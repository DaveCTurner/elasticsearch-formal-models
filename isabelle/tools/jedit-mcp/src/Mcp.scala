package jedit_mcp

import isabelle.JSON

import java.io.{BufferedReader, BufferedWriter, IOException, InputStreamReader, OutputStreamWriter}
import java.net.{StandardProtocolFamily, UnixDomainSocketAddress}
import java.nio.channels.{Channels, ServerSocketChannel, SocketChannel}
import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path, StandardCopyOption}
import java.nio.file.attribute.PosixFilePermissions
import java.util.concurrent.{ConcurrentHashMap, Executors}
import scala.util.control.NonFatal

private[jedit_mcp] object Mcp {
  type Obj = JSON.Object.T
  val obj = JSON.Object

  private val versions = Set("2024-11-05", "2025-03-26", "2025-06-18", "2025-11-25")

  def argument[A](value: Option[A], name: String): A =
    value.getOrElse(throw new IllegalArgumentException(s"Missing or invalid $name"))

  def tool(name: String, description: String, required: List[String], properties: (String, Obj)*): Obj =
    obj("name" -> name, "description" -> description,
      "inputSchema" -> obj("type" -> "object", "properties" -> obj(properties*),
        "required" -> required, "additionalProperties" -> false))

  def result(value: Obj, failed: Boolean = false): Obj =
    obj("content" -> List(obj("type" -> "text", "text" -> JSON.Format(value))),
      "structuredContent" -> value, "isError" -> failed)

  /** MCP requests on one connection. The stdio adapter forwards these messages unchanged. */
  final class Connection(tools: List[Obj], call: (String, Obj) => Obj) {
    private var initialized = false
    private var version = ""
    private val names = tools.flatMap(JSON.string(_, "name")).toSet

    def handle(line: String): Option[Obj] = {
      val parsed = try { JSON.parse(line, strict = false) } catch {
        case NonFatal(_) => return Some(error(null, -32700, "Invalid JSON"))
      }

      JSON.Object.unapply(parsed) match {
        case Some(request) if JSON.string(request, "jsonrpc").contains("2.0") =>
          val id = request.getOrElse("id", null)
          JSON.string(request, "method") match {
            case None => Some(error(id, -32600, "Missing method"))
            case Some(_) if !request.contains("id") => None
            case Some(method) =>
              val params = request.getOrElse("params", obj.empty)
              val reply = method match {
                case "initialize" =>
                  JSON.string(params, "protocolVersion") match {
                    case Some(requested) if !initialized =>
                      initialized = true
                      version = if (versions(requested)) requested else "2025-11-25"
                      success(id, obj("protocolVersion" -> version,
                        "capabilities" -> obj("tools" -> obj.empty),
                        "serverInfo" -> obj("name" -> "isabelle-jedit", "version" -> "0.4.0")))
                    case _ => error(id, -32602, "Expected one initialize request with protocolVersion")
                  }
                case "ping" => success(id, obj.empty)
                case _ if !initialized => error(id, -32000, "Initialize the connection first")
                case "tools/list" => success(id, obj("tools" -> tools))
                case "tools/call" =>
                  val args = params match {
                    case JSON.Object(fields) => fields.getOrElse("arguments", obj.empty)
                    case _ => null
                  }
                  (JSON.string(params, "name"), JSON.Object.unapply(args)) match {
                    case (Some(name), Some(arguments)) if names(name) =>
                      val value = try { call(name, arguments) } catch {
                        case NonFatal(e) => result(obj("message" -> Option(e.getMessage)
                          .getOrElse(e.getClass.getSimpleName)), failed = true)
                      }
                      success(id, if (version < "2025-06-18") value - "structuredContent" else value)
                    case _ => error(id, -32602, "Expected a known tool name and an arguments object")
                  }
                case _ => error(id, -32601, s"Unknown method $method")
              }
              Some(reply)
          }
        case _ => Some(error(null, -32600, "Invalid JSON-RPC request"))
      }
    }

    private def success(id: JSON.T, value: Obj): Obj =
      obj("jsonrpc" -> "2.0", "id" -> id, "result" -> value)

    private def error(id: JSON.T, code: Int, message: String): Obj =
      obj("jsonrpc" -> "2.0", "id" -> id, "error" -> obj("code" -> code, "message" -> message))
  }
}

/** The socket lives in a private directory. The endpoint file contains its path. */
private[jedit_mcp] final class LocalServer(endpoint: Path, connection: () => Mcp.Connection)
    extends AutoCloseable {
  private val privateDir = Files.createTempDirectory(Path.of("/tmp"), "isabelle-mcp-",
    PosixFilePermissions.asFileAttribute(PosixFilePermissions.fromString("rwx------")))
  private val socket = privateDir.resolve("mcp.sock")
  private val listener = ServerSocketChannel.open(StandardProtocolFamily.UNIX)
  private val workers = Executors.newVirtualThreadPerTaskExecutor()
  private val clients = ConcurrentHashMap.newKeySet[SocketChannel]()
  private val lifecycle = new Object
  @volatile private var closed = false

  def start(): Unit = {
    listener.bind(UnixDomainSocketAddress.of(socket))
    Files.createDirectories(endpoint.getParent)
    val temp = Files.createTempFile(endpoint.getParent, "endpoint-", ".tmp")
    try {
      Files.writeString(temp, socket.toString + "\n")
      Files.move(temp, endpoint, StandardCopyOption.ATOMIC_MOVE, StandardCopyOption.REPLACE_EXISTING)
    } finally Files.deleteIfExists(temp)

    workers.submit(new Runnable {
      override def run(): Unit = {
        try {
          while (!closed) {
            val client = listener.accept()
            lifecycle.synchronized {
              if (closed) client.close()
              else {
                clients.add(client)
                workers.submit(new Runnable { override def run(): Unit = serve(client) })
              }
            }
          }
        } catch { case _: IOException if closed => () }
      }
    })
  }

  private def serve(client: SocketChannel): Unit = {
    try {
      val input = new BufferedReader(new InputStreamReader(Channels.newInputStream(client), UTF_8))
      val output = new BufferedWriter(new OutputStreamWriter(Channels.newOutputStream(client), UTF_8))
      val rpc = connection()
      var line = input.readLine()
      while (line != null && !closed) {
        rpc.handle(line).foreach { response =>
          output.write(JSON.Format(response))
          output.newLine()
          output.flush()
        }
        line = input.readLine()
      }
    } catch { case _: IOException => () }
    finally {
      clients.remove(client)
      client.close()
    }
  }

  override def close(): Unit = {
    lifecycle.synchronized {
      closed = true
      listener.close()
      clients.forEach(_.close())
      workers.shutdownNow()
    }
    if (Files.exists(endpoint) && Files.readString(endpoint).trim == socket.toString)
      Files.deleteIfExists(endpoint)
    Files.deleteIfExists(socket)
    Files.deleteIfExists(privateDir)
  }
}
