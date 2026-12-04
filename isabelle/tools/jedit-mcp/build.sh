#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"

isabelle=${ISABELLE:-isabelle}
if [[ $("$isabelle" version) != Isabelle2025-2* ]]; then
    echo "This plugin requires Isabelle2025-2" >&2
    exit 1
fi
jdk=$("$isabelle" getenv -b ISABELLE_JDK_HOME)
isabelle_home=$("$isabelle" getenv -b ISABELLE_HOME)
classpath=$("$isabelle" getenv -b ISABELLE_CLASSPATH)
settings=$("$isabelle" getenv -b JEDIT_SETTINGS)

mkdir -p build
classes=$(mktemp -d "$PWD/build/classes.XXXXXXXX")
trap 'rmdir "$classes" 2>/dev/null || true' EXIT

"$jdk/bin/java" -cp "$classpath" dotty.tools.dotc.Main \
    -classpath "$classpath:$isabelle_home/lib/classes/isabelle.jar" \
    -deprecation -d "$classes" src/*.scala
"$jdk/bin/jar" --create --file build/jedit-mcp.jar -C "$classes" . -C src plugin.props
find "$classes" -type f -delete
find "$classes" -depth -type d -empty -delete

if [[ ${1:-} == --install ]]; then
    mkdir -p "$settings/jars"
    install -m 644 build/jedit-mcp.jar "$settings/jars/jedit-mcp.jar"
fi
