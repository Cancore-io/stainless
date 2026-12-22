#!/usr/bin/env bash
# Validates a packaged stainless-dotty-plugin JAR artifact and prints its SHA-256 (CAN-4054).
set -euo pipefail

if [ "$#" -ne 1 ]; then
  echo "usage: smoke-dotty-plugin.sh <path-to-stainless-dotty-plugin.jar>" >&2
  exit 2
fi

JAR="$1"
[ -f "$JAR" ] || { echo "FAIL: plugin jar not found: $JAR" >&2; exit 1; }
[ -s "$JAR" ] || { echo "FAIL: plugin jar is empty: $JAR" >&2; exit 1; }

if command -v jar >/dev/null 2>&1; then
  ENTRIES="$(jar tf "$JAR")"
elif command -v unzip >/dev/null 2>&1; then
  ENTRIES="$(unzip -Z1 "$JAR")"
else
  echo "FAIL: neither 'jar' nor 'unzip' is available to inspect $JAR" >&2
  exit 1
fi

# Scala 3 (Dotty) compiler plugins use plugin.properties, not Scala 2's scalac-plugin.xml.
if ! grep -qx 'plugin.properties' <<<"$ENTRIES"; then
  echo "FAIL: $JAR does not contain plugin.properties" >&2
  exit 1
fi

if command -v unzip >/dev/null 2>&1; then
  PLUGIN_PROPS="$(unzip -p "$JAR" plugin.properties)"
elif command -v python3 >/dev/null 2>&1; then
  PLUGIN_PROPS="$(python3 -c 'import sys, zipfile; sys.stdout.write(zipfile.ZipFile(sys.argv[1]).read("plugin.properties").decode("utf-8"))' "$JAR")"
else
  echo "FAIL: neither 'unzip' nor 'python3' is available to read plugin.properties from $JAR" >&2
  exit 1
fi

if ! tr -d '\r' <<<"$PLUGIN_PROPS" | grep -qx 'pluginClass=stainless\.frontends\.dotc\.StainlessPlugin'; then
  echo "FAIL: $JAR plugin.properties missing pluginClass=stainless.frontends.dotc.StainlessPlugin" >&2
  exit 1
fi

echo "OK: $JAR contains plugin.properties with StainlessPlugin ($(wc -c < "$JAR" | tr -d '[:space:]') bytes)"
sha256sum "$JAR"
