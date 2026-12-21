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

if ! grep -qx 'scalac-plugin.xml' <<<"$ENTRIES"; then
  echo "FAIL: $JAR does not contain scalac-plugin.xml" >&2
  exit 1
fi

echo "OK: $JAR contains scalac-plugin.xml ($(wc -c < "$JAR" | tr -d '[:space:]') bytes)"
sha256sum "$JAR"
