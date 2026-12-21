#!/usr/bin/env bash
# G3/G4 packaging contract test for stainless-dotty-plugin release asset (CAN-4054).
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
WF="$REPO_ROOT/.github/workflows/stainless-release.yml"
SMOKE="$REPO_ROOT/scripts/smoke-dotty-plugin.sh"

fail() {
  echo "FAIL: $*" >&2
  exit 1
}

[ -f "$WF" ] || fail "missing workflow $WF"
[ -x "$SMOKE" ] || fail "missing executable smoke script $SMOKE"

grep -q 'stainless-dotty-plugin/packageBin' "$WF" \
  || fail "stainless-release.yml must build stainless-dotty-plugin/packageBin"
grep -q 'scripts/smoke-dotty-plugin.sh' "$WF" \
  || fail "stainless-release.yml must invoke scripts/smoke-dotty-plugin.sh"
grep -Eq 'sha256sum.*stainless-dotty-plugin-.*\.jar' "$WF" \
  || fail "stainless-release.yml must hash stainless-dotty-plugin-<ver>.jar into SHA256SUMS"
grep -Eq 'stainless-dotty-plugin-.*\.jar' "$WF" \
  || fail "stainless-release.yml must attach stainless-dotty-plugin-<ver>.jar to the GitHub release"

# Positive + negative checks for smoke-dotty-plugin.sh using a scratch jar.
TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

GOOD_JAR="$TMP_DIR/stainless-dotty-plugin-0.11.5-cancore.1.jar"
BAD_JAR="$TMP_DIR/empty-plugin.jar"
MISSING_XML_JAR="$TMP_DIR/no-xml.jar"

mkdir -p "$TMP_DIR/good" "$TMP_DIR/noxml"
echo "<plugin><name>stainless</name></plugin>" > "$TMP_DIR/good/scalac-plugin.xml"
echo "dummy" > "$TMP_DIR/noxml/README.txt"
(cd "$TMP_DIR/good" && python3 -c "import sys, zipfile; z=zipfile.ZipFile(sys.argv[1],'w'); z.write('scalac-plugin.xml'); z.close()" "$GOOD_JAR")
(cd "$TMP_DIR/noxml" && python3 -c "import sys, zipfile; z=zipfile.ZipFile(sys.argv[1],'w'); z.write('README.txt'); z.close()" "$MISSING_XML_JAR")
: > "$BAD_JAR"

OUT="$("$SMOKE" "$GOOD_JAR")"
echo "$OUT" | grep -q 'OK:' || fail "smoke script did not report OK for valid jar: $OUT"
echo "$OUT" | grep -Eq '[0-9a-f]{64}  ' || fail "smoke script did not emit sha256sum line: $OUT"

if "$SMOKE" "$BAD_JAR" >/dev/null 2>&1; then
  fail "smoke script accepted an empty jar"
fi
if "$SMOKE" "$MISSING_XML_JAR" >/dev/null 2>&1; then
  fail "smoke script accepted a jar missing scalac-plugin.xml"
fi
if "$SMOKE" "$TMP_DIR/does-not-exist.jar" >/dev/null 2>&1; then
  fail "smoke script accepted a missing jar path"
fi

echo "PASS: stainless-dotty-plugin packaging contract and smoke checks passed"
