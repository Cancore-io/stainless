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

grep -q 'stainless-dotty-plugin/Compile/packageBin' "$WF" \
  || fail "stainless-release.yml must resolve stainless-dotty-plugin/Compile/packageBin via sbt"
if grep -q 'frontends/stainless-dotty-plugin/target' "$WF"; then
  fail "stainless-release.yml must not search frontends/stainless-dotty-plugin/target (packageBin emits to frontends/dotty/target)"
fi
grep -q 'scripts/smoke-dotty-plugin.sh' "$WF" \
  || fail "stainless-release.yml must invoke scripts/smoke-dotty-plugin.sh"
grep -Eq 'sha256sum.*stainless-dotty-plugin-.*\.jar' "$WF" \
  || fail "stainless-release.yml must hash stainless-dotty-plugin-<ver>.jar into SHA256SUMS"
grep -Eq 'stainless-dotty-plugin-.*\.jar' "$WF" \
  || fail "stainless-release.yml must attach stainless-dotty-plugin-<ver>.jar to the GitHub release"

# Positive + negative checks for smoke-dotty-plugin.sh using scratch jars.
TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

GOOD_JAR="$TMP_DIR/stainless-dotty-plugin-0.11.5-cancore.1.jar"
BAD_JAR="$TMP_DIR/empty-plugin.jar"
SCALA2_ONLY_JAR="$TMP_DIR/scala2-only.jar"
WRONG_CLASS_JAR="$TMP_DIR/wrong-class.jar"

mkdir -p "$TMP_DIR/good" "$TMP_DIR/scala2" "$TMP_DIR/wrong"
printf 'pluginClass=stainless.frontends.dotc.StainlessPlugin\n' > "$TMP_DIR/good/plugin.properties"
echo "<plugin><name>stainless</name></plugin>" > "$TMP_DIR/scala2/scalac-plugin.xml"
printf 'pluginClass=example.WrongPlugin\n' > "$TMP_DIR/wrong/plugin.properties"
(cd "$TMP_DIR/good" && python3 -c "import sys, zipfile; z=zipfile.ZipFile(sys.argv[1],'w'); z.write('plugin.properties'); z.close()" "$GOOD_JAR")
(cd "$TMP_DIR/scala2" && python3 -c "import sys, zipfile; z=zipfile.ZipFile(sys.argv[1],'w'); z.write('scalac-plugin.xml'); z.close()" "$SCALA2_ONLY_JAR")
(cd "$TMP_DIR/wrong" && python3 -c "import sys, zipfile; z=zipfile.ZipFile(sys.argv[1],'w'); z.write('plugin.properties'); z.close()" "$WRONG_CLASS_JAR")
: > "$BAD_JAR"

OUT="$("$SMOKE" "$GOOD_JAR")"
echo "$OUT" | grep -q 'OK:' || fail "smoke script did not report OK for valid jar: $OUT"
echo "$OUT" | grep -Eq '[0-9a-f]{64}  ' || fail "smoke script did not emit sha256sum line: $OUT"

if "$SMOKE" "$BAD_JAR" >/dev/null 2>&1; then
  fail "smoke script accepted an empty jar"
fi
if "$SMOKE" "$SCALA2_ONLY_JAR" >/dev/null 2>&1; then
  fail "smoke script accepted a jar with Scala 2 scalac-plugin.xml instead of plugin.properties"
fi
if "$SMOKE" "$WRONG_CLASS_JAR" >/dev/null 2>&1; then
  fail "smoke script accepted a jar with wrong pluginClass in plugin.properties"
fi
if "$SMOKE" "$TMP_DIR/does-not-exist.jar" >/dev/null 2>&1; then
  fail "smoke script accepted a missing jar path"
fi

echo "PASS: stainless-dotty-plugin packaging contract and smoke checks passed"
