#!/usr/bin/env bash

set -e

# --fast: all the projects but the two heavy ones, QOI and ZipLex
if [[ "$1" == "--fast" ]]; then
  FAST_BOLTS=true
  shift # past argument
fi
# --project <path>: only verify this bolts project (such as qoi)
if [[ "$1" == "--project" ]]; then
  PROJECT="$2"
  shift 2
fi

# TEST_DIR should exist
TEST_DIR=$1
echo "Moving to $TEST_DIR"
# mkdir -p "$TEST_DIR"
cd "$TEST_DIR" || exit 1


if [[ -d "bolts" ]]; then
  echo "Found bolts directory in $TEST_DIR!"
  cd bolts
  # We do not pull so that we can run the 
  # git pull || exit 1 
else
  git clone https://git:git@github.com/epfl-lara/bolts
  cd bolts || exit 1
fi

if [[ -n "$PROJECT" ]]; then
  echo "Only verifying the bolts project $PROJECT"
  # ZipLex exports a 32 GiB heap and starts eight solver workers. Leave room
  # for native solvers on the 16 GiB hosted runner without editing its proofs.
  normalized_project=${PROJECT#./}
  while [[ "$normalized_project" == */ ]]; do
    normalized_project=${normalized_project%/}
  done
  if [[ "$normalized_project" == lexers/regex/ziplex && "${RUNNER_ENVIRONMENT:-}" == github-hosted ]]; then
    real_stainless=$(command -v stainless-dotty)
    wrapper=$(mktemp -d)
    trap 'rm -rf "$wrapper"' EXIT
    cat > "$wrapper/stainless-dotty" <<'WRAPPER'
#!/usr/bin/env bash
set -eu
args=()
for arg in "$@"; do
  case "$arg" in
    -Dparallel=*) args+=("-Dparallel=2") ;;
    *) args+=("$arg") ;;
  esac
done
export _JAVA_OPTIONS="-Xmx8g -Xss64M -XX:+ExitOnOutOfMemoryError"
WRAPPER
    # shellcheck disable=SC2016
    printf 'exec %q "${args[@]}"\n' "$real_stainless" >> "$wrapper/stainless-dotty"
    chmod +x "$wrapper/stainless-dotty"
    export PATH="$wrapper:$PATH"
  fi
  bash ./run-one-test.sh stainless-dotty "$PROJECT"
elif [[ "$FAST_BOLTS" = true ]]; then
  echo "Running the fast bolts tests: all the projects but QOI and ZipLex"
  bash ./run-tests.sh --fast stainless-dotty
else
  bash ./run-tests.sh stainless-dotty
fi

cd ../.. || true
