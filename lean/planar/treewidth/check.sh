#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd -P)
cd "$here"
case "${1:-all}" in
  all|converse|positive) mode="${1:-all}" ;;
  *) printf '%s\n' 'usage: sh check.sh [all|converse|positive]' >&2; exit 2 ;;
esac
lean_bin=${LEAN_BIN:-lean}
if ! "$lean_bin" --version | grep -F 'version 4.35.0'; then
  printf '%s\n' 'This release requires Lean 4.35.0.' >&2
  exit 2
fi
if [ "$mode" != positive ]; then
  if [ -z "${MATHLIB_ROOT:-}" ]; then
    printf '%s\n' 'Point MATHLIB_ROOT at the pinned, built Mathlib checkout; see README.' >&2
    exit 2
  fi
  mathlib=$(CDPATH='' cd -- "$MATHLIB_ROOT" && pwd -P)
  expected=56a005855ea17e0b0958f73ec801ae140b0a1679
  actual=$(git -C "$mathlib" rev-parse HEAD)
  if [ "$actual" != "$expected" ]; then
    printf 'Expected Mathlib %s, found %s\n' "$expected" "$actual" >&2
    exit 2
  fi
  if [ ! -d "$mathlib/.lake/build/lib/lean" ]; then
    printf '%s\n' 'Build the pinned Mathlib or fetch its Lake cache before replay.' >&2
    exit 2
  fi
  mathlib_libs="$mathlib/.lake/build/lib/lean"
  for dep in "$mathlib"/.lake/packages/*; do
    if [ -d "$dep/.lake/build/lib/lean" ]; then
      mathlib_libs="$mathlib_libs:$dep/.lake/build/lib/lean"
    fi
  done
  printf '%s\n' '--- Theorem 2: treewidth-two converse ---'
  LEAN_BIN="$lean_bin" LEAN_PATH="$mathlib_libs" sh "$here/converse/check-kernel.sh"
fi
if [ "$mode" != converse ]; then
  printf '%s\n' '--- Theorem 2: treewidth-three positive witness ---'
  LEAN_BIN="$lean_bin" LEAN_PATH= sh "$here/positive/check.sh"
fi
printf 'V2 Theorem 2 (%s): PASS\n' "$mode"

