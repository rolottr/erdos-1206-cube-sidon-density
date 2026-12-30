#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/lean"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
sources=(LocalCubes.lean LocalCubes/*.lean)
if grep -nE '\b(sorry|admit|native_decide|axiom|unsafe)\b' "${sources[@]}"; then
    exit 1
fi
modules=()
for file in "${sources[@]}"; do
    name=${file%.lean}
    modules+=("${name//\//.}")
done
test "${#modules[@]}" -eq 8
test "$(sort -u targets.txt | wc -l)" -eq 33
lean --version
lake build LocalCubes
lake env leanchecker "${modules[@]}"
audit=$(mktemp -d)
trap 'rm -rf "$audit"' EXIT
{
    echo 'import LocalCubes'
    sed 's/^/#print axioms /' targets.txt
} > "$audit/Audit.lean"
lake env lean "$audit/Audit.lean" | tee "$audit/result"
diff -u axioms.txt "$audit/result"
