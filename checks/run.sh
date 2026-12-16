#!/bin/sh
set -eu
cd "$(dirname "$0")"
for test_file in check_*.py; do
    printf '\n%s\n' "$test_file"
    python3 -B "$test_file"
done
