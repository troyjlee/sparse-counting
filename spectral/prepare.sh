#!/bin/sh
# Prepare only the external sources needed by SpectralCounting.
# Lake handles mathlib and its dependencies through lake-manifest.json.
set -eu
cd "$(dirname "$0")"
mkdir -p .lake/packages

# Each directory belongs to this build. Never reset an existing checkout.
checkout_dependency() {
    dir=.lake/packages/$1
    url=$2
    rev=$3
    if [ ! -d "$dir/.git" ]; then
        mkdir "$dir"
        git -C "$dir" init -q
        git -C "$dir" remote add origin "$url"
    fi
    if [ "$(git -C "$dir" remote get-url origin)" != "$url" ]; then
        echo "Unexpected origin in $dir" >&2
        exit 1
    fi
    if git -C "$dir" rev-parse --verify HEAD >/dev/null 2>&1; then
        if [ "$(git -C "$dir" rev-parse HEAD)" != "$rev" ]; then
            echo "Expected commit $rev in $dir" >&2
            exit 1
        fi
        return
    fi
    if [ "$1" = openai-math ]; then
        git -C "$dir" config remote.origin.promisor true
        git -C "$dir" config remote.origin.partialclonefilter blob:none
        git -C "$dir" fetch --no-tags --depth=1 --filter=blob:none origin "$rev"
        git -C "$dir" sparse-checkout init --no-cone
        git -C "$dir" sparse-checkout set --no-cone --stdin < upstream.paths
    else
        git -C "$dir" fetch --no-tags --depth=1 origin "$rev"
    fi
    git -C "$dir" checkout --detach "$rev"
}

apply_upstream_patch() {
    dir=.lake/packages/$1
    patch="$PWD/.lake/packages/openai-math/lean/patches/$1-lean4341.patch"
    if ! git -C "$dir" apply --reverse --check "$patch" 2>/dev/null; then
        git -C "$dir" apply --check "$patch"
        git -C "$dir" apply "$patch"
    fi
}

checkout_dependency openai-math https://github.com/openai/math.git \
    d8a83e95f2784780115951f4e26343f0de305676
checkout_dependency lemmata https://github.com/ZIB-IOL/lemmata.git \
    a2dd430f283febd755a6ee6932d0b0fdabfb330c
checkout_dependency fixed-point-theorems https://github.com/harfe/fixed-point-theorems-lean4.git \
    770940ddf9878cf61952ed53d910b92bca841838
apply_upstream_patch lemmata
apply_upstream_patch fixed-point-theorems
cmp lean-toolchain .lake/packages/openai-math/lean/lean-toolchain
