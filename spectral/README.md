# The spectral plane for sparse counting

[`SpectralCounting.spectralPlane`](SpectralCounting.lean) constructs the
[full four-leg price system](../SparseCounting/FourierSaturation.lean) used by
the [counting proofs](../FORMALIZATION.md#fourier-rigidity). It imports
[OpenAI's plane existence theorem](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/LinearAlgebra/SpectralBooks/EveryField.lean#L66-L70)
and proves the rules for our gate convention. The resulting rank and
communication lower bounds have no geometric premise.

## Build

This directory is a separate Lake project. Run these commands from here
with Git, Elan and a POSIX shell. The combined proof imports
7,274 modules from the upstream repository. On this machine the first
build used about 57 GiB including intermediate files.

```sh
sh prepare.sh
lake exe cache get
lake build
lake env lean --trust=0 SpectralChecks.lean
lake env leanchecker --verbose SpectralCounting OAI.LinearAlgebra.SpectralBooks.EveryField
```

[`prepare.sh`](prepare.sh) checks out three pinned revisions in
`.lake/packages`. It selects [the relevant upstream source directories](upstream.paths)
and applies the upstream compatibility patches for `lemmata` and
`fixed-point-theorems` to their local checkouts. The mathlib pin in
[`lakefile.toml`](lakefile.toml) agrees with the upstream revision.
The package uses Lean 4.34.1 and compiles the parent project's original
Lean sources into its own `.lake/build`. The parent build stays on its
own Lean version and never imports this package.

To audit the counting proofs again under the geometry toolchain, use
`lake env lean --trust=0 ../SparseCountingChecks.lean` and
`lake env leanchecker --verbose SparseCounting`. On a machine with
limited memory, set `LEAN_NUM_THREADS` to limit parallel compilation.

For a faster check of the translation, run `lake build SpectralCounting.Plane`
after preparation and cache retrieval. That target checks the implication
from the statement of `matrix_spectral_plane` to `Fourier.SpectralPlane`.
The default build also checks the upstream existence proof, applies it,
and verifies the [axiom guards and proof dependencies](SpectralChecks.lean).

## Proof

1. [Gates](SpectralCounting/Gates.lean) represents a matrix with inputs
   indexing the rows as a four-legged tensor. It proves agreement with
   the upstream diagonal phase and identifies the Euclidean distances.
2. [Local maps](SpectralCounting/LocalMaps.lean) handles independent
   changes to the four registers. [Contraction](SpectralCounting/Contraction.lean)
   groups the two gates at six sites. Two local pairings sum out the
   intermediate indices, giving ordinary matrix multiplication. Coincident
   physical positions are allowed.
3. [Wires](SpectralCounting/Wires.lean) exchanges the two output legs and
   identifies the registers by a bijection when they have equal size.
   [Common site](SpectralCounting/CommonSite.lean) copies both labels to
   any point, then applies a linear functional there. This gives the
   entrywise multiplier rule even for weights that vanish.
   [Copying](SpectralCounting/Copying.lean) combines it with the input
   motion bound.
4. [Normalization](SpectralCounting/Normalization.lean) reads the scale
   of a spectral point from the shared binary label and proves the sum
   inequality for arbitrary gates. [Placement](SpectralCounting/Placement.lean)
   translates the rectangle to the upstream coordinates, where that
   label costs $L+W$. The proof includes rectangles on either axis.
5. [Plane](SpectralCounting/Plane.lean) uses the [upstream tangent plane](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/LinearAlgebra/FiniteFourier/RadialPlaneLaws.lean#L60-L65)
   to obtain a single sublinear price for every finite format over a field.
   We then use the counting project's [weighted swap](../SparseCounting/FourierSwap.lean)
   and [finite distance bound](../SparseCounting/PlaneEstimate.lean)
   to prove saturation.

## Statements

All names in the table are in `SpectralCounting` and are exported from
[the root module](SpectralCounting.lean).

| Name | Result |
| --- | --- |
| `spectralPlane` | The complete `SparseCounting.Fourier.SpectralPlane` proposition |
| `williams` | Both assertions of [Williams's Theorem 1](https://people.csail.mit.edu/rrw/ai-findings/fourier-matrix-rigidity.pdf#page=2) for any full character table |
| `from_primitive_root` | The evaluation matrix under the original field hypotheses |
| `walsh_rigidity` | Strict rank and edit bounds in characteristic different from two |
| `majority_rank` | Sharp probabilistic rank for majority of ANDs in every fixed prime characteristic |
| `walsh_rank` | Sharp probabilistic rank for Walsh in odd prime characteristic |
| `character_rank` | Sharp bounds for tensor powers of a nontrivial full character table |
| `communication` | Public-coin AM and coAM lower bounds of $\Omega(\sqrt n)$ for majority of ANDs |
