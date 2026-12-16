# Sparse counting

This Lean 4 project proves sharp bounds on the degree and sparsity of
probabilistic polynomials for counting. It also proves that for every fixed
$\alpha<1/2$, one division-free circuit for each shape multiplies
$n\times m$ by $m\times n$ matrices with $m\le n^\alpha$ over **every
commutative ring with identity**.

| Working draft | Lean entry point | Guide |
| --- | --- | --- |
| [Sparse probabilistic polynomials for counting](output/pdf/sparse-counting.pdf) · [TeX](paper/sparse-counting.tex) | [Counting](SparseCounting/CountBound.lean) · [Lower bounds](SparseCounting/LowerBounds.lean) | [Counting proof](FORMALIZATION.md#joint-counting) |
| [Rectangular matrix multiplication over commutative rings](output/pdf/rectangular-multiplication.pdf) · [TeX](paper/rectangular-multiplication.tex) | [Universal program](SparseCounting/WideTheorem.lean) | [Circuit proof](FORMALIZATION.md#rectangular-products-below-one-half) |

The [proof guide](FORMALIZATION.md) gives the hypotheses, explicit
thresholds and dependencies. [SparseCounting.lean](SparseCounting.lean)
imports the main project. The [spectral project](spectral/README.md)
supplies the geometry used for the Fourier rigidity, rank and communication
lower bounds.

## Counting all weights at once

For a fixed prime $p$ and $1\le A\le n$, a single sample gives all
$n+1$ indicators of the Hamming weight of a Boolean input. At each
fixed input, the probability of **any** wrong indicator is at most
$2^{-A}$. The degree is $O_p(\sqrt{nA})$ and the total number of
monomials is $2^{O_p(\sqrt{nA})}$. Even majority requires both orders
of growth for $\log_2 3\le A\le n$.

The construction separates each integer into a multiple of a growing
power of $p$ and a remainder. Raising the place values of the remainders
keeps their low digits zero and limits the number of monomials.
The [expansion theorem](SparseCounting/ExpansionTime.lean) bounds the
expected work of sampling and expanding the entire table.

For a prime power $q=p^e$, set $H=\sqrt{nA}$ and $D=\min(q,H)$.
The [residue indicators](SparseCounting/ResidueBound.lean) have degree
$O_p(D)$ and total log-sparsity $O_p(D(1+\log_2(H/D)))$. The
[matching lower bounds](SparseCounting/LowerBounds.lean) hold over
every field.

## Rectangular multiplication

[`SparseCounting.rectangular_ring_program`](SparseCounting/WideTheorem.lean)
chooses the gates and all $n^2$ output wires before quantifying over
the coefficient ring and the inputs. For each fixed $\alpha<1/2$ the
gate count is at most

$$
C_\alpha n^2 (1+\lceil\log_2 n\rceil)^{d_\alpha}
\qquad\text{when } m\le n^\alpha .
$$

Only $0,1,-1$ are free constants. Every binary addition and multiplication
is counted. The proof adapts the construction in
[Williams, Sections 4–6](https://people.csail.mit.edu/rrw/ai-findings/rect-mm.pdf).
It keeps the scale factors from interpolation, computes two scaled
products and combines them over the integers. The circuit bound is
nonuniform. It leaves the endpoint $\alpha=1/2$ and the time to
generate the circuit open.

At $m\le n^{0.172}$, the [base circuit](SparseCounting/ShortRingCircuit.lean)
uses $O(n^2(1+\log n)^5)$ gates. The [finite table algorithm](SparseCounting/ShortProducts.lean)
uses $O(n^2(1+\log n)^6)$ work including setup.

## Further results

- [Fourier rigidity](FORMALIZATION.md#fourier-rigidity) follows from
  the spectral plane for every field. The separate spectral build
  proves the required rules from the pinned
  [OpenAI theorem](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/LinearAlgebra/SpectralBooks/EveryField.lean#L66-L70).
- For majority of coordinatewise ANDs, the
  [logarithm of the probabilistic rank](FORMALIZATION.md#probabilistic-rank-and-communication)
  is $\Theta_p(\sqrt{nA})$ at error $2^{-A}$ in every fixed prime
  characteristic, for $\log_2 3\le A\le n$. Both public-coin AM and
  coAM cost $\Omega(\sqrt n)$. See the
  [unconditional declarations](spectral/SpectralCounting.lean).
- [Batched Hamming nearest neighbors](FORMALIZATION.md#batched-hamming-nearest-neighbors)
  uses the binary specialization of the finite table algorithm.
  With $N$ queries and $N$ database points in dimension
  $d=\lceil c\log_2 N\rceil$, it finds exact witnesses simultaneously
  with failure probability at most $N^{-\beta}$ and work
  $O_\beta(N^{2-\delta/c}(d+1)^9)$.

## Build and verify

With [Elan](https://github.com/leanprover/elan) installed, run these
commands from the repository root. The [toolchain](lean-toolchain) and
[dependencies](lake-manifest.json) are pinned.

```sh
lake exe cache get
lake build --wfail
lake env lean --trust=0 SparseCountingChecks.lean
```

The main build compiles both papers' counting and multiplication results
using mathlib. To build just the rectangular program and its dependencies,
run `lake build SparseCounting.WideTheorem` after fetching the cache.
The [axiom checks](SparseCountingChecks.lean) guard the named theorems.
To replay the project modules with the Lean kernel, run
`lake env leanchecker --verbose SparseCounting`.

The [spectral build](spectral/README.md#build) recompiles the main
sources with the toolchain used by the upstream geometry library.
Run it separately from the root.

```sh
(
  cd spectral
  sh prepare.sh
  lake exe cache get
  lake build
  lake env lean --trust=0 SpectralChecks.lean
  lake env lean --trust=0 ../SparseCountingChecks.lean
)
```

## Computational checks and papers

Run `sh checks/run.sh` with Python 3.10 or newer. The [finite checks](checks/)
use the standard library. For the two multiplication constructions,
run `python3 -B checks/check_short_products.py` and
`python3 -B checks/check_ring_lift.py`. They test small examples over
the integers and rings with zero divisors.

Run `sh paper/build.sh` with TeX Live and latexmk to rebuild
[both PDFs](output/pdf/). The vector figure is included. To regenerate
it, use `python3 paper/figure.py` with ReportLab installed.

Both manuscripts are working drafts. AI systems contributed to the
mathematical arguments, Lean proofs and exposition. Lean verifies the
formal declarations. The prose and its correspondence with those
declarations remain open to review.
