import SparseCounting.ResidueBound
import SparseCounting.LowerBounds
import SparseCounting.FourierTables
import SparseCounting.ExpansionTime
import SparseCounting.Nearest
import SparseCounting.ShortProducts
import SparseCounting.ShortRingCircuit
import SparseCounting.WideTheorem

/-!
# Sparse counting

`SparseCounting.Layout.exact_digit`, `SparseCounting.Layout.lemma_four`
and `SparseCounting.Layout.lemma_five` prove the three construction lemmas.
`SparseCounting.counting` gives explicit bounds at integral accuracy.
`SparseCounting.counting_real` and `SparseCounting.residue_upper` give the
degree, total size and pointwise error bounds at real accuracy for the
full count and prime-power residues.
`SparseCounting.counting_expansion_time` bounds expected work for a
specified fair-bit program that emits all the count indicators.

`SparseCounting.batched_hamming` proves the simultaneous nearest-neighbor
guarantee and bounds the dimensions of every rectangular product.
`SparseCounting.batched_hamming_engine` gives the work bound for any
routine satisfying the short-product cost hypothesis.
`SparseCounting.short_ring_products` proves the finite table bound over
any commutative ring for widths through h^0.172. `SparseCounting.short_ring_circuit`
counts additions and multiplications in a single circuit for all outputs.
`SparseCounting.short_binary_products` specializes the algorithm to the
binary field. `SparseCounting.batched_hamming_time` instantiates the search
with this algorithm and needs no multiplication hypothesis.

`SparseCounting.rectangular_ring_program` gives one program for all
commutative rings for each shape with inner dimension at most n^α,
for any fixed α < 1/2. It uses n² times a polylogarithmic number of
binary addition and multiplication gates, with literals 0, 1 and -1.

`SparseCounting.majority_lower`, `SparseCounting.counting_lower` and
`SparseCounting.residue_lower` prove matching lower bounds over any field
for arbitrary probability distributions.

`SparseCounting.rank_upper` and `SparseCounting.tensor_upper` give the
unconditional rank upper bounds. `SparseCounting.williams_theorem_one`
derives both Fourier rigidity claims from the spectral plane rules.
`SparseCounting.williams_from_primitive_root` constructs the character
table from Williams's field hypotheses. `SparseCounting.williams_walsh`
specializes both claims to the Walsh matrix.
`SparseCounting.majority_rank_from_geometry` and
`SparseCounting.communication_from_geometry` use the same hypothesis.
`SparseCounting.Fourier.RectangleGeometry.characters` handles tensor
powers of full character tables. See FORMALIZATION.md for the dependencies.
-/
