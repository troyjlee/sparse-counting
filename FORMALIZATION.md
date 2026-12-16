# Lean proof guide

**The degree and total sparsity bounds for counting and residues are
proved in both directions.** The pointwise constructions apply for
$A\ge1$. The matching lower bounds cover $\log_2 3\le A\le n$ over
every field, with explicit input thresholds below. The statements use
the namespace `SparseCounting`. The [expansion theorem](#expected-expansion-time)
also bounds the expected work of sampling and emitting the joint count table.
The [rank and communication proofs](#probabilistic-rank-and-communication)
derive the lower bounds from the [spectral-plane rules](#fourier-rigidity).
The [spectral project](spectral/README.md) proves these rules and exports
the results without a geometric hypothesis in the namespace `SpectralCounting`.

The [nearest-neighbor proof](#batched-hamming-nearest-neighbors) gives
simultaneous exact witnesses. The main library also verifies the
[short matrix product](#short-products-over-commutative-rings) used for the running time.
The [rectangular program](#rectangular-products-below-one-half) extends
the circuit bound to every fixed inner exponent below one half.

## From the papers to Lean

The table follows the numbering in the [counting paper](output/pdf/sparse-counting.pdf)
and the [rectangular multiplication paper](output/pdf/rectangular-multiplication.pdf).
Declarations in the main build use `SparseCounting`. Entries that use the
geometry library are qualified by `SpectralCounting`.

| Statement | Lean declarations | Details |
| --- | --- | --- |
| Theorem 1, counting | [`counting_real`](SparseCounting/CountBound.lean) and [`counting_expansion_time`](SparseCounting/ExpansionTime.lean) | [Joint table](#joint-counting) and [work model](#expected-expansion-time) |
| Theorem 2, residues | [`residue_upper`](SparseCounting/ResidueBound.lean) and [`residue_lower`](SparseCounting/LowerBounds.lean) | [Indicators](#joint-residues) and [restrictions](#matching-lower-bounds) |
| Lemmas 3–5, construction | [`Layout.exact_digit`](SparseCounting/Exact.lean), [`Layout.lemma_four`](SparseCounting/LemmaFour.lean), [`Layout.lemma_five`](SparseCounting/LemmaFive.lean) | [Digit costs](#exact-digit-and-residue-bounds), [scales](#scales-for-independent-inputs) and [coverage](#simultaneous-coverage-on-a-fixed-input) |
| Lemma 6 and Corollary 7, majority | [`majority_errors`](SparseCounting/Majority.lean) and [`majority_lower`](SparseCounting/LowerBounds.lean) | [Free cube](#majority-on-the-free-cube) |
| Theorem 8 and Corollary 9, rank and communication | [`SpectralCounting.majority_rank`, `SpectralCounting.character_rank` and `SpectralCounting.communication`](spectral/SpectralCounting.lean) | [Fourier rigidity](#fourier-rigidity) and [reduction](#probabilistic-rank-and-communication) |
| Corollary 10, nearest neighbors | [`batched_hamming_time`](SparseCounting/ShortProducts.lean) | [Batched search](#batched-hamming-nearest-neighbors) |
| Lemma 11, short products | [`short_ring_products`](SparseCounting/ShortProducts.lean) and [`short_ring_circuit`](SparseCounting/ShortRingCircuit.lean) | [Tabulation and gate counts](#short-products-over-commutative-rings) |
| Theorem 12 and rectangular Theorem 1 | [`rectangular_ring_program`](SparseCounting/WideTheorem.lean) | [Universal program](#rectangular-products-below-one-half) |
| Rectangular Lemma 2, terminal products | [`Wide.Base.leaf`](SparseCounting/WideBlock.lean) | [Base case](#counting-ring-operations) |

The main build needs only mathlib. For the spectral results, use the
[separate build instructions](spectral/README.md#build). The source files
state all finite thresholds and quantifiers. The paper uses asymptotic
notation, and several paper statements combine multiple Lean results.

## Exact digit and residue bounds

For any prime $p$, integer cutoff $T\ge2$, array length $2^k$ and slot
of the dyadic construction, [Layout.exact_digit](SparseCounting/Exact.lean)
gives an exact multilinear expansion of the digit at place $w=p^a$ with
$$
  \deg \le w,\qquad
  \#\text{terms}\le 2^{(\lfloor\log_2 T\rfloor+4098)w}.
$$
The array may include padding, permutations and repeated variables. A
[scalar expansion](SparseCounting/Sparse.lean) is a finite sum of
scalar multiples of squarefree monomials, evaluated on all Boolean inputs.
It counts repetitions even when coefficients cancel. Collecting terms
can only decrease this bound.

The proof bounds a stored integer at log-size $k$ by $p^{3k}$, so the
high branch needs only finitely many factors even for $w>2^k$.
The [integral budget](SparseCounting/Budget.lean) charges
$4(i+1)\lfloor w/2^{\lfloor i/16\rfloor}\rfloor$ at each scale $i$.
Grouping scales in blocks of 16 bounds their sum by $4096w$.
The constants here and below are upper bounds with no optimization.

[Layout.exact_residue](SparseCounting/Residue.lean) tests a prescribed
residue of one stored integer modulo $q=p^r$ with degree at most $q-1$
and at most $2^{(\lfloor\log_2 T\rfloor+4100)(q-1)}$ terms. This includes
$q=1$, used for a constant guess.

## Scales for independent inputs

[Layout.lemma_four](SparseCounting/LemmaFour.lean) applies to every
prime $p$, cutoff $T\ge1$ and $N=2^k\ge n$. The first $n$ inputs
have any product distribution on bits, followed by fixed zeros.
The permutation of the real bits is fixed here. The scales depend
only on the layout.

At a leaf of length $s$ the scale is $\sqrt s$. A node with $K$ blocks
and promotion factor $M$ assigns the high and low outputs scales
$\sqrt K(\sigma_j+M)$ and $\sqrt K M^2$ respectively. With
$$
  B_p=2p^2\sum_{i\ge0}(i+1)^2 2^{-i/16},
$$
the kernel checks that the series converges and that
$$
  \sigma_0\le (1+B_p)\sqrt N,\qquad
  \sum_{j\ne0}\sigma_j\sqrt{1+h_j}
      \le B_p\sqrt N/T^{1/16}.
$$
Position zero means the path taking the high branch at every split.
The proof bounds the weighted sum over all slots, subtracts the
leaf contribution $\sqrt N$ retained on that path, and multiplies
the excess by $T^{1/16}$ before summing over scales.

For each stored value $V_j$, Lean proves
$$
  \mathbb E\exp(t(V_j-\mathbb E V_j))\le\exp(t^2\sigma_j^2/2)
   \quad(t\in\mathbb R),\qquad
  \operatorname{Var}(V_j)\le\sigma_j^2.
$$
It also bounds the probability of an absolute deviation of at least
$u\sigma_j$ by $2\exp(-u^2/2)$ for $u\ge0$. For a partial sum over
a subset $S$ of the blocks, [Layout.partial_scales](SparseCounting/TreeMGF.lean)
replaces $\sqrt K$ by $\sqrt{|S|}$. The proof derives independence
of the block computations from the input law. Within each block
the scale for subtraction allows dependence between a value and
its own remainder.

## Simultaneous coverage on a fixed input

[Layout.lemma_five](SparseCounting/LemmaFive.lean) applies for any
$n\le N=2^k\le 2n$, $k\ge 4$, $T<N$, sample length $m\ge 1$ and real
$A\ge 1$. Fix the input before drawing a uniform permutation of its $n$
positions and an independent uniform tuple of $m$ positions with replacement.
Write $\theta$ for the fraction of ones in the input and $\widehat\theta$
for the fraction in the sample. For any $C\ge16$, the theorem gives
$$
 \Pr\left[\exists j,\quad
 |V_j-\mu_j(\widehat\theta)| >
 C\sigma_j\left(\sqrt{A+h_j}+\sqrt{nA/m}\right)\right]\le 2^{-A-1}.
$$
Here $\mu_j(t)$ is the product-law mean with bias $t$ on the real bits
and the same zero padding. [sampleWord](SparseCounting/Affinity.lean)
represents a count $v$ by a word with exactly $v$ ones. Consequently the
table `Layout.sampleCenter` uses only the observed count, even at $v=0,m$.

### Transferring the independent tails

The Lean proof uses a finite counting argument. For a prescribed pattern
on $a$ positions, let $P_a$ be its probability under the permutation
and $Q_a$ its probability under independent bits of bias $\theta$.
[permMass_bound](SparseCounting/Pattern.lean) proves
$$
  (n+1-a)P_a\le(n+1)Q_a.
$$
For a nonempty pattern choose a bit $b$ occurring at least
$1+(a-2)p_b$ times, where $p_b$ is its input frequency. Such a bit
exists by summing over the two colors, with $a=1$ immediate. Delete
one occurrence and let $c$ be the remaining multiplicity of $b$.
A [swap count](SparseCounting/Swap.lean) gives
$(n+1-a)P_a=(np_b-c)P_{a-1}$. Since $c\ge(a-2)p_b$, induction gives
the bound without dividing by either probability.

For $a\le n/2$, [permutation_domination](SparseCounting/Conditioning.lean)
therefore costs a factor of at most two for any event on those positions.
Each [quarter of the root blocks](SparseCounting/Quarters.lean)
uses at most $N/4\le n/2$ real positions. Applying Lemma 4 to each
quarter at radius $r\sigma_j/4$ gives
[the permutation estimate](SparseCounting/PermutationTail.lean)
$$
  \Pr[|V_j-\mu_j(\theta)|>r\sigma_j]\le16\exp(-r^2/32).
$$
The quarters can depend on one another. At $r=16\sqrt{A+h_j}$, the
[label sum](SparseCounting/TailBudget.lean) bounds the failure
probability over all slots by $32e^{-8A}$.

### Moving the center

Define the Bernoulli affinity
$\rho(p,q)=\sqrt{pq}+\sqrt{(1-p)(1-q)}$. For the two product laws
$P,Q$ on $d$ bits, [affinity_pow](SparseCounting/Affinity.lean) gives
$\sum_y\sqrt{P(y)Q(y)}=\rho(p,q)^d$.

[The sampling bound](SparseCounting/SampleTail.lean) is
$\Pr[\rho(\theta,\widehat\theta)^m<\delta]\le2\delta$ for $\delta\ge0$.
Split the bad event at $\theta$. On each nonempty side, choose the bad
sample bias $q$ closest to $\theta$. For every word on that side, $q$ lies between
$\theta$ and the word's empirical bias. Its [likelihood](SparseCounting/Likelihood.lean)
under $Q$ is at least its likelihood under $P$. Hence the probability of
this side is at most the sum of $\sqrt{P(y)Q(y)}$ over all sample words,
which is $\rho(\theta,q)^m<\delta$.

For the two laws on $n$ real bits, [affinity_center](SparseCounting/CenterShift.lean)
combines opposite exponential tilts. The observable cancels in the
geometric mean, and Lemma 4 bounds the arithmetic mean. For every real $t$,
$$
 \rho(p,q)^n\exp\left(t(\mu_j(p)-\mu_j(q))/2\right)
 \le \exp(\sigma_j^2t^2/2).
$$
Choosing $t=(\mu_j(p)-\mu_j(q))/(2\sigma_j^2)$ shows that whenever
$\rho(\theta,\widehat\theta)^m\ge e^{-8A}$, every center moves by at
most $8\sigma_j\sqrt{nA/m}$. This single sample event costs $2e^{-8A}$.
Combining both errors gives $34e^{-8A}\le2^{-A-1}$.

## Joint counting

[coverage](SparseCounting/CountBound.lean) specializes Lemma 5 to
`Covers p T n A` for $128\le T<n$, the least dyadic padding,
$m=\lfloor n/64\rfloor$, integer $A\ge1$ and $C=100$.
[Layout.radius_sum](SparseCounting/Radii.lean) proves
$\sum_j r_j\le R_p\sqrt{nA}$ with $R_p=\lceil2600(1+B_p)\rceil$.
The [integer windows](SparseCounting/Intervals.lean) start at
$\max(0,\lceil\mu_j-r_j\rceil)$ and use the least power $q_j$ of $p$
strictly above $\lfloor2r_j\rfloor$. They charge $q_j-1$ per modulus,
at most $4pR_p\lfloor\sqrt{nA}\rfloor$ in total.

For every fixed prime $p$, cutoff $T\ge128$, input length $n$ and
integer $A\ge1$, [counting](SparseCounting/CountBound.lean) gives one
joint predictor for all count indicators with pointwise error at most
$2^{-A}$ and
$$
 d=(T+8pR_p)\lfloor\sqrt{nA}\rfloor,\qquad
 \deg\le d,\qquad \#\text{terms across all outputs}
 \le 2^{(\lfloor\log_2 T\rfloor+4101)d}.
$$
The recursion uses exact interpolation for $n\le T$ or $A\ge n$. It
splits the failure budget equally, using accuracy $A+1$ for the sample.
Independent inner coins allow the sample guarantee to be applied at
each fixed outer outcome. [counting_real](SparseCounting/CountBound.lean)
fixes $T=4096$ and rounds real $A\ge1$ up. It gives one constant
depending only on $p$ for the degree and the logarithm of total size.

## Expected expansion time

[`counting_expansion_time`](SparseCounting/ExpansionTime.lean)
proves the time assertion of Theorem 1 together with the size, degree and
pointwise error assertions for the **same sampling program**. For each
prime $p$, $n\ge1$ and real $a\ge1$ it runs
[`Expansion.build`](SparseCounting/ExpansionStep.lean) with $T=4096$
and $A=\lceil a\rceil$. On every outcome it emits a table of degree at
most $d$ and size at most $2^d$, where $d\le C_p\sqrt{na}$. Its
deterministic work for each outcome and expected work including
sampling are at most $2^d$. Each fixed input has probability at most
$2^{-a}$ of an incorrect output vector.

### Synthetic centers

Use $B=A+1$ for both the recursive sample table and Lemma 5. Draw one
independent list $Y_1,\ldots,Y_n$ of uniform indices in $[m]$. At
proposed sample count $h$, the synthetic word has bit $[Y_i\le h]$ at
position $i$. Its stored values serve as integer centers. Conditional
on the real sample, the word for the true branch is distributed as
independent bits of bias $h/m$ before padding. The
[simultaneous bound](SparseCounting/SyntheticCenters.lean) charges
$2^{-B-1}$ each for the real and synthetic deviations and $2^{-B}$
for the recursive error. All branches share the list of indices.
This removes the need to compute the means in Lemma 5.

[Integer rounding](SparseCounting/IntegerRadii.lean) replaces each
square root by $u(x)=1+\lfloor\sqrt x\rfloor$. The rounded scale
$U_j$ lies in $[\sigma_j,2\sigma_j]$ since the unit lost on the high
branch is absorbed by $\sqrt K M$. The radius
$2600U_j u(B+h_j)$ lies between twice and 104 times the original
radius at precision $B$. No real quantities from the concentration
proof are needed to generate the windows.

### Expanding the residue indicators

[`Compiler.dyadic`](SparseCounting/SlotCompiler.lean) builds a tree
for a requested slot and power $q=p^r$. Its register has one collected
multilinear polynomial for each residue. A [join](SparseCounting/ResidueMachine.lean)
computes a cyclic convolution after applying the child transformation
to the right register. [Both transformations](SparseCounting/RegisterScan.lean)
depend only on the child residue modulo $q$. At every intermediate
step, zeroing the remaining blocks gives a valid input wiring to the
same layout. Thus the exact residue theorem and
[uniqueness on the Boolean cube](SparseCounting/Collected.lean) bound
each collected cell by $2^{(\lfloor\log_2 T\rfloor+4100)(q-1)}$ terms.
The existence proof of a sparse representation supplies a bound on
the computed dictionary. It supplies no coefficients to the program.

[Window expansion](SparseCounting/WindowRun.lean) visits every residue
tuple, checks for empty factors and enumerates the products of the
remaining keys. [Emission and composition](SparseCounting/Emit.lean)
use each sample term's label to select its branch. The
[counting program](SparseCounting/CountingProgram.lean) expands the
inner table only once.

### Work model and scope

The model charges field operations and operations on term records,
indices and integer parameters. The [join charge](SparseCounting/ResidueMachine.lean)
counts visits to pairs of keys before cancellation, including a header
per cell. With $v$ visits and $q$ residues it allows $(q+1)(v+1)^2$
work for separate passes with linear dictionary scans. The window
charge includes the tree evaluations, interval scans, tuple enumeration
and emitted terms. [Rejection sampling](SparseCounting/Rejection.lean)
uses blocks of $\lceil\log_2 q\rceil$ fair bits, with a geometric sum
for each accepted value and at most two trials in expectation. The
permutation is generated by $n$ successive finite choices.

For the [recurrence](SparseCounting/ExpansionBudget.lean), let
$H=\lfloor\sqrt{nA}\rfloor$, $L_p=8p\cdot104 R_p$ and
$W=2^{(\lfloor\log_2 T\rfloor+4101)(T+2L_p)H}$.
The inner width squared is at most $W$. The combined work is at
most $W^{32}$. [`polynomial_overhead`](SparseCounting/ExpansionTime.lean)
also permits a fixed power of $n+1$ per operation, including for
scanning support masks.

These are mathematical finite loops over sparse dictionaries. Lean
uses noncomputable finite enumerations when order is immaterial.
The formalization counts operations in this model and does not certify
machine instructions or Lean evaluator runtime. An independent
[finite check](checks/check_expansion.py) compares each prefix with
Boolean Möbius inversion, including padding and repeated wires.

## Joint residues

[residue_upper](SparseCounting/ResidueBound.lean) proves the upper bound
of Theorem 2. Fix a prime $p$, let $q=p^e$ with $e\ge0$, and take
$n\ge1$ and real $A\ge1$. Write $H=\sqrt{nA}$ and $D=\min(q,H)$.
One finite uniform draw gives all residue indicators over $\mathbb F_p$.
At every fixed input the probability of any incorrect output is at most
$2^{-A}$. Every draw has
$$
  \deg\le C_p D,\qquad
  \#\text{terms across all outputs}\le
  2^{C_p D(1+\log_2(H/D))}.
$$
[Table.CorrectMod](SparseCounting/ModOutput.lean) checks every natural
output index against the indicator of the residue. Indices above $n$
have no terms. This convention includes the case $q>n$.

For $q\ge H$ the full count predictor suffices. Group its terms by
the residue of their output label. The degree and total size stay
unchanged. For $q<H$ use the [dyadic parameters](SparseCounting/ModChoice.lean)
$$
  b=\lceil\log_2(H/q)\rceil,\qquad B=2^b,\qquad
  T=2^{12+32b},\qquad m=\lfloor n/B^2\rfloor .
$$
If the padded input is a leaf, reading just its residue costs $q-1$.
Otherwise the [sample bounds](SparseCounting/ModParameters.lean) give
$m\ge1$ and $mB^2\le n\le2mB^2$. Since the sample uses the full
counting theorem directly, its length needs no extra factor of $1/64$.

Write $A'=\lceil A\rceil$. The proof uses $\sqrt{nA'}\le2Bq$ and
$T^{1/16}\ge B^2$ to get two separate estimates.

* [The sample predictor](SparseCounting/SmallModulus.lean) uses cutoff
  $4096$ and accuracy $A'+1$. Its degree parameter
  $\lfloor\sqrt{m(A'+1)}\rfloor$ is at most $4q$ before multiplication
  by the fixed constant for full counting.
* [The mixed lookup](SparseCounting/ModWindows.lean) reads only the
  distinguished slot modulo $q$. The other slots are recovered exactly
  on the event of Lemma 5 with $C=16$. The [sum of their radii](SparseCounting/SideCost.lean)
  is at most $192 B_p q$ by Lemma 4, so the entire lookup costs at most
  $(1+384p B_p)q$ in degree. Here $B_p$ is the scale constant above.

The two failure probabilities add to at most $2^{-A'}$. For the total
size, the cutoff costs at most $4145(1+\log_2(H/q))$ bits per degree
in the small-modulus case. Terms of the sample predictor are multiplied
only by terms in the indicated branch.

## Matching lower bounds

[LowerBounds](SparseCounting/LowerBounds.lean) takes an arbitrary
probability space of draws and any field. Assume each draw has degree
at most $d$ and at most $s$ squarefree terms, counted across all outputs
for a table. At each fixed input, the probability of any incorrect
output must be at most $2^{-A}$. For $\log_2 3\le A\le n$, let
$H=\sqrt{nA}$ and $D=\min(q,H)$.

| Result | Range | Necessary degree | Necessary log-sparsity |
| --- | --- | --- | --- |
| `majority_lower` | $n\ge2^{32}$ | $d\ge H/2048$ | $\log_2 s\ge H/32768$ |
| `counting_lower` | $n\ge1024$ | $d\ge H/131072$ | $\log_2 s\ge H/196608$ |
| `residue_lower` | $n\ge1024$, $q\ge2$ | $d\ge D/131072$ | $\log_2 s\ge D(1+\log_2(H/D))/196608$ |

The last row holds for every integer modulus. It matches the upper
bound when $q$ is a positive power of the field characteristic. Taking
$q=n+1$ gives the counting row. The constants and thresholds are loose.

### Majority on the free cube

Write $t=\lceil m/2\rceil$. For $1\le h\le t$,
[majority_errors](SparseCounting/Majority.lean) proves that any
polynomial of degree below $h$ makes at least
$\sum_{j=0}^{t-h}\binom mj$ errors. The evaluation map from polynomials
of degree at most $t-h$ to their values on the errors is injective.
Indeed, if $Q$ is in its kernel and $P$ is the predictor, $PQ$ vanishes
below weight $t$ and has degree below $t$. [Triangular interpolation](SparseCounting/CubeDegree.lean)
forces $PQ$ to vanish everywhere. Then $Q$ vanishes at every weight at
least $t$, so interpolation after flipping all bits forces $Q=0$.

[lemma_six](SparseCounting/MajorityTail.lean) gives uniform error at
least $(6/5)2^{-A}$ for $h\le\sqrt{mA}/256$, $m\ge1$ and
$\log_2 3\le A\le 3m$. For $A\le64$ a [central binomial estimate](SparseCounting/MiddleLayer.lean)
bounds the probability in the middle layers. For larger $A$, set
$X=m-2S$ on uniform free bits and $\lambda=\sqrt A/(3\sqrt m)$.
The [exponential moment](SparseCounting/FairMoment.lean) is
$\mathbb E e^{\lambda X}=\cosh(\lambda)^m\ge e^{A/36}$.
Outside the bottom ball, $e^{\lambda X}\le e^{A/384}$. At least one
unit of the moment remains on the ball. Cauchy–Schwarz and
$\mathbb E e^{2\lambda X}\le e^{2A/9}$ lower bound its probability
by $e^{-2A/9}$.

### Transferring the obstruction

A [random restriction](SparseCounting/Pins.lean) leaves $m$ free bits,
sets $b$ bits to one and fixes the rest to zero. For $2h\le n$, the
permutation bound from Lemma 5 shows that each term of degree at least
$h$ survives with probability at most $2((m+b)/n)^h$. When the target
agrees with majority except on a fraction $2^{-A}/20$ of the free cube,
[restriction_obstruction](SparseCounting/Obstruction.lean) gives
$$
 d\ge h,\qquad 20s\ge (n/(m+b))^h .
$$
[FiniteTests](SparseCounting/FiniteTests.lean) transfers this uniform
finite input test to any distribution with the pointwise guarantee.
For finite uniform coins, `test_uniform` also accepts the `chance`
formulation used by the upper bounds.

For [majority](SparseCounting/MajorityLower.lean), choose
$m=\lfloor n/2\rfloor$ and enough fixed ones to align the thresholds.
For [residues](SparseCounting/ResidueLower.lean), fix the other bits
to zero. Weights $k$ in the band $|m-2k|<q$ have distinct residues modulo
$q$. The [test](SparseCounting/ResidueTest.lean) sums the indicators of
the residues from the upper half of that band. This recovers majority
on the band over any field, with no increase in degree or total size.

For $D\ge65536$ take $m=\lfloor\max(D,D^2/A)/128\rfloor$,
$h=\lfloor D/65536\rfloor$ and use accuracy $\min(A,m)$.
The [parameter bounds](SparseCounting/LowerParameters.lean) ensure
the [band error](SparseCounting/BandTail.lean) is small enough and
$n/m\ge128H/D$, yielding the [logarithmic factor](SparseCounting/LowerLog.lean).
For smaller $D$, one free bit gives $d\ge1$ and $20s\ge n$.

## Fourier rigidity

[`SpectralCounting.williams`](spectral/SpectralCounting.lean) proves both parts of
[Williams, Theorem 1](https://people.csail.mit.edu/rrw/ai-findings/fourier-matrix-rigidity.pdf#page=2)
by applying [`williams_theorem_one`](SparseCounting/FourierBounds.lean) to
[`SpectralCounting.spectralPlane`](spectral/SpectralCounting.lean).
Let $F$ be a [full character table](SparseCounting/CharacterTable.lean)
of a finite abelian group of order $N$ over a field in which $N$ is invertible.
The columns enumerate all field-valued characters and the table is square.
Write $m=\log_2 N\ge16$. For $16\le A\le m$ the first part is

$$
F=B+E,\qquad |\operatorname{supp}E|\le 2^{-A} N^2
\quad\Longrightarrow\quad
\log_2\operatorname{rank} B > \frac{\sqrt{mA}}{7}.
$$

At $A=16$ this gives $R_F(\lfloor 2^{\sqrt m/2}\rfloor)>2^{-16}N^2$.
[`rigidity`](SparseCounting/Rigidity.lean) is the minimum number of entries
that must change to reach rank at most the specified threshold. Lean proves
that the minimum is attained.

[`williams_from_primitive_root`](SparseCounting/FourierTables.lean) constructs
$F(x,\chi)=\chi(x)$ under the field hypotheses in the paper. A primitive
root of order $\exp(G)$ lets Lean count the characters by finite abelian
duality, so the evaluation matrix has exactly $N$ columns.
[`williams_walsh`](SparseCounting/FourierTables.lean) gives both
inequalities with $m=n$ for the $2^n$ by $2^n$ sign matrix over any field
of characteristic different from two.

The spectral project also exports these two specializations as
[`from_primitive_root` and `walsh_rigidity`](spectral/SpectralCounting.lean).

### Constructing the spectral plane

[`SpectralPlane`](SparseCounting/FourierSaturation.lean) asks for a price
on four-legged tensors whose legs are placed at points in the Euclidean
plane, over each algebraically closed field. The
[rules](SparseCounting/PhasePlane.lean) specialize the geometric input of
[Section 2 of The Logarithmic Exponent of Finite Fourier Transforms](https://github.com/openai/math/blob/main/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/build/geometry.tex).
They cover separate linear maps, contraction at shared sites, wire prices,
copying, reordering and the two axis prices. They also include subadditivity
in the positions and a sum inequality at each rectangle. In particular,
a label of size $N$ shared at $X,Y$ can be used at $Z$ at extra cost at most
$m(|X-Z|+|Y-Z|-|X-Y|)/2$. The rules contain no condition on Fourier matrices.

The [separate build](spectral/README.md#build) imports
[`matrix_spectral_plane`](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/LinearAlgebra/SpectralBooks/EveryField.lean#L66-L70).
This supplies a single jointly convex price assignment on finite tensors
over each field. [`of_convex_planes`](spectral/SpectralCounting/Plane.lean)
takes its tangent plane and proves the rules above for the counting
library's convention, where rows index the inputs of a gate.

* [Contraction](spectral/SpectralCounting/Contraction.lean) realizes
  multiplication by grouping two gates at six sites and summing over
  the two intermediate labels.
* [Copying](spectral/SpectralCounting/Copying.lean) allows a joint weight
  on both labels at a common site. The weight can have zero entries.
* [Normalization](spectral/SpectralCounting/Normalization.lean) and
  [placement](spectral/SpectralCounting/Placement.lean) give the sum
  inequality at scale $L+W$ and handle both degenerate axes.

For a matrix $T$ write $P_T(L,W)$ for the price of the diagonal gate with
entries $T(a,b)$. Place inputs at $(\pm W/2,L)$ and outputs at $(\pm W/2,0)$.
On the two axes this reads $P_T(0,W)=W\log_2\operatorname{rank} T$
and $P_T(L,0)=L\log_2|\operatorname{supp}T|$ for $T\ne 0$.
At fixed $L+W>0$ the function $T\mapsto 2^{P_T(L,W)/(L+W)}$ is
subadditive whenever both terms and their sum are nonzero.
For $d=\sqrt{L^2+W^2}$, [sharing both labels at the center](SparseCounting/PlaneRectangle.lean)
gives $P_T(L,W)\le m(L+d)$ for every nonzero $T$ of order $N$.
[`SpectralPlane.rectangles`](SparseCounting/FourierSaturation.lean) proves
equality for full character tables. This supplies the
[rectangle properties](SparseCounting/RectanglePrice.lean) needed for the rigidity proof.

### Why character tables attain the upper bound

The [two-phase argument for Walsh](https://people.csail.mit.edu/rrw/ai-findings/fourier-matrix-rigidity.pdf#page=16)
extends to distinct group and character registers. Let $T$ be a full
character table and let $U$ be its [inverse](SparseCounting/FourierInverse.lean).
In the [gate convention](SparseCounting/PhaseGates.lean), inputs index
rows. For a character index $x$ and group element $y$, the entry of
$(T^\top\otimes T)\,\mathrm{phase}(T)\,(T\otimes U)$
from $(x,y)$ to $(u,v)$ is $T(v-y,x)T(v-y,u)$.
Multiply by $T(-v,u)$ and apply the separate maps with entries
$U(u,-c)$ and $U(e,v)$. Summing over $u$ and $v$ uses $TU=I$ and $UT=I$.
The [result](SparseCounting/FourierSwap.lean) has a single nonzero
entry at output $(c,e)=(y,x)$, with weight $T(-y,x)$.

For any $t>0$, put the inputs at $p=t(-W,L)$ and $q=t(W,L)$ and the
outputs at $-q,-p$. The [weighted swap](SparseCounting/SwapPrice.lean)
costs at least $4tdm$ since its weights can be inverted for free at the
origin. The second phase uses the [intersection of the diagonals](SparseCounting/PlanePaths.lean)
at $(0,-tL/(2t+1))$. With $a=(-W/2,L)$ and $c=(-W/2,0)$, the resulting bound is

$$
4tdm\le P_T(L,W)+(S-L)m,\qquad
S=|a-p|+|c-p|+|c+q|+|c+p|.
$$

The [four squared lengths](SparseCounting/PlaneEstimate.lean) sum to
$(4t^2-2t+1)d^2$. Applying $2tds\le s^2+(td)^2$ to each length $s$
gives $2t((L+d)m-P_T(L,W))\le dm$ when $d>0$. A positive gap $g$ would
contradict this at the finite choice $t=(dm+1)/g$. The axis rule handles
$d=0$. This proof works for any nonzero first phase realizing a weighted
swap in two phases with all output weights nonzero.

### From price to rank

[`price_rigidity`](SparseCounting/PriceRigidity.lean) uses the
[width](SparseCounting/PriceScale.lean) $w=\sqrt{A/(2m)}$ and height $1$.
For nonzero summands the axis rules and splitting the rectangle give

$$
P_B(1,w)\le 2m+w\log_2\operatorname{rank}B,\qquad
P_E(1,w)\le P_E(1/2,0)+P_E(1/2,w)\le 2m.
$$

The full price is at least $2m+2A/9$. The sum inequality gives
$P_F(1,w)\le\max(P_B(1,w),P_E(1,w))+1+w$. Since $1+w<7/4<A/9$,
this forces $w\log_2\operatorname{rank} B>A/9$ and hence the strict
bound above. The proof rules out $B=0$ and handles $E=0$ separately.
[`williams`](SparseCounting/Williams.lean) applies this argument over
the algebraic closure. Extension preserves the support and cannot increase
the rank, giving the claimed bound over the original field.

## Probabilistic rank and communication

### Statements and reductions

[Theorem 8](paper/sparse-counting.tex) concerns pointwise error $2^{-A}$,
with $\log_2 3\le A\le n$ for the lower bound. For
$F_n(x,y)=[\sum_i x_i y_i\ge\lceil n/2\rceil]$, the upper bound gives
rank $2^{O_p(\sqrt{nA})}$ and the lower bound gives
$\sqrt{nA}\le C_p\log_2 R$ for every qualifying predictor of rank at most
$R$, once $n$ is sufficiently large. The constants and thresholds are
independent of $A$.

The [spectral project](spectral/SpectralCounting.lean) applies
[`majority_rank_from_geometry` and `communication_from_geometry`](SparseCounting/FourierBounds.lean)
to its proof of `Fourier.SpectralPlane`. The resulting `majority_rank`
covers every fixed prime characteristic. The theorem `communication`
covers both public-coin AM and coAM. The project also exports
`walsh_rank` and `character_rank` for Walsh in odd prime characteristic
and tensor powers of nontrivial full character tables, respectively.
The table lists the intermediate
reductions and the inputs Lean supplies to them.

| Statement | Scope and input |
| --- | --- |
| [rank_upper](SparseCounting/RankUpper.lean) | Both $F_n$ and Walsh over any field of prime characteristic, unconditionally. |
| [rank_bounds](SparseCounting/RankBounds.lean) | Both lower bounds in odd prime characteristic via [`RectangleGeometry.walsh`](SparseCounting/WalshPrice.lean). |
| [majAnd_two_bounds](SparseCounting/CharacteristicTwo.lean) | The matching bound for $F_n$ in characteristic two via [`RectangleGeometry.ternary`](SparseCounting/TernaryPrice.lean) over the algebraic closure. |
| [tensor_upper](SparseCounting/ProductRank.lean) | Tensor powers of any fixed finite matrix whose entries are powers of a common field element, unconditionally. |
| [character_bounds](SparseCounting/CharacterRank.lean) | For full character tables, [`CharacterValues`](SparseCounting/CharacterValues.lean) supplies the column group and common root of unity. [`RectangleGeometry.tensor`](SparseCounting/FourierPowers.lean) supplies rigidity. |
| [communication_lower](SparseCounting/Communication.lean) | Corollary 9 for both AM and coAM via Walsh over $\mathbb F_3$. |

For $16\le B\le r$, a fixed matrix of rank at most $R$ with uniform
error at most $2^{-B}$ on the relevant $r$-fold tensor power must have
$\sqrt{rB}\le7\log_2 R$. This follows from
[`williams_uniform`](SparseCounting/Williams.lean) since $\log_2|G|\ge1$
for a nontrivial base group. The counting and residue results and all
rank upper bounds are independent of `SpectralPlane`.

The [finite predictor](SparseCounting/ProbRank.lean) uses uniform coins.
[MeasureRankLE](SparseCounting/RankMeasure.lean) allows any probability
measure on a sample space in `Type` and bounds the rank for every draw.
An erroneous entry can be any field element. [UniformRankLE](SparseCounting/ProbRank.lean)
uses a single matrix and a uniform pair of inputs. [Translations](SparseCounting/CharacterShift.lean)
and averaging give the equivalence of the last two models for
bicharacters, with identical rank and error. The
[Walsh specialization](SparseCounting/WalshShift.lean) uses bitwise XOR.
For general predictors, [finite patterns](SparseCounting/FiniteCoins.lean)
and [rounding](SparseCounting/RoundCoins.lean) give uniform coins with
arbitrarily small additive error. [Three votes](SparseCounting/Vote.lean)
reduce any error up to $4/9$ by a factor of $19/20$ even with one
arbitrary field entry among two correct votes. [Iteration](SparseCounting/Amplify.lean)
absorbs the rounding loss. [Interpolation](SparseCounting/SymbolTest.lean)
and [recombination](SparseCounting/Alphabet.lean) extend this to a fixed
finite alphabet.

### From majority of ANDs to a Fourier approximation

The [intersection upper bound](SparseCounting/RankUpper.lean) holds for
every function of intersection size. [Transport of coefficients](SparseCounting/ExtendTable.lean)
keeps the table supports and labels fixed. For a table of local powers
$\zeta^{e(x,y)}$, the [encoding](SparseCounting/ExponentCode.lean)
uses a block for each possible column symbol. In each coordinate the
column activates one block, and the row fills its first $e(x,y)$
positions. The overlap counts the sum of exponents.

For the lower bound, let $r$ be the number of Fourier coordinates and
$m$ the length of the encoded intersection. Put $B=\min(r,\max(16,A))$
and $H=\sqrt{mB}$. [Padding](SparseCounting/Comparisons.lean) realizes
each comparison $[U\ge j]$ on the overlap $U$ by a submatrix of $F_n$.
For $m\le n/4$ this includes the comparison immediately after the last
possible value. The [reduction](SparseCounting/WalshReduction.lean)
recovers any $f(U)$ using the differences of consecutive comparisons.

The [mask construction](SparseCounting/RankMasks.lean) fixes a dyadic
scale $D$ depending only on $p$ and takes the first $p$-power $q$ with
$Dq\ge H$. The masks use at most $2^{H/28}$ terms and have error at
most $2^{-B}/4$. Each [residue class](SparseCounting/Fiber.lean) inside
$|4j-m|\le40H$ contains at most $20D+1$ candidates. Only the two
comparisons per candidate in the true class need to be correct.
[Reading matrix labels](SparseCounting/MatrixRead.lean) charges each
term of the table once, with no extra factor for the number of residues.

* In [odd characteristic](SparseCounting/MajAndLower.lean), use
  $m=r=\lfloor n/4\rfloor$. The [overlap tail](SparseCounting/OverlapBand.lean)
  follows from the sign sums of the inputs and their XOR.
* In characteristic two, [extend the field](SparseCounting/FieldRank.lean)
  and [choose a nontrivial cube root](SparseCounting/CubeRoot.lean).
  Use $r=\lfloor n/48\rfloor$ and $m=12r$. For a ternary product use
  the integer representatives $2,3,4$ of $-1,0,1$ modulo three. For
  each fixed row symbol, the [centered contribution](SparseCounting/TernaryMoment.lean)
  is either zero or uniform on $\{-1,0,1\}$. The
  [total exponent](SparseCounting/TernaryTail.lean) is concentrated
  around $3r=m/4$. The [reduction](SparseCounting/TernaryReduction.lean)
  works because $\sqrt{12}/28<1/7$.

### Public coins

[AMCostLE](SparseCounting/PublicCoins.lean) uses the rectangle formulation.
For every public coin outcome the accepting set is a union of at most
$2^c$ rectangles, with pointwise error at most $1/3$ over the coins.
CoAM uses the complemented target. A [random linear form](SparseCounting/Rectangles.lean)
on the indicators is uniform over $\mathbb F_3$ on covered inputs.
The [two-form test](SparseCounting/RectangleTest.lean) misses such an
input with probability at most $1/9$ and is exact on uncovered inputs.
Rounding the public coins to error $3/8$ gives total error at most
$1/9+(8/9)(3/8)=4/9$. The rank is at most $2^{4c+2}$ including
complementation. Amplifying and applying the lower bound for $F_n$
gives $\sqrt n\le Cc$ for either polarity.

## Batched Hamming nearest neighbors

[`batched_hamming`](SparseCounting/Nearest.lean) proves the search
guarantee of Corollary 10. Let $N\ge2$, $c\ge1$ and
$d=\lceil c\log_2 N\rceil$. The input consists of two indexed families
$X,Y$ of $N$ bit vectors each. On one uniform binary tape the output
is a function $f:[N]\to[N]$ satisfying
$$
 \Pr\big[\exists i,j\colon
   \operatorname{dist}(X_i,Y_{f(i)})>\operatorname{dist}(X_i,Y_j)\big]
 \le N^{-\beta}.
$$
The same absolute $\delta>0$ works for every $c$ and $\beta>0$.
The [binary engine](#short-products-over-commutative-rings) supplies the runtime bound.

### The algorithm and its randomness

1. [Group](SparseCounting/NearGrouping.lean) the database into
   $h=\lceil N/g\rceil$ groups of $g=\lfloor N^{\delta/c}\rfloor$ entries.
   Fill any empty positions with index zero. The queries form $g$
   blocks of $h$ rows. At $g=1$ scan the database directly with zero
   random bits.
2. For $g>1$, use the [counting program](SparseCounting/NearBudget.lean)
   at $A=\lceil\log_2(100g)\rceil$. One draw supplies all thresholds.
   The [mixed-radix numbering](SparseCounting/NearCoins.lean) of its $Q$
   equally likely outcomes comes from the tree of independent finite
   draws. Project a uniform integer below $2^{\lceil\log_2 Q\rceil}$ onto
   its remainder modulo $Q$. The embedding into two copies of the
   outcome space bounds each event's probability by twice its uniform
   probability. The chance of a wrong count anywhere in one fixed
   query-group pair is at most $1/50$.
3. The [feature factorization](SparseCounting/NearFeatures.lean) indexes
   a term by a subset of its support. For a correct threshold vector
   $v\in\mathbb F_2^g$, a uniform mask gives zero parity with certainty
   if $v=0$ and with probability $1/2$ otherwise. The
   [OR of six parities](SparseCounting/NearTest.lean) therefore gives
   a vote with error at most $1/50+1/64<1/16$.
4. Take $r=(\lceil\beta\rceil+2)\lceil\log_2 N\rceil+
   \lceil\log_2(d+1)\rceil$ independent votes. If $M$ votes are wrong,
   the [moment bound](SparseCounting/NearMajority.lean) gives
   $\mathbb E[16^M]\le 2^r$ and hence $\Pr[2M\ge r]\le2^{-r}$.
   [One tape](SparseCounting/NearTape.lean) of
   $r(\lceil\log_2 Q\rceil+6g)$ bits serves all $Nh(d+1)$ decisions.
   The [union bound](SparseCounting/NearBatch.lean) and
   [choice of repetitions](SparseCounting/NearPlan.lean) cover every
   query simultaneously.
5. [Decode](SparseCounting/NearDecode.lean) by taking a least threshold
   with a hit and scanning a single group attaining it. Any minimizer
   in that group is a valid witness. Ties, repeated points and copies
   used for padding preserve the conclusion.

### Work of the reduction

Let $F$ denote the constant `Nearest.factor` from the expansion bound.
The [scale calculation](SparseCounting/NearScale.lean) takes
$\delta=1/(18(32F)^2)$. In the grouped branch
$U=2^{F\lfloor\sqrt{dA}\rfloor}$ satisfies $U^{32}\le N$.
The combined source and expansion charge $a$ satisfies $a\le U$
and the feature count $R$ satisfies $R\le U^2$. Since $N\le gh\le h^2$,
each draw has $a^3\le h$ and $R^8\le h$.

The [work model](SparseCounting/NearWork.lean) charges $1+a^3$ for a
draw and expansion, allowing cubic overhead for mixed-radix arithmetic.
It also counts the mask bits, loops over features and coordinates,
aggregation, votes, table search and witness scans. There are
$6r(d+1)g$ products of shape $h\times R$ by $R\times h$ over $\mathbb F_2$.
The [routine interface](SparseCounting/NearExecution.lean) tabulates
the returned matrices and sums the individual reported costs. Lean
proves that every exact routine gives the same outputs on each tape.

[`batched_hamming_engine`](SparseCounting/Nearest.lean) assumes a price
bound $Ch^2(1+\lceil\log_2 h\rceil)^k$ for each such product with
$R^8\le h$. For every tape the work in this model, including the
number of random bits, is bounded by
$$
 640(C+1)(\lceil\beta\rceil+3)N^{2-\delta/c}(d+1)^{k+3}.
$$
[`batched_hamming_time`](SparseCounting/ShortProducts.lean) supplies
the binary multiplication algorithm below. With $k=6$ it gives
$O_\beta(N^{2-\delta/c}(d+1)^9)$ on every tape. The
[finite checks](checks/check_nearest.py) cover seed multiplicities,
six-mask error, majority tails and witness recovery on small databases.

## Short products over commutative rings

Lemma 11 concerns the product of $h\times R$ and $R\times h$
matrices over any commutative ring $K$. The dimension conditions
are $h\ge1$ and $R^{250}\le h^{43}$, or equivalently $R\le h^{0.172}$
for positive $h$. The middle index can be any finite type of size $R$.

| Theorem | What Lean proves |
| --- | --- |
| [`short_ring_circuit`](SparseCounting/ShortRingCircuit.lean) | One arithmetic circuit for all outputs uses $O(h^2(1+\log h)^5)$ additions and multiplications. |
| [`short_ring_products`](SparseCounting/ShortProducts.lean) | The finite table algorithm returns the exact product with $O(h^2(1+\log h)^6)$ work including setup. |
| [`short_binary_products`](SparseCounting/ShortProducts.lean) | The same algorithm over $\mathbb F_2$ supplies the multiplication step for batched Hamming search. |

The proof of the short product bound in
[Williams, Lemma C.1](https://arxiv.org/pdf/1312.6680#page=21)
uses the partial product and tensor powers of
[Coppersmith (1982)](https://doi.org/10.1137/0211037). Here the
two binary parity maps operate only on addresses. All data arithmetic
takes place in $K$, including when $K$ has zero divisors or $1=0$.

### The transformed product

[`Short.five`](SparseCounting/ShortDigit.lean) proves the five-product
identity over $K[x]$. Write
$
\begin{aligned}
p_1&=(u+x^2a)c, & p_2&=v(c-xd), & p_3&=(u-xb)e,\\
p_4&=(v+xb)(e+xd), & p_5&=(u+v)(c+e).
\end{aligned}
$
Then $p_1+p_2+p_3+p_4-p_5=x^2(ac+bd)$. The other four answers
$uc,vc,ue,ve$ occur in degree two of $x^2p_1,\ldots,x^2p_4$.
All smaller coefficients vanish. The proof extracts coefficients
directly, so it needs neither division nor interpolation.
Pairing a copy with its transpose uses 16 symbols on each input and
25 on the output.
[`Short.sparse_spec`](SparseCounting/ShortKernel.lean) extracts degree
$4m$ in the $m$-fold tensor power. [`Short.contract`](SparseCounting/ShortRoute.lean)
identifies the two independent inner sums this computes.

The [linear transforms](SparseCounting/ShortSweep.lean) first tabulate
one recursive call per input digit. If the input and output alphabet
sizes are $a,b\le25$, the polynomial operation count is
$$
 T_0=1,\qquad T_{i+1}=aT_i+2ab^{i+1},\qquad T_m\le(50m+1)25^m.
$$
The full [polynomial calculation](SparseCounting/ShortDegree.lean)
has degree at most $12m$. The [coefficient arrays](SparseCounting/ShortPrefix.lean)
used by the algorithm stop at degree $4m$. Lean proves that triangular
convolution on these arrays produces the same answer and costs at most
$2(4m+1)^2$ scalar operations per multiplication.

### Why binary projections suffice

A row pattern uses a hole or one of two tags at each position. Its
inner indices are vectors supported on the holes, its free output
indices vectors supported on the tags. For any family of subcubes of
dimension $k\ge1$, take $k-1$ parities. At each step choose a parity
minimizing the sum of the restricted kernel sizes. If their current
mean is $z$, the [averaging argument](SparseCounting/ShortParity.lean)
bounds the next mean by $(1+z)/2$. The final mean is below three.
A [restricted kernel](SparseCounting/ShortCube.lean) has at least
two elements and has at least four whenever some label is missing.
Thus the [greedy projection](SparseCounting/ShortGreedy.lean) is onto
for at least half the family.

Set $r=\lceil\log_{3125} h\rceil$, $t=r+1$ and $m=5t$. Use the
[layer](SparseCounting/ShortLayer.lean) with $t$ holes and apply the
two projections successively on the hole and tag positions. The
[packing](SparseCounting/ShortPacking.lean) retains at least a quarter
of these patterns. The inner map gives $r$ bits and the outer map
$4t-1$ bits. The [address tables](SparseCounting/ShortAddress.lean)
select one representative of each label. To read the dense entry
at $((s,b),(s',b'))$, use label $b'$ on pattern $s$ and label $b$
on pattern $s'$. The [dense block theorem](SparseCounting/ShortBlock.lean)
then gives an ordinary matrix product of inner dimension $4^r$.

The maximum term in the expansion of $5^m=(1+4)^m$ is at $t$.
The resulting block side $L$ satisfies $8(m+1)L\ge 5^m\ge h$.
Since $3125^{43}\le4^{250}$, the width fits. The
[tiling](SparseCounting/ShortTile.lean) uses zero padding and at most
$8(m+1)$ blocks per axis. The [rounding bound](SparseCounting/ShortScale.lean)
$5^m\le3125^2h$ also covers $h=1$.

### Counting ring operations

In the [circuit model](SparseCounting/ShortCircuit.lean), a signal is
a function of the two input matrices. A trace starts from the input
entries. A gate adjoins one sum or one product of available signals or
fixed ring constants. Previously computed values remain available.
One trace must supply **all** output entries on **every** input pair.

The [composition rules](SparseCounting/ShortGates.lean) add the costs
of independent computations and allow the outputs of one trace to
feed another. The [transform proof](SparseCounting/ShortTransforms.lean)
constructs the recursive tables once for all output words. The
[kernel](SparseCounting/ShortKernelCircuit.lean) combines both input
transforms, the entrywise products and the output transform.
The [wiring proof](SparseCounting/ShortBlockCircuit.lean) shows that
placement, zero padding and output selection need no arithmetic gates.

One block pair uses at most $(150m+4)25^m$ polynomial operations.
The [final bound](SparseCounting/ShortRingCircuit.lean) is
$
 [8(m+1)]^2 (150m+4)25^m \cdot 2(4m+1)^2
 \le 327680(m+1)^5 (5^m)^2.
$
Since $m+1\le 6(1+\lceil\log_2 h\rceil)$ and $5^m\le3125^2 h$,
the implied constant is independent of the ring. This is an arithmetic
gate bound. The bit cost of representing ring elements is outside the model.

### Finite table work

The [array bounds](SparseCounting/ShortStorage.lean) include all
$2^m$ candidate parities per round, every retained pattern and all
$2^m$ possible vectors per pattern. Tabulate the maps, the label
representatives and the finite enumerations once, then reuse the
tables across all blocks. Each block pair pays for input placement,
two transforms, pointwise products, the output transform and decoding.

The [work theorem](SparseCounting/ShortCost.lean) bounds these
finite loop counts with an allowance of $1024(m+1)^3$ per address
visit or polynomial operation. It gives the leading constant
$11000\cdot1024\cdot6^6\cdot3125^4$ with no attempt at optimization.
As in the [expansion model](#expected-expansion-time), the implementation
uses mathematical finite tables and allows arbitrary choices among
minimizers and representatives. Lean verifies the declared operation
count. It does not measure evaluation of the noncomputable definitions
or certify the running time of compiled code.

The [independent checks](checks/check_short_products.py) compare
all 6,400 paired basis coefficients over $\mathbb Z$ and dense products
over $\mathbb Z$, $\mathbb F_2$, $\mathbb Z/6\mathbb Z$ and the zero ring
against direct multiplication. They also test both projections on the
layers for $m=5,10$.

## Rectangular products below one half

The [companion paper](output/pdf/rectangular-multiplication.pdf)
explains why the circuit is independent of the ring. The
[finite checks](checks/check_ring_lift.py) cover interpolation,
separation of copies, coefficient recovery and the gate counts for
combining the two scales.

For each fixed real $\alpha<1/2$,
[`rectangular_ring_program`](SparseCounting/WideTheorem.lean) gives
integers $C,d$ such that whenever $n\ge1$ and $0\le m\le n^\alpha$,
the product of an $n\times m$ and an $m\times n$ matrix can be computed
using at most
$$
 n^2 C (1+\lceil\log_2 n\rceil)^d
$$
binary gates. The quantifier order matters. For each shape Lean chooses
one [program and its $n^2$ output wires](SparseCounting/WideProgram.lean)
before quantifying over the commutative ring with identity and both
inputs. Gates add or multiply, and wires can read $0,1,-1$, an input,
or an earlier gate. All other constants must be built with gates.
The proof covers rings of arbitrary characteristic and rings with
zero divisors. The exponent $1/2$ itself remains outside this statement.
The bound is nonuniform and gives neither a bit complexity estimate
nor a time bound for constructing the program.

The proof adapts the construction in Sections 4–6 of
[Ryan Williams, *A Quasi-Linear Time Algorithm for Rectangular Matrix Multiplication*](https://people.csail.mit.edu/rrw/ai-findings/rect-mm.pdf).
Lean proves the arithmetic identities and size estimates directly.
The key to working over every ring is to keep the interpolation factors
in the answer. Two calculations give $2^a AB$ and $3^b AB$. From these
we recover $AB$ using only additions and multiplications. This permits
interpolation nodes to coincide after a change of rings.

| Part of the proof | Entry points |
| --- | --- |
| Gate accounting | [Traces](SparseCounting/WideTrace.lean) allow shared outputs. The [universal trace](SparseCounting/WideUniversal.lean) computes polynomials over the integers. [Extraction](SparseCounting/WideProgram.lean) turns it into a finite list of gates. |
| Scaled interpolation | [Integral identities](SparseCounting/WideCycloIntegral.lean) and the [transform](SparseCounting/WideCycloTransform.lean) preserve the number of evaluation points. [Phase separation](SparseCounting/WideCycloSeparate.lean) selects the required digit vector. |
| Local restrictions | The [unequal window identity](SparseCounting/WideWindowStep.lean) is [raised to powers](SparseCounting/WideWindowPower.lean) and [grouped by sector](SparseCounting/WideWindowNodeTree.lean). The [local cost proof](SparseCounting/WideCycloNodeCost.lean) charges the three linear maps and their transposes. |
| Assembly | [Trilinear substitutions](SparseCounting/WideContract.lean) compose along the [tree](SparseCounting/WideFactors.lean). The [matrix interpretation](SparseCounting/WideMatrix.lean) and [cost bound](SparseCounting/WideAssembly.lean) give a finite restriction. |
| Parameters | The [score estimate](SparseCounting/WideWindowScoreRate.lean), [type class bound](SparseCounting/WideTypeMass.lean) and [padding](SparseCounting/WideTypePadding.lean) enter the [tree selection theorem](SparseCounting/WideWindowSelection.lean). |
| Amplification | [Symmetry](SparseCounting/WideSymmetry.lean), [repeated multiplication](SparseCounting/WideRecursion.lean) and the [short base circuit](SparseCounting/WideBlock.lean) turn the finite restriction into the desired shape. |
| Return to the base ring | [Cyclic arithmetic](SparseCounting/WideCyclic.lean), [scalar recovery](SparseCounting/WideRead.lean), [simulation](SparseCounting/WideDescent.lean) and [combination](SparseCounting/WideCombine.lean) give the [final budget](SparseCounting/WideBudget.lean). |

In detail, a calculation in the cyclotomic quotient of order
$q=p^{k+1}$ is simulated using $q$ cyclic coordinates. Whenever a
vector $v$ represents a scalar, that scalar is $v_0-v_{q-p^k}$.
This follows from $(X^{p^k}-1)\Phi_q=X^q-1$ and holds for every
representative. The two scaled copies of an entry $x$ are combined by
iterating $3x-2x=x$, at cost at most $(2+3a)b$ gates per entry.

[`rectangular_ring_circuit`](SparseCounting/WideRing.lean)
discharges all the hypotheses on the restriction and provides the
trace in the free ring and its specialization to functions of the
inputs. The [program theorem](SparseCounting/WideTheorem.lean)
then selects the wires and proves correctness by evaluation.

## Proof map

| Topic | Files and main results |
| --- | --- |
| Integer reconstruction | [Split](SparseCounting/Split.lean) proves exact decoding and reduction of only the distinguished entry. |
| Padded block tree | [Layout](SparseCounting/Layout.lean) builds the plan and proves the value bounds. [Labels](SparseCounting/Labels.lean) bounds the width by $\max(1,2k-2)$ and gives the label multiplicities. |
| Expansion | [Digits](SparseCounting/Digits.lean) gives the two generating series. [Selections](SparseCounting/Selections.lean) and [Expansion](SparseCounting/Expansion.lean) bound the weighted profiles and the full coefficient. |
| Induction | [Stored](SparseCounting/Stored.lean) handles a leaf and both split branches. [Exact](SparseCounting/Exact.lean) proves the tree invariant and Lemma 3. |
| Scales | [Scale](SparseCounting/Scale.lean) defines the recurrence. [ScaleSum](SparseCounting/ScaleSum.lean) controls the series. [ScaleBounds](SparseCounting/ScaleBounds.lean) proves both root estimates. |
| Moments | [CenteredMGF](SparseCounting/CenteredMGF.lean) handles centering and tails. [BlockMGF](SparseCounting/BlockMGF.lean) proves independence across blocks. [TreeMGF](SparseCounting/TreeMGF.lean) lifts the bounds through the recursion. |
| Product law | [PaddedMGF](SparseCounting/PaddedMGF.lean) handles permutations and zeros. [Variance](SparseCounting/Variance.lean) deduces the second moment bound by comparing the two exponential moments. |
| Fixed inputs | [PermutationTail](SparseCounting/PermutationTail.lean) bounds deviations at the true bias. [SampleTail](SparseCounting/SampleTail.lean) and [CenterShift](SparseCounting/CenterShift.lean) control the sampled bias. [LemmaFive](SparseCounting/LemmaFive.lean) combines them. |
| Joint outputs | [Pack](SparseCounting/Pack.lean) assigns each term to one output. [Windows](SparseCounting/Windows.lean) builds one lookup for every proposed sample count. |
| Recursive sampling | [Compose](SparseCounting/Compose.lean) handles repeated variables. [Sampling](SparseCounting/Sampling.lean) bounds the joint failure count. [Counting](SparseCounting/Counting.lean) closes the recurrence. [CountBound](SparseCounting/CountBound.lean) supplies coverage and the final bounds. |
| Residue lookup | [ModOutput](SparseCounting/ModOutput.lean) groups outputs. [ModWindows](SparseCounting/ModWindows.lean) decodes the main residue and exact side entries. [ModSampling](SparseCounting/ModSampling.lean) composes the lookup with the sample. |
| Residue bounds | [ModCoverage](SparseCounting/ModCoverage.lean) uses Lemma 5. [SideCost](SparseCounting/SideCost.lean) and [ModParameters](SparseCounting/ModParameters.lean) bound both costs. [ModChoice](SparseCounting/ModChoice.lean) selects the cutoff for [ResidueBound](SparseCounting/ResidueBound.lean). |
| Majority lower bound | [Majority](SparseCounting/Majority.lean) counts errors. [MajorityTail](SparseCounting/MajorityTail.lean) lower bounds their probability. [MajorityLower](SparseCounting/MajorityLower.lean) uses balanced restrictions. |
| Joint lower bounds | [RestrictDegree](SparseCounting/RestrictDegree.lean) controls the surviving degree. [ResidueTest](SparseCounting/ResidueTest.lean) transfers majority to residues. [LowerBounds](SparseCounting/LowerBounds.lean) states the three pointwise theorems. |
| Rank | [Rank](SparseCounting/Rank.lean) gives the transfer over any field. `Predicts.to_matrix` applies it to the counting predictor over $\mathbb F_p$. |

## Scope and checks

The public-coin result uses the rectangle formulation of cost directly.
The Hamming reduction accepts any exact multiplication routine. The
binary specialization discharges its cost hypothesis in the main library.

The [main](SparseCountingChecks.lean) and [spectral](spectral/SpectralChecks.lean)
axiom guards cover the named theorems
and allow only the recorded subsets of `propext`, `Classical.choice` and
`Quot.sound`. The spectral checks also trace the proof of Williams's
theorem to the two-phase swap and finite distance estimate and guard
against use of the upstream Fourier saturation theorem.
The [finite checks](checks/) are independent of the Lean proofs.
