# Boxes with cyclic tiling groups have one layer or size 2 × 2 × 4

[twinheterodox · Hexagon 2611.00730v1](https://hexagonmath.org/2611.00730v1) · [Illustrated paper](../output/pdf/boxed-plane-partitions.pdf) · [Statements](TilingBoxesChallenge.lean) · [Proofs](TilingBoxes.lean)

A box with sides $1,3,3$ has twenty stacks, as does the cube with side two. The first tiling group is cyclic. The second needs two generators. The formalization explains this difference and determines the minimum number of generators for every box.

## Results

Write $e(d)$ for the multiplicity of the cyclotomic polynomial $\Phi_d$ in the volume polynomial $M(q)$. The [residue formula](TilingBoxes/Levels.lean) defines this number in Lean. [MacMahon’s identity](TilingBoxes/Volume.lean) verifies the resulting product after clearing denominators.

| Paper | Checked statement | Proof |
| --- | --- | --- |
| Section 1 | The triangle group and the signed Carlitz cokernel are isomorphic in the given side order. | [triangle_presentation](TilingBoxes/TriangleEquiv.lean) |
| Theorem 1 | A positive box has cyclic group precisely when one side is one or the sides are a permutation of $2,2,4$. The exceptional group has order $105$. | [triangle_cyclic](TilingBoxes/TriangleResults.lean) · [exceptional_iso](TilingBoxes/Exceptional.lean) |
| Theorem 2 | A tuple of $n$ generators exists exactly when every prime-power multiplicity is at most $n$. | [triangle_generators](TilingBoxes/TriangleResults.lean) |
| Theorem 3 | Over the rational Laurent ring, $\Phi_d$ occurs once in each of the last $e(d)$ Smith factors. Exactly $\min(a,b,c)$ factors are nonunits for positive sides. | [weighted_smith and smith_nonunits](TilingBoxes/SmithFactors.lean) |
| Corollary 5 | Each integer minor is divisible by the specialization of the corresponding prefix product. The last specialized factor kills the group and divides the least common multiple through $a+b+c-1$. | [integer_minors](TilingBoxes/IntegerMinors.lean) · [exponent_bound](TilingBoxes/Exponent.lean) |
| Section 6 | The cube of side $n>0$ needs exactly $n$ generators precisely when $n$ is a power of two. | [cube_generators](TilingBoxes/Cube.lean) |
| Theorem 6 | The dimension of $G/pG$ is the maximum of $e(p^j)$ over positive $j$. At most two active indices suffice to determine the entire primary group. | [ordinary_rank](TilingBoxes/QuotientRank.lean) · [primary_classification](TilingBoxes/OrdinaryPrimary.lean) |
| Lemma 7 | The Gaussian coefficients in any nonempty interval of the row generate the ideal of their common product over the integer polynomial ring. | [interval_ideal](TilingBoxes/IntervalIdeal.lean) · [first factor](TilingBoxes/FirstFactor.lean) |
| Section 8 | Two rows give both ordinary Smith factors and a weighted diagonalization over each local ring where the variable is a unit. | [ordinary_two_smith](TilingBoxes/OrdinaryTwo.lean) · [local_smith_two](TilingBoxes/LocalSmith.lean) |

The [alignment table](formalization.yaml) lists all 43 comparison targets and their roles.

## From triangles to a smaller presentation

The [triangle generators and relations](TilingBoxes/Triangle.lean) use layer $t$ and position $i$ in the hexagon. Right triangles occupy layers $0$ through $b+c-1$, left triangles layers $1$ through $b+c$. In either orientation the positions satisfy $0\le i<\min(a+t,a+b)$ and $t\le c+i$. A left triangle at $(t,i)$ touches the right triangles at $(t,i)$, $(t-1,i)$ and $(t-1,i-1)$ that lie in the region.

The [forward map](TilingBoxes/TriangleDown.lean) sends a right triangle to the vector whose $j$th entry is $(-1)^i$ times the coefficient of $X^i$ in $(X-1)^t X^j$. The [inverse](TilingBoxes/TriangleUp.lean) uses the initial layer. The terminal relations give the [signed Carlitz columns](TilingBoxes/Presentation.lean). Row and column signs account for the difference from the positive binomial matrix. The older declaration `TilingGroup` chooses a shortest side. The triangle theorems work directly with the three sides in the order supplied.

## Weighted matrix and integer group

The [determinant proof](TilingBoxes/CarlitzDet.lean) compares Vandermonde determinants for two intervals of exponents. It yields $q^{a\binom{b}{2}}M(q)$. A [scaled inverse](TilingBoxes/Clearing.lean) gives [divisibility of all minors](TilingBoxes/MinorDivisor.lean) over the integer polynomial ring. For the opposite inclusion over rational Laurent polynomials, [differentiation](TilingBoxes/MinorDerivative.lean) puts the derivative of a determinant into the next smaller minor ideal. [Cyclotomic separability](TilingBoxes/CycloDerivative.lean) then gives the [exact ideals](TilingBoxes/RationalMinors.lean) by descent. These ideals and the divisibility chain specify the Smith factors up to units.

For a prime $p$, call $j>0$ active if $e(p^j)>0$. The [order valuation](TilingBoxes/OrderValuation.lean) sums the active multiplicities. The valuation of the proved annihilator counts active indices. With at most two active indices, pad the list of positive multiplicities with zeros to obtain $u\le v$. The [primary decomposition](TilingBoxes/OrdinaryPrimary.lean) is

$$
G_p \cong (\mathbb Z/p\mathbb Z)^{v-u} \oplus (\mathbb Z/p^2\mathbb Z)^u.
$$

This includes every prime with $p^3>a+b+c-1$. The [rank argument](TilingBoxes/Dual.lean) uses a [Wronskian](TilingBoxes/Wronskian.lean) and [Frobenius descent](TilingBoxes/Obstruction.lean). The formal proofs take the triangle adjacency rule and the algebraic volume product as definitions. The geometric projection of stacks and the classical interpretation of the product as a stack enumerator remain background.

## Verification

With Lean and Mathlib 4.36.0, run the following from this directory.

~~~sh
lake exe cache get
lake --wfail build TilingBoxesSolution
sh compare.sh
~~~

[Comparator configuration](comparator.json) · [Verification script](compare.sh) · [Apache License 2.0](LICENSE)

Only the independent [Challenge](TilingBoxesChallenge.lean) uses placeholders. The [Solution](TilingBoxesSolution.lean) proves the targets using only `propext`, `Classical.choice` and `Quot.sound`.
