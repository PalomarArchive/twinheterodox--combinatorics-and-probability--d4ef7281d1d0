# When unfair dice need at least four ways to make one sum

[Hexagon 2612.01146v1](https://hexagonmath.org/2612.01146v1) · [Paper](../output/pdf/letac-dice-and-representations.pdf) · [Challenge](LetacRollsChallenge.lean) · [Solution](LetacRollsSolution.lean)

**twinheterodox** · Lean 4.36.0 · Mathlib 4.36.0

Take two independent dice with finite integer supports. Suppose their attainable sums are equally likely. If the dice use at most two and four distinct probabilities respectively, then either both are fair or some sum has at least four representations. The size of each support is arbitrary.

## Statements

The nine targets in the [Comparator configuration](comparator.json) are in the namespace `Letac.Rolls`.

| Paper | Lean targets | Proof |
| --- | --- | --- |
| Theorem 1 | `fairness`, `four_ways` | [The three-representation bound](LetacRolls/Fair.lean) |
| Theorem 2 | `second_pair`, `rational_ratio` | [Unordered pairs in two rolls](LetacRolls/Double.lean) |
| Lemma 3 | `normalization`, `first_fraction` | [Common coefficient field and first fractional weights](LetacRolls/Normalization.lean) |
| Theorem 4 | `product_relations`, `independence_test` | [Quadratic relations](LetacRolls/Products.lean) and [fairness](LetacRolls/Independent.lean) |
| Proposition 5 | `cubic_exclusions` | [123 exclusions on the specified list](LetacRolls/PaletteResult.lean) |

A die records its support and the probability of each label. Its normalized weights are the probabilities divided by the probability at the least label. For uniform sums this denominator is a maximum. The two-roll result allows repeated labels. Its uniqueness condition lists both orders of the pair in a finite set, which gives a singleton for a double.

The class polynomials have exponents shifted by the least label. Symmetric rational matrices encode the quadratic relations, with each off-diagonal entry counted twice. A [projection argument](LetacRolls/Powers.lean) gives enough independent rows to preserve the rank of the constructed relations. The proof uses the earlier [totally real criterion](../../letac-totally-real-probabilities/lean/README.md) to exclude quadratic weights.

## Finite checks

Theorem 1 has no table or certificate hypothesis. The proof [bounds the possible weights](LetacRolls/Alphabet.lean), [recovers the possible minimal polynomials](LetacRolls/Factors.lean) and checks an enlarged collection of cases. [Crossing](LetacRolls/Crossing.lean) exchanges the second labels of two rolls with the same sum. The [inequalities](LetacRolls/Exchange.lean) apply even when a difference has arbitrarily many representations. The [last case](LetacRolls/Strict.lean) uses a [finite Fourier identity](LetacRolls/Parseval.lean).

For Proposition 5 the [Challenge](LetacRollsChallenge.lean) lists 159 tables. A triple denotes the coefficients of a polynomial in increasing degree. The first triple gives the lower coefficients of a monic cubic with root $a$. The next two give the additional weights alongside $1$ and $1-a$ on the second die. Lean checks that the list has 159 distinct entries and proves that 123 are impossible. This result allows unrestricted sum and difference multiplicities. [Positive integer weights](LetacRolls/Fill.lean) give an exhaustive list of possible rows for each exclusion. The other 36 tables remain undecided by this test.

The paper's [verification programs](../checks/README.md) reconstruct the list from the admissibility conditions. That reconstruction is separate from the Lean statement of Proposition 5. All integer witnesses used by the Lean proofs are checked by kernel reduction.

## Build and verify

Keep the four dice projects together in their repository layout. From this directory run

```sh
lake exe cache get
lake build LetacRolls LetacRollsSolution
sh compare.sh
```

The last command uses LeanExport and Comparator to check the independent Challenge against the Solution. Only the Challenge has statement placeholders. The allowed axioms are propositional extensionality, classical choice and quotient soundness.

[Apache License 2.0](LICENSE)
