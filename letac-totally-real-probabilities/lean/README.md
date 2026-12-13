# Letac’s dice conjecture holds if either die has totally real probabilities

[Hexagon 2612.00827v1](https://hexagonmath.org/2612.00827v1) · [Paper](../output/pdf/letac-totally-real-probabilities.pdf) · [Challenge](LetacRealChallenge.lean) · [Solution](LetacRealSolution.lean)

**twinheterodox** · Lean 4.36.0 · Mathlib 4.36.0

Let two independent dice have finite integer supports. If all attainable sums are equally likely and all probabilities on either die are totally real, then both dice are fair. There is no restriction on the number of pairs giving a sum. A number is totally real here if it is algebraic over the rationals and every complex root of its minimal polynomial is real.

## Statements

The [nine targets](comparator.json) are in the namespace `Letac`.

| Source | Declaration | What Lean proves |
| --- | --- | --- |
| Theorem 1 | [totally_real_fair](LetacReal/Real.lean) | Totally real probabilities on one die suffice for fairness. |
| Corollary 2 | [golden_exclusion](LetacReal/Golden.lean) | The only submaximal weight on the first die cannot be the reciprocal golden ratio. The proof allows arbitrary weights on the second die. |
| Corollary 2 | [four_submaximal](LetacReal/Golden.lean) | A single submaximal label on one die forces at least four distinct submaximal weights on the other. |
| Theorem 3 | [difference_count](LetacReal/Count.lean) | If either die is unfair, there are more distinct differences than sums. |
| Section 2 | [weighted_identity](LetacReal/Energy.lean) | The difference masses and their squares both sum to the number of distinct sums. |
| Section 3 | [probability_algebraic](LetacReal/Real.lean) | Each label probability is algebraic over the rationals. |
| Section 3 | [real_differences](LetacReal/Real.lean) | Totally real difference masses also suffice for fairness. |
| Proposition 4 | [progression_bound](LetacReal/Progressions.lean) | If the first labels representing each difference form an arithmetic progression, the number of differences is at most the number of sums. |
| Proposition 4 | [progression_fair](LetacReal/Progressions.lean) | Under that condition, uniform sums force fairness for arbitrary probabilities. |

## Proof

The [first dice project](../../letac-unfair-dice/lean/README.md) provides the finite probability model and normalization. Pair masses are products and uniformity is tested only at attainable sums. Each weight is the probability divided by the probability at the least label, which is maximal. The [second project](../../letac-probability-values/lean/README.md) supplies integrality and the classification for a single submaximal label.

The proof groups pairs by difference and [swaps the second labels](LetacReal/Energy.lean) to compare the sums of squares. Equality of the two support sizes would force every difference mass to be one. The [first and last submaximal labels](LetacReal/Count.lean) then give an extra pair at a sum already filled by a pair of maximal labels.

For the reverse inequality, the [field argument](LetacReal/Field.lean) recovers each weight on the second die from a sum equation. The [norm bound](LetacReal/Mean.lean) gives a mean square of at least one for each nonzero algebraic integer whose conjugates are real. [Summing over embeddings](LetacReal/Transfer.lean) bounds the number of differences.

The progression proof [matches consecutive representations](LetacReal/Progressions.lean) of sums to consecutive representations of differences. The step may depend on the difference.

## Build and verify

Keep the three dice directories together in their repository layout. From this directory run

```sh
lake exe cache get
lake build LetacReal LetacRealSolution
sh compare.sh
```

The last command exports the independent Challenge and the Solution and checks them with Comparator. Statement placeholders are confined to the Challenge. The allowed axioms are propositional extensionality, classical choice and quotient soundness.

[Apache License 2.0](LICENSE)
