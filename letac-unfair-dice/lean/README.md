# Letac’s dice conjecture through seven lighter labels

[Paper](../output/pdf/letac-unfair-dice.pdf) · [Hexagon 2612.00708v1](https://hexagonmath.org/2612.00708v1) · [Statements](LetacChallenge.lean) · [Solution](LetacSolution.lean) · [Source record](formalization.yaml)

A label is **lighter** if another label on the same die is more likely. If two independent dice give every attainable sum the same probability, at most seven lighter labels in all force both dice to be fair. If one die has exactly one lighter label, the other must have at least eight.

Each die has a finite nonempty set of integer labels. Its probabilities are positive real numbers summing to one. The [definitions](Letac/Basic.lean) give each ordered pair the product of its marginal probabilities. Uniformity compares only sums with nonempty fibers. Neither die has a prescribed maximum support size.

## What Lean proves

The [eight targets](comparator.json) have the following names in the `Letac` namespace.

| Declaration | Statement |
| --- | --- |
| `seven_lighter` | At most seven lighter labels across the dice force fairness. |
| `one_lighter` | A single lighter label on one die forces at least eight on the other. |
| `existence` | For supports of combined size at most eleven, uniform attainable sums are possible exactly when all pair sums are distinct. |
| `uniqueness` | Under that size bound the only possible marginal probabilities are the uniform ones. |
| `twelve_labels` | With twelve labels, an unfair example must have support sizes 4 and 8, 5 and 7, or 6 and 6, with exactly two maximal labels on each die. |
| `common_probability` | If the lighter labels on each die share one probability, both dice are fair. This strengthens the common-weight proposition using the [subsequent paper](https://hexagonmath.org/2612.00755v1). |
| `position_splits` | The splits 2 + 4, 3 + 3, 2 + 5 and 3 + 4 are impossible. |
| `single_splits` | The splits 1 + 6 and 1 + 7 are impossible. |

The coefficient-field results in [the appendix](../paper/field-bounds.tex) are outside these targets.

## How the proof works

[Normalization](Letac/Rows.lean) sets the maximal weight on each die to one. A total receiving a lighter label must then have total weight one. For example, if there is a unique lighter pair with weights $a,b$ at a total, the other pairs there have to contribute exactly $1-ab$.

* [One lighter label](Letac/Seven.lean) uses subset equations and the [shared-label argument](Letac/Shared.lean). The [certificates](Letac/Cert/) exclude the remaining possibilities.
* [Several lighter labels](Letac/Bounds.lean) uses cases for equalities between sums of lighter labels. Lean checks the [41 cases for 2 + 5](Letac/TwoFivePartition.lean) and [194 cases for 3 + 4](Letac/ThreeFourPartition.lean). When base sums alone leave a possibility, [a second total](Letac/ShiftProof.lean) can force incompatible contributions.
* The [arithmetic checker](Letac/Wide.lean) verifies integer combinations of equations in a positive polynomial basis. The [packing lemmas](Letac/Packed.lean) justify checking several coefficients together. Lean checks the search trees in the kernel.
* The [common-probability proof](Letac/Common.lean) uses [integer descent](Letac/Rigid.lean) and a [finite correlation bound](Letac/Correlation.lean).

The [original computations](../checks/README.md) remain available separately. Replaying the Lean proof requires neither the archived solver proofs nor the numerical programs used to find certificates.

## Build and verify

Use the pinned Lean 4.36.0 toolchain and Lake manifest. From this directory run

```sh
lake exe cache get
lake build Letac LetacSolution
sh compare.sh
```

The certificate checks take most of the build time. Private imports stagger the largest independent checks to limit memory use. The last command uses LeanExport and Comparator to compare the [Challenge](LetacChallenge.lean) with the [Solution](LetacSolution.lean). Only the Challenge contains statement placeholders. The allowed axioms are propositional extensionality, classical choice and quotient soundness.

[Apache License 2.0](LICENSE)
