# If two unfair dice give equally likely sums, one die must assign at least three different probabilities to its numbers

- [Reader PDF](output/pdf/letac-probability-values.pdf)
- [LaTeX source](paper/letac-probability-values.tex)

Letac conjectured that if two independent dice with integer labels give
every attainable sum the same probability, then both dice must be fair.
We prove the conjecture when each die uses at most two distinct positive
probabilities, with any number of labels (Theorem 1).

Suppose one label on the first die is less likely than all the others,
which are equally likely. We prove that equally likely sums would then
require at least three distinct probabilities below the maximum on the
second die (Theorem 2). With exactly three, we show that the relative
weights are {1, a} on the first die and {1, a, a², a³} on the second,
where a is the reciprocal of the golden ratio. We divide each probability
by the largest on its own die, so the most likely labels have weight 1.
[Corollary 2 of the subsequent paper](https://hexagonmath.org/2612.00827v1) rules out these weights, so at least four distinct probabilities below the maximum are necessary.

Suppose at most two pairs of labels give each total. If all attainable
totals are equally likely and at least one die is unfair, we prove that
the labels give more distinct differences than sums (Theorem 3).

## Lean formalization

[Hexagon 2612.00755v1](https://hexagonmath.org/2612.00755v1) · [Pinned Lean proof](https://github.com/twinheterodox/combinatorics-and-probability/blob/39f9c7d923ab642d02238c514bf5822fb4f3a9de/letac-probability-values/lean/README.md) · [Ten statements](lean/LetacValuesChallenge.lean)

Lean proves Theorems 1–3, Lemmas 4–5 and Propositions 6–7. It also verifies integrality of the weights and the exact count of differences with three representations. The [build guide](lean/README.md) explains how to check the proofs.

## Reproduce the computations

Build from this directory with `make`. The [`Makefile`](Makefile) uses pdfLaTeX with
Latin Modern, AMS packages, microtype, mathtools, geometry, booktabs and
hyperref. `make check` runs the exact calculations with Python 3 and SymPy.
The checker covers the norm identity, all incoming configurations in the
two golden-ratio table columns, and the identities in the complementary-pair
proof at the end of Theorem 3. It also verifies the last exclusion
independently by a polynomial gcd calculation.

Project-owned material is covered by the Apache License, Version 2.0,
in the subject repository's [`LICENSE`](../LICENSE).
