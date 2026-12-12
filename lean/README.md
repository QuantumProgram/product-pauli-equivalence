# Lean proofs of sharp Pauli-input detection

For every positive qubit count the development uses the six normalized density matrices of the Pauli eigenstates on each wire. Two outputs are distinguished by exact matrix inequality. A unitary acts by conjugation, so a global phase has no effect. Complete positivity means that tensoring with the identity in every finite ancillary dimension preserves positive semidefiniteness.

| Checked conclusion | Declaration |
| --- | --- |
| For each unitary specification the minimum over all distinct CPTP implementations is exactly 5ⁿ−1. | [ChoiKraus.lean](ChoiKraus.lean), `ProductPauliChoi.unitary_reference_minimum` |
| Every two unitaries inequivalent up to scalar reach the lower bound or exceed it. For every specification a unitary competitor attains it. | [UnitaryDetection.lean](UnitaryDetection.lean), `normalized_unitaries_mod_phase`, `normalized_sharp_for_every_unitary` |
| Over all pairs of distinct CPTP maps the minimum is exactly 2ⁿ. | [ChannelSharp.lean](ChannelSharp.lean), `ProductPauliSharp.unrestricted_channel_minimum` |
| Uniform sampling is minimax over all joint distributions in all three physical comparison models. | [PauliMinimax.lean](PauliMinimax.lean), `unitary_physical_minimax`, `reference_physical_minimax`, `channel_physical_minimax` |
| Nonempty cross-agreeing families of six-letter words obey the sharp sum bound. For n≥3 the equality case is a singleton and its entire agreeing neighborhood. | [CrossAgreement.lean](CrossAgreement.lean), `cross_bound`, `cross_equality_iff` |
| For n≥3 the worst-case relative unitary multiplies one product Pauli ray and its orthogonal complement by distinct phases, and these are exactly the extremizers. | [UnitaryExtremizers.lean](UnitaryExtremizers.lean), `normalized_extremizers_iff` |
| The unrestricted CPTP minimum occurs precisely when the difference map has the form tr(PX)H for a single full-weight Pauli word P and a nonzero traceless Hermitian H. | [ChannelExtremizers.lean](ChannelExtremizers.lean), `cptp_extremizers` |

[PauliNormalization.lean](PauliNormalization.lean) identifies the vector and density representations and proves positivity and trace one. [PauliIsometry.lean](PauliIsometry.lean) derives factorization on missed pure inputs and consistency on nonorthogonal pairs. The Choi–Kraus equivalence uses a positive factorization of the Choi matrix and gives at most 4ⁿ Kraus operators. [ChannelLower.lean](ChannelLower.lean) proves a stronger unrestricted lower bound for arbitrary distinct complex-linear matrix maps, even with a different output dimension. [ChannelWitness.lean](ChannelWitness.lean) constructs normalized matrix-unit Kraus operators and verifies trace preservation, unitality, complete positivity, and the exact detection count for the two parity channels.

[Axiom audit](axioms.txt) from a clean build with Lean 4.24.0.

## Reproduce

With elan installed, run from this directory. The dependency manifest and toolchain pin mathlib and Lean 4.24.0. The last three commands replay the named proofs and print their axiom dependencies.

```sh
lake exe cache get
lake build
lake env lean ChoiKraus.lean
lake env lean ChannelSharp.lean
lake env lean PauliMinimax.lean
```
