# Worst-case detection with product Pauli inputs

How often can a random test expose a difference between two quantum programs? On each qubit, independently choose one of the six eigenstates of $X$, $Y$ and $Z$ with equal probability. Run both programs on that product state and compare the output density matrices exactly.

**For any two inequivalent $n$-qubit unitary programs, at least $5^n-1$ of the $6^n$ inputs detect a difference.** This bound is sharp. It also holds when the specification is unitary and the implementation is an arbitrary quantum channel.

[Read the first draft (PDF)](preprint/main.pdf) · [Lean 4 theorems and build instructions](lean/README.md) · [Exact enumeration results](preprint/results/checks.json)

## What the bound means

At 20 qubits the worst-case probability of detecting a unitary discrepancy in one test is about 2.61%. With independent draws, 114 tests give at least a 95% chance of detecting any fixed inequivalent pair in this model. The miss probability after $t$ draws is at most $(1-(5^n-1)/6^n)^t$.

To see why the bound can be attained, compare the identity with a gate that flips the sign of the all-zero basis state. Five of the six local states overlap with zero on each wire. Of the resulting $5^n$ inputs, only the all-zero state itself changes by a global phase. Every other overlapping input detects the difference.

## Unitary and noisy programs

| Programs being compared | Fewest detecting inputs out of 6ⁿ | Worst-case one-test probability |
| --- | ---: | ---: |
| Two distinct unitary channels | 5ⁿ − 1 | (5ⁿ − 1)/6ⁿ |
| A unitary specification and an arbitrary different CPTP implementation | 5ⁿ − 1 | (5ⁿ − 1)/6ⁿ |
| Two unrestricted, distinct CPTP channels | 2ⁿ | 1/3ⁿ |

For the last row, both channels can measure the same X parity and prepare opposite output parity distributions. The output density matrices then agree unless every input wire is prepared in the X basis. The ideal-reference case uses the connectedness of fixed pure inputs under a channel, studied by Mayer and Knill. [Quantum process fidelity bounds, Theorem 1](https://doi.org/10.1103/PhysRevA.98.052326)

## What was established

- The lower bound applies to arbitrary unitary programs, including programs with entangling gates. It follows by counting eigenvectors of the relative unitary on this particular input grid.
- From three qubits onward, every worst-case relative unitary changes the phase of a single product Pauli ray, up to an overall phase. Two qubits admit other extremizers.
- Allowing dependent inputs or reweighting the same grid cannot improve the best guaranteed rate for a single draw. Uniform sampling attains the minimax value.
- The rate concerns exact state-vector comparison. A positive infidelity threshold or a finite-shot hardware readout requires a separate error model.

Burgholzer, Kueng and Wille proved the qualitative guarantee that at least one of these inputs detects a difference. Here we posed the quantitative worst-case question. Its counting proof uses the cross-intersecting word bound of Frankl, Liu, Wang and Yang. We make no priority claim for this application. [Random stimuli for verification, Theorem 1](https://arxiv.org/abs/2011.07288) · [Cross-intersecting integer sequences, Theorem 1.4](https://doi.org/10.1016/j.disc.2023.113574)

## Reproduce

With Python 3.10 or later, run the following from this project directory. The script uses only the standard library and regenerates the result table.

```sh
python3 preprint/experiments/verify.py
```

The checks exhaust 65,534 nonconstant four-qubit Boolean phase functions and 1,535 two-qubit fourth-root monomial unitaries up to scalar phase, excluding the identity class. They also check two explicit circuit families, a marked dephasing channel, and the parity measure-and-prepare pair through five qubits, together with small finite cross-agreement optima. The analytic proof handles the continuous space of all unitaries.

Run the Lean replay as described in the `lean/` directory.
