# Lean verification guide

The archive contains 89 modules named `T4*.lean` and the separate driver `ReplayT4.lean`. The latter imports external dependencies, then replays the local declarations in a fresh kernel environment.

## Setup

- Lean 4.34.0-rc2, pinned by [lean-toolchain](lean-toolchain)
- Mathlib commit [44ac711a0bebe1a2ea9d4ffa84264fd9134ed4d7](https://github.com/leanprover-community/mathlib4/tree/44ac711a0bebe1a2ea9d4ffa84264fd9134ed4d7)
- Python 3.10 or later, with assertions enabled

Use elan with the specified Lean toolchain. To prepare the dependencies in a new checkout, run these commands in the repository root.

```sh
lake update
lake exe cache get
python -B lean/run.py
```

The script expects Mathlib and its dependencies in the root project's `.lake/packages`. If a compatible build exists elsewhere, set `T4_PACKAGES` to the absolute path of that project's `.lake/packages` directory and run the last command. The full path must contain `mathlib/.lake/build/lib/lean`. The isolated build uses unmodified source files copied to a temporary directory. No compiled local objects are distributed.

For the 36 Init-only modules use `python -B witness_replay.py` from the repository root. This smaller check covers the discrete terminal records.

## What the declarations prove

| Entry point | Scope |
|---|---|
| [T4Witness](T4Witness.lean) and [T4ZWitness](T4ZWitness.lean) | Count the terminal records, cover the grid and decode the real terminal comparisons. |
| [T4ZZZMesh](T4ZZZMesh.lean) and [T4ZZZNodes](T4ZZZNodes.lean) | Count nodes, including the recorded retry endpoints, and pair each final record with its stopping index. |
| [T4.Rad.audited_edge and all_A](T4ZZZZTransfer.lean) | Check the radius and increment bounds on each grid. Propagate the rising-branch enclosure given the speed law, monotonicity, bounds for the increments of z and the residual rounding inequalities. |
| [T4.Cell.moving_slope](T4ZZZXLink.lean) | Derive two strict slope inequalities from the stored terminal comparison, cost bound, incoming estimate and the remaining cell and tail enclosures. |
| [T4.Phase.count_from_flow](T4ZZZWindow.lean) | Bound multiplicity for ordered lists of returns, given a suitable flow, finite first crossings, the limiting shape and local counting windows. |

The archive preserves the entire development used for the replay, including supplementary quartic lemmas such as `T4Abel`, `T4ZZZQuartic` and `T4ZZZYAbel`. Their presence does not certify a general four-cycle bound at every strength.

## Recorded checks

[replay.log](replay.log) contains the compilation diagnostics, axiom queries and kernel replay summary. The recorded build used 72 previously compiled modules checked against their sources and 17 newly compiled modules. The combined declarations were replayed in a fresh kernel. The 333 queries include 42 with no axiom dependencies. The others use only subsets of `propext`, `Classical.choice` and `Quot.sound`.

The analytic flow construction, conversion of the continuous estimates to all numerical enclosures, localization and exhaustion of the cycles, and sharpness are among the steps still requiring the paper. The last section of the preprint explains the boundary in detail.
