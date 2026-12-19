# Rigid-Motion Upper Bound `C_13a < 0.25640057` (`upper-bound-lean`)

- **Author**: G. Du
- **Assistance Disclosure**: Prepared with AI assistance for numerical optimization, certificate sparsification, and Lean 4 formalization. Continuous-arc compactness, finite witness reduction, and quadrilateral geometry foundations are adapted under the Apache License 2.0 from Ethan Keller's `MoserWorm` formalization (`[K2026]`, `arXiv:2609.21968`, `https://github.com/ethan-keller/moser-worm-improved-bounds`; see `../THIRD_PARTY_NOTICES.md`).
- **Toolchain**: Lean `v4.36.0` + Mathlib `v4.36.0` (standard `module` mode).
- **License**: Apache-2.0 (see `../LICENSE` and `../THIRD_PARTY_NOTICES.md`).

## Main Result

In `Solution.lean`, we prove `solution : MoserWorm.TargetStatement` (with `Challenge.lean` strictly unimported), under orientation-preserving rigid motions only (rotations and translations, no reflections — matching `teorth/optimizationproblems` `constants/13a.md`):

1. `optimalRigidArea ≤ ENNReal.ofReal (areaExact : ℝ)`, where `areaExact = 4733430100319458357685626852676289 / 18461075226566868189140000000000000` (`= 0.256400564009...`).
2. `(areaExact : ℝ) < 25640057 / 100000000` (`= 0.25640057`).

## Build Instructions

```bash
lake build Challenge Solution AxiomAudit
```
