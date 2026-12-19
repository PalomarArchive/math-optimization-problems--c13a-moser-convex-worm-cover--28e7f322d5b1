# Rigid-Motion Upper Bound `C_13a < 0.25640057` for Moser's Convex Worm Cover Constant

- **Author**: G. Du
- **Assistance Disclosure**: Prepared with AI assistance for numerical optimization, certificate sparsification, and Lean 4 formalization. Continuous-arc compactness, finite witness reduction, and quadrilateral geometry foundations are adapted under the Apache License 2.0 from Ethan Keller's `MoserWorm` formalization (`[K2026]`, `arXiv:2609.21968`, `https://github.com/ethan-keller/moser-worm-improved-bounds`; see `THIRD_PARTY_NOTICES.md`).
- **Toolchain**: Lean `v4.36.0` + Mathlib `v4.36.0` (standard `module` mode).
- **License**: Apache-2.0 (see `LICENSE` and `THIRD_PARTY_NOTICES.md`).

## Main Result

In `upper-bound-lean/Solution.lean`, we prove `solution : MoserWorm.TargetStatement` (with `Challenge.lean` strictly unimported), under **orientation-preserving rigid motions only** (rotations and translations, no reflections — matching `teorth/optimizationproblems` `constants/13a.md`):

1. `MoserWorm.UpperBound.optimalArea_upper_bound_wr`: `optimalRigidArea ≤ ENNReal.ofReal (areaExact : ℝ)`, where `areaExact = 4733430100319458357685626852676289 / 18461075226566868189140000000000000` (`= 0.256400564009...`).
2. `MoserWorm.UpperBound.areaExact_lt`: `(areaExact : ℝ) < 25640057 / 100000000` (`= 0.25640057`).

## Architecture

- `upper-bound-lean/MoserWormCover/WormDefs.lean`: Verbatim mirror of `Challenge.lean` rigid-motion definitions (`IsRigidMotion`, `CoversRigid`, `IsConvexRigidUniversalCover`, `optimalRigidArea`, `areaExact`, `TargetStatement`).
- `upper-bound-lean/MoserWormCover/PlanarGeometry.lean`, `FiniteArcReduction.lean`, `QuadrilateralK4.lean`: Rigid-motion compactness (`sphere 0 1 × K`), Hamiltonian path reversal (`ShortestVertexPath.reverse`), `det = +1` proper-rotation escape criteria (`isDetOne`, `matrixLinear_rot`), and exact rational shoelace area of `K_4^*`.
- `upper-bound-lean/MoserWormCover/AgendaCore.lean`, `TableData.lean`: Non-recursive 2-level `Row16` lookup tables for 155 fan normals, 356 proper-rotation matrices, and 712 escape rows.
- `upper-bound-lean/MoserWormCover/AgendaPart0.lean` .. `AgendaPart11.lean`, `SoundnessAndMain.lean`: 16,992 bit-packed sparse integer dual leaves organized as a flat linear refutation agenda verified directly in the Lean 4.36.0 kernel.

## Verification Boundary

- **Verified in the Lean 4.36.0 kernel**: All rigid-motion definitions, continuous-arc compactness reduction, quadrilateral area, all 155 fan normals, 356 `det = +1` rotation matrices, 712 escape rows, all 16,992 sparse dual leaves, and soundness compile with zero `sorry` in `Solution.lean` and all submodules, zero `native_decide`, zero `set_option`, and strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
- **Outside the kernel**: Offline numerical search for the quadrilateral parameters, placement set, and sparse dual certificates is not formalized; only the exact integer certificate and its analytic soundness proof are verified by Lean.

## Build Instructions

```bash
cd upper-bound-lean
lake build Challenge Solution AxiomAudit
```
