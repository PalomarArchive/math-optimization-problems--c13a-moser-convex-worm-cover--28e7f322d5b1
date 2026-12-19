# Third-Party Notices and Attribution

This repository is licensed under the Apache License, Version 2.0 (see `LICENSE`).

## Adapted Works

- **Ethan Keller — `MoserWorm` (`moser-worm-improved-bounds`)**
  - Paper: *Improved bounds for universal convex covers of unit arcs* (`arXiv:2609.21968`, `[K2026]`)
  - Source repository: `https://github.com/ethan-keller/moser-worm-improved-bounds`
  - License: Apache License 2.0
  - Portions adapted: continuous-arc compactness reduction, Hamiltonian path normalization, cyclic contact-order analysis, and two-ray quadrilateral geometry foundations in `upper-bound-lean/Challenge.lean` and `upper-bound-lean/MoserWormCover/{WormDefs,PlanarGeometry,FiniteArcReduction,QuadrilateralK4,SoundnessAndMain}.lean`, modified for orientation-preserving rigid motions (`IsRigidMotion`, `CoversRigid`, `optimalRigidArea`, no reflections) matching `teorth/optimizationproblems` `constants/13a.md`.

## Original Contributions

- Exact rational convex quadrilateral `K_4^*` (`areaExact = 4733430100319458357685626852676289 / 18461075226566868189140000000000000`), non-recursive paged lookup tables (155 fan normals, 356 `det = +1` proper-rotation matrices, 712 escape rows), 16,992-leaf sparse integer refutation agenda across `upper-bound-lean/MoserWormCover/{AgendaCore,TableData,AgendaPart0..11}.lean`, and rigid-motion soundness proof: Copyright 2026 G. Du, licensed under the Apache License 2.0.
