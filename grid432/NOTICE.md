# Source and attribution

The Jordan–Schönflies proof is by Álvaro Begué, copyright © 2026 Álvaro Begué.
The proof sources come from [alonamaloh/schoenflies-lean at 05a43d2](https://github.com/alonamaloh/schoenflies-lean/tree/05a43d29cde026618777db3d4e4316204ccca237) and are distributed under the Apache License, version 2.0, reproduced in [LICENSE](LICENSE). The repository's separate challenge, comparator, solution wrappers and blueprint are not inputs to this proof.

The distribution makes the following changes for this build. It includes the 128 upstream source modules needed by the theorem. Sixteen are compiled under their original names. The other 112 are grouped into `src/JordanBatch01.lean` through `src/JordanBatch19.lean`. These grouped files have consolidated imports and section boundaries, with the original module names marked in comments. Original copyright headers and proof bodies are retained. The build-time comparison against the pinned source archive covers the non-import bodies. [Source hashes](records/upstream-sha256.txt) refer to the original files. [The module map](modules.json) records the grouped locations.

`src/PublishedJordan.lean` and `src/Schoenflies/JordanSchoenflies.lean` are local import adapters. The proof of `Schoenflies.jordan_schoenflies_of_homeomorph` is in [JordanBatch19](src/JordanBatch19.lean#L982). Local adaptation to the product plane and the square boundary is in [PlaneCurve](src/PlaneCurve.lean) and [PlaneExtension](src/PlaneExtension.lean). All other proof modules belong to the local GridGenus development. The included Apache license documents the terms for the vendored upstream work.

The Lean and Mathlib installations are external build dependencies. No Lean binary, imported object file, dependency cache or credential is distributed here.

