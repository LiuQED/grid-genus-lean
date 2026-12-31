# Odd lines and the orientable genus of three-dimensional grids

[Paper (PDF)](paper/grid-genus.pdf) · [LaTeX](paper/grid-genus.tex) · [Main theorem in Lean](grid432/src/MinimumEmbedding.lean#L26) · [Verification](#reproduce-the-checks) · [中文证明导读](grid432/README.md)

**Public research draft · 31 December 2026 · Lean 4.32.2.** Independent review is welcome. This AI-generated draft has not undergone journal peer review. No priority claim is made.

The paper gives a proposed resolution of [Conjecture 1 of Millichap and Salinas](https://arxiv.org/pdf/2104.12270v2#page=16). The Lean development proves sharpness of the three bounds in their Proposition 3 for positive path lengths. It starts with the union of closed lattice segments and quantifies over continuous injections into a standard closed orientable surface.

## The result

Let $x,y,z$ be the numbers of **edges** in the three paths. Let $g$ be the least genus of an orientable surface admitting an embedding of their Cartesian product. Assume at least one length is even.

| Parities, in any order | Minimum genus |
|---|---|
| Exactly one even length $e$ | $g=(xyz-e)/4$ |
| Two or three even lengths | $g=xyz/4$ |

The paper also uses vertex counts $A=x+1$, $B=y+1$, $C=z+1$. For example, the grid on $7$ by $7$ by $8$ vertices has minimum genus $63$. The [supplementary Lean file](fresh/IndependentCheck.lean) proves both the minimum and the impossibility of a continuous injection into genus $62$.

The key estimate counts boundary lines on which a facial walk has odd incidence. In the case with at least three layers, a walk of length $n$ contributes at most $n-4$ such lines, counting repeated visits correctly. After summation, the remaining gap in the face excess is at most six. Changing the genus by one changes the excess by eight. The two-layer case has a separate argument.

### Where to start reading

| Question | Source |
|---|---|
| Does the minimum exist, and what is its value? | [`MillichapSalinas.sharp`](grid432/src/MinimumEmbedding.lean#L26) uses `IsLeast` for continuous injections. |
| How does this recover the original three equalities? | [`conjecture_one`](grid432/src/GridConjecture.lean#L118) and [`all_orders`](grid432/src/GridConjecture.lean#L193) give the recurrences and the formula without division. |
| How does an arbitrary topological embedding yield a rotation? | [`recover_embedding`](grid432/src/GridRecovery.lean#L303) recovers a rotation on the original grid after [suppressing subdivisions](grid432/src/CollapseChains.lean). |
| How is the combinatorial minimum proved? | [Lower bound and construction](grid432/src/Minimum.lean), [arbitrary axis order](grid432/src/GridTheorem.lean) and [the topological conclusion](grid432/src/GridConjecture.lean#L59). |
| Why does the extra inequality in Section 7 need three layers? | [Lean witness](review/ThinWitness.lean) and [independent Python check](review/check_thin.py) for a minimum rotation on $3$ by $5$ by $2$ vertices. The genus formula still holds. |

The theorem concerns equality in the bounds. The Lean upper bound uses an explicit rotation system. The geometric construction in the paper requires its own mathematical review. Appendix B explains our reading of the extra comma in the second recurrence of the [original preprint](https://arxiv.org/pdf/2104.12270v2#page=9), also supported by [Moy, Proposition 6(b)](https://arxiv.org/pdf/2406.13202#page=4).

## Reproduce the checks

Use [elan](https://github.com/leanprover/elan), Git and Python 3.10 or later. The [toolchain](grid432/lean-toolchain) and [dependency manifest](grid432/lake-manifest.json) pin Lean and Mathlib. Allow several GB for dependencies. Run the following commands in a fresh directory.

```sh
git clone https://github.com/hajimi-manbo/grid-genus-lean.git
cd grid-genus-lean/grid432
lake exe cache get
lake env python ../check.py
```

Substitute `python3` for `python` if needed. The first Lake command obtains the dependencies. The second command checks the snapshot, rebuilds the 127 modules, checks public declarations, replays the project in the Lean kernel and runs the two supplementary Lean files. It prints the directory containing the full logs. The main project can also be checked alone with `lake env python verify.py` from `grid432/`.

For a quick offline integrity check from the repository root, run `python check.py --offline`. This verifies the [file digests](SHA256SUMS), the module inventory and the [two-layer face list](review/thin-example.json). It does not run Lean.

### What was checked

The [clean build](verification/build.log) used fresh Windows x64 toolchain and dependency directories, the official Mathlib cache, and no previously built project objects. All [127 rebuilt objects](verification/modules.csv) matched the earlier digests. The [summary](verification/result.json) records zero warnings under the project's build flags. The earlier incremental verification is documented separately in [the original proof package](grid432/README.md).

- [Audit](grid432/Audit.lean) checked [39 public declarations](grid432/records/audit.txt).
- [Kernel replay](grid432/Replay.lean) covered 14,139 safe declarations, including generated declarations. Lean.Replay excluded 16 compiler support declarations. Six [dependency traversals](grid432/records/kernel.txt) found only `propext`, `Classical.choice` and `Quot.sound`.
- [Supplementary checks](verification/IndependentCheck.txt) restate the theorem using explicit coordinates and polygon side indices. They reuse the project's boundary parametrization and proofs. The [two-layer counterexample](verification/ThinWitness.txt) is a separate Lean certificate.

These checks rely on Lean and its imported libraries. Review of the mathematical interpretation, including the exact formal statement and prior literature, is welcome. Please open an [issue](https://github.com/hajimi-manbo/grid-genus-lean/issues) with a precise statement, file and line, or a reproducible failure.

## Provenance and citation

An OpenAI Codex assistant selected the problem, developed the argument, wrote the project-specific Lean code and drafted the paper under user direction. The user requested the formalization, further checks and public release. The [internal review notes](grid432/REVIEW.md) describe checks by AI agents.

The Jordan–Schönflies development is by [Álvaro Begué](https://github.com/alonamaloh/schoenflies-lean/tree/05a43d29cde026618777db3d4e4316204ccca237). See the [attribution and modifications](grid432/NOTICE.md), [upstream Apache 2.0 license](grid432/LICENSE) and [source comparison](verification/upstream.log). The included upstream license applies to the vendored work. No additional blanket license is granted for the paper or the new project code.

To reference the work, cite *Odd lines and the orientable genus of three-dimensional grids*, public research draft, 31 December 2026, [repository snapshot `draft-1`](https://github.com/hajimi-manbo/grid-genus-lean/tree/draft-1). Please include the commit identifier used for your checks.
