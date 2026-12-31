import JordanBatch01
import JordanBatch02
import JordanBatch03
import JordanBatch04
import Schoenflies.Concatenate
import Schoenflies.Strip

-- Schoenflies.ArcCollars
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/




/-!
# Two-sided collars along a simple polygonal arc

`Schoenflies/CrosscutAtMostTwo.lean` proves Lemma "At most two sides" assuming
`Schoenflies.HasArcCollars`: every compact piece of `D ∩ P` has a two-sided collar inside `D`.
This module discharges that hypothesis for a polygonal arc presented by its vertex list.

## The route: a linear chain, not a cyclic one

`Schoenflies/Strip.lean` builds the collar of blueprint Lemma 1.8 for a `ClosedPolygon`, whose
vertex family is indexed by `ZMod (m + 3)`. The apparatus is redone here on a *linear* index —
route (A) of the three the blueprint's arc case admits. Closing the arc into a polygon (route
(B)) was rejected: it needs a return path from one end of the arc back to the other meeting the
arc only at its ends, and producing one is the two-sided collar of the arc all over again.

Two things change from the cyclic case, and both make the arc case *easier*.

* **There are no sectors at the two extreme vertices.** An edge block already stops short of
  both of its endpoints by the trim `lam`, so the collar of the whole chain of blocks is an open
  neighbourhood of the arc minus two small end caps — which is all that is wanted, because the
  compact piece `K` sits at positive distance from the two endpoints of a crosscut (they are
  outside `D` and `K` is inside).
* **The neighbourhood is open by construction.** The collar of a closed polygon has to contain
  the curve, so `StripData.nbhd` is a union of open sets *plus the carrier*, and
  `StripData.nbhd_eq` is needed to see that it is open. Here `nbhd` is defined outright as the
  union of the vertex balls and the edge tubes; it contains the arc only away from its two ends,
  and there is nothing to prove.

What does **not** change is the germ argument at a corner: `Plane.germs_split'` is applied
exactly as in the cyclic case, with the incoming ray at vertex `i + 1` written `A.back i` and
the outgoing one `A.tang (i + 1)`.

## The one thing left open

`PolyArc` is a *presentation*: a simple polygonal arc given by its vertex list, exactly as
`ClosedPolygon` presents a simple closed polygonal curve. Everything is proved for a `PolyArc`,
and `Schoenflies.polyArc_crosscut_at_most_two` is Lemma "At most two sides" for one with no
hypothesis left standing at all. What is *not* proved is the converse presentation statement:
that a set which happens to be a simple polygonal arc is the carrier of some `PolyArc`. That is
the arc analogue of `Schoenflies.exists_closedPolygon`, which `Schoenflies/Realization.lean`
proves for a Jordan curve; it is normalisation, not geometry.
`Schoenflies.hasArcCollars` therefore carries it as the hypothesis
`Schoenflies.IsPolyArcCarrier`. See the note at the end of the file for the route.

The presentation is checked in both other directions, so neither the structure nor the
hypothesis is vacuous or accidentally false: `Schoenflies.PolyArc.isArcBetween_carrier` and
`Schoenflies.PolyArc.isPolygonal_carrier` say the carrier of a `PolyArc` *is* a simple polygonal
arc, and `Schoenflies.isPolyArcCarrier_segment` exhibits one.

## Blueprint

* `Schoenflies.PolyArc` — a simple polygonal arc presented by its vertex list; the arc analogue
  of `Schoenflies.ClosedPolygon`.
* `Schoenflies.ArcStrip` — the constants of blueprint Lemma 1.8 (b), as a structure: the cone
  radius `R`, the trim `lam`, the half-width `rho`, and the separations they satisfy. The arc
  analogue of `Schoenflies.StripData`, with the two clauses that make the collar fit inside the
  prescribed region and clear of the two endpoints.
* `Schoenflies.ArcStrip.nbhd`, `.sideL`, `.sideR` — the collar `N` and its two tracks `N_L`,
  `N_R` of Lemma 1.8 (b).
* `Schoenflies.ArcStrip.nbhd_diff_carrier`, `.isConnected_sideL`, `.isConnected_sideR`,
  `.sideL_disjoint_sideR`, `.subset_closure_sideL`, `.subset_closure_sideR` — the clauses of
  Lemma 1.8 (b).
* `Schoenflies.exists_arcStrip` — the constants exist. The arc analogue of
  `Schoenflies.exists_stripData_subset`.
* `Schoenflies.ArcStrip.collar`, `Schoenflies.PolyArc.exists_arcCollar`,
  `Schoenflies.PolyArc.hasArcCollars` — Lemma 1.8 (b) itself, as the interface
  `Schoenflies.ArcCollar` that `Schoenflies/CrosscutAtMostTwo.lean` consumes.
* `Schoenflies.PolyArc.isArcBetween_carrier`, `Schoenflies.PolyArc.isPolygonal_carrier` — the
  carrier of a `PolyArc` is a simple polygonal arc between its two extreme vertices.
* `Schoenflies.polyArc_crosscut_at_most_two`,
  `Schoenflies.polyArc_crosscut_components_exhaust` — Lemma "At most two sides" for a polygonal
  arc presented by a vertex list, with no further assumptions.
* `Schoenflies.hasArcCollars`, `Schoenflies.crosscut_at_most_two_of_polyArc`,
  `Schoenflies.crosscut_components_exhaust_of_polyArc` — the same for a *set* `P` presented by
  `Schoenflies.IsPolyArcCarrier`.
* `Schoenflies.segmentPolyArc`, `Schoenflies.isPolyArcCarrier_segment` — a straight crosscut as
  a `PolyArc`, which recovers `Schoenflies.hasArcCollars_segment` as a special case.
-/

open Metric Set

namespace Schoenflies

open Plane

/-! ## Simple polygonal arcs

A polygonal arc is presented by its vertex list `v 0, …, v (n + 1)`; its edges are the `n + 1`
segments `edge i = [v i, v (i + 1)]` for `i ≤ n`, and its *interior* vertices — the ones that
carry a corner, and hence a sector of the collar — are `v 1, …, v n`.

The vertex function is indexed by all of `ℕ` and asked to be injective outright, rather than
injective on `{0, …, n + 1}`. Nothing past `v (n + 1)` is ever looked at except through
`A.tang i` and `A.len i`, which are only well behaved when `v i ≠ v (i + 1)`; asking for global
injectivity buys that for free and removes an `i ≤ n` side condition from every lemma about the
edge frame. It costs a discharger nothing: a finite vertex list is padded to an injective
sequence by any tail of fresh points. -/

/-- A **simple polygonal arc**, presented by its vertex list. The arc runs from `vertex 0` to
`vertex (n + 1)` along the `n + 1` edges `[vertex i, vertex (i + 1)]`, `i ≤ n`. -/
structure PolyArc (n : ℕ) where
  /-- The vertices, in order along the arc. Only `vertex 0, …, vertex (n + 1)` are on it. -/
  vertex : ℕ → Plane
  /-- The vertices are distinct. -/
  vertex_inj : Function.Injective vertex
  /-- Simplicity: an edge meets any other edge only at one of its own endpoints. -/
  edges_meet : ∀ i ≤ n, ∀ j ≤ n, i ≠ j →
    segment ℝ (vertex i) (vertex (i + 1)) ∩ segment ℝ (vertex j) (vertex (j + 1)) ⊆
      {vertex i, vertex (i + 1)}
  /-- No redundant vertex: the two edges at an *interior* vertex are not collinear. The two
  extreme vertices carry no condition, because the collar puts no sector there. -/
  corner : ∀ i < n, det (vertex i - vertex (i + 1)) (vertex (i + 2) - vertex (i + 1)) ≠ 0

/-! ### The turned vector of a reversed direction -/

namespace Plane

/-- Turning the reverse of a vector is the reverse of turning it. -/
theorem perp_neg (u : Plane) : perp (-u) = -perp u := by
  ext k; fin_cases k <;> simp [perp]

end Plane

namespace PolyArc

variable {n : ℕ} (A : PolyArc n) (i j : ℕ) (c t s : ℝ)

/-- The length of edge `i`. -/
noncomputable def len : ℝ := ‖A.vertex (i + 1) - A.vertex i‖

/-- The unit tangent of edge `i`, which is also the outgoing ray at `vertex i`. -/
noncomputable def tang : Plane := dir (A.vertex (i + 1) - A.vertex i)

/-- The incoming ray at `vertex (i + 1)`: the direction back along edge `i`. -/
noncomputable def back : Plane := dir (A.vertex i - A.vertex (i + 1))

/-- The point at progress `t` and signed offset `s` in the frame of edge `i`. -/
noncomputable def off : Plane := A.vertex i + t • A.tang i + s • perp (A.tang i)

/-- The point of edge `i` at distance `c` from its initial vertex. -/
noncomputable def pt : Plane := A.off i c 0

/-- Edge `i` of the arc. -/
def edge : Set Plane := segment ℝ (A.vertex i) (A.vertex (i + 1))

/-- The carrier of the arc: the union of its `n + 1` edges. -/
def carrier : Set Plane := ⋃ i, ⋃ (_ : i ≤ n), A.edge i

variable {A i j c t s}

theorem mem_carrier_iff {x : Plane} : x ∈ A.carrier ↔ ∃ i ≤ n, x ∈ A.edge i := by
  simp only [carrier, Set.mem_iUnion, exists_prop]

theorem edge_subset_carrier (hi : i ≤ n) : A.edge i ⊆ A.carrier :=
  fun _ hx => mem_carrier_iff.2 ⟨i, hi, hx⟩

theorem vertex_ne : A.vertex i ≠ A.vertex (i + 1) := fun h => by
  have := A.vertex_inj h; omega

theorem sub_ne_zero_of_edge : A.vertex (i + 1) - A.vertex i ≠ 0 :=
  sub_ne_zero.2 (vertex_ne (A := A) (i := i)).symm

theorem len_pos : 0 < A.len i := norm_pos_iff.2 sub_ne_zero_of_edge

theorem isDirection_tang : IsDirection (A.tang i) := isDirection_dir sub_ne_zero_of_edge

theorem len_smul_tang : (A.len i) • A.tang i = A.vertex (i + 1) - A.vertex i := by
  rw [tang, dir, smul_smul, len, mul_inv_cancel₀ (norm_ne_zero_iff.2 sub_ne_zero_of_edge),
    one_smul]

theorem vertex_succ_eq : A.vertex (i + 1) = A.vertex i + (A.len i) • A.tang i := by
  rw [len_smul_tang]; module

/-- The incoming ray at `vertex (i + 1)` is the reverse of the tangent of edge `i`. -/
theorem back_eq : A.back i = -A.tang i := by
  rw [back, tang, dir, dir, norm_sub_rev (A.vertex i) (A.vertex (i + 1))]
  module

theorem isDirection_back : IsDirection (A.back i) := by
  rw [back_eq, IsDirection, norm_neg]; exact isDirection_tang.norm

theorem perp_back : perp (A.back i) = -perp (A.tang i) := by
  rw [back_eq, perp_neg]

/-- The corner condition, read on the two unit rays at an interior vertex. -/
theorem det_rays_ne_zero (hi : i < n) : det (A.back i) (A.tang (i + 1)) ≠ 0 := by
  obtain ⟨c₁, hc₁, h₁⟩ := dir_eq_smul (sub_ne_zero.2 (vertex_ne (A := A) (i := i)))
  obtain ⟨c₂, hc₂, h₂⟩ := dir_eq_smul (sub_ne_zero_of_edge (A := A) (i := i + 1))
  rw [back, tang, h₁, h₂, det_smul_left, det_smul_right]
  exact mul_ne_zero hc₁.ne' (mul_ne_zero hc₂.ne' (A.corner i hi))

/-! ### The edge frame -/

theorem off_zero_zero : A.off i 0 0 = A.vertex i := by rw [off]; module

theorem pt_zero : A.pt i 0 = A.vertex i := off_zero_zero

theorem pt_eq : A.pt i c = A.vertex i + c • A.tang i := by rw [pt, off, zero_smul, add_zero]

theorem pt_len : A.pt i (A.len i) = A.vertex (i + 1) := by
  rw [pt_eq, ← vertex_succ_eq]

theorem off_sub_vertex : A.off i t s - A.vertex i = t • A.tang i + s • perp (A.tang i) := by
  rw [off]; module

theorem pt_sub_vertex : A.pt i c - A.vertex i = c • A.tang i := by
  rw [pt, off_sub_vertex, zero_smul, add_zero]

theorem dist_pt_vertex : dist (A.pt i c) (A.vertex i) = |c| := by
  rw [dist_eq_norm, pt_sub_vertex, norm_smul, Real.norm_eq_abs, isDirection_tang.norm, mul_one]

theorem off_sub_vertex_succ :
    A.off i t s - A.vertex (i + 1) = (t - A.len i) • A.tang i + s • perp (A.tang i) := by
  rw [off, vertex_succ_eq]; module

/-- The same difference written in the frame of the incoming ray, which is the form the germ
argument at `vertex (i + 1)` consumes. -/
theorem off_sub_vertex_succ_ray :
    A.off i t s - A.vertex (i + 1) =
      (A.len i - t) • A.back i - s • perp (A.back i) := by
  rw [off_sub_vertex_succ, perp_back, back_eq]
  module

theorem dist_off_vertex_le : dist (A.off i t s) (A.vertex i) ≤ |t| + |s| := by
  rw [dist_eq_norm, off_sub_vertex]
  calc ‖t • A.tang i + s • perp (A.tang i)‖ ≤ ‖t • A.tang i‖ + ‖s • perp (A.tang i)‖ :=
        norm_add_le _ _
    _ = |t| + |s| := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_perp,
          isDirection_tang.norm, mul_one, mul_one]

theorem dist_off_vertex_succ_le :
    dist (A.off i t s) (A.vertex (i + 1)) ≤ |t - A.len i| + |s| := by
  rw [dist_eq_norm, off_sub_vertex_succ]
  calc ‖(t - A.len i) • A.tang i + s • perp (A.tang i)‖
      ≤ ‖(t - A.len i) • A.tang i‖ + ‖s • perp (A.tang i)‖ := norm_add_le _ _
    _ = |t - A.len i| + |s| := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_perp,
          isDirection_tang.norm, mul_one, mul_one]

theorem dist_pt_vertex_succ : dist (A.pt i c) (A.vertex (i + 1)) = |c - A.len i| := by
  rw [pt, dist_eq_norm, off_sub_vertex_succ, zero_smul, add_zero, norm_smul, Real.norm_eq_abs,
    isDirection_tang.norm, mul_one]

theorem dist_off_pt : dist (A.off i t s) (A.pt i t) = |s| := by
  rw [pt, dist_eq_norm, show A.off i t s - A.off i t 0 = s • perp (A.tang i) by
    rw [off, off]; module, norm_smul, Real.norm_eq_abs, norm_perp, isDirection_tang.norm,
    mul_one]

@[simp] theorem coordAlong_off : coordAlong (A.vertex i) (A.tang i) (A.off i t s) = t :=
  coordAlong_param isDirection_tang _ _ _

@[simp] theorem coordAcross_off : coordAcross (A.vertex i) (A.tang i) (A.off i t s) = s :=
  coordAcross_param isDirection_tang _ _ _

/-- Every point is the point of some frame position, so the two coordinates identify it. -/
theorem off_coord (A : PolyArc n) (i : ℕ) (x : Plane) :
    x = A.off i (coordAlong (A.vertex i) (A.tang i) x) (coordAcross (A.vertex i) (A.tang i) x) :=
  frame_decomp isDirection_tang _ _

/-! ### Edges as sets -/

theorem mem_edge_iff {x : Plane} :
    x ∈ A.edge i ↔ ∃ c ∈ Set.Icc (0 : ℝ) (A.len i), x = A.pt i c := by
  rw [edge, segment_eq_image' ℝ]
  constructor
  · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    refine ⟨θ * A.len i, ⟨mul_nonneg hθ0 len_pos.le, ?_⟩, ?_⟩
    · nlinarith [len_pos (A := A) (i := i)]
    · rw [pt_eq, ← len_smul_tang]
      simp [smul_smul]
  · rintro ⟨c, ⟨hc0, hc1⟩, rfl⟩
    refine ⟨c / A.len i, ⟨div_nonneg hc0 len_pos.le, ?_⟩, ?_⟩
    · rw [div_le_one len_pos]; exact hc1
    · rw [pt_eq, ← len_smul_tang]
      simp [smul_smul, div_mul_cancel₀ _ (len_pos (A := A) (i := i)).ne']

theorem pt_mem_edge (hc : c ∈ Set.Icc (0 : ℝ) (A.len i)) : A.pt i c ∈ A.edge i :=
  mem_edge_iff.2 ⟨c, hc, rfl⟩

theorem vertex_mem_edge : A.vertex i ∈ A.edge i := by
  rw [← pt_zero]; exact pt_mem_edge ⟨le_refl _, len_pos.le⟩

theorem vertex_succ_mem_edge : A.vertex (i + 1) ∈ A.edge i := by
  rw [← pt_len]; exact pt_mem_edge ⟨len_pos.le, le_refl _⟩

theorem vertex_mem_carrier (hi : i ≤ n) : A.vertex i ∈ A.carrier :=
  edge_subset_carrier hi vertex_mem_edge

/-- A point of edge `i`, seen from the vertex it leaves, is a nonnegative multiple of the
outgoing ray. -/
theorem mem_edge_sub {x : Plane} (hx : x ∈ A.edge i) :
    ∃ c : ℝ, 0 ≤ c ∧ x - A.vertex i = c • A.tang i := by
  obtain ⟨c, ⟨hc0, _⟩, rfl⟩ := mem_edge_iff.1 hx
  exact ⟨c, hc0, pt_sub_vertex⟩

/-- A point of edge `i`, seen from the vertex it arrives at, is a nonnegative multiple of the
incoming ray there. -/
theorem mem_edge_sub_succ {x : Plane} (hx : x ∈ A.edge i) :
    ∃ c : ℝ, 0 ≤ c ∧ x - A.vertex (i + 1) = c • A.back i := by
  obtain ⟨c, ⟨hc0, hc1⟩, rfl⟩ := mem_edge_iff.1 hx
  refine ⟨A.len i - c, by linarith, ?_⟩
  rw [pt, off_sub_vertex_succ, back_eq, zero_smul, add_zero]
  module

/-- Walking back along the incoming ray from `vertex (i + 1)` traverses edge `i`. -/
theorem vertex_add_smul_back : A.vertex (i + 1) + c • A.back i = A.pt i (A.len i - c) := by
  rw [pt_eq, back_eq, vertex_succ_eq]
  module

theorem mem_edge_of_smul_back (hc0 : 0 ≤ c) (hc1 : c ≤ A.len i) :
    A.vertex (i + 1) + c • A.back i ∈ A.edge i := by
  rw [vertex_add_smul_back]
  exact pt_mem_edge ⟨by linarith, by linarith⟩

theorem mem_edge_of_smul_tang (hc0 : 0 ≤ c) (hc1 : c ≤ A.len i) :
    A.vertex i + c • A.tang i ∈ A.edge i := by
  rw [← pt_eq]; exact pt_mem_edge ⟨hc0, hc1⟩

theorem isCompact_edge : IsCompact (A.edge i) := isCompact_segment _ _

theorem continuous_pt (A : PolyArc n) (i : ℕ) : Continuous (A.pt i) := by
  have h : A.pt i = fun c : ℝ => A.vertex i + c • A.tang i := funext fun _ => pt_eq
  rw [h]
  exact continuous_const.add (continuous_id.smul continuous_const)

/-! ### What simplicity gives -/

/-- **Simplicity, first form.** A vertex lies on no edge but the (at most two) edges incident
to it. -/
theorem vertex_notMem_edge (hi : i ≤ n + 1) (hj : j ≤ n) (h1 : i ≠ j) (h2 : i ≠ j + 1) :
    A.vertex i ∉ A.edge j := by
  intro hx
  rcases Nat.lt_or_ge i (n + 1) with hlt | hge
  · -- `vertex i` is also the initial vertex of edge `i`, which exists.
    have hi' : i ≤ n := by omega
    have hmem : A.vertex i ∈ A.edge j ∩ A.edge i := ⟨hx, vertex_mem_edge⟩
    have hsub := A.edges_meet j hj i hi' (Ne.symm h1) hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hsub
    rcases hsub with h | h
    · exact h1 (A.vertex_inj h)
    · exact h2 (A.vertex_inj h)
  · -- `vertex (n + 1)` is the terminal vertex of edge `n`.
    have hin : i = n + 1 := by omega
    subst hin
    have hjn : j ≠ n := fun h => h2 (by omega)
    have hmem : A.vertex (n + 1) ∈ A.edge j ∩ A.edge n := ⟨hx, vertex_succ_mem_edge⟩
    have hsub := A.edges_meet j hj n (le_refl n) hjn hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hsub
    rcases hsub with h | h
    · exact h1 (A.vertex_inj h)
    · exact h2 (A.vertex_inj h)

/-- The trimmed core of edge `i`: the points at distance at least `lam` from both endpoints. -/
def trimmed (A : PolyArc n) (i : ℕ) (lam : ℝ) : Set Plane :=
  A.pt i '' Set.Icc lam (A.len i - lam)

theorem pt_mem_trimmed {lam : ℝ} (hc : c ∈ Set.Icc lam (A.len i - lam)) :
    A.pt i c ∈ A.trimmed i lam := ⟨c, hc, rfl⟩

theorem isCompact_trimmed {lam : ℝ} : IsCompact (A.trimmed i lam) :=
  isCompact_Icc.image (A.continuous_pt i)

theorem trimmed_subset_edge {lam : ℝ} (hlam : 0 < lam) : A.trimmed i lam ⊆ A.edge i := by
  rintro _ ⟨c, hc, rfl⟩
  exact pt_mem_edge ⟨le_trans hlam.le hc.1, le_trans hc.2 (by linarith)⟩

/-- **Simplicity, second form.** The trimmed core of an edge misses every other edge: the two
common points `edges_meet` allows are the endpoints, and the trim removes them. -/
theorem trimmed_disjoint_edge {lam : ℝ} (hlam : 0 < lam) (hi : i ≤ n) (hj : j ≤ n) (hij : j ≠ i) :
    Disjoint (A.trimmed i lam) (A.edge j) := by
  rw [Set.disjoint_left]
  rintro x ⟨c, hc, rfl⟩ hx
  have hc0 : (0 : ℝ) ≤ c := le_trans hlam.le hc.1
  have hcl : c ≤ A.len i := le_trans hc.2 (by linarith)
  have hmem : A.pt i c ∈ A.edge i ∩ A.edge j := ⟨pt_mem_edge ⟨hc0, hcl⟩, hx⟩
  have hsub := A.edges_meet i hi j hj (Ne.symm hij) hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hsub
  rcases hsub with h | h
  · have h0 : |c| = 0 := by rw [← dist_pt_vertex (A := A) (i := i) (c := c), h, dist_self]
    rw [abs_of_nonneg hc0] at h0
    linarith [hc.1]
  · have h0 : |c - A.len i| = 0 := by
      rw [← dist_pt_vertex_succ (A := A) (i := i) (c := c), h, dist_self]
    rw [abs_of_nonpos (by linarith)] at h0
    linarith [hc.2]

/-! ### The four germs at an interior vertex

`Plane.germs_split'` applied at the interior vertex `v (i + 1)`, whose incoming ray is
`A.back i` and whose outgoing ray is `A.tang (i + 1)`. The smallness of the offset is left as a
hypothesis; the block versions supply it from the `germ` field of an `ArcStrip`. -/

theorem off_sub_mem_arcL_start (hi : i < n) (hs : 0 < s)
    (hsm : s * |inner ℝ (A.back i) (A.tang (i + 1))| <
      t * |det (A.back i) (A.tang (i + 1))|) :
    A.off (i + 1) t s - A.vertex (i + 1) ∈ arcCCW (A.tang (i + 1)) (A.back i) := by
  rw [off_sub_vertex]
  exact (germs_split' (det_rays_ne_zero hi) hs hsm).1.2

theorem off_sub_mem_arcR_start (hi : i < n) (hs : s < 0)
    (hsm : (-s) * |inner ℝ (A.back i) (A.tang (i + 1))| <
      t * |det (A.back i) (A.tang (i + 1))|) :
    A.off (i + 1) t s - A.vertex (i + 1) ∈ arcCCW (A.back i) (A.tang (i + 1)) := by
  have h : A.off (i + 1) t s - A.vertex (i + 1) =
      t • A.tang (i + 1) - (-s) • perp (A.tang (i + 1)) := by
    rw [off_sub_vertex]; module
  rw [h]
  exact (germs_split' (det_rays_ne_zero hi) (by linarith) hsm).2.2

theorem off_sub_mem_arcL_finish (hi : i < n) (hs : 0 < s)
    (hsm : s * |inner ℝ (A.back i) (A.tang (i + 1))| <
      (A.len i - t) * |det (A.back i) (A.tang (i + 1))|) :
    A.off i t s - A.vertex (i + 1) ∈ arcCCW (A.tang (i + 1)) (A.back i) := by
  rw [off_sub_vertex_succ_ray]
  exact (germs_split' (det_rays_ne_zero hi) hs hsm).1.1

theorem off_sub_mem_arcR_finish (hi : i < n) (hs : s < 0)
    (hsm : (-s) * |inner ℝ (A.back i) (A.tang (i + 1))| <
      (A.len i - t) * |det (A.back i) (A.tang (i + 1))|) :
    A.off i t s - A.vertex (i + 1) ∈ arcCCW (A.back i) (A.tang (i + 1)) := by
  have h : A.off i t s - A.vertex (i + 1) =
      (A.len i - t) • A.back i + (-s) • perp (A.back i) := by
    rw [off_sub_vertex_succ_ray]; module
  rw [h]
  exact (germs_split' (det_rays_ne_zero hi) (by linarith) hsm).2.1

end PolyArc

/-! ## The constants

`ArcStrip` is the arc analogue of `Schoenflies.StripData`: the blueprint's "choose the blocks so
that consecutive ones overlap and nonadjacent closures are disjoint", with every constant named.
Three fields have no counterpart in the closed case, and they are what makes the collar a collar
*of `K` inside `D`*: `ball_subset` and `tube_subset` put every piece inside the prescribed open
set, and `sep_ends` keeps `K` clear of the two ends of the arc, where the collar has no pieces.

`sep_ends` is not a restriction in the intended application: the two endpoints of a crosscut lie
outside `D` and `K` lies inside, so the distance from `K` to either endpoint is positive and `R`
is chosen below it. -/

/-- The constants of the collar of a compact piece `K` of the simple polygonal arc `A`, inside a
prescribed open set `D`. -/
structure ArcStrip {n : ℕ} (A : PolyArc n) (D K : Set Plane) where
  /-- The radius of the vertex sectors. -/
  R : ℝ
  /-- The distance by which an edge block stops short of each endpoint of its edge. -/
  lam : ℝ
  /-- The half-width of an edge block. -/
  rho : ℝ
  rho_pos : 0 < rho
  rho_lt_lam : rho < lam
  /-- The sectors reach past the ends of the blocks they have to overlap. -/
  two_lam_lt_R : 2 * lam < R
  /-- The blocks are nonempty, with room to spare at both ends. -/
  four_lam_lt_len : ∀ i ≤ n, 4 * lam < A.len i
  /-- A sector does not run past the far end of an incident edge. -/
  R_le_len : ∀ i ≤ n, R ≤ A.len i
  /-- Distinct vertices are `2R` apart, so distinct sectors are disjoint. -/
  sep_vertex : ∀ i ≤ n + 1, ∀ j ≤ n + 1, i ≠ j → 2 * R ≤ dist (A.vertex i) (A.vertex j)
  /-- A vertex is `2R` away from every nonincident edge. -/
  sep_vertex_edge : ∀ i ≤ n + 1, ∀ j ≤ n, i ≠ j → i ≠ j + 1 →
    ∀ y ∈ A.edge j, 2 * R ≤ dist (A.vertex i) y
  /-- The trimmed edge `i` is `2 * rho` away from every other edge. -/
  sep_trim_edge : ∀ i ≤ n, ∀ j ≤ n, j ≠ i → ∀ c ∈ Set.Icc lam (A.len i - lam),
    ∀ y ∈ A.edge j, 2 * rho ≤ dist (A.pt i c) y
  /-- **The vertex-matching threshold**, at the interior vertices only. -/
  germ : ∀ i < n, rho * (1 + |inner ℝ (A.back i) (A.tang (i + 1))|) ≤
    lam * |det (A.back i) (A.tang (i + 1))|
  /-- The sector at an interior vertex is inside the prescribed open set. -/
  ball_subset : ∀ i < n, ball (A.vertex (i + 1)) R ⊆ D
  /-- The block of an edge is inside the prescribed open set: a `rho`-ball about a point of the
  trimmed core is. -/
  tube_subset : ∀ i ≤ n, ∀ c ∈ Set.Icc lam (A.len i - lam), ball (A.pt i c) rho ⊆ D
  /-- The compact piece is inside the arc… -/
  subset_carrier : K ⊆ A.carrier
  /-- …and clear of its two endpoints, where the collar has no pieces. -/
  sep_ends : ∀ x ∈ K, R ≤ dist x (A.vertex 0) ∧ R ≤ dist x (A.vertex (n + 1))

namespace ArcStrip

variable {n : ℕ} {A : PolyArc n} {D K : Set Plane} (S : ArcStrip A D K) {i j k : ℕ} {x : Plane}

theorem lam_pos : 0 < S.lam := lt_trans S.rho_pos S.rho_lt_lam

theorem R_pos : 0 < S.R := by have := S.lam_pos; linarith [S.two_lam_lt_R]

theorem rho_lt_R : S.rho < S.R := by
  have := S.lam_pos; have := S.rho_lt_lam; linarith [S.two_lam_lt_R]

theorem lam_lt_R : S.lam < S.R := by have := S.lam_pos; linarith [S.two_lam_lt_R]

/-! ### The four families of blocks -/

/-- The left block of edge `i`. -/
def blockL (i : ℕ) : Set Plane :=
  strip (A.vertex i) (A.tang i) S.lam (A.len i - S.lam) 0 S.rho

/-- The right block of edge `i`. -/
def blockR (i : ℕ) : Set Plane :=
  strip (A.vertex i) (A.tang i) S.lam (A.len i - S.lam) (-S.rho) 0

/-- The full tube of edge `i`: the trimmed edge thickened by `rho` on both sides. -/
def tube (i : ℕ) : Set Plane :=
  strip (A.vertex i) (A.tang i) S.lam (A.len i - S.lam) (-S.rho) S.rho

/-- The left sector at the interior vertex `vertex (i + 1)`. -/
def sectorL (i : ℕ) : Set Plane :=
  cone (A.vertex (i + 1)) (arcCCW (A.tang (i + 1)) (A.back i)) S.R

/-- The right sector at the interior vertex `vertex (i + 1)`. -/
def sectorR (i : ℕ) : Set Plane :=
  cone (A.vertex (i + 1)) (arcCCW (A.back i) (A.tang (i + 1))) S.R

/-- The `k`-th link of the left chain: the block of edge `0` to start with, and thereafter the
sector at `vertex k` glued to the block of edge `k`. Consecutive links overlap in the block of
the earlier edge, which is what makes the union connected. -/
def chainL (T : ArcStrip A D K) : ℕ → Set Plane
  | 0 => T.blockL 0
  | (k + 1) => T.sectorL k ∪ T.blockL (k + 1)

/-- The `k`-th link of the right chain. -/
def chainR (T : ArcStrip A D K) : ℕ → Set Plane
  | 0 => T.blockR 0
  | (k + 1) => T.sectorR k ∪ T.blockR (k + 1)

/-- The left track of the collar. -/
def sideL : Set Plane := ⋃ k, ⋃ (_ : k ≤ n), S.chainL k

/-- The right track of the collar. -/
def sideR : Set Plane := ⋃ k, ⋃ (_ : k ≤ n), S.chainR k

/-- The collar: the union of the edge tubes and the balls about the interior vertices. Unlike
the closed case it is *not* a neighbourhood of the whole arc — it stops short of the two
endpoints — and it is manifestly open. -/
def nbhd : Set Plane :=
  (⋃ i, ⋃ (_ : i ≤ n), S.tube i) ∪ (⋃ i, ⋃ (_ : i < n), ball (A.vertex (i + 1)) S.R)

theorem mem_blockL_iff : x ∈ S.blockL i ↔
    S.lam < coordAlong (A.vertex i) (A.tang i) x ∧
      coordAlong (A.vertex i) (A.tang i) x < A.len i - S.lam ∧
      0 < coordAcross (A.vertex i) (A.tang i) x ∧
      coordAcross (A.vertex i) (A.tang i) x < S.rho := Iff.rfl

theorem mem_blockR_iff : x ∈ S.blockR i ↔
    S.lam < coordAlong (A.vertex i) (A.tang i) x ∧
      coordAlong (A.vertex i) (A.tang i) x < A.len i - S.lam ∧
      -S.rho < coordAcross (A.vertex i) (A.tang i) x ∧
      coordAcross (A.vertex i) (A.tang i) x < 0 := Iff.rfl

theorem mem_tube_iff : x ∈ S.tube i ↔
    S.lam < coordAlong (A.vertex i) (A.tang i) x ∧
      coordAlong (A.vertex i) (A.tang i) x < A.len i - S.lam ∧
      -S.rho < coordAcross (A.vertex i) (A.tang i) x ∧
      coordAcross (A.vertex i) (A.tang i) x < S.rho := Iff.rfl

theorem mem_blockL_off {t s : ℝ} : A.off i t s ∈ S.blockL i ↔
    S.lam < t ∧ t < A.len i - S.lam ∧ 0 < s ∧ s < S.rho := by
  rw [mem_blockL_iff, PolyArc.coordAlong_off, PolyArc.coordAcross_off]

theorem mem_blockR_off {t s : ℝ} : A.off i t s ∈ S.blockR i ↔
    S.lam < t ∧ t < A.len i - S.lam ∧ -S.rho < s ∧ s < 0 := by
  rw [mem_blockR_iff, PolyArc.coordAlong_off, PolyArc.coordAcross_off]

theorem mem_tube_off {t s : ℝ} : A.off i t s ∈ S.tube i ↔
    S.lam < t ∧ t < A.len i - S.lam ∧ -S.rho < s ∧ s < S.rho := by
  rw [mem_tube_iff, PolyArc.coordAlong_off, PolyArc.coordAcross_off]

theorem isOpen_blockL : IsOpen (S.blockL i) := isOpen_strip _ _ _ _ _ _
theorem isOpen_blockR : IsOpen (S.blockR i) := isOpen_strip _ _ _ _ _ _
theorem isOpen_tube : IsOpen (S.tube i) := isOpen_strip _ _ _ _ _ _
theorem isOpen_sectorL : IsOpen (S.sectorL i) := isOpen_cone (isOpen_arcCCW _ _)
theorem isOpen_sectorR : IsOpen (S.sectorR i) := isOpen_cone (isOpen_arcCCW _ _)

theorem convex_blockL : Convex ℝ (S.blockL i) := convex_strip _ _ _ _ _ _
theorem convex_blockR : Convex ℝ (S.blockR i) := convex_strip _ _ _ _ _ _

theorem isConnected_sectorL (hi : i < n) : IsConnected (S.sectorL i) :=
  isConnected_cone_arcCCW _
    (by rw [det_comm]; exact neg_ne_zero.2 (PolyArc.det_rays_ne_zero hi)) S.R_pos

theorem isConnected_sectorR (hi : i < n) : IsConnected (S.sectorR i) :=
  isConnected_cone_arcCCW _ (PolyArc.det_rays_ne_zero hi) S.R_pos

theorem blockL_subset_tube : S.blockL i ⊆ S.tube i := fun _ hy =>
  ⟨hy.1, hy.2.1, by linarith [S.rho_pos, hy.2.2.1], hy.2.2.2⟩

theorem blockR_subset_tube : S.blockR i ⊆ S.tube i := fun _ hy =>
  ⟨hy.1, hy.2.1, hy.2.2.1, by linarith [S.rho_pos, hy.2.2.2]⟩

theorem sectorL_subset_ball : S.sectorL i ⊆ ball (A.vertex (i + 1)) S.R := cone_subset_ball
theorem sectorR_subset_ball : S.sectorR i ⊆ ball (A.vertex (i + 1)) S.R := cone_subset_ball

/-- The foot of the perpendicular from a point of a tube lies on the trimmed edge, within `rho`
of the point. -/
theorem exists_foot (h : x ∈ S.tube i) :
    ∃ c ∈ Set.Icc S.lam (A.len i - S.lam), dist x (A.pt i c) < S.rho := by
  obtain ⟨h1, h2, h3, h4⟩ := S.mem_tube_iff.1 h
  refine ⟨coordAlong (A.vertex i) (A.tang i) x, ⟨h1.le, h2.le⟩, ?_⟩
  rw [PolyArc.pt_eq, dist_foot PolyArc.isDirection_tang, abs_lt]
  exact ⟨h3, h4⟩

theorem pt_mem_edge_of_trim {c : ℝ} (hc : c ∈ Set.Icc S.lam (A.len i - S.lam)) :
    A.pt i c ∈ A.edge i :=
  PolyArc.pt_mem_edge ⟨le_trans S.lam_pos.le hc.1, le_trans hc.2 (by linarith [S.lam_pos])⟩

/-! ### The germ argument at an interior vertex -/

/-- The threshold hypothesis, specialised to a point of a block. -/
theorem germ_ineq (hi : i < n) {t s : ℝ} (ht : S.lam < t) (hs0 : 0 < s) (hs : s < S.rho) :
    s * |inner ℝ (A.back i) (A.tang (i + 1))| < t * |det (A.back i) (A.tang (i + 1))| := by
  have hd : 0 < |det (A.back i) (A.tang (i + 1))| := abs_pos.2 (PolyArc.det_rays_ne_zero hi)
  have habs : (0 : ℝ) ≤ |inner ℝ (A.back i) (A.tang (i + 1))| := abs_nonneg _
  have h1 : s * |inner ℝ (A.back i) (A.tang (i + 1))| ≤
      s * (1 + |inner ℝ (A.back i) (A.tang (i + 1))|) := by nlinarith
  have h2 : s * (1 + |inner ℝ (A.back i) (A.tang (i + 1))|) <
      S.rho * (1 + |inner ℝ (A.back i) (A.tang (i + 1))|) := by nlinarith
  have h3 := S.germ i hi
  nlinarith

/-- A point of the left block of edge `i + 1`, seen from the interior vertex it leaves, is in the
left arc there. -/
theorem blockL_sub_mem_arcL_start (hi : i < n) (h : x ∈ S.blockL (i + 1)) :
    x - A.vertex (i + 1) ∈ arcCCW (A.tang (i + 1)) (A.back i) := by
  obtain ⟨h1, h2, h3, h4⟩ := S.mem_blockL_iff.1 h
  rw [PolyArc.off_coord A (i + 1) x]
  exact PolyArc.off_sub_mem_arcL_start hi h3 (S.germ_ineq hi h1 h3 h4)

/-- A point of the left block of edge `i`, seen from the interior vertex it arrives at. -/
theorem blockL_sub_mem_arcL_finish (hi : i < n) (h : x ∈ S.blockL i) :
    x - A.vertex (i + 1) ∈ arcCCW (A.tang (i + 1)) (A.back i) := by
  obtain ⟨h1, h2, h3, h4⟩ := S.mem_blockL_iff.1 h
  rw [PolyArc.off_coord A i x]
  exact PolyArc.off_sub_mem_arcL_finish hi h3
    (S.germ_ineq hi (by linarith) h3 h4)

theorem blockR_sub_mem_arcR_start (hi : i < n) (h : x ∈ S.blockR (i + 1)) :
    x - A.vertex (i + 1) ∈ arcCCW (A.back i) (A.tang (i + 1)) := by
  obtain ⟨h1, h2, h3, h4⟩ := S.mem_blockR_iff.1 h
  rw [PolyArc.off_coord A (i + 1) x]
  exact PolyArc.off_sub_mem_arcR_start hi h4
    (S.germ_ineq hi h1 (by linarith) (by linarith))

theorem blockR_sub_mem_arcR_finish (hi : i < n) (h : x ∈ S.blockR i) :
    x - A.vertex (i + 1) ∈ arcCCW (A.back i) (A.tang (i + 1)) := by
  obtain ⟨h1, h2, h3, h4⟩ := S.mem_blockR_iff.1 h
  rw [PolyArc.off_coord A i x]
  exact PolyArc.off_sub_mem_arcR_finish hi h4
    (S.germ_ineq hi (by linarith) (by linarith) (by linarith))

end ArcStrip

/-! ### Two shapes of bounded union

Both tracks and the collar are unions over an initial segment of `ℕ`. These two rewrites are the
only interface to that indexing. -/

theorem mem_iUnion_le_nat {α : Type*} {F : ℕ → Set α} {m : ℕ} {x : α} :
    x ∈ (⋃ i, ⋃ (_ : i ≤ m), F i) ↔ ∃ i ≤ m, x ∈ F i := by
  simp only [Set.mem_iUnion, exists_prop]

theorem mem_iUnion_lt_nat {α : Type*} {F : ℕ → Set α} {m : ℕ} {x : α} :
    x ∈ (⋃ i, ⋃ (_ : i < m), F i) ↔ ∃ i < m, x ∈ F i := by
  simp only [Set.mem_iUnion, exists_prop]

namespace ArcStrip

variable {n : ℕ} {A : PolyArc n} {D K : Set Plane} (S : ArcStrip A D K) {i j k : ℕ} {x : Plane}

/-! ### Nonadjacent blocks are disjoint

Every step is one of the separation hypotheses of `ArcStrip` against one of the two containments
`exists_foot` and `sectorL_subset_ball`. -/

/-- A tube misses every edge but its own. -/
theorem tube_notMem_edge (hi : i ≤ n) (hj : j ≤ n) (hji : j ≠ i) (h : x ∈ S.tube i) :
    x ∉ A.edge j := by
  intro hx
  obtain ⟨c, hc, hd⟩ := S.exists_foot h
  have := S.sep_trim_edge i hi j hj hji c hc x hx
  rw [dist_comm] at hd
  linarith [S.rho_pos]

/-- A block misses its own edge, because its points have nonzero offset. -/
theorem block_notMem_own_edge (h : x ∈ S.blockL i ∪ S.blockR i) : x ∉ A.edge i := by
  intro hx
  obtain ⟨c, -, rfl⟩ := PolyArc.mem_edge_iff.1 hx
  have hzero : coordAcross (A.vertex i) (A.tang i) (A.pt i c) = 0 := by
    rw [PolyArc.pt]; exact PolyArc.coordAcross_off
  rcases h with h | h
  · have hpos := (S.mem_blockL_iff.1 h).2.2.1
    rw [hzero] at hpos; exact lt_irrefl 0 hpos
  · have hneg := (S.mem_blockR_iff.1 h).2.2.2
    rw [hzero] at hneg; exact lt_irrefl 0 hneg

theorem block_notMem_carrier (hi : i ≤ n) (h : x ∈ S.blockL i ∪ S.blockR i) : x ∉ A.carrier := by
  intro hx
  obtain ⟨j, hj, hxj⟩ := PolyArc.mem_carrier_iff.1 hx
  by_cases hij : j = i
  · exact S.block_notMem_own_edge h (hij ▸ hxj)
  · have htube : x ∈ S.tube i :=
      h.elim (fun h => S.blockL_subset_tube h) (fun h => S.blockR_subset_tube h)
    exact S.tube_notMem_edge hi hj hij htube hxj

/-- A tube stays out of the sectors at every vertex other than its edge's own two. -/
theorem tube_notMem_ball_vertex (hi : i ≤ n) (hj : j ≤ n + 1) (hj1 : j ≠ i) (hj2 : j ≠ i + 1)
    (h : x ∈ S.tube i) : x ∉ ball (A.vertex j) S.R := by
  intro hx
  obtain ⟨c, hc, hd⟩ := S.exists_foot h
  have hsep := S.sep_vertex_edge j hj i hi hj1 hj2 _ (S.pt_mem_edge_of_trim hc)
  have h1 : dist (A.vertex j) (A.pt i c) ≤ dist (A.vertex j) x + dist x (A.pt i c) :=
    dist_triangle _ _ _
  rw [mem_ball, dist_comm] at hx
  linarith [S.rho_lt_R]

/-- A sector misses every edge that is not incident to its vertex. -/
theorem sector_notMem_far_edge (hi : i ≤ n + 1) (hj : j ≤ n) (h1 : i ≠ j) (h2 : i ≠ j + 1)
    (h : x ∈ ball (A.vertex i) S.R) : x ∉ A.edge j := by
  intro hx
  have := S.sep_vertex_edge i hi j hj h1 h2 x hx
  rw [mem_ball, dist_comm] at h
  linarith [S.R_pos]

/-- A sector misses the two edges incident to its vertex: their points lie on the two bounding
rays, and the arcs are open. -/
theorem sectorL_notMem_carrier (hi : i < n) (h : x ∈ S.sectorL i) : x ∉ A.carrier := by
  intro hx
  obtain ⟨j, hj, hxj⟩ := PolyArc.mem_carrier_iff.1 hx
  by_cases hji : j = i
  · rw [hji] at hxj
    obtain ⟨c, hc, he⟩ := PolyArc.mem_edge_sub_succ hxj
    exact ((notMem_arcCCW_smul (A.back i) (A.tang (i + 1)) hc).2) (he ▸ h.1)
  by_cases hjs : j = i + 1
  · rw [hjs] at hxj
    obtain ⟨c, hc, he⟩ := PolyArc.mem_edge_sub hxj
    exact ((notMem_arcCCW_smul (A.tang (i + 1)) (A.back i) hc).1) (he ▸ h.1)
  · exact S.sector_notMem_far_edge (by omega) hj (fun he => hjs he.symm)
      (fun he => hji (by omega)) h.2 hxj

theorem sectorR_notMem_carrier (hi : i < n) (h : x ∈ S.sectorR i) : x ∉ A.carrier := by
  intro hx
  obtain ⟨j, hj, hxj⟩ := PolyArc.mem_carrier_iff.1 hx
  by_cases hji : j = i
  · rw [hji] at hxj
    obtain ⟨c, hc, he⟩ := PolyArc.mem_edge_sub_succ hxj
    exact ((notMem_arcCCW_smul (A.back i) (A.tang (i + 1)) hc).1) (he ▸ h.1)
  by_cases hjs : j = i + 1
  · rw [hjs] at hxj
    obtain ⟨c, hc, he⟩ := PolyArc.mem_edge_sub hxj
    exact ((notMem_arcCCW_smul (A.tang (i + 1)) (A.back i) hc).2) (he ▸ h.1)
  · exact S.sector_notMem_far_edge (by omega) hj (fun he => hjs he.symm)
      (fun he => hji (by omega)) h.2 hxj

/-! ### The two tracks, as sets -/

theorem blockL_subset_chainL (k : ℕ) : S.blockL k ⊆ S.chainL k := by
  cases k with
  | zero => exact subset_rfl
  | succ k => exact subset_union_right

theorem blockR_subset_chainR (k : ℕ) : S.blockR k ⊆ S.chainR k := by
  cases k with
  | zero => exact subset_rfl
  | succ k => exact subset_union_right

theorem mem_sideL_iff :
    x ∈ S.sideL ↔ (∃ i ≤ n, x ∈ S.blockL i) ∨ (∃ i < n, x ∈ S.sectorL i) := by
  rw [sideL, mem_iUnion_le_nat]
  constructor
  · rintro ⟨k, hk, hxk⟩
    cases k with
    | zero => exact Or.inl ⟨0, Nat.zero_le n, hxk⟩
    | succ k =>
        rcases hxk with h | h
        · exact Or.inr ⟨k, by omega, h⟩
        · exact Or.inl ⟨k + 1, hk, h⟩
  · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
    · exact ⟨i, hi, S.blockL_subset_chainL i h⟩
    · exact ⟨i + 1, by omega, Or.inl h⟩

theorem mem_sideR_iff :
    x ∈ S.sideR ↔ (∃ i ≤ n, x ∈ S.blockR i) ∨ (∃ i < n, x ∈ S.sectorR i) := by
  rw [sideR, mem_iUnion_le_nat]
  constructor
  · rintro ⟨k, hk, hxk⟩
    cases k with
    | zero => exact Or.inl ⟨0, Nat.zero_le n, hxk⟩
    | succ k =>
        rcases hxk with h | h
        · exact Or.inr ⟨k, by omega, h⟩
        · exact Or.inl ⟨k + 1, hk, h⟩
  · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
    · exact ⟨i, hi, S.blockR_subset_chainR i h⟩
    · exact ⟨i + 1, by omega, Or.inl h⟩

theorem blockL_subset_sideL (hi : i ≤ n) : S.blockL i ⊆ S.sideL :=
  fun _ h => S.mem_sideL_iff.2 (Or.inl ⟨i, hi, h⟩)

theorem blockR_subset_sideR (hi : i ≤ n) : S.blockR i ⊆ S.sideR :=
  fun _ h => S.mem_sideR_iff.2 (Or.inl ⟨i, hi, h⟩)

theorem sectorL_subset_sideL (hi : i < n) : S.sectorL i ⊆ S.sideL :=
  fun _ h => S.mem_sideL_iff.2 (Or.inr ⟨i, hi, h⟩)

theorem sectorR_subset_sideR (hi : i < n) : S.sectorR i ⊆ S.sideR :=
  fun _ h => S.mem_sideR_iff.2 (Or.inr ⟨i, hi, h⟩)

theorem sideL_disjoint_carrier : Disjoint S.sideL A.carrier := by
  rw [Set.disjoint_left]
  intro y hy hc
  rcases S.mem_sideL_iff.1 hy with ⟨i, hi, h⟩ | ⟨i, hi, h⟩
  · exact S.block_notMem_carrier hi (Or.inl h) hc
  · exact S.sectorL_notMem_carrier hi h hc

theorem sideR_disjoint_carrier : Disjoint S.sideR A.carrier := by
  rw [Set.disjoint_left]
  intro y hy hc
  rcases S.mem_sideR_iff.1 hy with ⟨i, hi, h⟩ | ⟨i, hi, h⟩
  · exact S.block_notMem_carrier hi (Or.inr h) hc
  · exact S.sectorR_notMem_carrier hi h hc

theorem sideL_subset_nbhd : S.sideL ⊆ S.nbhd := by
  intro y hy
  rcases S.mem_sideL_iff.1 hy with ⟨i, hi, h⟩ | ⟨i, hi, h⟩
  · exact Or.inl (mem_iUnion_le_nat.2 ⟨i, hi, S.blockL_subset_tube h⟩)
  · exact Or.inr (mem_iUnion_lt_nat.2 ⟨i, hi, S.sectorL_subset_ball h⟩)

theorem sideR_subset_nbhd : S.sideR ⊆ S.nbhd := by
  intro y hy
  rcases S.mem_sideR_iff.1 hy with ⟨i, hi, h⟩ | ⟨i, hi, h⟩
  · exact Or.inl (mem_iUnion_le_nat.2 ⟨i, hi, S.blockR_subset_tube h⟩)
  · exact Or.inr (mem_iUnion_lt_nat.2 ⟨i, hi, S.sectorR_subset_ball h⟩)

/-! ### The collar minus the arc is exactly the two tracks -/

/-- **A vertex ball minus the arc is covered by the two sectors at that vertex.** A point of the
ball off the arc points in some direction from the vertex; that direction is either one of the
two incident rays — and then the point is *on* the incident edge, because `R_le_len` says the
sector does not run past the far end — or on one of the two arcs, and then the point is in the
corresponding sector. -/
theorem ball_diff_carrier_subset (hi : i < n) :
    ball (A.vertex (i + 1)) S.R \ A.carrier ⊆ S.sectorL i ∪ S.sectorR i := by
  rintro y ⟨hy, hyc⟩
  have hne : y - A.vertex (i + 1) ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    exact hyc (h ▸ PolyArc.vertex_mem_carrier (i := i + 1) (by omega))
  rcases mem_ray_or_mem_arcCCW' (PolyArc.det_rays_ne_zero hi) hne with
    ⟨c, hc, hcy⟩ | ⟨c, hc, hcy⟩ | harc | harc
  · -- Back along the incoming edge: the point lies on edge `i`.
    refine absurd ?_ hyc
    have hd : dist y (A.vertex (i + 1)) = c := by
      rw [dist_eq_norm, hcy, norm_smul, Real.norm_eq_abs,
        (PolyArc.isDirection_back (A := A) (i := i)).norm, mul_one, abs_of_pos hc]
    rw [mem_ball, hd] at hy
    have hy' : y = A.vertex (i + 1) + c • A.back i := by rw [← hcy]; module
    rw [hy']
    exact PolyArc.edge_subset_carrier (by omega)
      (PolyArc.mem_edge_of_smul_back hc.le (le_trans hy.le (S.R_le_len i (by omega))))
  · -- Out along the outgoing edge: the point lies on edge `i + 1`.
    refine absurd ?_ hyc
    have hd : dist y (A.vertex (i + 1)) = c := by
      rw [dist_eq_norm, hcy, norm_smul, Real.norm_eq_abs,
        (PolyArc.isDirection_tang (A := A) (i := i + 1)).norm, mul_one, abs_of_pos hc]
    rw [mem_ball, hd] at hy
    have hy' : y = A.vertex (i + 1) + c • A.tang (i + 1) := by rw [← hcy]; module
    rw [hy']
    exact PolyArc.edge_subset_carrier (by omega)
      (PolyArc.mem_edge_of_smul_tang hc.le (le_trans hy.le (S.R_le_len (i + 1) (by omega))))
  · exact Or.inr ⟨harc, hy⟩
  · exact Or.inl ⟨harc, hy⟩

/-- **A tube minus the arc is its two blocks.** -/
theorem tube_diff_carrier_subset (hi : i ≤ n) :
    S.tube i \ A.carrier ⊆ S.blockL i ∪ S.blockR i := by
  rintro y ⟨⟨h1, h2, h3, h4⟩, hyc⟩
  rcases lt_trichotomy (coordAcross (A.vertex i) (A.tang i) y) 0 with h | h | h
  · exact Or.inr (S.mem_blockR_iff.2 ⟨h1, h2, h3, h⟩)
  · refine absurd ?_ hyc
    have hy0 : y = A.pt i (coordAlong (A.vertex i) (A.tang i) y) := by
      rw [PolyArc.pt, ← h]; exact PolyArc.off_coord A i y
    rw [hy0]
    exact PolyArc.edge_subset_carrier hi (PolyArc.pt_mem_edge
      ⟨by linarith [S.lam_pos], by linarith [S.lam_pos]⟩)
  · exact Or.inl (S.mem_blockL_iff.2 ⟨h1, h2, h, h4⟩)

/-- **Lemma 1.8 (b), the set equality.** Removing the arc from the collar leaves exactly the two
labelled tracks. -/
theorem nbhd_diff_carrier : S.nbhd \ A.carrier = S.sideL ∪ S.sideR := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro y ⟨hy, hyc⟩
    rcases hy with hy | hy
    · obtain ⟨i, hi, hyi⟩ := mem_iUnion_le_nat.1 hy
      rcases S.tube_diff_carrier_subset hi ⟨hyi, hyc⟩ with h | h
      · exact Or.inl (S.blockL_subset_sideL hi h)
      · exact Or.inr (S.blockR_subset_sideR hi h)
    · obtain ⟨i, hi, hyi⟩ := mem_iUnion_lt_nat.1 hy
      rcases S.ball_diff_carrier_subset hi ⟨hyi, hyc⟩ with h | h
      · exact Or.inl (S.sectorL_subset_sideL hi h)
      · exact Or.inr (S.sectorR_subset_sideR hi h)
  · rintro y (hy | hy)
    · exact ⟨S.sideL_subset_nbhd hy, fun hc => Set.disjoint_left.1 S.sideL_disjoint_carrier hy hc⟩
    · exact ⟨S.sideR_subset_nbhd hy, fun hc => Set.disjoint_left.1 S.sideR_disjoint_carrier hy hc⟩

theorem isOpen_nbhd : IsOpen S.nbhd :=
  (isOpen_iUnion fun _ => isOpen_iUnion fun _ => S.isOpen_tube).union
    (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball)

/-- **The collar is inside the prescribed open set.** -/
theorem nbhd_subset : S.nbhd ⊆ D := by
  rintro y (hy | hy)
  · obtain ⟨i, hi, hyi⟩ := mem_iUnion_le_nat.1 hy
    obtain ⟨c, hc, hd⟩ := S.exists_foot hyi
    exact S.tube_subset i hi c hc (mem_ball.2 hd)
  · obtain ⟨i, hi, hyi⟩ := mem_iUnion_lt_nat.1 hy
    exact S.ball_subset i hi hyi

end ArcStrip

/-! ## Chaining a linear family

The union of the left pieces is connected because consecutive pieces overlap. Unlike the cyclic
case there is no closing overlap to discard: the chain `0, 1, …, N` is exactly the spanning tree
of the overlap graph. -/

/-- A family of connected sets indexed by an initial segment of `ℕ`, in which every member meets
its successor, has connected union. -/
theorem isConnected_iUnion_chain {α : Type*} [TopologicalSpace α] {F : ℕ → Set α} :
    ∀ N : ℕ, (∀ k ≤ N, IsConnected (F k)) → (∀ k < N, (F k ∩ F (k + 1)).Nonempty) →
      IsConnected (⋃ k, ⋃ (_ : k ≤ N), F k) := by
  intro N
  induction N with
  | zero =>
      intro hconn _
      have h : (⋃ k, ⋃ (_ : k ≤ 0), F k) = F 0 := by
        ext y
        rw [mem_iUnion_le_nat]
        exact ⟨fun ⟨k, hk, hy⟩ => by rwa [Nat.le_zero.1 hk] at hy, fun hy => ⟨0, le_refl 0, hy⟩⟩
      rw [h]
      exact hconn 0 (le_refl 0)
  | succ N ih =>
      intro hconn hmeet
      have h : (⋃ k, ⋃ (_ : k ≤ N + 1), F k) = (⋃ k, ⋃ (_ : k ≤ N), F k) ∪ F (N + 1) := by
        ext y
        simp only [mem_iUnion_le_nat, Set.mem_union]
        constructor
        · rintro ⟨k, hk, hy⟩
          rcases Nat.lt_or_ge k (N + 1) with hlt | hge
          · exact Or.inl ⟨k, by omega, hy⟩
          · exact Or.inr (by rwa [show k = N + 1 by omega] at hy)
        · rintro (⟨k, hk, hy⟩ | hy)
          · exact ⟨k, by omega, hy⟩
          · exact ⟨N + 1, le_refl _, hy⟩
      rw [h]
      obtain ⟨z, hz1, hz2⟩ := hmeet N (by omega)
      exact IsConnected.union ⟨z, mem_iUnion_le_nat.2 ⟨N, le_refl N, hz1⟩, hz2⟩
        (ih (fun k hk => hconn k (by omega)) fun k hk => hmeet k (by omega))
        (hconn (N + 1) (le_refl _))

/-- One positive offset below an accuracy, below a geometric bound, and small enough against a
germ threshold. This is the arc's replacement for the `exists_common_bound` of
`Schoenflies/StripLocal.lean`, which is private there. -/
theorem exists_offset_bound {ε b X k : ℝ} (hε : 0 < ε) (hb : 0 < b) (hX : 0 < X) (hk : 0 < k) :
    ∃ σ : ℝ, 0 < σ ∧ σ < ε ∧ σ < b ∧ σ * k < X := by
  refine ⟨min (min (ε / 2) (b / 2)) (X / (2 * k)),
    lt_min (lt_min (by linarith) (by linarith)) (by positivity), ?_, ?_, ?_⟩
  · exact lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
  · exact lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith)
  · have h : min (min (ε / 2) (b / 2)) (X / (2 * k)) ≤ X / (2 * k) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h hk.le
    have h3 : X / (2 * k) * k = X / 2 := by field_simp
    rw [h3] at h2
    linarith

namespace ArcStrip

variable {n : ℕ} {A : PolyArc n} {D K : Set Plane} (S : ArcStrip A D K) {i j k : ℕ} {x : Plane}

/-! ### The overlaps

The blueprint's "consecutive edge and vertex blocks overlap in a nonempty labelled half-strip".
Both witnesses sit at across-coordinate `rho / 2`, at along-coordinate `3 lam / 2` from the
interior vertex in question. -/

theorem lam_lt_three_halves_lam : S.lam < 3 * S.lam / 2 := by have := S.lam_pos; linarith

theorem three_halves_lam_lt (hi : i ≤ n) : 3 * S.lam / 2 < A.len i - S.lam := by
  have := S.lam_pos
  have := S.four_lam_lt_len i hi
  linarith

theorem overlap_dist_lt : 3 * S.lam / 2 + S.rho / 2 < S.R := by
  have := S.rho_lt_lam
  have := S.two_lam_lt_R
  linarith

theorem mem_blockL_overlap_start (hi : i < n) :
    A.off (i + 1) (3 * S.lam / 2) (S.rho / 2) ∈ S.blockL (i + 1) :=
  S.mem_blockL_off.2 ⟨S.lam_lt_three_halves_lam, S.three_halves_lam_lt (by omega),
    by linarith [S.rho_pos], by linarith [S.rho_pos]⟩

theorem mem_blockR_overlap_start (hi : i < n) :
    A.off (i + 1) (3 * S.lam / 2) (-(S.rho / 2)) ∈ S.blockR (i + 1) :=
  S.mem_blockR_off.2 ⟨S.lam_lt_three_halves_lam, S.three_halves_lam_lt (by omega),
    by linarith [S.rho_pos], by linarith [S.rho_pos]⟩

theorem mem_blockL_overlap_finish (hi : i < n) :
    A.off i (A.len i - 3 * S.lam / 2) (S.rho / 2) ∈ S.blockL i := by
  have h1 : S.lam < A.len i - 3 * S.lam / 2 := by
    have := S.lam_pos; have := S.four_lam_lt_len i (by omega); linarith
  exact S.mem_blockL_off.2 ⟨h1, by have := S.lam_pos; linarith, by linarith [S.rho_pos],
    by linarith [S.rho_pos]⟩

theorem mem_blockR_overlap_finish (hi : i < n) :
    A.off i (A.len i - 3 * S.lam / 2) (-(S.rho / 2)) ∈ S.blockR i := by
  have h1 : S.lam < A.len i - 3 * S.lam / 2 := by
    have := S.lam_pos; have := S.four_lam_lt_len i (by omega); linarith
  exact S.mem_blockR_off.2 ⟨h1, by have := S.lam_pos; linarith, by linarith [S.rho_pos],
    by linarith [S.rho_pos]⟩

/-- **The overlap at the departure vertex.** -/
theorem mem_overlapL_start (hi : i < n) :
    A.off (i + 1) (3 * S.lam / 2) (S.rho / 2) ∈ S.blockL (i + 1) ∩ S.sectorL i := by
  refine ⟨S.mem_blockL_overlap_start hi,
    S.blockL_sub_mem_arcL_start hi (S.mem_blockL_overlap_start hi), ?_⟩
  refine lt_of_le_of_lt PolyArc.dist_off_vertex_le ?_
  rw [abs_of_pos (by linarith [S.lam_pos] : (0:ℝ) < 3 * S.lam / 2),
    abs_of_pos (by linarith [S.rho_pos] : (0:ℝ) < S.rho / 2)]
  exact S.overlap_dist_lt

/-- **The overlap at the arrival vertex.** -/
theorem mem_overlapL_finish (hi : i < n) :
    A.off i (A.len i - 3 * S.lam / 2) (S.rho / 2) ∈ S.blockL i ∩ S.sectorL i := by
  refine ⟨S.mem_blockL_overlap_finish hi,
    S.blockL_sub_mem_arcL_finish hi (S.mem_blockL_overlap_finish hi), ?_⟩
  refine lt_of_le_of_lt PolyArc.dist_off_vertex_succ_le ?_
  rw [show A.len i - 3 * S.lam / 2 - A.len i = -(3 * S.lam / 2) by ring,
    abs_neg, abs_of_pos (by linarith [S.lam_pos] : (0:ℝ) < 3 * S.lam / 2),
    abs_of_pos (by linarith [S.rho_pos] : (0:ℝ) < S.rho / 2)]
  exact S.overlap_dist_lt

theorem mem_overlapR_start (hi : i < n) :
    A.off (i + 1) (3 * S.lam / 2) (-(S.rho / 2)) ∈ S.blockR (i + 1) ∩ S.sectorR i := by
  refine ⟨S.mem_blockR_overlap_start hi,
    S.blockR_sub_mem_arcR_start hi (S.mem_blockR_overlap_start hi), ?_⟩
  refine lt_of_le_of_lt PolyArc.dist_off_vertex_le ?_
  rw [abs_of_pos (by linarith [S.lam_pos] : (0:ℝ) < 3 * S.lam / 2),
    abs_neg, abs_of_pos (by linarith [S.rho_pos] : (0:ℝ) < S.rho / 2)]
  exact S.overlap_dist_lt

theorem mem_overlapR_finish (hi : i < n) :
    A.off i (A.len i - 3 * S.lam / 2) (-(S.rho / 2)) ∈ S.blockR i ∩ S.sectorR i := by
  refine ⟨S.mem_blockR_overlap_finish hi,
    S.blockR_sub_mem_arcR_finish hi (S.mem_blockR_overlap_finish hi), ?_⟩
  refine lt_of_le_of_lt PolyArc.dist_off_vertex_succ_le ?_
  rw [show A.len i - 3 * S.lam / 2 - A.len i = -(3 * S.lam / 2) by ring,
    abs_neg, abs_of_pos (by linarith [S.lam_pos] : (0:ℝ) < 3 * S.lam / 2),
    abs_neg, abs_of_pos (by linarith [S.rho_pos] : (0:ℝ) < S.rho / 2)]
  exact S.overlap_dist_lt

theorem blockL_nonempty (hi : i ≤ n) : (S.blockL i).Nonempty :=
  ⟨A.off i (3 * S.lam / 2) (S.rho / 2), S.mem_blockL_off.2
    ⟨S.lam_lt_three_halves_lam, S.three_halves_lam_lt hi, by linarith [S.rho_pos],
      by linarith [S.rho_pos]⟩⟩

theorem blockR_nonempty (hi : i ≤ n) : (S.blockR i).Nonempty :=
  ⟨A.off i (3 * S.lam / 2) (-(S.rho / 2)), S.mem_blockR_off.2
    ⟨S.lam_lt_three_halves_lam, S.three_halves_lam_lt hi, by linarith [S.rho_pos],
      by linarith [S.rho_pos]⟩⟩

theorem isConnected_blockL (hi : i ≤ n) : IsConnected (S.blockL i) :=
  S.convex_blockL.isConnected (S.blockL_nonempty hi)

theorem isConnected_blockR (hi : i ≤ n) : IsConnected (S.blockR i) :=
  S.convex_blockR.isConnected (S.blockR_nonempty hi)

/-! ### The two tracks are connected -/

theorem isConnected_chainL (hk : k ≤ n) : IsConnected (S.chainL k) := by
  cases k with
  | zero => exact S.isConnected_blockL (Nat.zero_le n)
  | succ k =>
      exact IsConnected.union ⟨_, (S.mem_overlapL_start (by omega)).2,
        (S.mem_overlapL_start (by omega)).1⟩ (S.isConnected_sectorL (by omega))
        (S.isConnected_blockL hk)

theorem isConnected_chainR (hk : k ≤ n) : IsConnected (S.chainR k) := by
  cases k with
  | zero => exact S.isConnected_blockR (Nat.zero_le n)
  | succ k =>
      exact IsConnected.union ⟨_, (S.mem_overlapR_start (by omega)).2,
        (S.mem_overlapR_start (by omega)).1⟩ (S.isConnected_sectorR (by omega))
        (S.isConnected_blockR hk)

theorem chainL_meet (hk : k < n) : (S.chainL k ∩ S.chainL (k + 1)).Nonempty :=
  ⟨_, S.blockL_subset_chainL k (S.mem_overlapL_finish hk).1,
    Or.inl (S.mem_overlapL_finish hk).2⟩

theorem chainR_meet (hk : k < n) : (S.chainR k ∩ S.chainR (k + 1)).Nonempty :=
  ⟨_, S.blockR_subset_chainR k (S.mem_overlapR_finish hk).1,
    Or.inl (S.mem_overlapR_finish hk).2⟩

/-- **The left track of the collar is connected.** -/
theorem isConnected_sideL : IsConnected S.sideL :=
  isConnected_iUnion_chain n (fun _ hk => S.isConnected_chainL hk) fun _ hk => S.chainL_meet hk

/-- **The right track of the collar is connected.** -/
theorem isConnected_sideR : IsConnected S.sideR :=
  isConnected_iUnion_chain n (fun _ hk => S.isConnected_chainR hk) fun _ hk => S.chainR_meet hk

theorem isOpen_sideL : IsOpen S.sideL := by
  rw [isOpen_iff_forall_mem_open]
  intro y hy
  rcases S.mem_sideL_iff.1 hy with ⟨i, hi, h⟩ | ⟨i, hi, h⟩
  · exact ⟨S.blockL i, S.blockL_subset_sideL hi, S.isOpen_blockL, h⟩
  · exact ⟨S.sectorL i, S.sectorL_subset_sideL hi, S.isOpen_sectorL, h⟩

theorem isOpen_sideR : IsOpen S.sideR := by
  rw [isOpen_iff_forall_mem_open]
  intro y hy
  rcases S.mem_sideR_iff.1 hy with ⟨i, hi, h⟩ | ⟨i, hi, h⟩
  · exact ⟨S.blockR i, S.blockR_subset_sideR hi, S.isOpen_blockR, h⟩
  · exact ⟨S.sectorR i, S.sectorR_subset_sideR hi, S.isOpen_sectorR, h⟩

end ArcStrip

namespace ArcStrip

variable {n : ℕ} {A : PolyArc n} {D K : Set Plane} (S : ArcStrip A D K) {i j k : ℕ} {x : Plane}

/-! ### The two tracks are disjoint

Not a clause of `Schoenflies.ArcCollar` — the consumer does not need it — but it comes out of
the same four families times four families as in the cyclic case, and a later consumer will
want it. -/

theorem blockL_disjoint_blockR (hi : i ≤ n) (hj : j ≤ n) (hL : x ∈ S.blockL i)
    (hR : x ∈ S.blockR j) : False := by
  by_cases hij : j = i
  · rw [hij] at hR
    exact absurd (S.mem_blockL_iff.1 hL).2.2.1 (asymm (S.mem_blockR_iff.1 hR).2.2.2)
  · obtain ⟨c, hc, hd⟩ := S.exists_foot (S.blockL_subset_tube hL)
    obtain ⟨c', hc', hd'⟩ := S.exists_foot (S.blockR_subset_tube hR)
    have hsep := S.sep_trim_edge i hi j hj hij c hc _ (S.pt_mem_edge_of_trim hc')
    have h1 : dist (A.pt i c) (A.pt j c') ≤ dist (A.pt i c) x + dist x (A.pt j c') :=
      dist_triangle _ _ _
    rw [dist_comm] at hd
    linarith

theorem blockL_disjoint_sectorR (hi : i ≤ n) (hj : j < n) (hL : x ∈ S.blockL i)
    (hR : x ∈ S.sectorR j) : False := by
  by_cases hij : i = j
  · rw [hij] at hL
    exact (arcCCW_disjoint' (PolyArc.det_rays_ne_zero hj)).ne_of_mem
      hR.1 (S.blockL_sub_mem_arcL_finish hj hL) rfl
  by_cases hij2 : i = j + 1
  · rw [hij2] at hL
    exact (arcCCW_disjoint' (PolyArc.det_rays_ne_zero hj)).ne_of_mem
      hR.1 (S.blockL_sub_mem_arcL_start hj hL) rfl
  · exact S.tube_notMem_ball_vertex hi (by omega) (fun h => hij2 h.symm)
      (fun h => hij (by omega)) (S.blockL_subset_tube hL) hR.2

theorem sectorL_disjoint_blockR (hi : i < n) (hj : j ≤ n) (hL : x ∈ S.sectorL i)
    (hR : x ∈ S.blockR j) : False := by
  by_cases hij : j = i
  · rw [hij] at hR
    exact (arcCCW_disjoint' (PolyArc.det_rays_ne_zero hi)).ne_of_mem
      (S.blockR_sub_mem_arcR_finish hi hR) hL.1 rfl
  by_cases hij2 : j = i + 1
  · rw [hij2] at hR
    exact (arcCCW_disjoint' (PolyArc.det_rays_ne_zero hi)).ne_of_mem
      (S.blockR_sub_mem_arcR_start hi hR) hL.1 rfl
  · exact S.tube_notMem_ball_vertex hj (by omega) (fun h => hij2 h.symm)
      (fun h => hij (by omega)) (S.blockR_subset_tube hR) hL.2

theorem sectorL_disjoint_sectorR (hi : i < n) (hj : j < n) (hL : x ∈ S.sectorL i)
    (hR : x ∈ S.sectorR j) : False := by
  by_cases hij : i = j
  · rw [hij] at hL
    exact (arcCCW_disjoint' (PolyArc.det_rays_ne_zero hj)).ne_of_mem hR.1 hL.1 rfl
  · have hsep := S.sep_vertex (i + 1) (by omega) (j + 1) (by omega) (by omega)
    have hdL : dist x (A.vertex (i + 1)) < S.R := hL.2
    have hdR : dist x (A.vertex (j + 1)) < S.R := hR.2
    have h1 : dist (A.vertex (i + 1)) (A.vertex (j + 1)) ≤
        dist (A.vertex (i + 1)) x + dist x (A.vertex (j + 1)) := dist_triangle _ _ _
    rw [dist_comm (A.vertex (i + 1)) x] at h1
    linarith

/-- **The two tracks of the collar are disjoint.** -/
theorem sideL_disjoint_sideR : Disjoint S.sideL S.sideR := by
  rw [Set.disjoint_left]
  intro y hy hz
  rcases S.mem_sideL_iff.1 hy with ⟨i, hi, h⟩ | ⟨i, hi, h⟩ <;>
    rcases S.mem_sideR_iff.1 hz with ⟨j, hj, h'⟩ | ⟨j, hj, h'⟩
  · exact S.blockL_disjoint_blockR hi hj h h'
  · exact S.blockL_disjoint_sectorR hi hj h h'
  · exact S.sectorL_disjoint_blockR hi hj h h'
  · exact S.sectorL_disjoint_sectorR hi hj h h'

/-! ### The compact piece is inside the collar

`sep_ends` is what makes this work: a point of `K` on the first edge is at least `R` from the
first vertex, so it is never in the gap the collar leaves at that end, and symmetrically at the
other end. -/

/-- **`K` is inside the collar.** -/
theorem subset_nbhd : K ⊆ S.nbhd := by
  intro y hy
  obtain ⟨i, hi, hyi⟩ := PolyArc.mem_carrier_iff.1 (S.subset_carrier hy)
  obtain ⟨hend0, hend1⟩ := S.sep_ends y hy
  obtain ⟨c, ⟨hc0, hc1⟩, rfl⟩ := PolyArc.mem_edge_iff.1 hyi
  have hlow : i = 0 → S.R ≤ c := by
    intro h
    have heq : A.vertex 0 = A.vertex i := by rw [h]
    rwa [heq, PolyArc.dist_pt_vertex, abs_of_nonneg hc0] at hend0
  have hhigh : i = n → S.R ≤ A.len i - c := by
    intro h
    have heq : A.vertex (n + 1) = A.vertex (i + 1) := by rw [h]
    rw [heq, PolyArc.dist_pt_vertex_succ, abs_of_nonpos (by linarith)] at hend1
    linarith
  rcases lt_or_ge c S.R with h1 | h1
  · have hi0 : i ≠ 0 := fun h => by have h2 := hlow h; linarith
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    refine Or.inr (mem_iUnion_lt_nat.2 ⟨j, by omega, ?_⟩)
    rw [mem_ball, PolyArc.dist_pt_vertex, abs_of_nonneg hc0]
    exact h1
  rcases lt_or_ge (A.len i - S.R) c with h2 | h2
  · have hin : i ≠ n := fun h => by have h2' := hhigh h; linarith
    refine Or.inr (mem_iUnion_lt_nat.2 ⟨i, by omega, ?_⟩)
    rw [mem_ball, PolyArc.dist_pt_vertex_succ, abs_of_nonpos (by linarith)]
    linarith
  · refine Or.inl (mem_iUnion_le_nat.2 ⟨i, hi, ?_⟩)
    rw [PolyArc.pt]
    exact S.mem_tube_off.2 ⟨by linarith [S.lam_lt_R], by linarith [S.lam_lt_R],
      by linarith [S.rho_pos], S.rho_pos⟩

/-! ### Both tracks approach every point of `K` -/

/-- A sector comes arbitrarily close to its vertex: shrink a point of it towards the vertex,
which stays in the arc because an arc of directions is a cone. -/
theorem exists_near_sectorL (hi : i < n) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ S.sectorL i, dist y (A.vertex (i + 1)) < ε := by
  obtain ⟨z, hz⟩ := (S.isConnected_sectorL hi).nonempty
  have harc : z - A.vertex (i + 1) ∈ arcCCW (A.tang (i + 1)) (A.back i) := hz.1
  have hwne : z - A.vertex (i + 1) ≠ 0 := fun h => zero_notMem_arcCCW _ _ (h ▸ harc)
  have hwpos : 0 < ‖z - A.vertex (i + 1)‖ := norm_pos_iff.2 hwne
  have hzR : ‖z - A.vertex (i + 1)‖ < S.R := by rw [← dist_eq_norm]; exact hz.2
  refine ⟨A.vertex (i + 1) + (min 1 (ε / (2 * ‖z - A.vertex (i + 1)‖))) • (z - A.vertex (i + 1)),
    ⟨?_, ?_⟩, ?_⟩ <;>
    (have hδpos : 0 < min 1 (ε / (2 * ‖z - A.vertex (i + 1)‖)) := lt_min one_pos (by positivity)
     have hsub : A.vertex (i + 1) +
         (min 1 (ε / (2 * ‖z - A.vertex (i + 1)‖))) • (z - A.vertex (i + 1)) -
         A.vertex (i + 1) =
         (min 1 (ε / (2 * ‖z - A.vertex (i + 1)‖))) • (z - A.vertex (i + 1)) := by module)
  · rw [Set.mem_setOf_eq, hsub]
    exact (smul_mem_arcCCW hδpos).2 harc
  · rw [mem_ball, dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hδpos]
    have h1 : min 1 (ε / (2 * ‖z - A.vertex (i + 1)‖)) ≤ 1 := min_le_left _ _
    nlinarith
  · rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hδpos]
    have h2 : min 1 (ε / (2 * ‖z - A.vertex (i + 1)‖)) ≤ ε / (2 * ‖z - A.vertex (i + 1)‖) :=
      min_le_right _ _
    have hkey : ε / (2 * ‖z - A.vertex (i + 1)‖) * ‖z - A.vertex (i + 1)‖ = ε / 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right h2 hwpos.le]

theorem exists_near_sectorR (hi : i < n) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ S.sectorR i, dist y (A.vertex (i + 1)) < ε := by
  obtain ⟨z, hz⟩ := (S.isConnected_sectorR hi).nonempty
  have harc : z - A.vertex (i + 1) ∈ arcCCW (A.back i) (A.tang (i + 1)) := hz.1
  have hwne : z - A.vertex (i + 1) ≠ 0 := fun h => zero_notMem_arcCCW _ _ (h ▸ harc)
  have hwpos : 0 < ‖z - A.vertex (i + 1)‖ := norm_pos_iff.2 hwne
  have hzR : ‖z - A.vertex (i + 1)‖ < S.R := by rw [← dist_eq_norm]; exact hz.2
  refine ⟨A.vertex (i + 1) + (min 1 (ε / (2 * ‖z - A.vertex (i + 1)‖))) • (z - A.vertex (i + 1)),
    ⟨?_, ?_⟩, ?_⟩ <;>
    (have hδpos : 0 < min 1 (ε / (2 * ‖z - A.vertex (i + 1)‖)) := lt_min one_pos (by positivity)
     have hsub : A.vertex (i + 1) +
         (min 1 (ε / (2 * ‖z - A.vertex (i + 1)‖))) • (z - A.vertex (i + 1)) -
         A.vertex (i + 1) =
         (min 1 (ε / (2 * ‖z - A.vertex (i + 1)‖))) • (z - A.vertex (i + 1)) := by module)
  · rw [Set.mem_setOf_eq, hsub]
    exact (smul_mem_arcCCW hδpos).2 harc
  · rw [mem_ball, dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hδpos]
    have h1 : min 1 (ε / (2 * ‖z - A.vertex (i + 1)‖)) ≤ 1 := min_le_left _ _
    nlinarith
  · rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hδpos]
    have h2 : min 1 (ε / (2 * ‖z - A.vertex (i + 1)‖)) ≤ ε / (2 * ‖z - A.vertex (i + 1)‖) :=
      min_le_right _ _
    have hkey : ε / (2 * ‖z - A.vertex (i + 1)‖) * ‖z - A.vertex (i + 1)‖ = ε / 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right h2 hwpos.le]

/-- **Both tracks come arbitrarily close to every point of `K`.** In the middle of an edge this
is the block; at an interior vertex it is `exists_near_sectorL`; in between it is the germ with
the progress held fixed and the offset shrunk below the corner's threshold. The two cases the
cyclic argument does not have — a point near an *extreme* vertex, where there is no sector —
are excluded by `sep_ends`. -/
theorem exists_near_sides (hx : x ∈ K) {ε : ℝ} (hε : 0 < ε) :
    (∃ y ∈ S.sideL, dist x y < ε) ∧ (∃ y ∈ S.sideR, dist x y < ε) := by
  obtain ⟨i, hi, hxi⟩ := PolyArc.mem_carrier_iff.1 (S.subset_carrier hx)
  obtain ⟨hend0, hend1⟩ := S.sep_ends x hx
  obtain ⟨c, ⟨hc0, hc1⟩, rfl⟩ := PolyArc.mem_edge_iff.1 hxi
  have hlow : i = 0 → S.R ≤ c := by
    intro h
    have heq : A.vertex 0 = A.vertex i := by rw [h]
    rwa [heq, PolyArc.dist_pt_vertex, abs_of_nonneg hc0] at hend0
  have hhigh : i = n → S.R ≤ A.len i - c := by
    intro h
    have heq : A.vertex (n + 1) = A.vertex (i + 1) := by rw [h]
    rw [heq, PolyArc.dist_pt_vertex_succ, abs_of_nonpos (by linarith)] at hend1
    linarith
  rcases eq_or_lt_of_le hc0 with hc0' | hc0'
  · -- the initial vertex of the edge, which `sep_ends` forces to be an interior vertex
    have hi0 : i ≠ 0 := fun h => by
      have h2 := hlow h; rw [← hc0'] at h2; linarith [S.R_pos]
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hj : j < n := by omega
    rw [← hc0', PolyArc.pt_zero]
    obtain ⟨y, hy, hd⟩ := S.exists_near_sectorL hj hε
    obtain ⟨y', hy', hd'⟩ := S.exists_near_sectorR hj hε
    exact ⟨⟨y, S.sectorL_subset_sideL hj hy, by rw [dist_comm]; exact hd⟩,
      ⟨y', S.sectorR_subset_sideR hj hy', by rw [dist_comm]; exact hd'⟩⟩
  rcases eq_or_lt_of_le hc1 with hc1' | hc1'
  · -- the terminal vertex of the edge
    have hin : i ≠ n := fun h => by
      have h2 := hhigh h; rw [hc1'] at h2; linarith [S.R_pos]
    have hin' : i < n := by omega
    rw [hc1', PolyArc.pt_len]
    obtain ⟨y, hy, hd⟩ := S.exists_near_sectorL hin' hε
    obtain ⟨y', hy', hd'⟩ := S.exists_near_sectorR hin' hε
    exact ⟨⟨y, S.sectorL_subset_sideL hin' hy, by rw [dist_comm]; exact hd⟩,
      ⟨y', S.sectorR_subset_sideR hin' hy', by rw [dist_comm]; exact hd'⟩⟩
  by_cases hmid : S.lam < c ∧ c < A.len i - S.lam
  · -- an interior point of the middle stretch: the block does it
    have hσpos : 0 < min (S.rho / 2) (ε / 2) := lt_min (by linarith [S.rho_pos]) (by linarith)
    have hσrho : min (S.rho / 2) (ε / 2) < S.rho :=
      lt_of_le_of_lt (min_le_left _ _) (by linarith [S.rho_pos])
    have hσε : min (S.rho / 2) (ε / 2) < ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    refine ⟨⟨A.off i c (min (S.rho / 2) (ε / 2)), S.blockL_subset_sideL hi
        (S.mem_blockL_off.2 ⟨hmid.1, hmid.2, hσpos, hσrho⟩), ?_⟩,
      ⟨A.off i c (-min (S.rho / 2) (ε / 2)), S.blockR_subset_sideR hi
        (S.mem_blockR_off.2 ⟨hmid.1, hmid.2, by linarith, by linarith⟩), ?_⟩⟩
    · rw [dist_comm, PolyArc.dist_off_pt, abs_of_pos hσpos]; exact hσε
    · rw [dist_comm, PolyArc.dist_off_pt,
        abs_of_neg (by linarith : -min (S.rho / 2) (ε / 2) < 0)]
      linarith
  push Not at hmid
  by_cases hnear : c ≤ S.lam
  · -- near the initial vertex, which `sep_ends` again forces to be interior
    have hi0 : i ≠ 0 := fun h => by have h2 := hlow h; linarith [S.lam_lt_R]
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hj : j < n := by omega
    have hdet : 0 < |det (A.back j) (A.tang (j + 1))| := abs_pos.2 (PolyArc.det_rays_ne_zero hj)
    have hker : (0 : ℝ) < 1 + |inner ℝ (A.back j) (A.tang (j + 1))| := by positivity
    obtain ⟨σ, hσpos, hσε, hσR, hσm⟩ := exists_offset_bound hε
      (show (0 : ℝ) < S.R - S.lam by linarith [S.lam_lt_R]) (mul_pos hc0' hdet) hker
    have hgerm : σ * |inner ℝ (A.back j) (A.tang (j + 1))| <
        c * |det (A.back j) (A.tang (j + 1))| := by
      have h1 := mul_le_mul_of_nonneg_left
        (show |inner ℝ (A.back j) (A.tang (j + 1))| ≤
          1 + |inner ℝ (A.back j) (A.tang (j + 1))| by linarith) hσpos.le
      linarith
    have hdv : ∀ τ : ℝ, |τ| ≤ σ → dist (A.off (j + 1) c τ) (A.vertex (j + 1)) < S.R := by
      intro τ hτ
      have h := PolyArc.dist_off_vertex_le (A := A) (i := j + 1) (t := c) (s := τ)
      rw [abs_of_pos hc0'] at h
      linarith
    refine ⟨⟨A.off (j + 1) c σ, S.sectorL_subset_sideL hj
        ⟨PolyArc.off_sub_mem_arcL_start hj hσpos hgerm, hdv σ (by rw [abs_of_pos hσpos])⟩, ?_⟩,
      ⟨A.off (j + 1) c (-σ), S.sectorR_subset_sideR hj
        ⟨PolyArc.off_sub_mem_arcR_start hj (by linarith) (by rw [neg_neg]; exact hgerm),
          hdv (-σ) (by rw [abs_of_neg (by linarith : -σ < 0), neg_neg])⟩, ?_⟩⟩
    · rw [dist_comm, PolyArc.dist_off_pt, abs_of_pos hσpos]; exact hσε
    · rw [dist_comm, PolyArc.dist_off_pt, abs_of_neg (by linarith : -σ < 0)]; linarith
  · -- near the terminal vertex
    push Not at hnear
    have hfar : A.len i - c ≤ S.lam := by have h := hmid hnear; linarith
    have hin : i ≠ n := fun h => by have h2 := hhigh h; linarith [S.lam_lt_R]
    have hin' : i < n := by omega
    have hdet : 0 < |det (A.back i) (A.tang (i + 1))| :=
      abs_pos.2 (PolyArc.det_rays_ne_zero hin')
    have hker : (0 : ℝ) < 1 + |inner ℝ (A.back i) (A.tang (i + 1))| := by positivity
    obtain ⟨σ, hσpos, hσε, hσR, hσm⟩ := exists_offset_bound hε
      (show (0 : ℝ) < S.R - S.lam by linarith [S.lam_lt_R])
      (mul_pos (show (0 : ℝ) < A.len i - c by linarith) hdet) hker
    have hgerm : σ * |inner ℝ (A.back i) (A.tang (i + 1))| <
        (A.len i - c) * |det (A.back i) (A.tang (i + 1))| := by
      have h1 := mul_le_mul_of_nonneg_left
        (show |inner ℝ (A.back i) (A.tang (i + 1))| ≤
          1 + |inner ℝ (A.back i) (A.tang (i + 1))| by linarith) hσpos.le
      linarith
    have hdv : ∀ τ : ℝ, |τ| ≤ σ → dist (A.off i c τ) (A.vertex (i + 1)) < S.R := by
      intro τ hτ
      have h := PolyArc.dist_off_vertex_succ_le (A := A) (i := i) (t := c) (s := τ)
      rw [abs_sub_comm, abs_of_pos (show (0 : ℝ) < A.len i - c by linarith)] at h
      linarith
    refine ⟨⟨A.off i c σ, S.sectorL_subset_sideL hin'
        ⟨PolyArc.off_sub_mem_arcL_finish hin' hσpos hgerm, hdv σ (by rw [abs_of_pos hσpos])⟩, ?_⟩,
      ⟨A.off i c (-σ), S.sectorR_subset_sideR hin'
        ⟨PolyArc.off_sub_mem_arcR_finish hin' (by linarith) (by rw [neg_neg]; exact hgerm),
          hdv (-σ) (by rw [abs_of_neg (by linarith : -σ < 0), neg_neg])⟩, ?_⟩⟩
    · rw [dist_comm, PolyArc.dist_off_pt, abs_of_pos hσpos]; exact hσε
    · rw [dist_comm, PolyArc.dist_off_pt, abs_of_neg (by linarith : -σ < 0)]; linarith

/-- Every point of `K` is in the closure of the left track. -/
theorem subset_closure_sideL : K ⊆ closure S.sideL := by
  intro y hy
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨⟨z, hz, hd⟩, -⟩ := S.exists_near_sides hy hε
  exact ⟨z, hz, hd⟩

/-- Every point of `K` is in the closure of the right track. -/
theorem subset_closure_sideR : K ⊆ closure S.sideR := by
  intro y hy
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨-, ⟨z, hz, hd⟩⟩ := S.exists_near_sides hy hε
  exact ⟨z, hz, hd⟩

/-! ### Lemma 1.8 (b) -/

/-- **The two-sided collar of the compact piece `K` along the arc**, as the record
`Schoenflies.ArcCollar` that `Schoenflies/CrosscutAtMostTwo.lean` consumes. The construction is
exported, not existentially packaged: `nbhd`, `sideL` and `sideR` are definitions with an API
of their own, and `Schoenflies.ArcStrip.sideL_disjoint_sideR` and
`Schoenflies.ArcStrip.isOpen_sideL` are two clauses of Lemma 1.8 (b) that the record drops. -/
def collar : ArcCollar D A.carrier K where
  nbhd := S.nbhd
  left := S.sideL
  right := S.sideR
  isOpen_nbhd := S.isOpen_nbhd
  subset_nbhd := S.subset_nbhd
  nbhd_subset := S.nbhd_subset
  nbhd_diff := S.nbhd_diff_carrier
  isConnected_left := S.isConnected_sideL
  isConnected_right := S.isConnected_sideR
  subset_closure_left := S.subset_closure_sideL
  subset_closure_right := S.subset_closure_sideR

@[simp] theorem collar_nbhd : S.collar.nbhd = S.nbhd := rfl
@[simp] theorem collar_left : S.collar.left = S.sideL := rfl
@[simp] theorem collar_right : S.collar.right = S.sideR := rfl

end ArcStrip

/-! ## Choosing the constants

The blueprint's own recipe, in the blueprint's order, with the two clauses about the prescribed
open set folded in at the step where they can be met.

1. `R` from the edge lengths, the pairwise vertex separations, the distance from each vertex to
   each nonincident edge, the openness of `D` at each interior vertex, and the distance from `K`
   to the two endpoints of the arc.
2. `lam := R / 5`, which gives `2 lam < R` and, through `R ≤ len i`, also `4 lam < len i`.
3. `rho` from the distance of each *trimmed* edge to every other edge, from the germ threshold
   at every interior vertex, and from the compact separation of each trimmed edge from the
   complement of `D`. Step 3 is where "the collar is inside `D`" is really paid for: a trimmed
   core is a compact subset of `D`, because the only points of the arc outside `D` are its two
   endpoints and the trim removes them. -/

namespace PolyArc

variable {n : ℕ} {A : PolyArc n} {i : ℕ} {c : ℝ}

/-- A point of a trimmed core is not the first vertex of the arc: on the first edge the trim
keeps it away, and on any other edge simplicity does. -/
theorem pt_ne_vertex_zero {lam : ℝ} (hlam : 0 < lam) (hi : i ≤ n)
    (hc : c ∈ Set.Icc lam (A.len i - lam)) : A.pt i c ≠ A.vertex 0 := by
  have hmem : A.pt i c ∈ A.edge i :=
    pt_mem_edge ⟨le_trans hlam.le hc.1, le_trans hc.2 (by linarith)⟩
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · intro h
    have hd : dist (A.pt 0 c) (A.vertex 0) = |c| := dist_pt_vertex
    rw [h, dist_self, abs_of_nonneg (le_trans hlam.le hc.1)] at hd
    linarith [hc.1]
  · intro h
    exact vertex_notMem_edge (A := A) (i := 0) (j := i) (by omega) hi (by omega) (by omega)
      (h ▸ hmem)

/-- …nor the last vertex of the arc. -/
theorem pt_ne_vertex_last {lam : ℝ} (hlam : 0 < lam) (hi : i ≤ n)
    (hc : c ∈ Set.Icc lam (A.len i - lam)) : A.pt i c ≠ A.vertex (n + 1) := by
  have hmem : A.pt i c ∈ A.edge i :=
    pt_mem_edge ⟨le_trans hlam.le hc.1, le_trans hc.2 (by linarith)⟩
  rcases Nat.lt_or_ge i n with hilt | hige
  · intro h
    exact vertex_notMem_edge (A := A) (i := n + 1) (j := i) (le_refl _) hi (by omega) (by omega)
      (h ▸ hmem)
  · have hin : i = n := by omega
    intro h
    have hd : dist (A.pt i c) (A.vertex (i + 1)) = |c - A.len i| := dist_pt_vertex_succ
    have heq : A.vertex (i + 1) = A.vertex (n + 1) := by rw [hin]
    rw [heq, h, dist_self, abs_of_nonpos (by linarith [hc.2, hlam] : c - A.len i ≤ 0)] at hd
    linarith [hc.2]

/-- **Step 1: the cone radius.** -/
theorem exists_cone_radius (A : PolyArc n) {D K : Set Plane} (hD : IsOpen D)
    (hKcompact : IsCompact K) (hKD : K ⊆ D) (hint : ∀ j, 1 ≤ j → j ≤ n → A.vertex j ∈ D)
    (ha : A.vertex 0 ∉ D) (hb : A.vertex (n + 1) ∉ D) :
    ∃ R > 0, (∀ i ≤ n, R ≤ A.len i) ∧
      (∀ i ≤ n + 1, ∀ j ≤ n + 1, i ≠ j → 2 * R ≤ dist (A.vertex i) (A.vertex j)) ∧
      (∀ i ≤ n + 1, ∀ j ≤ n, i ≠ j → i ≠ j + 1 → ∀ y ∈ A.edge j, 2 * R ≤ dist (A.vertex i) y) ∧
      (∀ i < n, ball (A.vertex (i + 1)) R ⊆ D) ∧
      (∀ x ∈ K, R ≤ dist x (A.vertex 0) ∧ R ≤ dist x (A.vertex (n + 1))) := by
  -- (1) below every edge length
  obtain ⟨e₁, he₁, hlen⟩ :=
    exists_pos_le_of_finite (Set.finite_le_nat n) (f := fun i => A.len i) fun _ _ => len_pos
  -- (2) the pairwise vertex separations
  have h₂ : ∃ ε > 0, ∀ p : ℕ × ℕ, p ∈ ({i | i ≤ n + 1} ×ˢ {i | i ≤ n + 1}) →
      (p.1 ≠ p.2 → ε ≤ dist (A.vertex p.1) (A.vertex p.2)) := by
    refine exists_pos_forall_of_finite
      ((Set.finite_le_nat (n + 1)).prod (Set.finite_le_nat (n + 1))) ?_ ?_
    · intro _ δ ε _ hδε h hne
      exact le_trans hδε (h hne)
    · rintro ⟨i, j⟩ -
      by_cases hij : i = j
      · exact ⟨1, one_pos, fun h => absurd hij h⟩
      · exact ⟨dist (A.vertex i) (A.vertex j), dist_pos.2 fun h => hij (A.vertex_inj h),
          fun _ => le_refl _⟩
  -- (3) a vertex against the edges it is not incident to
  have h₃ : ∃ ε > 0, ∀ p : ℕ × ℕ, p ∈ ({i | i ≤ n + 1} ×ˢ {i | i ≤ n}) →
      (p.1 ≠ p.2 → p.1 ≠ p.2 + 1 → ∀ y ∈ A.edge p.2, ε ≤ dist (A.vertex p.1) y) := by
    refine exists_pos_forall_of_finite
      ((Set.finite_le_nat (n + 1)).prod (Set.finite_le_nat n)) ?_ ?_
    · intro _ δ ε _ hδε h h1 h2 y hy
      exact le_trans hδε (h h1 h2 y hy)
    · rintro ⟨i, j⟩ hp
      by_cases h1 : i = j
      · exact ⟨1, one_pos, fun h => absurd h1 h⟩
      by_cases h2 : i = j + 1
      · exact ⟨1, one_pos, fun _ h => absurd h2 h⟩
      · obtain ⟨ρ, hρ, hsep⟩ := Plane.exists_dist_pos isCompact_singleton isCompact_edge
          (Set.disjoint_singleton_left.2 (vertex_notMem_edge hp.1 hp.2 h1 h2))
        exact ⟨ρ, hρ, fun _ _ y hy => hsep _ rfl y hy⟩
  -- (4) the prescribed open set, at the interior vertices
  have h₄ : ∃ ε > 0, ∀ i : ℕ, i ∈ {i | i < n} → ball (A.vertex (i + 1)) ε ⊆ D := by
    refine exists_pos_forall_of_finite (Set.finite_lt_nat n) ?_ ?_
    · intro _ δ ε _ hδε h
      exact subset_trans (ball_subset_ball hδε) h
    · intro i hi
      have hi' : i < n := hi
      exact Metric.isOpen_iff.1 hD _ (hint (i + 1) (by omega) (by omega))
  -- (5) the two endpoints of the arc, which are off `K`
  obtain ⟨e₅, he₅, hK0⟩ := Plane.exists_dist_pos hKcompact isCompact_singleton
    (Set.disjoint_singleton_right.2 fun h => ha (hKD h))
  obtain ⟨e₆, he₆, hK1⟩ := Plane.exists_dist_pos hKcompact isCompact_singleton
    (Set.disjoint_singleton_right.2 fun h => hb (hKD h))
  obtain ⟨e₂, he₂, hvv⟩ := h₂
  obtain ⟨e₃, he₃, hve⟩ := h₃
  obtain ⟨e₄, he₄, hball⟩ := h₄
  refine ⟨min (min e₁ (e₂ / 2)) (min (e₃ / 2) (min e₄ (min e₅ e₆))),
    lt_min (lt_min he₁ (by linarith)) (lt_min (by linarith) (lt_min he₄ (lt_min he₅ he₆))),
    fun i hi => ?_, fun i hi j hj hij => ?_, fun i hi j hj h1 h2 y hy => ?_,
    fun i hi => ?_, fun x hx => ⟨?_, ?_⟩⟩
  · exact le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (hlen i hi)
  · have h := hvv (i, j) (Set.mk_mem_prod hi hj) hij
    have hm : min (min e₁ (e₂ / 2)) (min (e₃ / 2) (min e₄ (min e₅ e₆))) ≤ e₂ / 2 :=
      le_trans (min_le_left _ _) (min_le_right _ _)
    linarith
  · have h := hve (i, j) (Set.mk_mem_prod hi hj) h1 h2 y hy
    have hm : min (min e₁ (e₂ / 2)) (min (e₃ / 2) (min e₄ (min e₅ e₆))) ≤ e₃ / 2 :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  · exact subset_trans (ball_subset_ball
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))) (hball i hi)
  · exact le_trans (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
      (hK0 x hx _ rfl)
  · exact le_trans (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
      (hK1 x hx _ rfl)

/-- **Step 3: the half-width.** -/
theorem exists_half_width (A : PolyArc n) {D : Set Plane} {lam : ℝ} (hD : IsOpen D)
    (hlam : 0 < lam) (hcore : ∀ i ≤ n, A.trimmed i lam ⊆ D) :
    ∃ rho > 0, rho < lam ∧
      (∀ i ≤ n, ∀ j ≤ n, j ≠ i → ∀ c ∈ Set.Icc lam (A.len i - lam), ∀ y ∈ A.edge j,
        2 * rho ≤ dist (A.pt i c) y) ∧
      (∀ i < n, rho * (1 + |inner ℝ (A.back i) (A.tang (i + 1))|) ≤
        lam * |det (A.back i) (A.tang (i + 1))|) ∧
      (∀ i ≤ n, ∀ c ∈ Set.Icc lam (A.len i - lam), ball (A.pt i c) rho ⊆ D) := by
  -- (1) each trimmed edge against every other edge
  have h₁ : ∃ ε > 0, ∀ p : ℕ × ℕ, p ∈ ({i | i ≤ n} ×ˢ {i | i ≤ n}) →
      (p.2 ≠ p.1 → ∀ x ∈ A.trimmed p.1 lam, ∀ y ∈ A.edge p.2, ε ≤ dist x y) := by
    refine exists_pos_forall_of_finite ((Set.finite_le_nat n).prod (Set.finite_le_nat n)) ?_ ?_
    · intro _ δ ε _ hδε h hne x hx y hy
      exact le_trans hδε (h hne x hx y hy)
    · rintro ⟨i, j⟩ hp
      by_cases hij : j = i
      · exact ⟨1, one_pos, fun h => absurd hij h⟩
      · obtain ⟨ρ, hρ, hsep⟩ := Plane.exists_dist_pos isCompact_trimmed isCompact_edge
          (trimmed_disjoint_edge hlam hp.1 hp.2 hij)
        exact ⟨ρ, hρ, fun _ => hsep⟩
  -- (2) the germ threshold at every interior vertex
  have h₂ : ∃ ε > 0, ∀ i : ℕ, i ∈ {i | i < n} →
      ε * (1 + |inner ℝ (A.back i) (A.tang (i + 1))|) ≤
        lam * |det (A.back i) (A.tang (i + 1))| := by
    refine exists_pos_forall_of_finite (Set.finite_lt_nat n) ?_ ?_
    · intro i δ ε _ hδε h
      have hnn : (0 : ℝ) ≤ 1 + |inner ℝ (A.back i) (A.tang (i + 1))| := by positivity
      nlinarith
    · intro i hi
      have hi' : i < n := hi
      have hbd : 0 < |det (A.back i) (A.tang (i + 1))| := abs_pos.2 (det_rays_ne_zero hi')
      have hac : (0 : ℝ) < 1 + |inner ℝ (A.back i) (A.tang (i + 1))| := by positivity
      exact ⟨lam * |det (A.back i) (A.tang (i + 1))| /
          (1 + |inner ℝ (A.back i) (A.tang (i + 1))|),
        div_pos (mul_pos hlam hbd) hac, le_of_eq (by field_simp)⟩
  -- (3) the prescribed open set, along every trimmed core
  have h₃ : ∃ ε > 0, ∀ i : ℕ, i ∈ {i | i ≤ n} →
      ∀ c ∈ Set.Icc lam (A.len i - lam), ball (A.pt i c) ε ⊆ D := by
    refine exists_pos_forall_of_finite (Set.finite_le_nat n) ?_ ?_
    · intro _ δ ε _ hδε h c hc
      exact subset_trans (ball_subset_ball hδε) (h c hc)
    · intro i hi
      have hi' : i ≤ n := hi
      obtain ⟨ρ, hρ, hsub⟩ :=
        Plane.exists_thickening_subset isCompact_trimmed hD (hcore i hi')
      exact ⟨ρ, hρ, fun c hc y hy => hsub (mem_thickening_iff.2 ⟨A.pt i c, pt_mem_trimmed hc, hy⟩)⟩
  obtain ⟨ε₁, hε₁, htrim⟩ := h₁
  obtain ⟨ε₂, hε₂, hgerm⟩ := h₂
  obtain ⟨ε₃, hε₃, hballs⟩ := h₃
  refine ⟨min (min (ε₁ / 2) ε₂) (min ε₃ (lam / 2)),
    lt_min (lt_min (by linarith) hε₂) (lt_min hε₃ (by linarith)), ?_, ?_, ?_, ?_⟩
  · exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (by linarith)
  · intro i hi j hj hij c hc y hy
    have h := htrim (i, j) (Set.mk_mem_prod hi hj) hij _ (pt_mem_trimmed hc) y hy
    have hm : min (min (ε₁ / 2) ε₂) (min ε₃ (lam / 2)) ≤ ε₁ / 2 :=
      le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  · intro i hi
    have h := hgerm i hi
    have hnn : (0 : ℝ) ≤ 1 + |inner ℝ (A.back i) (A.tang (i + 1))| := by positivity
    have hm : min (min (ε₁ / 2) ε₂) (min ε₃ (lam / 2)) ≤ ε₂ :=
      le_trans (min_le_left _ _) (min_le_right _ _)
    nlinarith
  · intro i hi c hc
    exact subset_trans (ball_subset_ball
      (le_trans (min_le_right _ _) (min_le_left _ _))) (hballs i hi c hc)

end PolyArc

/-- **Lemma 1.8 (b), the constants.** A simple polygonal arc whose two endpoints lie outside the
region `D` and whose remaining points lie inside it carries an `ArcStrip` for every compact
piece `K` of `D ∩ P`. -/
theorem exists_arcStrip {n : ℕ} (A : PolyArc n) {D K : Set Plane} (hD : IsOpen D)
    (ha : A.vertex 0 ∉ D) (hb : A.vertex (n + 1) ∉ D)
    (hPD : A.carrier \ {A.vertex 0, A.vertex (n + 1)} ⊆ D)
    (hKcompact : IsCompact K) (hKsub : K ⊆ D ∩ A.carrier) :
    Nonempty (ArcStrip A D K) := by
  -- Every interior vertex is inside the region, being on the arc and distinct from its ends.
  have hint : ∀ j, 1 ≤ j → j ≤ n → A.vertex j ∈ D := by
    intro j h1 h2
    refine hPD ⟨PolyArc.vertex_mem_carrier h2, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h)
    · exact absurd (A.vertex_inj h) (by omega)
    · exact absurd (A.vertex_inj h) (by omega)
  obtain ⟨R, hR, hRlen, hRvv, hRve, hRball, hRends⟩ :=
    A.exists_cone_radius hD hKcompact (fun _ hz => (hKsub hz).1) hint ha hb
  have hlam : (0 : ℝ) < R / 5 := by linarith
  -- Every trimmed core is a compact subset of the region: the trim removes the two endpoints.
  have hcore : ∀ i ≤ n, A.trimmed i (R / 5) ⊆ D := by
    rintro i hi _ ⟨c, hc, rfl⟩
    refine hPD ⟨PolyArc.edge_subset_carrier hi (PolyArc.pt_mem_edge
      ⟨le_trans hlam.le hc.1, le_trans hc.2 (by linarith)⟩), ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h)
    · exact PolyArc.pt_ne_vertex_zero hlam hi hc h
    · exact PolyArc.pt_ne_vertex_last hlam hi hc h
  obtain ⟨rho, hrho, hrl, htrim, hgerm, hballs⟩ := A.exists_half_width hD hlam hcore
  exact ⟨⟨R, R / 5, rho, hrho, hrl, by linarith, fun i hi => by have := hRlen i hi; linarith,
    hRlen, hRvv, hRve, htrim, hgerm, hRball, hballs, fun _ hz => (hKsub hz).2, hRends⟩⟩

/-! ## Lemma 1.8 (b), and `HasArcCollars` -/

namespace PolyArc

/-- **Two-sided polygonal strips, the arc case.** Every compact piece of the arc lying inside
the region has a two-sided collar there. The collar is `ArcStrip.collar`, a construction, not an
existential: `Schoenflies.exists_arcStrip` produces the constants and every part of the collar is
a definition with an API. -/
theorem exists_arcCollar {n : ℕ} (A : PolyArc n) {D K : Set Plane} (hD : IsOpen D)
    (ha : A.vertex 0 ∉ D) (hb : A.vertex (n + 1) ∉ D)
    (hPD : A.carrier \ {A.vertex 0, A.vertex (n + 1)} ⊆ D)
    (hKcompact : IsCompact K) (hKsub : K ⊆ D ∩ A.carrier) :
    Nonempty (ArcCollar D A.carrier K) := by
  obtain ⟨S⟩ := exists_arcStrip A hD ha hb hPD hKcompact hKsub
  exact ⟨S.collar⟩

/-- **`HasArcCollars` for a polygonal arc.** This is the hypothesis of
`Schoenflies.crosscut_at_most_two`, discharged.

Note that neither connectedness nor nontriviality of `K` is used: the collar exists for *every*
compact subset of `D ∩ P`. -/
theorem hasArcCollars {n : ℕ} (A : PolyArc n) {D : Set Plane} (hD : IsOpen D)
    (ha : A.vertex 0 ∉ D) (hb : A.vertex (n + 1) ∉ D)
    (hPD : A.carrier \ {A.vertex 0, A.vertex (n + 1)} ⊆ D) :
    HasArcCollars D A.carrier :=
  fun _ hKsub hKcompact _ _ => A.exists_arcCollar hD ha hb hPD hKcompact hKsub

end PolyArc

/-- **`P` is a simple polygonal arc from `a` to `b`, presented by a vertex list.** This is the
arc analogue of what `Schoenflies.exists_closedPolygon` proves for a Jordan curve, and it is the
one thing this module does not prove; see the note at the end of the file. -/
def IsPolyArcCarrier (P : Set Plane) (a b : Plane) : Prop :=
  ∃ (n : ℕ) (A : PolyArc n), A.carrier = P ∧ A.vertex 0 = a ∧ A.vertex (n + 1) = b

/-- **`HasArcCollars` for a set presented as the carrier of a `PolyArc`.** The conclusion is
literally the `Schoenflies.HasArcCollars` that `Schoenflies/CrosscutAtMostTwo.lean` carries as a
hypothesis, and the hypotheses are those of `Schoenflies.crosscut_at_most_two` together with the
presentation of `P` by a vertex list. -/
theorem hasArcCollars {D P : Set Plane} {a b : Plane} (hD : IsOpen D)
    (ha : a ∉ D) (hb : b ∉ D) (hPD : P \ {a, b} ⊆ D) (hchain : IsPolyArcCarrier P a b) :
    HasArcCollars D P := by
  obtain ⟨n, A, rfl, rfl, rfl⟩ := hchain
  exact A.hasArcCollars hD ha hb hPD

/-- **Lemma "At most two sides" for a polygonal arc presented by a vertex list.** -/
theorem crosscut_at_most_two_of_polyArc {D P : Set Plane} {a b : Plane}
    (hDopen : IsOpen D) (hDconn : IsPreconnected D)
    (hP : IsArcBetween P a b) (hPpoly : IsPolygonal P)
    (ha : a ∉ D) (hb : b ∉ D) (hPD : P \ {a, b} ⊆ D) (hchain : IsPolyArcCarrier P a b) :
    ∃ zL ∈ D \ P, ∃ zR ∈ D \ P, ∀ x ∈ D \ P,
      x ∈ connectedComponentIn (D \ P) zL ∨ x ∈ connectedComponentIn (D \ P) zR :=
  crosscut_at_most_two hDopen hDconn hP hPpoly ha hb hPD
    (hasArcCollars hDopen ha hb hPD hchain)

/-- **Lemma "At most two sides", in the form the crosscut theorem consumes**, for a polygonal
arc presented by a vertex list. -/
theorem crosscut_components_exhaust_of_polyArc {D P : Set Plane} {a b v₁ v₂ : Plane}
    (hDopen : IsOpen D) (hDconn : IsPreconnected D)
    (hP : IsArcBetween P a b) (hPpoly : IsPolygonal P)
    (ha : a ∉ D) (hb : b ∉ D) (hPD : P \ {a, b} ⊆ D) (hchain : IsPolyArcCarrier P a b)
    (h₁ : v₁ ∈ D \ P) (h₂ : v₂ ∈ D \ P)
    (hne : connectedComponentIn (D \ P) v₁ ≠ connectedComponentIn (D \ P) v₂) :
    ∀ x ∈ D \ P, x ∈ connectedComponentIn (D \ P) v₁ ∨ x ∈ connectedComponentIn (D \ P) v₂ :=
  crosscut_components_exhaust hDopen hDconn hP hPpoly ha hb hPD
    (hasArcCollars hDopen ha hb hPD hchain) h₁ h₂ hne

/-! ## The presentation is faithful: the carrier is a simple polygonal arc

`PolyArc` is a *presentation*, so the interface owes a check in the other direction: that the
carrier of a `PolyArc` really is a simple polygonal arc between its two extreme vertices. Both
halves are an induction along the chain of edges, and the only input is simplicity: consecutive
edges meet exactly at the vertex they share, and nonconsecutive ones not at all.

With them, Lemma "At most two sides" for an arc presented by a vertex list has **no hypothesis
left standing** — `Schoenflies.polyArc_crosscut_at_most_two`. -/

namespace PolyArc

variable {n k : ℕ} {A : PolyArc n}

/-- The union of the first `k + 1` edges. -/
def prefixCarrier (A : PolyArc n) (k : ℕ) : Set Plane := ⋃ i, ⋃ (_ : i ≤ k), A.edge i

theorem mem_prefixCarrier_iff {x : Plane} :
    x ∈ A.prefixCarrier k ↔ ∃ i ≤ k, x ∈ A.edge i := mem_iUnion_le_nat

theorem prefixCarrier_zero : A.prefixCarrier 0 = A.edge 0 := by
  ext y
  rw [mem_prefixCarrier_iff]
  exact ⟨fun ⟨i, hi, hy⟩ => by rwa [Nat.le_zero.1 hi] at hy, fun hy => ⟨0, le_refl 0, hy⟩⟩

theorem prefixCarrier_succ :
    A.prefixCarrier (k + 1) = A.prefixCarrier k ∪ A.edge (k + 1) := by
  ext y
  simp only [mem_prefixCarrier_iff, Set.mem_union]
  constructor
  · rintro ⟨i, hi, hy⟩
    rcases Nat.lt_or_ge i (k + 1) with hlt | hge
    · exact Or.inl ⟨i, by omega, hy⟩
    · exact Or.inr (by rwa [show i = k + 1 by omega] at hy)
  · rintro (⟨i, hi, hy⟩ | hy)
    · exact ⟨i, by omega, hy⟩
    · exact ⟨k + 1, le_refl _, hy⟩

theorem prefixCarrier_last (A : PolyArc n) : A.prefixCarrier n = A.carrier := rfl

/-- **Consecutive edges meet exactly at the vertex they share**, and nonconsecutive ones not at
all: the union of the first `k + 1` edges meets edge `k + 1` only at `vertex (k + 1)`. -/
theorem prefixCarrier_meet (hk : k + 1 ≤ n) :
    ∀ z ∈ A.prefixCarrier k, z ∈ A.edge (k + 1) → z = A.vertex (k + 1) := by
  intro z hz hz'
  obtain ⟨i, hi, hzi⟩ := mem_prefixCarrier_iff.1 hz
  have h1 := A.edges_meet i (by omega) (k + 1) hk (by omega) ⟨hzi, hz'⟩
  have h2 := A.edges_meet (k + 1) hk i (by omega) (by omega) ⟨hz', hzi⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact absurd (A.vertex_inj (h1.symm.trans h2)) (by omega)
  · exact absurd (A.vertex_inj (h1.symm.trans h2)) (by omega)
  · exact h2
  · exact absurd (A.vertex_inj (h1.symm.trans h2)) (by omega)

/-- **The union of the first `k + 1` edges is an arc from the first vertex to `vertex (k + 1)`.**
-/
theorem isArcBetween_prefixCarrier (A : PolyArc n) :
    ∀ k ≤ n, IsArcBetween (A.prefixCarrier k) (A.vertex 0) (A.vertex (k + 1)) := by
  intro k
  induction k with
  | zero =>
      intro _
      rw [prefixCarrier_zero]
      exact isArcBetween_segment (vertex_ne (A := A) (i := 0))
  | succ k ih =>
      intro hk
      rw [prefixCarrier_succ]
      exact IsArcBetween.concatenate (ih (by omega))
        (isArcBetween_segment (vertex_ne (A := A) (i := k + 1))) (prefixCarrier_meet hk)

/-- **The carrier of a `PolyArc` is an arc between its two extreme vertices.** -/
theorem isArcBetween_carrier (A : PolyArc n) :
    IsArcBetween A.carrier (A.vertex 0) (A.vertex (n + 1)) :=
  A.isArcBetween_prefixCarrier n (le_refl n)

theorem isPolygonal_prefixCarrier (A : PolyArc n) : ∀ k, IsPolygonal (A.prefixCarrier k) := by
  intro k
  induction k with
  | zero => rw [prefixCarrier_zero]; exact isPolygonal_segment _ _
  | succ k ih =>
      rw [prefixCarrier_succ]
      exact ih.union (isPolygonal_segment _ _)
        ⟨A.vertex (k + 1), mem_prefixCarrier_iff.2 ⟨k, le_refl k, vertex_succ_mem_edge⟩,
          vertex_mem_edge⟩

/-- **The carrier of a `PolyArc` is polygonal.** -/
theorem isPolygonal_carrier (A : PolyArc n) : IsPolygonal A.carrier :=
  A.isPolygonal_prefixCarrier n

end PolyArc

/-- **Lemma "At most two sides" for a polygonal arc presented by a vertex list, with nothing
left standing.** The arc hypothesis and the polygonality hypothesis of
`Schoenflies.crosscut_at_most_two` are supplied by the presentation itself, and the collar
hypothesis by `Schoenflies.PolyArc.hasArcCollars`. -/
theorem polyArc_crosscut_at_most_two {n : ℕ} (A : PolyArc n) {D : Set Plane} (hDopen : IsOpen D)
    (hDconn : IsPreconnected D) (ha : A.vertex 0 ∉ D) (hb : A.vertex (n + 1) ∉ D)
    (hPD : A.carrier \ {A.vertex 0, A.vertex (n + 1)} ⊆ D) :
    ∃ zL ∈ D \ A.carrier, ∃ zR ∈ D \ A.carrier, ∀ x ∈ D \ A.carrier,
      x ∈ connectedComponentIn (D \ A.carrier) zL ∨
        x ∈ connectedComponentIn (D \ A.carrier) zR :=
  crosscut_at_most_two hDopen hDconn A.isArcBetween_carrier A.isPolygonal_carrier ha hb hPD
    (A.hasArcCollars hDopen ha hb hPD)

/-- **Lemma "At most two sides", in the form the crosscut theorem consumes**, for a polygonal
arc presented by a vertex list, with nothing left standing. -/
theorem polyArc_crosscut_components_exhaust {n : ℕ} (A : PolyArc n) {D : Set Plane}
    {v₁ v₂ : Plane} (hDopen : IsOpen D) (hDconn : IsPreconnected D) (ha : A.vertex 0 ∉ D)
    (hb : A.vertex (n + 1) ∉ D) (hPD : A.carrier \ {A.vertex 0, A.vertex (n + 1)} ⊆ D)
    (h₁ : v₁ ∈ D \ A.carrier) (h₂ : v₂ ∈ D \ A.carrier)
    (hne : connectedComponentIn (D \ A.carrier) v₁ ≠ connectedComponentIn (D \ A.carrier) v₂) :
    ∀ x ∈ D \ A.carrier, x ∈ connectedComponentIn (D \ A.carrier) v₁ ∨
      x ∈ connectedComponentIn (D \ A.carrier) v₂ :=
  crosscut_components_exhaust hDopen hDconn A.isArcBetween_carrier A.isPolygonal_carrier ha hb
    hPD (A.hasArcCollars hDopen ha hb hPD) h₁ h₂ hne

/-! ## The presentation is not vacuous: a straight crosscut

A nondegenerate segment is a `PolyArc 0`: one edge, no interior vertex, so both `edges_meet` and
`corner` are vacuous. The vertex function is padded past the segment by walking on in the same
direction, which keeps it injective — this is the padding convention the structure's docstring
describes, in its simplest instance. With it, `Schoenflies.hasArcCollars_segment` of
`Schoenflies/CrosscutAtMostTwo.lean` is a special case of `Schoenflies.hasArcCollars`, which
certifies that `Schoenflies.IsPolyArcCarrier` is satisfiable and that the whole apparatus above
is not vacuous. -/

/-- The one-edge arc from `a` to `b`, with its vertex list padded injectively past `b`. -/
noncomputable def segmentPolyArc {a b : Plane} (hab : a ≠ b) : PolyArc 0 where
  vertex := fun k => a + (k : ℝ) • (b - a)
  vertex_inj := by
    intro k l h
    have hba : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
    have key : ((k : ℝ) - (l : ℝ)) • (b - a) = 0 := by
      linear_combination (norm := module) h
    rcases smul_eq_zero.1 key with hk | hk
    · have hkl : (k : ℝ) = (l : ℝ) := by linarith
      exact_mod_cast hkl
    · exact absurd hk hba
  edges_meet := by
    intro i hi j hj hij
    exact absurd (show i = j by omega) hij
  corner := by
    intro i hi
    exact absurd hi (Nat.not_lt_zero i)

@[simp] theorem segmentPolyArc_vertex_zero {a b : Plane} (hab : a ≠ b) :
    (segmentPolyArc hab).vertex 0 = a := by
  change a + ((0 : ℕ) : ℝ) • (b - a) = a
  push_cast
  module

@[simp] theorem segmentPolyArc_vertex_one {a b : Plane} (hab : a ≠ b) :
    (segmentPolyArc hab).vertex 1 = b := by
  change a + ((1 : ℕ) : ℝ) • (b - a) = b
  push_cast
  module

theorem segmentPolyArc_carrier {a b : Plane} (hab : a ≠ b) :
    (segmentPolyArc hab).carrier = segment ℝ a b := by
  ext y
  rw [PolyArc.mem_carrier_iff]
  constructor
  · rintro ⟨i, hi, hy⟩
    have hi0 : i = 0 := by omega
    rw [hi0] at hy
    simpa only [PolyArc.edge, Nat.zero_add, segmentPolyArc_vertex_zero,
      segmentPolyArc_vertex_one] using hy
  · intro hy
    exact ⟨0, le_refl 0, by
      simpa only [PolyArc.edge, Nat.zero_add, segmentPolyArc_vertex_zero,
      segmentPolyArc_vertex_one] using hy⟩

/-- A nondegenerate segment is presented by a vertex list. -/
theorem isPolyArcCarrier_segment {a b : Plane} (hab : a ≠ b) :
    IsPolyArcCarrier (segment ℝ a b) a b :=
  ⟨0, segmentPolyArc hab, segmentPolyArc_carrier hab, segmentPolyArc_vertex_zero hab,
    segmentPolyArc_vertex_one hab⟩

/-!
## What is still missing

Exactly one thing: `Schoenflies.IsPolyArcCarrier`. Everything above is proved for an arc
*presented by its vertex list*, and `Schoenflies.hasArcCollars` therefore carries that
presentation as a hypothesis in place of the blueprint's set-level "`P` is a simple polygonal
arc" (`IsArcBetween P a b` together with `IsPolygonal P`).

The missing theorem is

```
theorem isPolyArcCarrier_of_isPolygonal {P : Set Plane} {a b : Plane}
    (hP : IsArcBetween P a b) (hpoly : IsPolygonal P) (hab : a ≠ b) : IsPolyArcCarrier P a b
```

the arc analogue of `Schoenflies.exists_closedPolygon`, which `Schoenflies/Realization.lean`
proves for a Jordan curve. It is a *normalisation* statement, not geometry: it says a set that
happens to be both an arc and a finite union of segments can be cut into a chain. The route is
the one `Schoenflies/Realization.lean` takes in the closed case, and its three steps are:

1. `Schoenflies.IsArcBetween.exists_poly_eq` already gives a vertex list `vs` with
   `poly vs = P`, `vs.head = a`, `vs.getLast = b`. That list may backtrack: nothing yet says its
   vertices occur in order along `P`.
2. Order them. Each segment `[vs i, vs (i+1)]` is contained in `P` and is an arc between its
   ends, so by `Schoenflies.IsArcBetween.eq_of_subset` it *is* the subarc of `P` between the two
   parameters. The parameters of the `vs i`, sorted and deduplicated, therefore cut `[0, 1]` into
   intervals each of which is covered by one of those segments, and the subarc over each is a
   segment. That is the chain, with `vertex_inj` and `edges_meet` immediate from injectivity of
   the parametrisation.
3. Delete redundant vertices, i.e. merge two consecutive collinear edges into one. This is the
   blueprint's own first sentence ("Delete redundant vertices at which two consecutive edges are
   collinear") and is what `corner` needs; the closed-curve analogue is
   `Schoenflies.PrePolygon.exists_closedPolygon_of_prePolygon`.

None of the three is formalised for an arc. The remaining results require no such interface.
-/

end Schoenflies

end

-- Schoenflies.OverlayGraph
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/


/-!
# The polygonal overlay, assembled into a plane graph

`Schoenflies/Overlay.lean` does the separating half of `lem:polygonal-overlay`: after cutting
at the right points, two pieces of the subdivision whose interiors meet are the **same
segment**, in one order or the other. This module turns that into a plane graph.

The only thing standing between "the same segment" and "the same edge" is that a segment has
two names, `(a, b)` and `(b, a)`. `orientPiece` removes the choice by fixing a total order on
plane points — `Precedes`, lexicographic in the coordinates — and putting the smaller end
first. Two names for one segment then orient to the *same* name, so "represent each duplicated
subsegment once" stops being deduplication up to reversal and becomes deduplication up to
equality, which `List.dedup` does without knowing any geometry. Nothing geometric rests on
which order it is: only `precedes_total` and `eq_of_precedes_of_precedes` are ever used.

The graph is `overlayGraph`, a `Graph Plane Piece`: its edges are the oriented, deduplicated
pieces, and its vertices are their ends. `IsLink P x y` says that `P` is an edge and that `x`
and `y` are its two ends in one order or the other — which is why
`eq_or_eq_of_isLink_of_isLink` is a two-line case split rather than an argument.

The three clauses of `Graph.IsDrawing` come out as follows.

* *Each edge is drawn by an arc between its ends* — `isArcBetween_segment`, given
  nondegeneracy, which `subdivide_ne` preserves and orienting does not disturb.
* *An edge's arc meets the vertex set only at its own ends* — a vertex is an end of some
  edge, hence a cut point, and `subdivide_avoids` says a cut point is interior to nothing.
* *Distinct edges meet only at shared vertices* — a common point that is an end of neither
  would be interior to both, and `subdivide_separated` would make the two pieces the same
  segment, hence (after orienting) the same name. Once it is an end of one it is a cut point,
  so it cannot be interior to the other either, and it is an end of both.

## Blueprint

* `Precedes`, `orientPiece` — the canonical orientation of a segment.
* `overlayPieces`, `overlayGraph`, `segmentDrawing` — the graph of Lemma 3.7.
* `polygonal_overlay` — Lemma 3.7 (polygonal overlay), the whole statement.
-/

open Metric Set
open scoped Graph

namespace Schoenflies

/-! ### A total order on plane points

It exists to pick one of two points canonically. Only two facts about it are used: that it
compares any two points, and that it cannot rank two distinct points both ways round. -/

/-- The lexicographic order on plane points: first coordinate, then second. -/
def Precedes (p q : Plane) : Prop := p 0 < q 0 ∨ (p 0 = q 0 ∧ p 1 ≤ q 1)

theorem precedes_total (p q : Plane) : Precedes p q ∨ Precedes q p := by
  rcases lt_trichotomy (p 0) (q 0) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total (p 1) (q 1) with h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
  · exact Or.inr (Or.inl h)

theorem eq_of_precedes_of_precedes {p q : Plane} (h : Precedes p q) (h' : Precedes q p) :
    p = q := by
  -- Both coordinates are pinned: the first by trichotomy, the second by antisymmetry of `≤`.
  have key : p 0 = q 0 ∧ p 1 = q 1 := by
    rcases h with h | ⟨ha, hb⟩ <;> rcases h' with h' | ⟨ha', hb'⟩
    · exact absurd h (asymm h')
    · exact absurd h (by rw [ha']; exact lt_irrefl _)
    · exact absurd h' (by rw [ha]; exact lt_irrefl _)
    · exact ⟨ha, le_antisymm hb hb'⟩
  ext i
  fin_cases i
  · exact key.1
  · exact key.2

/-! ### The canonical orientation of a piece -/

open scoped Classical in
/-- A piece with its ends in lexicographic order. Two names for one segment orient to the
same name; that is the whole purpose. -/
noncomputable def orientPiece (P : Piece) : Piece :=
  if Precedes P.1 P.2 then P else (P.2, P.1)

theorem orientPiece_of_precedes {P : Piece} (h : Precedes P.1 P.2) : orientPiece P = P := by
  classical
  exact if_pos h

theorem orientPiece_of_not_precedes {P : Piece} (h : ¬ Precedes P.1 P.2) :
    orientPiece P = (P.2, P.1) := by
  classical
  exact if_neg h

/-- Orienting does not move the segment. -/
@[simp] theorem orientPiece_seg (P : Piece) : (orientPiece P).seg = P.seg := by
  by_cases h : Precedes P.1 P.2
  · rw [orientPiece_of_precedes h]
  · rw [orientPiece_of_not_precedes h]; exact segment_symm ℝ _ _

/-- Nor the interior. -/
@[simp] theorem orientPiece_interior (P : Piece) : (orientPiece P).interior = P.interior := by
  by_cases h : Precedes P.1 P.2
  · rw [orientPiece_of_precedes h]
  · rw [orientPiece_of_not_precedes h]; exact openSegment_symm ℝ _ _

/-- Nor which points are its ends. -/
theorem orientPiece_ends (P : Piece) (z : Plane) :
    (z = (orientPiece P).1 ∨ z = (orientPiece P).2) ↔ (z = P.1 ∨ z = P.2) := by
  by_cases h : Precedes P.1 P.2
  · rw [orientPiece_of_precedes h]
  · rw [orientPiece_of_not_precedes h]; exact or_comm

theorem orientPiece_nondeg {P : Piece} (h : P.Nondeg) : (orientPiece P).Nondeg := by
  by_cases hp : Precedes P.1 P.2
  · rw [orientPiece_of_precedes hp]; exact h
  · rw [orientPiece_of_not_precedes hp]; exact fun e => h e.symm

/-- The output is oriented — which is what makes `orientPiece` idempotent. -/
theorem precedes_orientPiece (P : Piece) : Precedes (orientPiece P).1 (orientPiece P).2 := by
  by_cases h : Precedes P.1 P.2
  · rw [orientPiece_of_precedes h]; exact h
  · rw [orientPiece_of_not_precedes h]
    exact (precedes_total P.1 P.2).resolve_left h

@[simp] theorem orientPiece_idem (P : Piece) : orientPiece (orientPiece P) = orientPiece P :=
  orientPiece_of_precedes (precedes_orientPiece P)

/-- **Orienting forgets the name it was given.** This is the fact that makes deduplication
carry no geometry. -/
@[simp] theorem orientPiece_swap (P : Piece) : orientPiece (P.2, P.1) = orientPiece P := by
  by_cases h : Precedes P.1 P.2
  · rw [orientPiece_of_precedes h]
    by_cases h' : Precedes P.2 P.1
    · -- Each end precedes the other, so they are the same point and the pair is its own
      -- reversal.
      have he : P.1 = P.2 := eq_of_precedes_of_precedes h h'
      rw [orientPiece_of_precedes (P := (P.2, P.1)) h']
      exact Prod.ext he.symm he
    · rw [orientPiece_of_not_precedes (P := (P.2, P.1)) h']
  · rw [orientPiece_of_not_precedes h,
      orientPiece_of_precedes (P := (P.2, P.1)) ((precedes_total P.1 P.2).resolve_left h)]

/-! ### Deduplication

`cover` only sees which pieces are in the list, so both steps of the assembly — orienting and
deduplicating — leave it alone. -/

theorem cover_eq_of_mem_iff {l₁ l₂ : List Piece} (h : ∀ P, P ∈ l₁ ↔ P ∈ l₂) :
    cover l₁ = cover l₂ := by
  ext x
  simp only [cover, mem_iUnion, exists_prop]
  exact ⟨fun ⟨P, hP, hx⟩ => ⟨P, (h P).1 hP, hx⟩, fun ⟨P, hP, hx⟩ => ⟨P, (h P).2 hP, hx⟩⟩

theorem cover_map_orientPiece (l : List Piece) : cover (l.map orientPiece) = cover l := by
  ext x
  simp only [cover, mem_iUnion, exists_prop, List.mem_map]
  constructor
  · rintro ⟨P, ⟨Q, hQ, rfl⟩, hx⟩
    exact ⟨Q, hQ, by rwa [orientPiece_seg] at hx⟩
  · rintro ⟨Q, hQ, hx⟩
    exact ⟨orientPiece Q, ⟨Q, hQ, rfl⟩, by rwa [orientPiece_seg]⟩

open scoped Classical in
/-- The edges of the overlay: the pieces of the subdivision, oriented and then deduplicated.
Orienting is what makes the deduplication a plain list operation. -/
noncomputable def overlayPieces (pieces : List Piece) (points : List Plane) : List Piece :=
  ((subdivide pieces points).map orientPiece).dedup

theorem mem_overlayPieces {pieces : List Piece} {points : List Plane} {P : Piece} :
    P ∈ overlayPieces pieces points ↔ ∃ Q ∈ subdivide pieces points, orientPiece Q = P := by
  rw [overlayPieces, List.mem_dedup, List.mem_map]

/-- The list of edges has no duplicates. -/
theorem overlayPieces_nodup (pieces : List Piece) (points : List Plane) :
    (overlayPieces pieces points).Nodup :=
  List.nodup_dedup _

/-- Neither orienting nor deduplicating changes what the pieces occupy. -/
theorem overlayPieces_cover (pieces : List Piece) (points : List Plane) :
    cover (overlayPieces pieces points) = cover pieces := by
  rw [overlayPieces,
    cover_eq_of_mem_iff (l₂ := (subdivide pieces points).map orientPiece) fun _ => List.mem_dedup,
    cover_map_orientPiece, subdivide_cover]

theorem overlayPieces_nondeg {pieces : List Piece} (points : List Plane)
    (hnd : ∀ P ∈ pieces, P.Nondeg) : ∀ P ∈ overlayPieces pieces points, P.Nondeg := by
  intro P hP
  obtain ⟨Q, hQ, rfl⟩ := mem_overlayPieces.1 hP
  exact orientPiece_nondeg (subdivide_ne points hnd Q hQ)

/-- Every end of every edge is a cut point: orienting does not change which points are ends,
and `subdivide_ends_are_cuts` covers the subdivision. -/
theorem overlayPieces_ends_cut {pieces : List Piece} {points : List Plane}
    (hEnds : EndsAreCut pieces points) :
    ∀ P ∈ overlayPieces pieces points, ∀ z, (z = P.1 ∨ z = P.2) → z ∈ points := by
  intro P hP z hz
  obtain ⟨Q, hQ, rfl⟩ := mem_overlayPieces.1 hP
  exact subdivide_ends_are_cuts hEnds Q hQ z ((orientPiece_ends Q z).1 hz)

/-- And a cut point is interior to no edge. -/
theorem overlayPieces_avoids {pieces : List Piece} {points : List Plane}
    (hnd : ∀ P ∈ pieces, P.Nondeg) :
    ∀ p ∈ points, ∀ P ∈ overlayPieces pieces points, p ∉ P.interior := by
  intro p hp P hP
  obtain ⟨Q, hQ, rfl⟩ := mem_overlayPieces.1 hP
  rw [orientPiece_interior]
  exact subdivide_avoids points hnd p hp Q hQ

/-- **Distinct edges have disjoint interiors.** This is where separation is spent: two pieces
sharing an interior point are the same segment, so after orienting they are the same *name*,
and a deduplicated list holds a name once. -/
theorem overlayPieces_disjoint_interiors {pieces : List Piece} {points : List Plane}
    (hnd : ∀ P ∈ pieces, P.Nondeg) (hEnds : EndsAreCut pieces points)
    (hMeets : MeetsAreCut pieces points) {P Q : Piece}
    (hP : P ∈ overlayPieces pieces points) (hQ : Q ∈ overlayPieces pieces points)
    (hPQ : P ≠ Q) {x : Plane} (hxP : x ∈ P.interior) : x ∉ Q.interior := by
  intro hxQ
  obtain ⟨P', hP', rfl⟩ := mem_overlayPieces.1 hP
  obtain ⟨Q', hQ', rfl⟩ := mem_overlayPieces.1 hQ
  rw [orientPiece_interior] at hxP hxQ
  rcases subdivide_separated hnd hEnds hMeets hP' hQ' hxP hxQ with h | h
  · exact hPQ (by rw [h])
  · exact hPQ (by rw [h, orientPiece_swap])

/-! ### The graph -/

/-- The ends of a list of pieces. -/
def endSet (edges : List Piece) : Set Plane := {v | ∃ P ∈ edges, v = P.1 ∨ v = P.2}

/-- The overlay graph: the oriented deduplicated pieces as edges, their ends as vertices.

An edge links `x` and `y` exactly when they are its two ends in one order or the other, which
is what makes `eq_or_eq_of_isLink_of_isLink` a case split with no content. -/
noncomputable def overlayGraph (pieces : List Piece) (points : List Plane) :
    Graph Plane Piece where
  vertexSet := endSet (overlayPieces pieces points)
  IsLink P x y := P ∈ overlayPieces pieces points ∧
    ((x = P.1 ∧ y = P.2) ∨ (x = P.2 ∧ y = P.1))
  edgeSet := {P | P ∈ overlayPieces pieces points}
  isLink_symm := fun _ _ => ⟨fun _ _ h => ⟨h.1, by tauto⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro P x y v w ⟨-, hxy⟩ ⟨-, hvw⟩
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink := by
    intro P
    simp only [mem_setOf_eq]
    exact ⟨fun hP => ⟨P.1, P.2, hP, Or.inl ⟨rfl, rfl⟩⟩, fun ⟨_, _, hP, _⟩ => hP⟩
  left_mem_of_isLink := by
    rintro P x y ⟨hP, h⟩
    exact ⟨P, hP, by tauto⟩

variable {pieces : List Piece} {points : List Plane} {P : Piece} {x y v : Plane}

@[simp] theorem overlayGraph_vertexSet :
    V(overlayGraph pieces points) = endSet (overlayPieces pieces points) := rfl

@[simp] theorem overlayGraph_mem_edgeSet :
    P ∈ E(overlayGraph pieces points) ↔ P ∈ overlayPieces pieces points := Iff.rfl

@[simp] theorem overlayGraph_isLink :
    (overlayGraph pieces points).IsLink P x y ↔
      P ∈ overlayPieces pieces points ∧ ((x = P.1 ∧ y = P.2) ∨ (x = P.2 ∧ y = P.1)) := Iff.rfl

theorem overlayGraph_mem_vertexSet :
    v ∈ V(overlayGraph pieces points) ↔ ∃ P ∈ overlayPieces pieces points, v = P.1 ∨ v = P.2 :=
  Iff.rfl

/-- An end of an edge is a vertex. -/
theorem overlayGraph_inc (hP : P ∈ overlayPieces pieces points) (h : v = P.1 ∨ v = P.2) :
    (overlayGraph pieces points).Inc P v := by
  rcases h with rfl | rfl
  · exact ⟨P.2, hP, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨P.1, hP, Or.inr ⟨rfl, rfl⟩⟩

/-! ### The drawing

A straight edge is drawn by the affine parametrization of its segment, so the arc clause of
`IsDrawing` is `isArcBetween_segment` and nothing else. -/

/-- Every piece is drawn by the affine parametrization of its segment. -/
noncomputable def segmentDrawing (P : Piece) : ℝ → Plane := AffineMap.lineMap P.1 P.2

@[simp] theorem edgeArc_segmentDrawing (P : Piece) :
    Graph.edgeArc segmentDrawing P = P.seg :=
  (segment_eq_image_lineMap ℝ P.1 P.2).symm

/-- **The overlay graph is a plane graph.** -/
theorem overlayGraph_isDrawing (pieces : List Piece) (points : List Plane)
    (hnd : ∀ P ∈ pieces, P.Nondeg) (hEnds : EndsAreCut pieces points)
    (hMeets : MeetsAreCut pieces points) :
    Graph.IsDrawing (overlayGraph pieces points) segmentDrawing := by
  refine ⟨?_, ?_, ?_⟩
  · -- An edge is a nondegenerate segment, and `segmentDrawing` IS its parametrization.
    intro P hP
    have hne : P.Nondeg := overlayPieces_nondeg points hnd P (by simpa using hP)
    refine ⟨AffineMap.lineMap_continuous.continuousOn, injOn_lineMap hne, ?_⟩
    have h0 : segmentDrawing P 0 = P.1 := by simp [segmentDrawing]
    have h1 : segmentDrawing P 1 = P.2 := by simp [segmentDrawing]
    rw [h0, h1]
    exact ⟨by simpa using hP, Or.inl ⟨rfl, rfl⟩⟩
  · -- A vertex is an end of some edge, hence a cut point, hence interior to nothing; and a
    -- point of a segment that is not interior to it is one of its ends.
    rintro P a b w ⟨hP, h⟩ hw hwarc
    rw [edgeArc_segmentDrawing] at hwarc
    obtain ⟨R, hR, hwR⟩ := hw
    have hwint : w ∉ P.interior :=
      overlayPieces_avoids hnd w (overlayPieces_ends_cut hEnds R hR w hwR) P hP
    have hend : w = P.1 ∨ w = P.2 := by
      by_contra hcon
      push Not at hcon
      exact hwint (mem_openSegment_of_ne_left_right (Ne.symm hcon.1) (Ne.symm hcon.2) hwarc)
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hend
    · exact hend.symm
  · -- A common point is an end of both edges: if it were an end of neither it would be
    -- interior to both, and if it were an end of just one it would be a cut point, hence not
    -- interior to the other.
    rintro P Q hP hQ hPQ p hpP hpQ
    rw [overlayGraph_mem_edgeSet] at hP hQ
    rw [edgeArc_segmentDrawing] at hpP hpQ
    have key : ∀ A B : Piece, A ∈ overlayPieces pieces points →
        B ∈ overlayPieces pieces points → A ≠ B → p ∈ A.seg → p ∈ B.seg →
        (p = A.1 ∨ p = A.2) := by
      intro A B hA hB hAB hpA hpB
      by_contra hcon
      push Not at hcon
      have hintA : p ∈ A.interior :=
        mem_openSegment_of_ne_left_right (Ne.symm hcon.1) (Ne.symm hcon.2) hpA
      by_cases hendB : p = B.1 ∨ p = B.2
      · exact overlayPieces_avoids hnd p (overlayPieces_ends_cut hEnds B hB p hendB) A hA hintA
      · push Not at hendB
        have hintB : p ∈ B.interior :=
          mem_openSegment_of_ne_left_right (Ne.symm hendB.1) (Ne.symm hendB.2) hpB
        exact overlayPieces_disjoint_interiors hnd hEnds hMeets hA hB hAB hintA hintB
    have hendP := key P Q hP hQ hPQ hpP hpQ
    have hendQ := key Q P hQ hP (Ne.symm hPQ) hpQ hpP
    exact ⟨⟨P, hP, hendP⟩, overlayGraph_inc hP hendP, overlayGraph_inc hQ hendQ⟩

/-- What the graph occupies is what its edges occupy: every vertex is an end of an edge, so
the vertices add nothing. -/
theorem overlayGraph_pointSet (pieces : List Piece) (points : List Plane) :
    Graph.pointSet (overlayGraph pieces points) segmentDrawing = cover pieces := by
  rw [← overlayPieces_cover pieces points]
  ext z
  simp only [Graph.pointSet, mem_union, mem_iUnion, exists_prop, overlayGraph_vertexSet,
    endSet, mem_setOf_eq, overlayGraph_mem_edgeSet, edgeArc_segmentDrawing, cover]
  constructor
  · rintro (⟨P, hP, hzP⟩ | ⟨P, hP, hzP⟩)
    · refine ⟨P, hP, ?_⟩
      rcases hzP with rfl | rfl
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _
    · exact ⟨P, hP, hzP⟩
  · rintro ⟨P, hP, hzP⟩
    exact Or.inr ⟨P, hP, hzP⟩

/-! ### Finiteness

Without this the whole face and outer-face machinery of `Schoenflies/Graph/Drawing.lean` and
`Schoenflies/Graph/OuterFace.lean` is inapplicable to the overlay, since every statement there
carries a `[G.Finite]` instance. Both sets come from one finite list, so it is immediate — but
it has to be said, and the instance has to be found by typeclass search at the call site. -/

theorem finite_endSet (edges : List Piece) : (endSet edges).Finite := by
  -- The end set is the image of a finite list under the two projections.
  have : endSet edges ⊆ (fun P : Piece => P.1) '' {P | P ∈ edges}
      ∪ (fun P : Piece => P.2) '' {P | P ∈ edges} := by
    rintro v ⟨P, hP, rfl | rfl⟩
    · exact Or.inl ⟨P, hP, rfl⟩
    · exact Or.inr ⟨P, hP, rfl⟩
  exact Set.Finite.subset
    ((edges.finite_toSet.image _).union (edges.finite_toSet.image _)) this

instance overlayGraph_finite (pieces : List Piece) (points : List Plane) :
    Graph.Finite (overlayGraph pieces points) where
  finite_vertexSet := finite_endSet _
  finite_edgeSet := (overlayPieces pieces points).finite_toSet

/-- **Lemma 3.7 (polygonal overlay).** Finitely many nondegenerate segments are the point set
of a *finite* plane graph.

The finiteness clause is not decoration. Every statement about faces and about the outer face
carries a `[G.Finite]` instance, and an existential that produced only `IsDrawing` would hide
the graph behind a binder with no way to recover the instance — so the overlay could not be
fed to the face machinery at all. -/
theorem polygonal_overlay (pieces : List Piece) (hnd : ∀ P ∈ pieces, P.Nondeg) :
    ∃ G : Graph Plane Piece, Graph.Finite G ∧ Graph.IsDrawing G segmentDrawing ∧
      Graph.pointSet G segmentDrawing = cover pieces := by
  obtain ⟨points, hEnds, hMeets⟩ := exists_cut_points pieces
  exact ⟨overlayGraph pieces points, overlayGraph_finite pieces points,
    overlayGraph_isDrawing pieces points hnd hEnds hMeets,
    overlayGraph_pointSet pieces points⟩

end Schoenflies

end

-- Schoenflies.PolygonBridge
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/





/-!
# The polygon bridge

Two independent representations of a closed polygon had grown up side by side and never met.
`Schoenflies/Strip.lean` carries `ClosedPolygon m`, a cyclic vertex list indexed by
`ZMod (m + 3)`, and everything the collar of Lemma 1.8 says is said about it.
`Schoenflies/Parity.lean` carries `List Piece` together with `IsClosedChain`, and everything
the crossing count of Lemma 2.1 and Lemma 2.2 says is said about *that*. Neither knew about
the other, and — worse — nothing anywhere produced a `ClosedPolygon`, so every theorem about
one was formally a theorem about a structure that might have been empty.

This module closes the three gaps.

## Non-vacuity

`Schoenflies.triangle` builds a `ClosedPolygon 0` out of any three points with nonzero
orientation determinant, and `Schoenflies.unitTriangle` is the concrete instance with vertices
`(0,0)`, `(1,0)`, `(0,1)`. The only real work is `edges_meet`: two edges of a triangle share
exactly one endpoint, and `Schoenflies.segment_inter_shared` says two segments meeting at an
endpoint whose far ends are off the shared line meet nowhere else. That lemma is proved by
taking the orientation form against the first segment's direction, which kills the first
segment's own parameter and forces the second's to vanish.

## The representation bridge

`ClosedPolygon.pieces` lists the `m + 3` edges as pairs of endpoints, in cyclic order.
It is a closed chain (`ClosedPolygon.isClosedChain_pieces`), every piece is nondegenerate
(`ClosedPolygon.pieces_nondeg`), and — the point of the exercise —
`ClosedPolygon.cover_pieces` says it occupies exactly the polygon's carrier. Closedness is a
telescoping sum: `Schoenflies.sum_range_boundary` evaluates the mod-`2` boundary of the chain
`0 → 1 → ⋯ → n` as the sum of its two ends, and the two ends of `0 → ⋯ → m + 3` are the same
vertex because `m + 3` is `0` in `ZMod (m + 3)`.

## The curve bridge

`ClosedPolygon.isJordanCurve_carrier` and `ClosedPolygon.isPolygonal_carrier` say the carrier
is a simple closed polygonal curve in the blueprint's sense, which is what the polygonal Jordan
curve theorem (Theorem 2.3) takes as its hypothesis. The loop is built by concatenating edge
parametrizations around the cycle: `ClosedPolygon.chain k` is the union of the edges leaving
vertices `0, …, k`, and `ClosedPolygon.isArcBetween_chain` grows it one edge at a time by
`IsArcBetween.concatenate`. The hypothesis that concatenation needs — the new edge meets what
came before only at the vertex they share — is exactly `edges_meet` twice over: once to place
the meeting point among the new edge's own two endpoints, and once more to rule out the far
one, which would otherwise let the polygon close early. The last edge closes the loop through
`IsJordanCurve.of_two_arcs`, and there the far endpoint is *not* ruled out: it is the second
shared point that makes the two arcs a curve rather than an arc.

## Both halves at once

The last section is what the bridge is for: the two statements of Lemma 2.2 — parity is
constant on a component of the complement, and it flips across an edge — restated for the
*carrier* of a `ClosedPolygon` rather than for the cover of an anonymous list. The flip needs
the edge list split around the edge being crossed, which is `List.append_of_mem` together with
`ClosedPolygon.pieces_nodup`; that the two remaining fragments miss the crossing point is
`edges_meet` a third time.

## Blueprint

* `Schoenflies.triangle`, `Schoenflies.unitTriangle` — witnesses that §1's "simple closed
  polygonal curve" is not vacuous.
* `ClosedPolygon.pieces`, `ClosedPolygon.cover_pieces`, `ClosedPolygon.isClosedChain_pieces` —
  the edge list the crossing count of §2 is defined on, and that it carries the polygon.
* `ClosedPolygon.isJordanCurve_carrier`, `ClosedPolygon.isPolygonal_carrier` — §1, "a simple
  closed polygonal curve"; jointly the hypothesis of Theorem 2.3.
* `ClosedPolygon.parity_eq_of_mem_connectedComponentIn_carrier`,
  `ClosedPolygon.parity_flip_carrier` — the two halves of Lemma 2.2, read off a
  `ClosedPolygon`. These are the statements Theorem 2.3 consumes.

One general lemma is stated here that does not belong here: `Schoenflies.exists_of_mem_cover`,
the destructor matching `Schoenflies.mem_cover`, whose home is `Schoenflies/Parity.lean`.
-/

open Metric Set

namespace Schoenflies

open Plane

variable {m : ℕ}

/-! ## Two segments that share an endpoint

The one piece of plane geometry this module needs. `Schoenflies/SegmentMeet.lean` describes
the intersection of two arbitrary segments; here the two are known to share an endpoint, and
the conclusion is sharper and the proof shorter. -/

/-- Two segments sharing the endpoint `b`, whose far ends are off the line through the other,
meet only at `b`. Taking the orientation form against `b - a` annihilates the first segment's
own parameter, so the second segment's parameter must vanish. -/
theorem segment_inter_shared {a b c : Plane} (h : det (b - a) (c - b) ≠ 0) :
    segment ℝ a b ∩ segment ℝ b c ⊆ {b} := by
  rintro z ⟨hz1, hz2⟩
  rw [segment_eq_image' ℝ a b] at hz1
  rw [segment_eq_image' ℝ b c] at hz2
  obtain ⟨s, -, hs⟩ := hz1
  obtain ⟨t, -, ht⟩ := hz2
  simp only at hs ht
  have hvec : t • (c - b) = (s - 1) • (b - a) := by
    have hz := ht.trans hs.symm
    linear_combination (norm := module) hz
  have key : t * det (b - a) (c - b) = 0 := by
    have h2 : det (b - a) (t • (c - b)) = det (b - a) ((s - 1) • (b - a)) := by rw [hvec]
    rw [det_smul_right, det_smul_right, det_self, mul_zero] at h2
    exact h2
  have ht0 : t = 0 := by
    rcases mul_eq_zero.1 key with h0 | h0
    · exact h0
    · exact absurd h0 h
  simp only [mem_singleton_iff]
  rw [← ht, ht0, zero_smul, add_zero]

/-! ## Non-vacuity: a triangle is a closed polygon

Nothing in the strip development ever built a `ClosedPolygon`, so `polygonal_collar` and every
theorem beside it was formally a theorem about a structure with no known inhabitant. A triangle
is the smallest witness, and no coordinates are needed: any three points with nonzero
orientation determinant will do. -/

section Triangle

variable {a b c : Plane}

/-- The orientation of a triple, read at its first corner and at its second, is the same. -/
private theorem det_rot₁ (a b c : Plane) : det (b - a) (c - b) = det (b - a) (c - a) := by
  simp only [Plane.det, Plane.sub_apply]; ring

/-- The same, one corner further round. -/
private theorem det_rot₂ (a b c : Plane) : det (c - b) (a - c) = det (b - a) (c - a) := by
  simp only [Plane.det, Plane.sub_apply]; ring

/-- And once more; the orientation form is invariant under cycling the triple. -/
private theorem det_rot₃ (a b c : Plane) : det (a - c) (b - a) = det (b - a) (c - a) := by
  simp only [Plane.det, Plane.sub_apply]; ring

/-- **A triangle is a simple closed polygon.** Any three points that are not collinear, taken
in that cyclic order. `edges_meet` holds because two of the three edges always share exactly
one endpoint, and `corner` because the orientation form is what nonzero says. -/
def triangle (h : det (b - a) (c - a) ≠ 0) : ClosedPolygon 0 where
  vertex := ![a, b, c]
  vertex_inj := by
    have hab : a ≠ b := by
      rintro rfl
      exact h (by simp [Plane.det])
    have hbc : b ≠ c := by
      rintro rfl
      exact h (det_self _)
    have hac : a ≠ c := by
      rintro rfl
      exact h (by simp [Plane.det])
    intro i j hij
    have hi : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases hi i with rfl | rfl | rfl <;> rcases hi j with rfl | rfl | rfl
    · rfl
    · exact absurd (show a = b from hij) hab
    · exact absurd (show a = c from hij) hac
    · exact absurd (show a = b from hij.symm) hab
    · rfl
    · exact absurd (show b = c from hij) hbc
    · exact absurd (show a = c from hij.symm) hac
    · exact absurd (show b = c from hij.symm) hbc
    · rfl
  edges_meet := by
    have mab : segment ℝ a b ∩ segment ℝ b c ⊆ {b} :=
      segment_inter_shared (by rw [det_rot₁]; exact h)
    have mbc : segment ℝ b c ∩ segment ℝ c a ⊆ {c} :=
      segment_inter_shared (by rw [det_rot₂]; exact h)
    have mca : segment ℝ c a ∩ segment ℝ a b ⊆ {a} :=
      segment_inter_shared (by rw [det_rot₃]; exact h)
    intro i j hij
    have hi : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases hi i with rfl | rfl | rfl <;> rcases hi j with rfl | rfl | rfl
    · exact absurd rfl hij
    · change segment ℝ a b ∩ segment ℝ b c ⊆ {a, b}
      exact subset_trans mab (by simp)
    · change segment ℝ a b ∩ segment ℝ c a ⊆ {a, b}
      rw [Set.inter_comm]
      exact subset_trans mca (by simp)
    · change segment ℝ b c ∩ segment ℝ a b ⊆ {b, c}
      rw [Set.inter_comm]
      exact subset_trans mab (by simp)
    · exact absurd rfl hij
    · change segment ℝ b c ∩ segment ℝ c a ⊆ {b, c}
      exact subset_trans mbc (by simp)
    · change segment ℝ c a ∩ segment ℝ a b ⊆ {c, a}
      exact subset_trans mca (by simp)
    · change segment ℝ c a ∩ segment ℝ b c ⊆ {c, a}
      rw [Set.inter_comm]
      exact subset_trans mbc (by simp)
    · exact absurd rfl hij
  corner := by
    intro i
    have hi : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases hi i with rfl | rfl | rfl
    · change det (c - a) (b - a) ≠ 0
      intro hc
      apply h
      simp only [Plane.det, Plane.sub_apply] at hc ⊢
      linarith
    · change det (a - b) (c - b) ≠ 0
      intro hc
      apply h
      simp only [Plane.det, Plane.sub_apply] at hc ⊢
      linarith
    · change det (b - c) (a - c) ≠ 0
      intro hc
      apply h
      simp only [Plane.det, Plane.sub_apply] at hc ⊢
      linarith

@[simp] theorem triangle_vertex_zero (h : det (b - a) (c - a) ≠ 0) :
    (triangle h).vertex 0 = a := rfl

@[simp] theorem triangle_vertex_one (h : det (b - a) (c - a) ≠ 0) :
    (triangle h).vertex 1 = b := rfl

@[simp] theorem triangle_vertex_two (h : det (b - a) (c - a) ≠ 0) :
    (triangle h).vertex 2 = c := rfl

end Triangle

/-- A concrete simple closed polygon: the triangle with vertices `(0,0)`, `(1,0)` and
`(0,1)`. -/
def unitTriangle : ClosedPolygon 0 :=
  triangle (a := mk 0 0) (b := mk 1 0) (c := mk 0 1)
    (by norm_num [Plane.det, Plane.sub_apply])

/-! ## A telescoping sum mod two -/

/-- The mod-`2` boundary of the chain `0 → 1 → ⋯ → n` is the sum of its two ends: every
interior vertex is counted twice. This is the whole content of "a cycle is a closed chain". -/
theorem sum_range_boundary (g : ℕ → ZMod 2) :
    ∀ n : ℕ, ((List.range n).map fun j => g j + g (j + 1)).sum = g 0 + g n
  | 0 => by simpa using (add_self_zmod_two (g 0)).symm
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_range_boundary g n]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    linear_combination add_self_zmod_two (g n)

namespace ClosedPolygon

/-! ## Natural-number indices

Both bridges run over the vertices with a natural number and cast into `ZMod (m + 3)`. Below
the modulus the cast is injective, which is what turns "these two indices are different
naturals" into "these are different edges" and back. -/

/-- Below the modulus, casting a natural number into `ZMod (m + 3)` is injective. -/
theorem natCast_inj {j k : ℕ} (hj : j < m + 3) (hk : k < m + 3)
    (h : (j : ZMod (m + 3)) = (k : ZMod (m + 3))) : j = k := by
  have hval := congrArg ZMod.val h
  rwa [ZMod.val_cast_of_lt hj, ZMod.val_cast_of_lt hk] at hval

/-- The successor, pushed through the cast. -/
theorem natCast_succ (j : ℕ) : ((j + 1 : ℕ) : ZMod (m + 3)) = (j : ZMod (m + 3)) + 1 := by
  push_cast; ring

variable {P : ClosedPolygon m}

/-- Distinct indices below the modulus name distinct vertices. -/
theorem vertex_natCast_ne {j k : ℕ} (hj : j < m + 3) (hk : k < m + 3) (hjk : j ≠ k) :
    P.vertex (j : ZMod (m + 3)) ≠ P.vertex (k : ZMod (m + 3)) :=
  fun heq => hjk (natCast_inj hj hk (P.vertex_inj heq))

/-- **An edge meets an earlier edge only at its own initial vertex.** `edges_meet` puts the
meeting point at one of the two ends of the later edge; the far end is ruled out by applying
`edges_meet` the other way round, which would put the later edge's *terminal* vertex on the
earlier edge and hence make it one of two vertices it cannot be. This is what stops the
polygon from closing before it has run through all its vertices. -/
theorem edge_meet_earlier {j k : ℕ} (hjk : j < k) (hk : k + 1 < m + 3) {z : Plane}
    (hzj : z ∈ P.edge (j : ZMod (m + 3))) (hzk : z ∈ P.edge (k : ZMod (m + 3))) :
    z = P.vertex (k : ZMod (m + 3)) := by
  have hjn : j < m + 3 := by omega
  have hkn : k < m + 3 := by omega
  have hne : (k : ZMod (m + 3)) ≠ (j : ZMod (m + 3)) :=
    fun heq => (by omega : k ≠ j) (natCast_inj hkn hjn heq)
  have hmem := P.edges_meet _ _ hne (Set.mem_inter hzk hzj)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with hmem | hmem
  · exact hmem
  -- The far end: it would have to be one of the earlier edge's two ends as well.
  exfalso
  have hmem2 := P.edges_meet _ _ (Ne.symm hne) (Set.mem_inter hzj hzk)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem2
  rw [← natCast_succ] at hmem
  rcases hmem2 with hmem2 | hmem2
  · have : k + 1 = j := natCast_inj hk hjn (P.vertex_inj (hmem ▸ hmem2))
    omega
  · rw [← natCast_succ] at hmem2
    have : k + 1 = j + 1 := natCast_inj hk (by omega) (P.vertex_inj (hmem ▸ hmem2))
    omega

/-- **The last edge meets every earlier edge only at a vertex it shares with the cycle's ends.**
Here the far end is *not* excluded: the last edge runs back to vertex `0`, so both of its ends
are legitimate meeting points, and that is precisely what makes the carrier a closed curve
rather than an arc. -/
theorem edge_meet_last {j : ℕ} (hj : j < m + 2) {z : Plane}
    (hzj : z ∈ P.edge (j : ZMod (m + 3)))
    (hz : z ∈ P.edge ((m + 2 : ℕ) : ZMod (m + 3))) :
    z = P.vertex 0 ∨ z = P.vertex ((m + 2 : ℕ) : ZMod (m + 3)) := by
  have hne : ((m + 2 : ℕ) : ZMod (m + 3)) ≠ (j : ZMod (m + 3)) :=
    fun heq => (by omega : m + 2 ≠ j) (natCast_inj (by omega) (by omega) heq)
  have hlast : ((m + 2 : ℕ) : ZMod (m + 3)) + 1 = 0 := by
    rw [← natCast_succ]
    exact ZMod.natCast_self (m + 3)
  have hmem := P.edges_meet _ _ hne (Set.mem_inter hz hzj)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with hmem | hmem
  · exact Or.inr hmem
  · rw [hlast] at hmem
    exact Or.inl hmem

/-! ## The representation bridge

`Schoenflies/Parity.lean` counts crossings of a `List Piece`; `ClosedPolygon.pieces` is the
list it should be handed. The four obligations below are exactly what every parity statement
asks for: a list, closedness, nondegeneracy, and — the one that carries the geometry — that
the list occupies the polygon. -/

/-- The `m + 3` edges of the polygon, as a list of pieces in cyclic order. This is the form
the crossing count of §2 is defined on. -/
def pieces (P : ClosedPolygon m) : List Piece :=
  (List.range (m + 3)).map fun j : ℕ =>
    (P.vertex (j : ZMod (m + 3)), P.vertex ((j : ZMod (m + 3)) + 1))

/-- Every edge of the polygon is on the list. -/
theorem mem_pieces (P : ClosedPolygon m) (i : ZMod (m + 3)) :
    (P.vertex i, P.vertex (i + 1)) ∈ P.pieces := by
  refine List.mem_map.2 ⟨i.val, List.mem_range.2 (ZMod.val_lt i), ?_⟩
  rw [ZMod.natCast_rightInverse i]

/-- Every piece on the list is an edge of the polygon. -/
theorem exists_of_mem_pieces {P : ClosedPolygon m} {Q : Piece} (hQ : Q ∈ P.pieces) :
    ∃ i : ZMod (m + 3), Q = (P.vertex i, P.vertex (i + 1)) := by
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hQ
  exact ⟨(j : ZMod (m + 3)), rfl⟩

/-- No edge of a simple closed polygon is degenerate: consecutive vertices are distinct. -/
theorem pieces_nondeg (P : ClosedPolygon m) : ∀ Q ∈ P.pieces, Q.Nondeg := by
  intro Q hQ
  obtain ⟨i, rfl⟩ := exists_of_mem_pieces hQ
  exact P.vertex_ne i

/-- **The edge list is a closed chain.** Each vertex is the terminal end of one edge and the
initial end of the next, so it is counted twice; the cycle closes because `m + 3` is `0` in
`ZMod (m + 3)`, which makes the two ends of the telescoping sum the same vertex. -/
theorem isClosedChain_pieces (P : ClosedPolygon m) : IsClosedChain P.pieces := by
  intro f
  have hmap : (P.pieces.map fun Q => f Q.1 + f Q.2)
      = (List.range (m + 3)).map fun j : ℕ =>
        f (P.vertex (j : ZMod (m + 3))) + f (P.vertex ((j + 1 : ℕ) : ZMod (m + 3))) := by
    rw [pieces, List.map_map]
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, natCast_succ]
  rw [hmap]
  have key := sum_range_boundary (fun k : ℕ => f (P.vertex (k : ZMod (m + 3)))) (m + 3)
  rw [key, Nat.cast_zero, ZMod.natCast_self]
  exact add_self_zmod_two _

/-- **The edge list carries the polygon.** Without this equation no parity statement says
anything about a `ClosedPolygon`: the crossing count is defined against `cover`, and the collar
against `carrier`. -/
theorem cover_pieces (P : ClosedPolygon m) : cover P.pieces = P.carrier := by
  apply Set.Subset.antisymm
  · rw [cover]
    refine Set.iUnion₂_subset fun Q hQ => ?_
    obtain ⟨i, rfl⟩ := exists_of_mem_pieces hQ
    exact Set.subset_iUnion (fun i => P.edge i) i
  · refine Set.iUnion_subset fun i => ?_
    exact fun z hz => mem_cover (P.mem_pieces i) hz

/-! ## The curve bridge

`chain k` is the union of the edges leaving vertices `0, …, k`. Each is an arc from vertex `0`
to vertex `k + 1`, obtained from its predecessor by `IsArcBetween.concatenate`; the whole
carrier is the last of them plus the edge that runs back to vertex `0`. -/

/-- The union of the edges leaving vertices `0, 1, …, k`. -/
def chain (P : ClosedPolygon m) : ℕ → Set Plane
  | 0 => P.edge 0
  | k + 1 => chain P k ∪ P.edge ((k + 1 : ℕ) : ZMod (m + 3))

theorem mem_chain_iff {z : Plane} {k : ℕ} :
    z ∈ P.chain k ↔ ∃ j ≤ k, z ∈ P.edge (j : ZMod (m + 3)) := by
  induction k with
  | zero =>
    constructor
    · intro hz
      exact ⟨0, le_rfl, by simpa [chain] using hz⟩
    · rintro ⟨j, hj, hzj⟩
      obtain rfl : j = 0 := Nat.le_zero.1 hj
      simpa [chain] using hzj
  | succ k ih =>
    simp only [chain, Set.mem_union]
    constructor
    · rintro (hz | hz)
      · obtain ⟨j, hj, hzj⟩ := ih.1 hz
        exact ⟨j, le_trans hj (Nat.le_succ k), hzj⟩
      · exact ⟨k + 1, le_rfl, hz⟩
    · rintro ⟨j, hj, hzj⟩
      rcases Nat.lt_or_ge j (k + 1) with hlt | hge
      · exact Or.inl (ih.2 ⟨j, Nat.lt_succ_iff.1 hlt, hzj⟩)
      · obtain rfl : j = k + 1 := le_antisymm hj hge
        exact Or.inr hzj

/-- Running through all `m + 3` edges exhausts the carrier. -/
theorem chain_eq_carrier (P : ClosedPolygon m) : P.chain (m + 2) = P.carrier := by
  ext z
  rw [mem_chain_iff]
  constructor
  · rintro ⟨j, -, hzj⟩
    exact Set.mem_iUnion.2 ⟨_, hzj⟩
  · intro hz
    obtain ⟨i, hzi⟩ := Set.mem_iUnion.1 hz
    refine ⟨i.val, ?_, ?_⟩
    · have := ZMod.val_lt i
      omega
    · rwa [ZMod.natCast_rightInverse i]

/-- **The partial chains are arcs.** One edge at a time, glued at the vertex they share:
`edge_meet_earlier` is exactly the hypothesis `IsArcBetween.concatenate` asks for. The bound
`k + 1 < m + 3` is what keeps the growing arc from meeting its own start. -/
theorem isArcBetween_chain (P : ClosedPolygon m) :
    ∀ k : ℕ, k + 1 < m + 3 →
      IsArcBetween (P.chain k) (P.vertex 0) (P.vertex ((k + 1 : ℕ) : ZMod (m + 3))) := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [natCast_succ]
    exact isArcBetween_segment (P.vertex_ne 0)
  | succ k ih =>
    intro hk
    have hA := ih (by omega)
    have hB : IsArcBetween (P.edge ((k + 1 : ℕ) : ZMod (m + 3)))
        (P.vertex ((k + 1 : ℕ) : ZMod (m + 3)))
        (P.vertex ((k + 1 + 1 : ℕ) : ZMod (m + 3))) := by
      rw [natCast_succ (k + 1)]
      exact isArcBetween_segment (P.vertex_ne _)
    have hmeet : ∀ z ∈ P.chain k, z ∈ P.edge ((k + 1 : ℕ) : ZMod (m + 3)) →
        z = P.vertex ((k + 1 : ℕ) : ZMod (m + 3)) := by
      intro z hz hze
      obtain ⟨j, hj, hzj⟩ := mem_chain_iff.1 hz
      exact edge_meet_earlier (by omega) (by omega) hzj hze
    exact hA.concatenate hB hmeet

/-- **The carrier of a simple closed polygon is a Jordan curve.** The arc through all but the
last edge, and the last edge running back to where it started, meet exactly at their two
shared endpoints. -/
theorem isJordanCurve_carrier (P : ClosedPolygon m) : IsJordanCurve P.carrier := by
  have hlast : ((m + 2 : ℕ) : ZMod (m + 3)) + 1 = 0 := by
    rw [← natCast_succ]
    exact ZMod.natCast_self (m + 3)
  have hA : IsArcBetween (P.chain (m + 1)) (P.vertex 0)
      (P.vertex ((m + 2 : ℕ) : ZMod (m + 3))) := P.isArcBetween_chain (m + 1) (by omega)
  have hedge : P.edge ((m + 2 : ℕ) : ZMod (m + 3))
      = segment ℝ (P.vertex ((m + 2 : ℕ) : ZMod (m + 3))) (P.vertex 0) := by
    rw [edge, hlast]
  have hB : IsArcBetween (P.edge ((m + 2 : ℕ) : ZMod (m + 3)))
      (P.vertex ((m + 2 : ℕ) : ZMod (m + 3))) (P.vertex 0) := by
    rw [hedge]
    refine isArcBetween_segment ?_
    rw [← hlast]
    exact P.vertex_ne _
  have hmeet : ∀ z ∈ P.chain (m + 1), z ∈ P.edge ((m + 2 : ℕ) : ZMod (m + 3)) →
      z = P.vertex 0 ∨ z = P.vertex ((m + 2 : ℕ) : ZMod (m + 3)) := by
    intro z hz hze
    obtain ⟨j, hj, hzj⟩ := mem_chain_iff.1 hz
    exact edge_meet_last (by omega) hzj hze
  have hcurve := IsJordanCurve.of_two_arcs hA hB hmeet
  have hsplit : P.chain (m + 2)
      = P.chain (m + 1) ∪ P.edge ((m + 2 : ℕ) : ZMod (m + 3)) := rfl
  rwa [← hsplit, chain_eq_carrier] at hcurve

/-! ### The carrier is polygonal

`IsPolygonal` asks for a vertex list whose `poly` carrier is the set. Cycling once round the
polygon and coming back to the first vertex is that list. -/

/-- The vertex list `v₀, v₁, …, v_{k+1}`, which walks the first `k + 1` edges. -/
def vlist (P : ClosedPolygon m) : ℕ → List Plane
  | 0 => [P.vertex 0, P.vertex ((1 : ℕ) : ZMod (m + 3))]
  | k + 1 => vlist P k ++ [P.vertex ((k + 1 + 1 : ℕ) : ZMod (m + 3))]

theorem vlist_ne_nil (P : ClosedPolygon m) (k : ℕ) : P.vlist k ≠ [] := by
  cases k <;> simp [vlist]

theorem getLast_vlist (P : ClosedPolygon m) (k : ℕ) :
    (P.vlist k).getLast (P.vlist_ne_nil k) = P.vertex ((k + 1 : ℕ) : ZMod (m + 3)) := by
  cases k with
  | zero => simp [vlist]
  | succ k => simp [vlist]

theorem poly_vlist (P : ClosedPolygon m) (k : ℕ) : poly (P.vlist k) = P.chain k := by
  induction k with
  | zero =>
    rw [vlist, poly_pair, chain, edge, natCast_succ]
    norm_num
  | succ k ih =>
    rw [vlist, poly_concat (P.vlist_ne_nil k), getLast_vlist, ih, chain, edge,
      natCast_succ (k + 1)]

/-- **The carrier of a simple closed polygon is polygonal**: it is the carrier of the vertex
list that runs once round the cycle and back to its first vertex. -/
theorem isPolygonal_carrier (P : ClosedPolygon m) : IsPolygonal P.carrier :=
  ⟨P.vlist (m + 2), by rw [poly_vlist, chain_eq_carrier]⟩

/-! ## The bridge in use

With both halves in place a parity statement can be read off a `ClosedPolygon` directly. -/

/-- A ray direction level for no edge of the polygon; the blueprint's "rotate the coordinate
system so that no edge is horizontal", with nothing rotated. -/
theorem exists_direction_pieces (P : ClosedPolygon m) :
    ∃ u : Plane, Plane.IsDirection u ∧ ∀ Q ∈ P.pieces, hgt u Q.1 ≠ hgt u Q.2 :=
  exists_direction_hgt_ne P.pieces P.pieces_nondeg

/-- **Crossing parity for a closed polygon** (Lemma 2.2): `π_C` is constant on the component
of the complement of the *carrier* containing a given point. -/
theorem parity_eq_of_mem_connectedComponentIn_carrier (P : ClosedPolygon m) {u : Plane}
    (hu : Plane.IsDirection u) (hL : ∀ Q ∈ P.pieces, hgt u Q.1 ≠ hgt u Q.2) {x y : Plane}
    (hx : x ∉ P.carrier) (hy : y ∈ connectedComponentIn P.carrierᶜ x) :
    parity u P.pieces y = parity u P.pieces x := by
  rw [← P.cover_pieces] at hx hy
  exact parity_eq_of_mem_connectedComponentIn hu hL P.isClosedChain_pieces hx hy

/-! ### The flip across an edge

The second half of Lemma 2.2 is stated for the edge list split around the edge being crossed,
`L₁ ++ (a, b) :: L₂`. Splitting is `List.append_of_mem`; what has to be checked is that the two
remaining fragments miss the point being crossed, and that is `edges_meet` again — another edge
can reach an interior point of this one only at one of this one's two ends, which an interior
point is not. -/

/-- What a list of pieces occupies, taken apart. The counterpart of `Schoenflies.mem_cover`,
which only builds; **this belongs next to it in `Schoenflies/Parity.lean`.** -/
theorem exists_of_mem_cover {L : List Piece} {z : Plane} (hz : z ∈ cover L) :
    ∃ R ∈ L, z ∈ R.seg := by
  rw [cover] at hz
  simpa using hz

/-- An interior point of one edge lies on no other edge: `edges_meet` puts any other edge's
meeting point at an end of this one, and an interior point is neither end. -/
theorem notMem_edge_of_mem_openSegment {i j : ZMod (m + 3)} (hij : j ≠ i) {p : Plane}
    (hp : p ∈ openSegment ℝ (P.vertex i) (P.vertex (i + 1))) : p ∉ P.edge j := by
  intro hpj
  have hmem := P.edges_meet i j (Ne.symm hij)
    (Set.mem_inter (openSegment_subset_segment ℝ _ _ hp) hpj)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with rfl | rfl
  · exact P.vertex_ne i (left_mem_openSegment_iff.1 hp)
  · exact P.vertex_ne i (right_mem_openSegment_iff.1 hp)

/-- The edge list has no repeated entry: distinct indices name distinct initial vertices. -/
theorem pieces_nodup (P : ClosedPolygon m) : P.pieces.Nodup := by
  rw [pieces]
  refine List.Nodup.map_on (fun j hj k hk heq => ?_) List.nodup_range
  exact natCast_inj (List.mem_range.1 hj) (List.mem_range.1 hk)
    (P.vertex_inj (congrArg Prod.fst heq))

/-- **Opposite sides of an edge, for a closed polygon** (Lemma 2.2, second half). Just before
and just after an interior point of an edge, in the ray direction, the base point is off the
carrier and the crossing parity differs by one. -/
theorem parity_flip_carrier (P : ClosedPolygon m) {u : Plane} (hu : Plane.IsDirection u)
    (hL : ∀ Q ∈ P.pieces, hgt u Q.1 ≠ hgt u Q.2) (i : ZMod (m + 3)) {p : Plane}
    (hp : p ∈ openSegment ℝ (P.vertex i) (P.vertex (i + 1))) :
    ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ →
      p - t • u ∉ P.carrier ∧ p + t • u ∉ P.carrier ∧
        parity u P.pieces (p - t • u) = parity u P.pieces (p + t • u) + 1 := by
  obtain ⟨L₁, L₂, hsplit⟩ := List.append_of_mem (P.mem_pieces i)
  -- the edge being crossed occurs only once, so it is on neither fragment
  have hnodup := P.pieces_nodup
  rw [hsplit, List.nodup_append] at hnodup
  obtain ⟨-, hnd2, hdisj⟩ := hnodup
  have hQ₁ : (P.vertex i, P.vertex (i + 1)) ∉ L₁ := fun hmem => hdisj _ hmem _ (by simp) rfl
  have hQ₂ : (P.vertex i, P.vertex (i + 1)) ∉ L₂ := (List.nodup_cons.1 hnd2).1
  have hmiss : ∀ R ∈ L₁ ++ L₂, p ∉ Piece.seg R := by
    intro R hR
    have hRne : R ≠ (P.vertex i, P.vertex (i + 1)) := by
      rcases List.mem_append.1 hR with h | h
      · exact fun heq => hQ₁ (heq ▸ h)
      · exact fun heq => hQ₂ (heq ▸ h)
    have hRmem : R ∈ P.pieces := by
      rw [hsplit]
      rcases List.mem_append.1 hR with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    obtain ⟨j, rfl⟩ := exists_of_mem_pieces hRmem
    exact notMem_edge_of_mem_openSegment (fun heq => hRne (by rw [heq])) hp
  have h1 : p ∉ cover L₁ := by
    intro hmem
    obtain ⟨R, hR, hpR⟩ := exists_of_mem_cover hmem
    exact hmiss R (List.mem_append_left _ hR) hpR
  have h2 : p ∉ cover L₂ := by
    intro hmem
    obtain ⟨R, hR, hpR⟩ := exists_of_mem_cover hmem
    exact hmiss R (List.mem_append_right _ hR) hpR
  have hL' : ∀ R ∈ L₁ ++ (P.vertex i, P.vertex (i + 1)) :: L₂, hgt u R.1 ≠ hgt u R.2 := by
    rw [← hsplit]; exact hL
  obtain ⟨δ, hδ, hmain⟩ := parity_flip hu hL' hp h1 h2
  refine ⟨δ, hδ, fun t ht htδ => ?_⟩
  obtain ⟨ha, hb, hc⟩ := hmain t ht htδ
  rw [← hsplit] at ha hb hc
  rw [P.cover_pieces] at ha hb
  exact ⟨ha, hb, hc⟩

end ClosedPolygon

end Schoenflies

end

-- Schoenflies.RefinementStars
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/


/-!
# Carriers, refinement compatibility, and the star lemmas

The interface between the *construction* of the nested cellulations and the *abstraction* the
limit homeomorphism uses. The blueprint says at the head of that section (tex, "The limit
homeomorphism of the interiors") that it "forgets how the decompositions were constructed and
uses only their nesting, matching, and shrinking properties"; everything below is therefore
stated for an abstract refinement relation `Realization.Refines` between two realizations of two
generated structures, and *not* for either elementary constructor. The two constructors enter
only at the very end, as the two theorems that produce a `Refines` from them.

## The carrier is a function

`Realization.carrier` is `car_Γ(x)` of the blueprint, exported as a total function `Plane → γ`
rather than as an existential: `σ_n(x)` is used on every line of the limit argument. Outside the
closed domain it is junk (whence the `[Nonempty γ]`), and every lemma about it carries the
hypothesis `x ∈ D` that makes it meaningful. Its characterising property is
`IsCellDecomposition.carrier_eq`: *any* cell whose open part contains `x` is the carrier.

## What `Refines` is, and why it is the right shape

`R'.Refines R par` says: `par` maps cells of the finer structure to cells of the coarser one and
2-cells to 2-cells, it is compatible with `≼_abs` (assertion (iv) of `lem:cellulation-invariants`),
and each *open* cell of the finer realization sits inside the open cell of its parent. The last
clause is the geometric content of the blueprint's proof of
`lem:refinement-compatibility`(a) — "a point in either new subedge or at the new vertex
had the old open edge as its old carrier" — and it implies the weaker
`closure (R'.cell σ) ⊆ closure (R.cell (par σ))` that part (b) needs.

`Refines` is a relation between two realizations of two *different* abstract structures over the
same name type `γ`, parametrised by the composite parent map. `Refines.trans` composes them, so
"a finite sequence of elementary refinements" needs no separate treatment: a consumer that builds
its stages one operation at a time gets the composite by iterating `trans`.

Part (c) of `lem:refinement-compatibility` — "corresponding cells have corresponding parents" —
is, under the representation of `CombinatorialInvariance.lean`, the statement that *one and the
same* `par : γ → γ` serves both realizations: cells are abstract names, and two `Refines`
instances sharing a `par` is exactly a compatible matched refinement. There is nothing to
transport, and the substance of (c) is its consequence, `Refines.carrier_congr`.

## Blueprint

* `Schoenflies.CellStructure.Realization.carrier` — `car_Γ(x)`, with
  `Schoenflies.CellStructure.Realization.IsCellDecomposition.carrier_eq` its characterisation.
* `Schoenflies.CellStructure.Realization.Refines` — a refinement of one generated matched cell
  structure by another, with `Refines.trans` for a finite sequence of them.
* `lem:refinement-compatibility`:
  * (a) `Schoenflies.CellStructure.Realization.Refines.parent_carrier`;
  * (b) `Schoenflies.CellStructure.Realization.Refines.star_subset` (cells) and
    `Schoenflies.CellStructure.Realization.Refines.star_carrier_subset` (points);
  * (c) `Schoenflies.CellStructure.SkeletonHomeo.carrier_congr` (corresponding *skeleton points*
    have corresponding carriers, via
    `Schoenflies.CellStructure.SkeletonHomeo.image_cell`),
    `Schoenflies.CellStructure.Realization.Refines.carrier_congr` (and then at every earlier
    stage), and the form the limit argument actually cites,
    `Schoenflies.CellStructure.Realization.Refines.target_star_subset` (`T_{n+1}(x) ⊆ T_n(x)`).
* `lem:star-intersection` — `Schoenflies.CellStructure.Realization.star_inter_nonempty_congr`.
* `lem:star-face-mesh` — `Schoenflies.CellStructure.Realization.IsCellDecomposition.star_eq_faces`,
  with (a) `…diam_star_le`, `…diam_star_lt`, `…diam_star_carrier_lt` and (b)
  `Schoenflies.CellStructure.Realization.Refines.diam_cell_le`,
  `Schoenflies.CellStructure.Realization.Refines.diam_cell_le_of_forall`.
* `lem:cell-neighborhood` — `Schoenflies.CellStructure.Realization.cellNbhd` and
  `Schoenflies.CellStructure.Realization.IsCellDecomposition.cell_neighborhood`.
* `rem:inductive-invariants` — honoured: nothing here is proved by a case check on the
  constructors. The inductive content lives in `GeneratedStructure.lean`; the two bridge theorems
  `Schoenflies.CellStructure.SubdivData.IsRefinement.refines` and
  `Schoenflies.CellStructure.SplitData.refines` are the only declarations that mention a
  constructor at all.

`Schoenflies.CellStructure.refines_of_elementary` is the shared bridge: both elementary
operations replace a single cell `c` by a set `N` of fresh cells and send `N` to `c`, so one
lemma serves both.
-/

open Set Metric Bornology
open scoped Graph

namespace Schoenflies

namespace CellStructure

variable {γ : Type*} {S : CellStructure γ}

/-- A cell structure has finitely many cells. -/
theorem finite_cells (S : CellStructure γ) : S.cells.Finite :=
  (S.finite_vertexSet.union S.finite_edgeSet).union S.finite_faces

namespace Realization

variable {R : S.Realization} {D : Set Plane} {σ τ ρ : γ} {x y z : Plane}

/-! ### Elementary facts about the closed star

`Realization.star` is the `St` of the blueprint and is defined in `CombinatorialInvariance.lean`;
these are the membership and containment lemmas its consumers need. -/

theorem mem_star_iff : y ∈ R.star σ ↔ ∃ τ, S.sub σ τ ∧ y ∈ closure (R.cell τ) := by
  simp only [star, Set.mem_iUnion, mem_supercells, exists_prop]

/-- A closed supercell sits inside the star. -/
theorem closure_cell_subset_star (h : S.sub σ τ) : closure (R.cell τ) ⊆ R.star σ := fun _ hz =>
  mem_star_iff.2 ⟨τ, h, hz⟩

/-- The index set of a star is finite: it consists of cells. -/
theorem finite_supercells (hS : S.CombInvariants) (σ : γ) : (S.supercells σ).Finite :=
  S.finite_cells.subset fun _ hτ => hS.sub_mem_right hτ

/-- A star is a finite union of closed sets, hence closed. -/
theorem isClosed_star (hS : S.CombInvariants) : IsClosed (R.star σ) :=
  (finite_supercells hS σ).isClosed_biUnion fun _ _ => isClosed_closure

/-! ### The carrier of a point

`car_Γ(x)`, the unique open cell containing `x`. It is a total function; off the closed domain
its value is junk, and every lemma below supplies `x ∈ D`. -/

open scoped Classical in
/-- **The carrier** `car_Γ(x)` of a point: the unique cell whose *open* cell contains `x`.
Uniqueness, and the fact that there is one at all for `x` in the closed domain, are assertion (i)
of `lem:cellulation-invariants` — see `IsCellDecomposition.carrier_eq` and
`IsCellDecomposition.mem_cell_carrier`. -/
noncomputable def carrier [Nonempty γ] (R : S.Realization) (x : Plane) : γ :=
  if h : ∃ σ, σ ∈ S.cells ∧ x ∈ R.cell σ then h.choose else Classical.arbitrary γ

theorem carrier_spec [Nonempty γ] (R : S.Realization) (x : Plane)
    (h : ∃ σ, σ ∈ S.cells ∧ x ∈ R.cell σ) :
    R.carrier x ∈ S.cells ∧ x ∈ R.cell (R.carrier x) := by
  rw [carrier, dif_pos h]
  exact h.choose_spec

namespace IsCellDecomposition

variable {R : S.Realization} {D : Set Plane} {σ τ ρ : γ} {x y z : Plane}

/-- Every open cell lies in the closed domain. -/
theorem cell_subset_domain (h : R.IsCellDecomposition D) (hσ : σ ∈ S.cells) : R.cell σ ⊆ D := by
  rw [← h.iUnion_eq]
  exact Set.subset_biUnion_of_mem hσ

/-- A point of the closed domain lies in some open cell — the covering half of assertion (i). -/
theorem exists_cell (h : R.IsCellDecomposition D) (hx : x ∈ D) :
    ∃ σ, σ ∈ S.cells ∧ x ∈ R.cell σ := by
  rw [← h.iUnion_eq] at hx
  obtain ⟨σ, hσ, hxσ⟩ := Set.mem_iUnion₂.1 hx
  exact ⟨σ, hσ, hxσ⟩

theorem mem_cells_carrier [Nonempty γ] (h : R.IsCellDecomposition D) (hx : x ∈ D) :
    R.carrier x ∈ S.cells := (R.carrier_spec x (h.exists_cell hx)).1

theorem mem_cell_carrier [Nonempty γ] (h : R.IsCellDecomposition D) (hx : x ∈ D) :
    x ∈ R.cell (R.carrier x) := (R.carrier_spec x (h.exists_cell hx)).2

/-- **The characterising property of the carrier**: any cell whose open part contains `x` *is*
the carrier of `x`. This is the uniqueness half of assertion (i), and it is the lemma every
computation of a carrier goes through. -/
theorem carrier_eq [Nonempty γ] (h : R.IsCellDecomposition D) (hσ : σ ∈ S.cells)
    (hx : x ∈ R.cell σ) : R.carrier x = σ := by
  have hxD : x ∈ D := h.cell_subset_domain hσ hx
  by_contra hne
  exact Set.disjoint_left.1 (h.disjoint (h.mem_cells_carrier hxD) hσ hne)
    (h.mem_cell_carrier hxD) hx

/-- A point lies in the star of its own carrier. -/
theorem mem_star_carrier [Nonempty γ] (h : R.IsCellDecomposition D) (hx : x ∈ D) :
    x ∈ R.star (R.carrier x) :=
  closure_cell_subset_star (h.sub_refl (h.mem_cells_carrier hx))
    (_root_.subset_closure (h.mem_cell_carrier hx))

theorem star_nonempty (h : R.IsCellDecomposition D) (hσ : σ ∈ S.cells) : (R.star σ).Nonempty := by
  obtain ⟨z, hz⟩ := h.nonempty hσ
  exact ⟨z, closure_cell_subset_star (h.sub_refl hσ) (_root_.subset_closure hz)⟩

/-- A star lies in the closure of the domain, so a bounded domain bounds every star. -/
theorem star_subset_closure_domain (h : R.IsCellDecomposition D) (hS : S.CombInvariants) :
    R.star σ ⊆ closure D := by
  intro y hy
  obtain ⟨τ, hτ, hyτ⟩ := mem_star_iff.1 hy
  exact closure_mono (h.cell_subset_domain (hS.sub_mem_right hτ)) hyτ

theorem isBounded_star (h : R.IsCellDecomposition D) (hS : S.CombInvariants)
    (hD : IsBounded D) : IsBounded (R.star σ) :=
  hD.closure.subset (h.star_subset_closure_domain hS)

/-- A star is compact: it is closed, and bounded once the domain is. The limit argument needs
this to intersect a nested sequence of stars. -/
theorem isCompact_star (h : R.IsCellDecomposition D) (hS : S.CombInvariants)
    (hD : IsBounded D) : IsCompact (R.star σ) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_star hS) (h.isBounded_star hS hD)

/-- Stars are antitone in the subcell relation. The transitivity this needs is not assumed of a
`CellStructure`; it is read off assertion (i) by `IsCellDecomposition.sub_trans`. -/
theorem star_anti_of_sub (h : R.IsCellDecomposition D) (hS : S.CombInvariants)
    (hσ : σ ∈ S.cells) (hρ : ρ ∈ S.cells) (hsub : S.sub σ ρ) : R.star ρ ⊆ R.star σ := by
  intro y hy
  obtain ⟨τ, hτ, hyτ⟩ := mem_star_iff.1 hy
  exact mem_star_iff.2 ⟨τ, h.sub_trans hσ hρ (hS.sub_mem_right hτ) hsub hτ, hyτ⟩

end IsCellDecomposition

/-! ### Refinement

The abstract relation "`R'` refines `R` with parent map `par`". It is deliberately not tied to
either elementary operation: the limit argument uses only these three clauses. -/

/-- **`R'` refines `R` along the parent map `par`.**

`R'` and `R` realize two different abstract structures over the same name type; `par` is the
composite parent map of `lem:cellulation-invariants`(iv). The three combinatorial
clauses say that `par` takes cells to cells, 2-cells to 2-cells, and respects `≼_abs`; the
geometric clause says that each *open* cell of the finer stage lies inside the open cell of its
parent, which is what makes carriers refine (part (a)). -/
structure Refines {S' S : CellStructure γ} (R' : S'.Realization) (R : S.Realization)
    (par : γ → γ) : Prop where
  /-- The parent of a cell is a cell. -/
  parent_mem_cells : ∀ ⦃σ⦄, σ ∈ S'.cells → par σ ∈ S.cells
  /-- The parent of a 2-cell is a 2-cell. -/
  parent_mem_faces : ∀ ⦃F⦄, F ∈ S'.faces → par F ∈ S.faces
  /-- **Assertion (iv)**: the parent map is compatible with the subcell relation. -/
  sub_parent : ∀ ⦃σ τ⦄, S'.sub σ τ → S.sub (par σ) (par τ)
  /-- Each open cell lies inside the open cell of its parent. -/
  cell_subset : ∀ ⦃σ⦄, σ ∈ S'.cells → R'.cell σ ⊆ R.cell (par σ)

namespace Refines

variable {S' S'' : CellStructure γ} {R : S.Realization} {R' : S'.Realization}
  {R'' : S''.Realization} {par par' : γ → γ}

/-- Every realization refines itself along the identity: the empty sequence of elementary
refinements. -/
theorem refl (R : S.Realization) : R.Refines R id where
  parent_mem_cells := fun _ hσ => hσ
  parent_mem_faces := fun _ hF => hF
  sub_parent := fun _ _ h => h
  cell_subset := fun _ _ => subset_rfl

/-- **Refinements compose.** This is what turns `lem:refinement-compatibility` from a statement
about one elementary refinement into a statement about "a finite sequence of elementary
refinements": a consumer that builds its stages one operation at a time iterates this. -/
theorem trans (h' : R''.Refines R' par') (h : R'.Refines R par) : R''.Refines R (par ∘ par') where
  parent_mem_cells := fun _ hσ => h.parent_mem_cells (h'.parent_mem_cells hσ)
  parent_mem_faces := fun _ hF => h.parent_mem_faces (h'.parent_mem_faces hF)
  sub_parent := fun _ _ hst => h.sub_parent (h'.sub_parent hst)
  cell_subset := fun _ hσ => (h'.cell_subset hσ).trans (h.cell_subset (h'.parent_mem_cells hσ))

/-- The closed cells refine along with the open ones. -/
theorem closure_cell_subset (h : R'.Refines R par) {σ : γ} (hσ : σ ∈ S'.cells) :
    closure (R'.cell σ) ⊆ closure (R.cell (par σ)) :=
  closure_mono (h.cell_subset hσ)

/-- **`lem:refinement-compatibility`(a)**: the parent of the carrier of `x` at the finer stage is
its carrier at the coarser stage. -/
theorem parent_carrier [Nonempty γ] (href : R'.Refines R par) (h : R.IsCellDecomposition D)
    (h' : R'.IsCellDecomposition D') {x : Plane} (hx : x ∈ D') :
    par (R'.carrier x) = R.carrier x :=
  (h.carrier_eq (href.parent_mem_cells (h'.mem_cells_carrier hx))
    (href.cell_subset (h'.mem_cells_carrier hx) (h'.mem_cell_carrier hx))).symm

/-- **`lem:refinement-compatibility`(b)**, the cell-star inclusion: once a star is small it stays
small. -/
theorem star_subset (href : R'.Refines R par) (hS' : S'.CombInvariants) {σ : γ} :
    R'.star σ ⊆ R.star (par σ) := by
  intro y hy
  obtain ⟨τ, hτ, hyτ⟩ := mem_star_iff.1 hy
  exact closure_cell_subset_star (href.sub_parent hτ)
    (href.closure_cell_subset (hS'.sub_mem_right hτ) hyτ)

/-- **`lem:refinement-compatibility`(b)**, pointwise: closed stars of a fixed point are monotone
under refinement. -/
theorem star_carrier_subset [Nonempty γ] (href : R'.Refines R par) (hS' : S'.CombInvariants)
    (h : R.IsCellDecomposition D) (h' : R'.IsCellDecomposition D') {x : Plane} (hx : x ∈ D') :
    R'.star (R'.carrier x) ⊆ R.star (R.carrier x) := by
  rw [← href.parent_carrier h h' hx]
  exact href.star_subset hS'

end Refines

/-! ### Matched refinements: part (c)

Two realizations of one abstract structure are matched; a *compatible matched refinement* is a
pair of `Refines` instances sharing one parent map. That sharing **is** the blueprint's
"corresponding cells have corresponding parents": the parent map is a map of abstract names, so
there is only ever one of it. The substance is the consequence recorded here. -/

namespace Refines

variable {S' : CellStructure γ} {R₁ R₂ : S.Realization} {R₁' R₂' : S'.Realization} {par : γ → γ}
  {D₁ D₂ D₁' D₂' : Set Plane}

/-- **`lem:refinement-compatibility`(c)**: if `x` and `y` have corresponding carriers at the
finer stage — corresponding means *equal as abstract cells* — then they have corresponding
carriers at the coarser stage, and hence at every earlier stage by iteration. -/
theorem carrier_congr [Nonempty γ] (h₁ : R₁'.Refines R₁ par) (h₂ : R₂'.Refines R₂ par)
    (hd₁ : R₁.IsCellDecomposition D₁) (hd₁' : R₁'.IsCellDecomposition D₁')
    (hd₂ : R₂.IsCellDecomposition D₂) (hd₂' : R₂'.IsCellDecomposition D₂')
    {x y : Plane} (hx : x ∈ D₁') (hy : y ∈ D₂')
    (hxy : R₁'.carrier x = R₂'.carrier y) : R₁.carrier x = R₂.carrier y := by
  rw [← h₁.parent_carrier hd₁ hd₁' hx, ← h₂.parent_carrier hd₂ hd₂' hy, hxy]

/-- **The nesting the limit map runs on.** With `R₁` the source realization and `R₂` the target
one, `T_n(x) = R₂.star (R₁.carrier x)` is the closed target star of the cell corresponding to
`σ_n(x)`, and this says `T_{n+1}(x) ⊆ T_n(x)`.

Only the *source* decompositions are needed: the parent map is abstract, so the target stage
inherits the inclusion from the source carrier. -/
theorem target_star_subset [Nonempty γ] (h₁ : R₁'.Refines R₁ par) (h₂ : R₂'.Refines R₂ par)
    (hS' : S'.CombInvariants) (hd₁ : R₁.IsCellDecomposition D₁)
    (hd₁' : R₁'.IsCellDecomposition D₁') {x : Plane} (hx : x ∈ D₁') :
    R₂'.star (R₁'.carrier x) ⊆ R₂.star (R₁.carrier x) := by
  rw [← h₁.parent_carrier hd₁ hd₁' hx]
  exact h₂.star_subset hS'

end Refines

/-! ### Intersection of corresponding stars -/

/-- One direction of `lem:star-intersection`. The two realizations are realizations of the *same*
abstract structure, so "the corresponding cells" are literally `σ` and `τ` again. -/
theorem star_inter_nonempty_of_star_inter_nonempty {R₁ R₂ : S.Realization} {D₁ D₂ : Set Plane}
    (h₁ : R₁.IsCellDecomposition D₁) (h₂ : R₂.IsCellDecomposition D₂) (hS : S.CombInvariants)
    {σ τ : γ} (hne : (R₁.star σ ∩ R₁.star τ).Nonempty) : (R₂.star σ ∩ R₂.star τ).Nonempty := by
  obtain ⟨p, hpσ, hpτ⟩ := hne
  obtain ⟨α, hσα, hpα⟩ := mem_star_iff.1 hpσ
  obtain ⟨β, hτβ, hpβ⟩ := mem_star_iff.1 hpτ
  have hα : α ∈ S.cells := hS.sub_mem_right hσα
  have hβ : β ∈ S.cells := hS.sub_mem_right hτβ
  -- the carrier `ρ` of `p` in the first realization is a subcell of both `α` and `β`
  rw [h₁.closure_eq hα] at hpα
  obtain ⟨ρ, ⟨hρ, hρα⟩, hpρ⟩ := Set.mem_iUnion₂.1 hpα
  have hρβ : S.sub ρ β := h₁.sub_of_mem hρ hβ hpρ hpβ
  -- both relations are relations of the common abstract structure, so they hold on the other side
  obtain ⟨w, hw⟩ := h₂.nonempty hρ
  exact ⟨w, closure_cell_subset_star hσα (h₂.subset_closure hρ hα hρα hw),
    closure_cell_subset_star hτβ (h₂.subset_closure hρ hβ hρβ hw)⟩

/-- **`lem:star-intersection`**: corresponding stars meet on one side exactly when they meet on
the other. This is what makes the limit map injective. -/
theorem star_inter_nonempty_congr {R₁ R₂ : S.Realization} {D₁ D₂ : Set Plane}
    (h₁ : R₁.IsCellDecomposition D₁) (h₂ : R₂.IsCellDecomposition D₂) (hS : S.CombInvariants)
    {σ τ : γ} : (R₁.star σ ∩ R₁.star τ).Nonempty ↔ (R₂.star σ ∩ R₂.star τ).Nonempty :=
  ⟨star_inter_nonempty_of_star_inter_nonempty h₁ h₂ hS,
    star_inter_nonempty_of_star_inter_nonempty h₂ h₁ hS⟩

/-! ### Stars and the face mesh -/

namespace IsCellDecomposition

variable {R : S.Realization} {D : Set Plane} {σ : γ} {x y : Plane} {η : ℝ}

/-- **`lem:star-face-mesh`**, the displayed equality: a closed star is the union of the closed
2-cells incident with the cell. Every supercell is a subcell of some 2-cell by assertion (v), and
its closure is then inside that closed 2-cell. -/
theorem star_eq_faces (h : R.IsCellDecomposition D) (hS : S.CombInvariants) (hσ : σ ∈ S.cells) :
    R.star σ = ⋃ F ∈ {F | F ∈ S.faces ∧ S.sub σ F}, closure (R.cell F) := by
  refine Set.Subset.antisymm (fun y hy => ?_) ?_
  · obtain ⟨τ, hτ, hyτ⟩ := mem_star_iff.1 hy
    have hτc : τ ∈ S.cells := hS.sub_mem_right hτ
    obtain ⟨F, hF, hτF⟩ := hS.mem_face hτc
    have hFc : F ∈ S.cells := S.mem_cells_of_mem_faces hF
    refine Set.mem_iUnion₂.2 ⟨F, ⟨hF, h.sub_trans hσ hτc hFc hτ hτF⟩, ?_⟩
    exact closure_minimal (h.subset_closure hτc hFc hτF) isClosed_closure hyτ
  · exact Set.iUnion₂_subset fun _ hF => closure_cell_subset_star hF.2

/-- Every closed 2-cell incident with `σ` contains every point of the open cell `σ`. -/
theorem mem_closure_face (h : R.IsCellDecomposition D) {F : γ} (hσ : σ ∈ S.cells)
    (hF : F ∈ S.faces) (hsub : S.sub σ F) (hx : x ∈ R.cell σ) : x ∈ closure (R.cell F) :=
  h.subset_closure hσ (S.mem_cells_of_mem_faces hF) hsub hx

/-- Every point of the star of `σ` is within `η` of every point of the open cell `σ`, when the
closed 2-cells incident with `σ` all have diameter at most `η`. -/
theorem dist_le_of_mem_star (h : R.IsCellDecomposition D) (hS : S.CombInvariants)
    (hD : IsBounded D) (hσ : σ ∈ S.cells)
    (hdiam : ∀ ⦃F⦄, F ∈ S.faces → S.sub σ F → diam (closure (R.cell F)) ≤ η)
    (hx : x ∈ R.cell σ) (hy : y ∈ R.star σ) : dist x y ≤ η := by
  rw [h.star_eq_faces hS hσ] at hy
  obtain ⟨F, ⟨hF, hsub⟩, hyF⟩ := Set.mem_iUnion₂.1 hy
  have hbdd : IsBounded (closure (R.cell F)) :=
    (hD.subset (h.cell_subset_domain (S.mem_cells_of_mem_faces hF))).closure
  exact le_trans (dist_le_diam_of_mem hbdd (h.mem_closure_face hσ hF hsub hx) hyF) (hdiam hF hsub)

/-- **`lem:star-face-mesh`(a)**, in its non-strict form: a mesh bound on the closed 2-cells
incident with a cell doubles to a bound on the diameter of its star. -/
theorem diam_star_le (h : R.IsCellDecomposition D) (hS : S.CombInvariants) (hD : IsBounded D)
    (hσ : σ ∈ S.cells)
    (hdiam : ∀ ⦃F⦄, F ∈ S.faces → S.sub σ F → diam (closure (R.cell F)) ≤ η) :
    diam (R.star σ) ≤ 2 * η := by
  obtain ⟨x, hx⟩ := h.nonempty hσ
  obtain ⟨F, hF, hσF⟩ := hS.mem_face hσ
  have hη : 0 ≤ η := le_trans diam_nonneg (hdiam hF hσF)
  refine diam_le_of_forall_dist_le (by linarith) fun y hy z hz => ?_
  have hxy : dist x y ≤ η := h.dist_le_of_mem_star hS hD hσ hdiam hx hy
  have hxz : dist x z ≤ η := h.dist_le_of_mem_star hS hD hσ hdiam hx hz
  calc dist y z ≤ dist y x + dist x z := dist_triangle y x z
    _ = dist x y + dist x z := by rw [dist_comm y x]
    _ ≤ 2 * η := by linarith

/-- **`lem:star-face-mesh`(a)**: if every closed 2-cell incident with `σ` has diameter *strictly*
less than `η`, the star has diameter strictly less than `2η`.

Strictness costs the finiteness of the set of incident 2-cells: the bound is realised at the
largest of them, and there are finitely many. -/
theorem diam_star_lt (h : R.IsCellDecomposition D) (hS : S.CombInvariants) (hD : IsBounded D)
    (hσ : σ ∈ S.cells)
    (hdiam : ∀ ⦃F⦄, F ∈ S.faces → S.sub σ F → diam (closure (R.cell F)) < η) :
    diam (R.star σ) < 2 * η := by
  classical
  have hfin : {F | F ∈ S.faces ∧ S.sub σ F}.Finite := S.finite_faces.subset fun _ hF => hF.1
  have hne : {F | F ∈ S.faces ∧ S.sub σ F}.Nonempty := by
    obtain ⟨F, hF, hσF⟩ := hS.mem_face hσ
    exact ⟨F, hF, hσF⟩
  obtain ⟨F₀, hF₀, hmax⟩ := Finset.exists_max_image hfin.toFinset
    (fun F => diam (closure (R.cell F))) (hfin.toFinset_nonempty.2 hne)
  rw [Set.Finite.mem_toFinset] at hF₀
  have hle : diam (R.star σ) ≤ 2 * diam (closure (R.cell F₀)) :=
    h.diam_star_le hS hD hσ fun F hF hsub =>
      hmax F (Set.Finite.mem_toFinset hfin |>.2 ⟨hF, hsub⟩)
  exact lt_of_le_of_lt hle (by have := hdiam hF₀.1 hF₀.2; linarith)

/-- **`lem:star-face-mesh`(a)** at a point: the form the shrinking-stars proposition consumes. -/
theorem diam_star_carrier_lt [Nonempty γ] (h : R.IsCellDecomposition D) (hS : S.CombInvariants)
    (hD : IsBounded D) (hx : x ∈ D)
    (hdiam : ∀ ⦃F⦄, F ∈ S.faces → S.sub (R.carrier x) F → diam (closure (R.cell F)) < η) :
    diam (R.star (R.carrier x)) < 2 * η :=
  h.diam_star_lt hS hD (h.mem_cells_carrier hx) hdiam

end IsCellDecomposition

namespace Refines

variable {S' : CellStructure γ} {R : S.Realization} {R' : S'.Realization} {par : γ → γ}
  {D : Set Plane} {η : ℝ}

/-- **`lem:star-face-mesh`(b)**: a new 2-cell is contained in its parent 2-cell, so refinement
cannot increase the diameter of a 2-cell. -/
theorem diam_cell_le (href : R'.Refines R par) (h : R.IsCellDecomposition D) (hD : IsBounded D)
    {F : γ} (hF : F ∈ S'.cells) :
    diam (closure (R'.cell F)) ≤ diam (closure (R.cell (par F))) :=
  diam_mono (href.closure_cell_subset hF)
    ((hD.subset (h.cell_subset_domain (href.parent_mem_cells hF))).closure)

/-- **`lem:star-face-mesh`(b)**: refinement cannot increase the maximum diameter of the
2-cells. -/
theorem diam_cell_le_of_forall (href : R'.Refines R par) (h : R.IsCellDecomposition D)
    (hD : IsBounded D) (hdiam : ∀ ⦃F⦄, F ∈ S.faces → diam (closure (R.cell F)) ≤ η)
    {F : γ} (hF : F ∈ S'.faces) : diam (closure (R'.cell F)) ≤ η :=
  le_trans (href.diam_cell_le h hD (S'.mem_cells_of_mem_faces hF))
    (hdiam (href.parent_mem_faces hF))

end Refines

/-! ### Finite cell neighborhoods -/

/-- **The finite cell neighbourhood** of `lem:cell-neighborhood`: the complement of the union of
all closed cells that do not contain `x`. It is open, contains `x`, and its points have carriers
above the carrier of `x`. -/
def cellNbhd (R : S.Realization) (x : Plane) : Set Plane :=
  (⋃ τ ∈ {τ | τ ∈ S.cells ∧ x ∉ closure (R.cell τ)}, closure (R.cell τ))ᶜ

theorem isOpen_cellNbhd (R : S.Realization) (x : Plane) : IsOpen (R.cellNbhd x) :=
  ((S.finite_cells.subset fun _ hτ => hτ.1).isClosed_biUnion
    fun _ _ => isClosed_closure).isOpen_compl

theorem mem_cellNbhd_self (R : S.Realization) (x : Plane) : x ∈ R.cellNbhd x := by
  intro hx
  obtain ⟨τ, hτ, hxτ⟩ := Set.mem_iUnion₂.1 hx
  exact hτ.2 hxτ

theorem cellNbhd_mem_nhds (R : S.Realization) (x : Plane) : R.cellNbhd x ∈ nhds x :=
  (isOpen_cellNbhd R x).mem_nhds (mem_cellNbhd_self R x)

/-- Every closed cell that meets the neighbourhood contains `x`. -/
theorem mem_closure_of_mem_cellNbhd {R : S.Realization} {x z : Plane} {τ : γ} (hτ : τ ∈ S.cells)
    (hz : z ∈ R.cellNbhd x) (hzτ : z ∈ closure (R.cell τ)) : x ∈ closure (R.cell τ) := by
  by_contra hx
  exact hz (Set.mem_iUnion₂.2 ⟨τ, ⟨hτ, hx⟩, hzτ⟩)

namespace IsCellDecomposition

variable {R : S.Realization} {D : Set Plane} {x z : Plane}

/-- **`lem:cell-neighborhood`**, the carrier half: for `z` in the neighbourhood, the carrier of
`x` is a subcell of the carrier of `z`. -/
theorem sub_carrier_of_mem_cellNbhd [Nonempty γ] (h : R.IsCellDecomposition D) (hx : x ∈ D)
    (hz : z ∈ R.cellNbhd x) (hzD : z ∈ D) : S.sub (R.carrier x) (R.carrier z) := by
  have hxclos : x ∈ closure (R.cell (R.carrier z)) :=
    mem_closure_of_mem_cellNbhd (h.mem_cells_carrier hzD) hz
      (_root_.subset_closure (h.mem_cell_carrier hzD))
  exact h.sub_of_mem (h.mem_cells_carrier hx) (h.mem_cells_carrier hzD)
    (h.mem_cell_carrier hx) hxclos

/-- **`lem:cell-neighborhood`**: `R.cellNbhd x ∩ D` is a relative neighbourhood of `x` in the
closed domain on which the carrier of `x` is a subcell of every carrier, so that the stars there
are all contained in the star of `x`.

For the *cross-realization* form the limit map needs — `T_n(z) ⊆ T_n(x)`, the target star of the
source carrier — combine `sub_carrier_of_mem_cellNbhd` in the source realization with
`star_anti_of_sub` in the target one: the subcell relation is a relation of the common abstract
structure, so it moves between realizations without transport. -/
theorem cell_neighborhood [Nonempty γ] (h : R.IsCellDecomposition D) (hS : S.CombInvariants)
    (hx : x ∈ D) (hz : z ∈ R.cellNbhd x) (hzD : z ∈ D) :
    S.sub (R.carrier x) (R.carrier z) ∧ R.star (R.carrier z) ⊆ R.star (R.carrier x) := by
  have hsub := h.sub_carrier_of_mem_cellNbhd hx hz hzD
  exact ⟨hsub, h.star_anti_of_sub hS (h.mem_cells_carrier hx) (h.mem_cells_carrier hzD) hsub⟩

end IsCellDecomposition

/-! ### Corresponding skeleton points

The second sentence of `lem:refinement-compatibility`(c). A point of the realized skeleton lies
in an open 0-cell or an open 1-cell, and the skeleton homeomorphism carries each of those onto
the open cell of the *same abstract name*; so corresponding skeleton points have carriers that
correspond, with nothing to transport. -/

/-- The two ends of a drawn edge lie on its arc. Needed to cut the two endpoints out of the arc
on both sides of the skeleton homeomorphism at once. -/
theorem pos_pair_subset_edgeArc (R : S.Realization) {e a b : γ} (hl : S.skel.IsLink e a b) :
    ({R.pos a, R.pos b} : Set Plane) ⊆ Graph.edgeArc R.drawing e := by
  obtain ⟨-, -, hlink⟩ := R.isDrawing.edge_param (by rw [Graph.edgeSet_map]; exact hl.edge_mem)
  have h0 : R.drawing e 0 ∈ Graph.edgeArc R.drawing e := Set.mem_image_of_mem _ zero_mem_I
  have h1 : R.drawing e 1 ∈ Graph.edgeArc R.drawing e := Set.mem_image_of_mem _ one_mem_I
  have hpair : ({R.pos a, R.pos b} : Set Plane) = {R.drawing e 0, R.drawing e 1} := by
    rcases (hl.map R.pos).eq_and_eq_or_eq_and_eq hlink with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb]
    · rw [ha, hb]; exact Set.pair_comm _ _
  rw [hpair]
  rintro z (rfl | rfl)
  exacts [h0, h1]

end Realization

namespace SkeletonHomeo

variable {R₁ R₂ : S.Realization} {D₁ D₂ : Set Plane} {σ : γ} {x : Plane}

/-- **The skeleton homeomorphism carries open skeleton cells onto open skeleton cells** of the
same abstract name. For a 0-cell this is `pos_apply`; for a 1-cell it is `edgeArc_image` with the
two endpoints removed from both sides, which is legitimate because `g` is injective on the
skeleton. -/
theorem image_cell (g : SkeletonHomeo R₁ R₂) (hσ : σ ∈ V(S.skel) ∪ E(S.skel)) :
    g.toFun '' R₁.cell σ = R₂.cell σ := by
  rcases hσ with hv | he
  · rw [R₁.cell_vertex hv, R₂.cell_vertex hv, Set.image_singleton, g.pos_apply hv]
  · obtain ⟨a, b, hl⟩ := Graph.exists_isLink_of_mem_edgeSet he
    have harc : Graph.edgeArc R₁.drawing σ ⊆ R₁.skeletonSet :=
      Graph.edgeArc_subset_pointSet (by rw [Realization.edgeSet_graph]; exact he)
    rw [R₁.cell_edge hl, R₂.cell_edge hl,
      (g.injOn.mono harc).image_sdiff_subset (R₁.pos_pair_subset_edgeArc hl),
      g.edgeArc_image he, Set.image_pair, g.pos_apply hl.left_mem, g.pos_apply hl.right_mem]

/-- **`lem:refinement-compatibility`(c)**, the skeleton clause: corresponding skeleton points
have corresponding carriers — the same abstract cell on both sides. -/
theorem carrier_congr [Nonempty γ] (g : SkeletonHomeo R₁ R₂) (h₁ : R₁.IsCellDecomposition D₁)
    (h₂ : R₂.IsCellDecomposition D₂) (hσ : σ ∈ V(S.skel) ∪ E(S.skel)) (hx : x ∈ R₁.cell σ) :
    R₂.carrier (g.toFun x) = R₁.carrier x := by
  have hcells : σ ∈ S.cells := by
    rcases hσ with hv | he
    exacts [S.mem_cells_of_mem_vertexSet hv, S.mem_cells_of_mem_edgeSet he]
  have hgx : g.toFun x ∈ R₂.cell σ := by
    rw [← g.image_cell hσ]; exact Set.mem_image_of_mem _ hx
  rw [h₁.carrier_eq hcells hx, h₂.carrier_eq hcells hgx]

end SkeletonHomeo

/-! ### The two elementary operations produce refinements

Both operations have the same shape: a single cell `c` is replaced by a set `N` of fresh cells,
and the parent map sends `N` to `c` and fixes everything else. `refines_of_elementary` proves the
geometric clause of `Refines` from that shape alone — the fresh cells must land inside `c`,
because any other cell of the old stage survives and is unmoved, and open cells of one stage are
disjoint. -/

variable {S' : CellStructure γ} {R : S.Realization} {R' : S'.Realization} {par : γ → γ}
  {c : γ} {N : Set γ} {D : Set Plane}

/-- **The shape shared by the two elementary operations.** Given that the refined cells are the
old ones minus `c` together with the fresh set `N`, that `par` collapses `N` to `c` and fixes old
cells, and that both stages decompose the *same* closed domain with the surviving cells unmoved,
the refined realization refines the old one. -/
theorem refines_of_elementary (hc : c ∈ S.cells) (hcells : S'.cells = (S.cells \ {c}) ∪ N)
    (hfresh : ∀ ⦃σ⦄, σ ∈ N → σ ∉ S.cells) (hpar_new : ∀ ⦃σ⦄, σ ∈ N → par σ = c)
    (hpar_old : ∀ ⦃σ⦄, σ ∈ S.cells → par σ = σ)
    (hfaces : ∀ ⦃F⦄, F ∈ S'.faces → par F ∈ S.faces)
    (hsub : ∀ ⦃σ τ⦄, S'.sub σ τ → S.sub (par σ) (par τ))
    (hcell_eq : ∀ ⦃σ⦄, σ ∈ S.cells → σ ≠ c → R'.cell σ = R.cell σ)
    (h : R.IsCellDecomposition D) (h' : R'.IsCellDecomposition D) : R'.Refines R par where
  parent_mem_cells := by
    intro σ hσ
    rw [hcells] at hσ
    rcases hσ with ⟨hσc, -⟩ | hσN
    · rw [hpar_old hσc]; exact hσc
    · rw [hpar_new hσN]; exact hc
  parent_mem_faces := hfaces
  sub_parent := hsub
  cell_subset := by
    intro σ hσ
    have hσ' := hσ
    rw [hcells] at hσ'
    rcases hσ' with ⟨hσc, hσne⟩ | hσN
    · rw [hpar_old hσc, hcell_eq hσc hσne]
    · rw [hpar_new hσN]
      intro w hw
      -- `w` lies in the old open cell of some old cell `ρ`; every old cell but `c` survives
      -- unmoved, and open cells of the refined stage are disjoint, so `ρ = c`.
      obtain ⟨ρ, hρ, hwρ⟩ := h.exists_cell (h'.cell_subset_domain hσ hw)
      by_cases hρc : ρ = c
      · exact hρc ▸ hwρ
      · have hρ' : ρ ∈ S'.cells := by rw [hcells]; exact Or.inl ⟨hρ, hρc⟩
        have hne : σ ≠ ρ := by rintro rfl; exact hfresh hσN hρ
        have hwρ' : w ∈ R'.cell ρ := by rw [hcell_eq hρ hρc]; exact hwρ
        exact absurd hwρ' (Set.disjoint_left.1 (h'.disjoint hσ hρ' hne) hw)

namespace SubdivData

variable {d : S.SubdivData}

/-- **An edge subdivision is a refinement.** `SubdivData.IsRefinement` already carries everything
the geometric clause needs, so no cell decomposition is required here. -/
theorem IsRefinement.refines (hS : S.CombInvariants) {R : S.Realization}
    {R' : (S.subdivideEdge d).Realization} (href : d.IsRefinement R R') :
    R'.Refines R d.parent where
  parent_mem_cells := by
    intro σ hσ
    rw [subdivideEdge_cells] at hσ
    rcases hσ with ⟨hσc, -⟩ | hσN
    · rw [d.parent_of_mem_cells hσc]; exact hσc
    · rw [d.parent_of_mem_newCells hσN]; exact d.edge_mem_cells
  parent_mem_faces := by
    intro F hF
    rw [subdivideEdge_faces] at hF
    rw [d.parent_of_mem_cells (S.mem_cells_of_mem_faces hF)]
    exact hF
  sub_parent := fun _ _ h => d.sub_parent hS h
  cell_subset := by
    intro σ hσ
    rw [subdivideEdge_cells] at hσ
    rcases hσ with ⟨hσc, hσe⟩ | hσN
    · rw [d.parent_of_mem_cells hσc, href.cell_eq hσc hσe]
    · rw [d.parent_of_mem_newCells hσN]; exact href.cell_subset_edge hσN

end SubdivData

namespace SplitData

variable {d : S.SplitData}

/-- **A 2-cell split is a refinement.** The geometric input is assertion (i) at the refined stage
together with "the split leaves the other cells where they were"; both are supplied by the
consumer, since the split analogue of `SubdivData.IsRefinement` is not yet on `main`. -/
theorem refines (hS : S.CombInvariants) {R : S.Realization}
    {R' : (S.splitFace d).Realization} {D : Set Plane} (h : R.IsCellDecomposition D)
    (h' : R'.IsCellDecomposition D)
    (hcell_eq : ∀ ⦃σ⦄, σ ∈ S.cells → σ ≠ d.face → R'.cell σ = R.cell σ) :
    R'.Refines R d.parent := by
  refine refines_of_elementary d.face_mem_cells (splitFace_cells d)
    (fun _ hσ => notMem_cells_of_mem_newCells hσ) (fun _ hσ => d.parent_of_mem_newCells hσ)
    (fun _ hσ => d.parent_of_mem_cells hσ) ?_ (fun _ _ h => d.sub_parent hS h) hcell_eq h h'
  intro F hF
  rw [splitFace_faces] at hF
  rcases hF with rfl | rfl | ⟨hFc, -⟩
  · rw [d.parent_of_mem_newCells d.face₁_mem_newCells]; exact d.face_mem
  · rw [d.parent_of_mem_newCells d.face₂_mem_newCells]; exact d.face_mem
  · rw [d.parent_of_mem_cells (S.mem_cells_of_mem_faces hFc)]; exact hFc

end SplitData

/-! ### The interface, exercised

The limit homeomorphism opens with: "the sets `T_n(x)` are nonempty and compact … the cell-star
inclusion gives `T_{n+1}(x) ⊆ T_n(x)` … their diameters tend to zero … by
`lem:nested-compact` their intersection is one point". This anonymous example is a machine-checked
statement that the four facts that sentence needs come out of this module for an *abstract*
nested sequence: nothing below mentions how the stages were built, and the mesh hypothesis is
read in the target realization while the carrier is read in the source one. -/
example {γ : Type*} [Nonempty γ] (St : ℕ → CellStructure γ)
    (R : ∀ n, (St n).Realization) (R' : ∀ n, (St n).Realization)
    (par : ℕ → γ → γ) (D D' : Set Plane) (hD' : IsBounded D')
    (hd : ∀ n, (R n).IsCellDecomposition D) (hd' : ∀ n, (R' n).IsCellDecomposition D')
    (hcomb : ∀ n, (St n).CombInvariants)
    (href : ∀ n, (R (n + 1)).Refines (R n) (par n))
    (href' : ∀ n, (R' (n + 1)).Refines (R' n) (par n))
    (η : ℕ → ℝ) (x : Plane) (hx : x ∈ D)
    (hmesh : ∀ n, ∀ ⦃F : γ⦄, F ∈ (St n).faces → (St n).sub ((R n).carrier x) F →
      diam (closure ((R' n).cell F)) < η n) :
    (∀ n, (R' (n + 1)).star ((R (n + 1)).carrier x) ⊆ (R' n).star ((R n).carrier x)) ∧
      (∀ n, ((R' n).star ((R n).carrier x)).Nonempty) ∧
      (∀ n, IsCompact ((R' n).star ((R n).carrier x))) ∧
      (∀ n, diam ((R' n).star ((R n).carrier x)) < 2 * η n) :=
  ⟨fun n => (href n).target_star_subset (href' n) (hcomb (n + 1)) (hd n) (hd (n + 1)) hx,
    fun n => (hd' n).star_nonempty ((hd n).mem_cells_carrier hx),
    fun n => (hd' n).isCompact_star (hcomb n) hD',
    fun n => (hd' n).diam_star_lt (hcomb n) hD' ((hd n).mem_cells_carrier hx) (hmesh n)⟩

end CellStructure

end Schoenflies

end

-- Schoenflies.SimpleArc
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/



/-!
# Simple polygonal arcs

`Schoenflies/PolyPath.lean` joins two points of a region by a polygonal *path* — a vertex list
whose carrier stays inside the region. A path may cross itself, so it is not an arc. This
module supplies the missing half of Lemma 1.1 and, with it, Lemma 1.2, by running the
blueprint's recipe: *subdivide at all intersections, delete duplicate subsegments, and take a
simple path in the resulting finite graph.*

The three steps are already available.

* Subdividing and deduplicating is `Schoenflies.overlayGraph`: a finite list of nondegenerate
  segments becomes a finite plane graph whose point set is exactly their union
  (`Schoenflies.overlayGraph_pointSet`).
* A simple path in that graph is `Graph.IsPath`, produced by `Graph.Reaches.exists_isPath`.
* Its realisation is an arc between its ends, by `Graph.IsDrawing.path_isArcBetween`.

## What actually has to be proved here

Two things, and neither is in the list above.

**The graph is connected when the union is.** The overlay is built from geometry, so nothing
so far says that two points joined *in the plane* are joined *along edges*. The argument is a
clopen one: for a vertex `a`, the points carried by the edges the walk relation can reach from
`a` form a compact set, the points carried by the other edges form another, the two are
disjoint — a common point would be a vertex incident with edges from both classes, by the
drawing condition — and together they are the whole union. Preconnectedness then forces the
second class to carry nothing.

**The realisation of a path is `poly` of a vertex list.** `Graph.IsDrawing.path_isArcBetween`
delivers `Graph.edgesCover`, a union of edge arcs with no order in it, while `IsPolygonal` and
every polygonal consumer downstream want a vertex list. `Schoenflies.exists_poly_eq_edgesCover`
recovers one by induction along the walk. Its statement returns the list, not the bare
existence of *some* polygonal set, so a consumer that needs the vertices — the redrawing
argument does — still has them.

Both endpoints have to be vertices of the overlay, which is arranged by putting them on the
list of cut points: `EndsAreCut` and `MeetsAreCut` only ask that certain points *occur* in
that list, so lengthening it is free.

## Blueprint

* `Schoenflies.segsOf`, `Schoenflies.cover_segsOf` — a vertex list read as a list of
  nondegenerate segments, the input format the overlay wants.
* `Schoenflies.overlayGraph_reaches` — the overlay graph of a connected union is connected.
* `Schoenflies.exists_simple_poly_of_cover` — Lemma 1.2 (finite polygonal unions), for a union
  given as a finite list of nondegenerate segments.
* `Schoenflies.exists_simple_poly_of_poly`, `Schoenflies.exists_simple_poly_of_isPolygonal` —
  Lemma 1.2 for a set presented as a polygonal carrier.
* `Schoenflies.exists_simple_poly_of_biUnion`, `Schoenflies.exists_simple_poly_of_union` —
  Lemma 1.2 as the blueprint states it, for a finite union of polygonal sets.
* `Schoenflies.exists_simple_poly_of_isPreconnected`,
  `Schoenflies.exists_simple_arc_of_isPreconnected` — Lemma 1.1 (polygonal connectedness), in
  full: any two points of a region are joined in it by a *simple* polygonal arc.

## Two lemmas that belong elsewhere

`Schoenflies.cover_flatMap_list` generalises `Schoenflies.cover_flatMap` to an arbitrary index
list and belongs beside it in `Schoenflies/Subdivide.lean`; `Schoenflies.subset_of_finite_diff`
is a general fact about preconnected sets. Both are here only because their homes are on
`main`.
-/

open Metric Set
open scoped Graph

namespace Schoenflies

variable {pieces : List Piece} {points : List Plane} {Ω : Set Plane} {a b x y : Plane}

/-! ### One more shape of `poly`

`poly_cons_cons` peels a segment off a list of length at least two. The overlay's induction
peels one off a list known only to be nonempty, so it needs the head as a term rather than as
a pattern. -/

/-- Prepending a vertex to a nonempty list adds the segment to its head. -/
theorem poly_cons_of_ne_nil {vs : List Plane} (h : vs ≠ []) (u : Plane) :
    poly (u :: vs) = segment ℝ u (vs.head h) ∪ poly vs := by
  match vs, h with
  | _ :: _, _ => rfl

/-! ### The segments of a vertex list

`poly` is a *chain*: consecutive vertices, with repetitions allowed. The overlay takes a list
of pieces and insists that each be nondegenerate, so a repetition has to be dropped rather
than passed on. Dropping one is harmless — a degenerate segment is a single point, and that
point is an end of the neighbouring segment — except when the whole chain degenerates to a
point, which is the second disjunct of `cover_segsOf`. -/

open scoped Classical in
/-- The nondegenerate segments of a polygonal chain, in order. A repeated vertex contributes
nothing. -/
noncomputable def segsOf : List Plane → List Piece
  | [] => []
  | [_] => []
  | u :: v :: rest => if u = v then segsOf (v :: rest) else (u, v) :: segsOf (v :: rest)

@[simp] theorem segsOf_nil : segsOf [] = [] := rfl

@[simp] theorem segsOf_singleton (v : Plane) : segsOf [v] = [] := rfl

open scoped Classical in
theorem segsOf_cons_cons (u v : Plane) (rest : List Plane) :
    segsOf (u :: v :: rest) =
      if u = v then segsOf (v :: rest) else (u, v) :: segsOf (v :: rest) := rfl

/-- Every segment produced is nondegenerate — which is the whole point of the definition. -/
theorem segsOf_nondeg (vs : List Plane) : ∀ P ∈ segsOf vs, P.Nondeg := by
  classical
  induction vs with
  | nil => simp
  | cons u tl ih =>
    match tl, ih with
    | [], _ => simp
    | v :: rest, ih =>
      rw [segsOf_cons_cons]
      split_ifs with huv
      · exact ih
      · intro P hP
        rcases List.mem_cons.1 hP with rfl | hP
        · exact huv
        · exact ih P hP

/-- The segments of a chain occupy the chain — unless the chain has collapsed to a point (or
to nothing), in which case there are no segments at all. -/
theorem cover_segsOf (vs : List Plane) :
    cover (segsOf vs) = poly vs ∨ (segsOf vs = [] ∧ (poly vs).Subsingleton) := by
  classical
  induction vs with
  | nil => exact Or.inr ⟨rfl, by simp⟩
  | cons u tl ih =>
    match tl, ih with
    | [], _ => exact Or.inr ⟨rfl, by simp [Set.Subsingleton]⟩
    | v :: rest, ih =>
      rw [segsOf_cons_cons, poly_cons_cons]
      by_cases huv : u = v
      · -- A repeated vertex contributes the point `u`, which the rest of the chain already
        -- holds.
        subst huv
        rw [if_pos rfl, segment_same]
        have hmem : u ∈ poly (u :: rest) := mem_poly_of_mem (List.mem_cons_self ..)
        rcases ih with h | ⟨h1, h2⟩
        · exact Or.inl (by rw [h, union_eq_self_of_subset_left (singleton_subset_iff.2 hmem)])
        · refine Or.inr ⟨h1, ?_⟩
          rw [union_eq_self_of_subset_left (singleton_subset_iff.2 hmem)]
          exact h2
      · rw [if_neg huv, cover_cons]
        refine Or.inl ?_
        rcases ih with h | ⟨h1, h2⟩
        · rw [h]; rfl
        · -- The rest of the chain is the single point `v`, already an end of the new segment.
          rw [h1, cover_nil, union_empty,
            h2.eq_singleton_of_mem (mem_poly_of_mem (List.mem_cons_self ..)),
            union_eq_self_of_subset_right (singleton_subset_iff.2 (right_mem_segment ℝ u v))]
          rfl

/-- When a chain carries two distinct points it has not collapsed, so its segments occupy
exactly it. -/
theorem cover_segsOf_eq {vs : List Plane} (ha : a ∈ poly vs) (hb : b ∈ poly vs)
    (hab : a ≠ b) : cover (segsOf vs) = poly vs := by
  rcases cover_segsOf vs with h | ⟨-, h⟩
  · exact h
  · exact absurd (h ha hb) hab

/-! ### The realisation of a walk is a polygonal chain

`Graph.edgesCover` is a union with no order in it. The walk supplies the order, and the
induction reads the vertex list off it. -/

/-- **The realisation of a nonempty walk of the overlay graph is the carrier of a vertex
list**, running from the walk's source to its target.

The list is returned rather than an unnamed polygonal set: the consumers of Lemma 1.1 that
overlay the arc with something else need its vertices. -/
theorem exists_poly_eq_edgesCover {u v : Plane} {W : List Piece}
    (hW : (overlayGraph pieces points).IsWalk u W v) (hne : W ≠ []) :
    ∃ vs : List Plane, ∃ h : vs ≠ [], vs.head h = u ∧ vs.getLast h = v ∧
      poly vs = Graph.edgesCover segmentDrawing W := by
  induction hW with
  | nil => exact absurd rfl hne
  | @cons u w v e W hl hW ih =>
    -- The edge's arc is the segment from the source to the waypoint, in whichever order the
    -- edge names its ends.
    have hedge : Graph.edgeArc segmentDrawing e = segment ℝ u w := by
      rw [edgeArc_segmentDrawing]
      rcases (overlayGraph_isLink.1 hl).2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact segment_symm ℝ _ _
    rcases eq_or_ne W [] with rfl | hWne
    · have hwv : w = v := hW.eq_of_nil
      subst hwv
      refine ⟨[u, w], by simp, rfl, by simp, ?_⟩
      rw [poly_pair, Graph.edgesCover_cons, Graph.edgesCover_nil, union_empty, hedge]
    · obtain ⟨vs, hvs, hhead, hlast, hpoly⟩ := ih hWne
      refine ⟨u :: vs, by simp, rfl, ?_, ?_⟩
      · rw [List.getLast_cons hvs]; exact hlast
      · rw [poly_cons_of_ne_nil hvs, hhead, hpoly, Graph.edgesCover_cons, hedge]

/-! ### The overlay graph of a connected union is connected

Nothing built so far relates the plane topology of the union to the walk relation of the
graph. This is where they meet. -/

/-- Both ends of an edge reach the same vertices. -/
theorem overlayGraph_reaches_end {P : Piece} (hP : P ∈ overlayPieces pieces points)
    (hz : x = P.1 ∨ x = P.2) :
    (overlayGraph pieces points).Reaches a P.1 ↔ (overlayGraph pieces points).Reaches a x := by
  have hlink : (overlayGraph pieces points).IsLink P P.1 P.2 :=
    overlayGraph_isLink.2 ⟨hP, Or.inl ⟨rfl, rfl⟩⟩
  rcases hz with rfl | rfl
  · exact Iff.rfl
  · exact ⟨fun h => h.trans (Graph.Reaches.of_isLink hlink),
      fun h => h.trans (Graph.Reaches.of_isLink hlink).symm⟩

/-- A cut point on the union is a vertex: it lies on some edge, and a cut point is interior to
no edge, so it is one of that edge's two ends. -/
theorem overlayGraph_mem_vertexSet_of_mem_cover (hnd : ∀ P ∈ pieces, P.Nondeg)
    (hxp : x ∈ points) (hx : x ∈ cover pieces) : x ∈ V(overlayGraph pieces points) := by
  rw [← overlayPieces_cover pieces points] at hx
  simp only [cover, mem_iUnion, exists_prop] at hx
  obtain ⟨P, hP, hxP⟩ := hx
  have hint : x ∉ P.interior := overlayPieces_avoids hnd x hxp P hP
  refine ⟨P, hP, ?_⟩
  by_contra hcon
  push Not at hcon
  exact hint (mem_openSegment_of_ne_left_right (Ne.symm hcon.1) (Ne.symm hcon.2) hxP)

/-- **The overlay graph of a connected union is connected**, in the form the construction
needs: any vertex reaches any other.

The proof is a clopen argument in the plane. Split the edges into those whose ends the walk
relation reaches from `a` and those it does not; each class carries a compact set, the two
carried sets cover the union, and they are disjoint — a common point would, by the drawing
condition, be a vertex incident with an edge of each class, and incidence is reachability.
Preconnectedness then leaves the second class carrying nothing. -/
theorem overlayGraph_reaches (hnd : ∀ P ∈ pieces, P.Nondeg)
    (hconn : IsPreconnected (cover pieces))
    (hEnds : EndsAreCut pieces points) (hMeets : MeetsAreCut pieces points)
    (hap : a ∈ points) (hbp : b ∈ points) (ha : a ∈ cover pieces) (hb : b ∈ cover pieces) :
    (overlayGraph pieces points).Reaches a b := by
  classical
  have hdraw : Graph.IsDrawing (overlayGraph pieces points) segmentDrawing :=
    overlayGraph_isDrawing pieces points hnd hEnds hMeets
  have haV : a ∈ V(overlayGraph pieces points) :=
    overlayGraph_mem_vertexSet_of_mem_cover hnd hap ha
  have hbV : b ∈ V(overlayGraph pieces points) :=
    overlayGraph_mem_vertexSet_of_mem_cover hnd hbp hb
  -- Every edge carries a link between its two ends; this is the only fact about the graph
  -- used below beyond the drawing condition.
  have hlink : ∀ P ∈ overlayPieces pieces points,
      (overlayGraph pieces points).IsLink P P.1 P.2 := fun P hP =>
    overlayGraph_isLink.2 ⟨hP, Or.inl ⟨rfl, rfl⟩⟩
  -- The two classes of edges, and the point sets they carry.
  set S : Set Plane :=
    ⋃ P ∈ {P | P ∈ overlayPieces pieces points ∧
      (overlayGraph pieces points).Reaches a P.1}, P.seg with hS
  set T : Set Plane :=
    ⋃ P ∈ {P | P ∈ overlayPieces pieces points ∧
      ¬ (overlayGraph pieces points).Reaches a P.1}, P.seg with hT
  have hSclosed : IsClosed S :=
    ((Set.Finite.subset (overlayPieces pieces points).finite_toSet
      fun _ hP => hP.1).isCompact_biUnion fun P _ => isCompact_segment P.1 P.2).isClosed
  have hTclosed : IsClosed T :=
    ((Set.Finite.subset (overlayPieces pieces points).finite_toSet
      fun _ hP => hP.1).isCompact_biUnion fun P _ => isCompact_segment P.1 P.2).isClosed
  -- The two classes carry the whole union between them.
  have hunion : ∀ z ∈ cover pieces, z ∈ S ∨ z ∈ T := by
    intro z hz
    rw [← overlayPieces_cover pieces points] at hz
    simp only [cover, mem_iUnion, exists_prop] at hz
    obtain ⟨P, hP, hzP⟩ := hz
    by_cases hr : (overlayGraph pieces points).Reaches a P.1
    · exact Or.inl (mem_biUnion (show P ∈ _ from ⟨hP, hr⟩) hzP)
    · exact Or.inr (mem_biUnion (show P ∈ _ from ⟨hP, hr⟩) hzP)
  -- And they carry disjoint sets: a common point is a vertex incident with an edge of each.
  have hdisj : ∀ z, z ∈ S → z ∈ T → False := by
    intro z hzS hzT
    simp only [hS, hT, mem_iUnion, mem_setOf_eq, exists_prop] at hzS hzT
    obtain ⟨P, ⟨hP, hPr⟩, hzP⟩ := hzS
    obtain ⟨Q, ⟨hQ, hQr⟩, hzQ⟩ := hzT
    have hPQ : P ≠ Q := by rintro rfl; exact hQr hPr
    obtain ⟨-, hincP, hincQ⟩ := hdraw.edge_inter (overlayGraph_mem_edgeSet.2 hP)
      (overlayGraph_mem_edgeSet.2 hQ) hPQ
      (by rwa [edgeArc_segmentDrawing]) (by rwa [edgeArc_segmentDrawing])
    have hzendP : z = P.1 ∨ z = P.2 := hincP.eq_or_eq_of_isLink (hlink P hP)
    have hzendQ : z = Q.1 ∨ z = Q.2 := hincQ.eq_or_eq_of_isLink (hlink Q hQ)
    exact hQr ((overlayGraph_reaches_end hQ hzendQ).2
      ((overlayGraph_reaches_end hP hzendP).1 hPr))
  -- `a` is carried by the reachable class, so that class is nonempty.
  have haS : a ∈ S := by
    obtain ⟨P, hP, hend⟩ := id haV
    refine mem_biUnion (show P ∈ _ from
      ⟨hP, (overlayGraph_reaches_end hP hend).2 (Graph.Reaches.refl haV)⟩) ?_
    rcases hend with rfl | rfl
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  -- Preconnectedness: the far class carries nothing that the union contains.
  have hbS : b ∈ S := by
    by_contra hbnot
    have hbT : b ∈ T := (hunion b hb).resolve_left hbnot
    have hsub : cover pieces ⊆ Tᶜ ∪ Sᶜ := by
      intro w hw
      rcases hunion w hw with h | h
      · exact Or.inl fun h' => hdisj w h h'
      · exact Or.inr fun h' => hdisj w h' h
    obtain ⟨z, hzc, hzT, hzS⟩ := hconn Tᶜ Sᶜ hTclosed.isOpen_compl hSclosed.isOpen_compl
      hsub ⟨a, ha, fun h => hdisj a haS h⟩ ⟨b, hb, fun h => hdisj b h hbT⟩
    exact (hunion z hzc).elim hzS hzT
  -- `b` is a vertex on an edge of the reachable class, hence an end of it.
  simp only [hS, mem_iUnion, mem_setOf_eq, exists_prop] at hbS
  obtain ⟨P, ⟨hP, hPr⟩, hbP⟩ := hbS
  have hbend : b = P.1 ∨ b = P.2 :=
    hdraw.vertex_mem_edgeArc (hlink P hP) hbV (by rwa [edgeArc_segmentDrawing])
  exact (overlayGraph_reaches_end hP hbend).1 hPr

/-! ### Lemma 1.2, and then Lemma 1.1 -/

/-- **Lemma 1.2 (finite polygonal unions).** If a finite union of nondegenerate segments is
connected, any two distinct points of it are joined inside it by a *simple* polygonal arc.

The arc is returned as a vertex list, not merely as a set: the consumers that overlay it with
another polygonal object need its vertices, and an existential over sets would not give them
back. -/
theorem exists_simple_poly_of_cover (hnd : ∀ P ∈ pieces, P.Nondeg)
    (hconn : IsPreconnected (cover pieces)) (hab : a ≠ b)
    (ha : a ∈ cover pieces) (hb : b ∈ cover pieces) :
    ∃ vs : List Plane, ∃ h : vs ≠ [], vs.head h = a ∧ vs.getLast h = b ∧
      poly vs ⊆ cover pieces ∧ IsArcBetween (poly vs) a b := by
  classical
  -- Put the two endpoints on the cut list, so that they become vertices of the overlay. The
  -- two cut conditions ask only that certain points occur in the list, so this is free.
  obtain ⟨pts₀, hEnds₀, hMeets₀⟩ := exists_cut_points pieces
  set pts : List Plane := a :: b :: pts₀ with hpts
  have hEnds : EndsAreCut pieces pts := fun P hP z hz => by
    simp [hpts, hEnds₀ P hP z hz]
  have hMeets : MeetsAreCut pieces pts := by
    intro P hP Q hQ hPQ hne
    obtain ⟨u, v, huv, hu, hv⟩ := hMeets₀ P hP Q hQ hPQ hne
    exact ⟨u, v, huv, by simp [hpts, hu], by simp [hpts, hv]⟩
  have hdraw : Graph.IsDrawing (overlayGraph pieces pts) segmentDrawing :=
    overlayGraph_isDrawing pieces pts hnd hEnds hMeets
  -- A walk from `a` to `b`, thinned to a path.
  have hreach : (overlayGraph pieces pts).Reaches a b :=
    overlayGraph_reaches hnd hconn hEnds hMeets (by simp [hpts]) (by simp [hpts]) ha hb
  obtain ⟨W, hpath⟩ := hreach.exists_isPath
  have hWne : W ≠ [] := by
    rintro rfl
    exact hab hpath.isWalk.eq_of_nil
  -- Its realisation is an arc, and it is the carrier of a vertex list.
  have harc : IsArcBetween (Graph.edgesCover segmentDrawing W) a b :=
    hdraw.path_isArcBetween hpath hWne
  obtain ⟨vs, hvs, hhead, hlast, hpoly⟩ := exists_poly_eq_edgesCover hpath.isWalk hWne
  refine ⟨vs, hvs, hhead, hlast, ?_, ?_⟩
  · rw [hpoly, ← overlayGraph_pointSet pieces pts]
    exact Graph.edgesCover_subset_pointSet fun e he => hpath.edge_mem he
  · rw [hpoly]; exact harc

/-- **Lemma 1.2**, for a set presented as a polygonal chain. -/
theorem exists_simple_poly_of_poly {vs : List Plane} (hconn : IsPreconnected (poly vs))
    (hab : a ≠ b) (ha : a ∈ poly vs) (hb : b ∈ poly vs) :
    ∃ ws : List Plane, ∃ h : ws ≠ [], ws.head h = a ∧ ws.getLast h = b ∧
      poly ws ⊆ poly vs ∧ IsArcBetween (poly ws) a b := by
  have hcov : cover (segsOf vs) = poly vs := cover_segsOf_eq ha hb hab
  have := exists_simple_poly_of_cover (segsOf_nondeg vs) (hcov ▸ hconn) hab
    (hcov ▸ ha) (hcov ▸ hb)
  rwa [hcov] at this

/-- **Lemma 1.2**, for a set given only as polygonal. -/
theorem exists_simple_poly_of_isPolygonal {A : Set Plane} (hA : IsPolygonal A)
    (hconn : IsPreconnected A) (hab : a ≠ b) (ha : a ∈ A) (hb : b ∈ A) :
    ∃ ws : List Plane, ∃ h : ws ≠ [], ws.head h = a ∧ ws.getLast h = b ∧
      poly ws ⊆ A ∧ IsArcBetween (poly ws) a b := by
  obtain ⟨vs, rfl⟩ := hA
  exact exists_simple_poly_of_poly hconn hab ha hb

/-! ### A finite union of polygonal arcs

The blueprint states Lemma 1.2 for a finite union, which `Schoenflies.cover` already is. The
only thing standing between the two readings is that a member of the union may have collapsed
to a single point, contributing no segment at all. A collapsed member is harmless: were its
point missing from the segments, it would be clopen in the union, which a connected set with
more than one point does not tolerate. -/

/-- Peeling the head off a union indexed by a list. -/
theorem biUnion_list_cons {α : Type*} (f : α → Set Plane) (x : α) (l : List α) :
    (⋃ y ∈ x :: l, f y) = f x ∪ ⋃ y ∈ l, f y := by
  ext z
  simp only [mem_iUnion, exists_prop, List.mem_cons, mem_union]
  constructor
  · rintro ⟨y, rfl | hy, hz⟩
    · exact Or.inl hz
    · exact Or.inr ⟨y, hy, hz⟩
  · rintro (hz | ⟨y, hy, hz⟩)
    · exact ⟨x, Or.inl rfl, hz⟩
    · exact ⟨y, Or.inr hy, hz⟩

/-- `Schoenflies.cover_flatMap`, over an arbitrary index list rather than a list of pieces.
Belongs beside it in `Schoenflies/Subdivide.lean`; it is here because that module is on
`main`. -/
theorem cover_flatMap_list {α : Type*} (f : α → List Piece) (l : List α) :
    cover (l.flatMap f) = ⋃ x ∈ l, cover (f x) := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.flatMap_cons, cover_append, ih, biUnion_list_cons]

/-- A preconnected set with two distinct points absorbs finitely many stray points: it cannot
be a closed set together with finitely many extra points, since each extra point would be
clopen in it. -/
theorem subset_of_finite_diff {U C : Set Plane} (hU : IsPreconnected U) (hC : IsClosed C)
    (hfin : (U \ C).Finite) (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b) : U ⊆ C := by
  intro z hz
  by_contra hzC
  -- `D` meets `U` in exactly `U \ {z}`, and it is closed.
  set D : Set Plane := C ∪ ((U \ C) \ {z}) with hD
  have hDclosed : IsClosed D := hC.union ((hfin.subset Set.sdiff_subset).isClosed)
  have hzD : z ∉ D := fun h => h.elim hzC fun h' => h'.2 rfl
  have hmemD : ∀ w ∈ U, w ≠ z → w ∈ D := fun w hw hwz =>
    (em (w ∈ C)).elim Or.inl fun h => Or.inr ⟨⟨hw, h⟩, hwz⟩
  -- `{z}` is clopen in `U`, so `U = {z}` — which two distinct points forbid.
  obtain ⟨w, hwU, hwD, hwz⟩ := hU Dᶜ ({z} : Set Plane)ᶜ hDclosed.isOpen_compl
    isClosed_singleton.isOpen_compl
    (fun w hw => (em (w = z)).elim (fun h => Or.inl (h ▸ hzD)) fun h => Or.inr h)
    ⟨z, hz, hzD⟩
    ((em (a = z)).elim (fun h => ⟨b, hb, fun hbz => hab (h.trans (mem_singleton_iff.1 hbz).symm)⟩)
      fun h => ⟨a, ha, h⟩)
  exact hwD (hmemD w hwU hwz)

/-- **Lemma 1.2 (finite polygonal unions).** A connected finite union of polygonal chains joins
any two of its distinct points by a simple polygonal arc inside it. -/
theorem exists_simple_poly_of_biUnion {L : List (List Plane)}
    (hconn : IsPreconnected (⋃ vs ∈ L, poly vs)) (hab : a ≠ b)
    (ha : a ∈ ⋃ vs ∈ L, poly vs) (hb : b ∈ ⋃ vs ∈ L, poly vs) :
    ∃ ws : List Plane, ∃ h : ws ≠ [], ws.head h = a ∧ ws.getLast h = b ∧
      poly ws ⊆ (⋃ vs ∈ L, poly vs) ∧ IsArcBetween (poly ws) a b := by
  classical
  have hnd : ∀ P ∈ L.flatMap segsOf, P.Nondeg := by
    intro P hP
    obtain ⟨vs, -, hPvs⟩ := List.mem_flatMap.1 hP
    exact segsOf_nondeg vs P hPvs
  have hcovsub : ∀ vs : List Plane, cover (segsOf vs) ⊆ poly vs := by
    intro vs
    rcases cover_segsOf vs with h | ⟨h, -⟩
    · exact h.subset
    · rw [h, cover_nil]; exact empty_subset _
  have hflat : cover (L.flatMap segsOf) = ⋃ vs ∈ L, cover (segsOf vs) :=
    cover_flatMap_list segsOf L
  have hsub : cover (L.flatMap segsOf) ⊆ ⋃ vs ∈ L, poly vs := by
    rw [hflat]
    exact iUnion₂_mono fun vs _ => hcovsub vs
  -- What the segments miss is finitely many collapsed members.
  have hdiff : ((⋃ vs ∈ L, poly vs) \ cover (L.flatMap segsOf)).Finite := by
    have hsmall : ∀ vs : List Plane, (poly vs \ cover (segsOf vs)).Subsingleton := by
      intro vs
      rcases cover_segsOf vs with h | ⟨-, h⟩
      · rw [h]; simp
      · exact h.anti Set.sdiff_subset
    refine (Set.Finite.biUnion L.finite_toSet
      fun vs _ => (hsmall vs).finite).subset ?_
    rintro z ⟨hzU, hzC⟩
    simp only [mem_iUnion, exists_prop] at hzU
    obtain ⟨vs, hvs, hz⟩ := hzU
    refine mem_biUnion hvs ⟨hz, fun hmem => hzC ?_⟩
    rw [hflat]
    exact mem_biUnion hvs hmem
  have hclosed : IsClosed (cover (L.flatMap segsOf)) :=
    Set.Finite.isClosed_biUnion (L.flatMap segsOf).finite_toSet fun P _ =>
      (isCompact_segment P.1 P.2).isClosed
  have heq : cover (L.flatMap segsOf) = ⋃ vs ∈ L, poly vs :=
    subset_antisymm hsub (subset_of_finite_diff hconn hclosed hdiff ha hb hab)
  have := exists_simple_poly_of_cover hnd (heq ▸ hconn) hab (heq ▸ ha) (heq ▸ hb)
  rwa [heq] at this

/-- A list of polygonal sets is a list of polygonal chains. -/
theorem exists_lists_of_isPolygonal : ∀ {L : List (Set Plane)}, (∀ A ∈ L, IsPolygonal A) →
    ∃ M : List (List Plane), (⋃ vs ∈ M, poly vs) = ⋃ A ∈ L, A
  | [], _ => ⟨[], by simp⟩
  | A :: L, h => by
    obtain ⟨vs, rfl⟩ := h A (List.mem_cons_self ..)
    obtain ⟨M, hM⟩ := exists_lists_of_isPolygonal fun B hB => h B (List.mem_cons_of_mem _ hB)
    refine ⟨vs :: M, ?_⟩
    rw [biUnion_list_cons (fun ws : List Plane => poly ws),
      biUnion_list_cons (fun B : Set Plane => B), hM]

/-- **Lemma 1.2 (finite polygonal unions)**, at the level of sets: if a connected set is the
union of finitely many polygonal sets, any two of its distinct points are joined in it by a
simple polygonal arc. -/
theorem exists_simple_poly_of_union {L : List (Set Plane)} (hL : ∀ A ∈ L, IsPolygonal A)
    (hconn : IsPreconnected (⋃ A ∈ L, A)) (hab : a ≠ b)
    (ha : a ∈ ⋃ A ∈ L, A) (hb : b ∈ ⋃ A ∈ L, A) :
    ∃ ws : List Plane, ∃ h : ws ≠ [], ws.head h = a ∧ ws.getLast h = b ∧
      poly ws ⊆ (⋃ A ∈ L, A) ∧ IsArcBetween (poly ws) a b := by
  obtain ⟨M, hM⟩ := exists_lists_of_isPolygonal hL
  have := exists_simple_poly_of_biUnion (L := M) (hM ▸ hconn) hab (hM ▸ ha) (hM ▸ hb)
  rwa [hM] at this

/-- **Lemma 1.1 (polygonal connectedness), in full.** Any two distinct points of a region are
joined in it by a *simple* polygonal arc.

`Schoenflies.exists_poly_of_isPreconnected` supplies a polygonal path; Lemma 1.2 extracts a
simple arc from its carrier. -/
theorem exists_simple_poly_of_isPreconnected (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hx : x ∈ Ω) (hy : y ∈ Ω) (hxy : x ≠ y) :
    ∃ vs : List Plane, ∃ h : vs ≠ [], vs.head h = x ∧ vs.getLast h = y ∧
      poly vs ⊆ Ω ∧ IsArcBetween (poly vs) x y := by
  obtain ⟨us, hus, hsub, hhead, hlast⟩ := exists_poly_of_isPreconnected hΩ hconn hx hy
  have hxu : x ∈ poly us := hhead ▸ head_mem_poly hus
  have hyu : y ∈ poly us := hlast ▸ getLast_mem_poly hus
  obtain ⟨vs, hvs, h1, h2, h3, h4⟩ :=
    exists_simple_poly_of_poly (isConnected_poly hus).2 hxy hxu hyu
  exact ⟨vs, hvs, h1, h2, h3.trans hsub, h4⟩

/-- **Lemma 1.1**, in set form: a simple polygonal arc inside the region between any two of
its points. -/
theorem exists_simple_arc_of_isPreconnected (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hx : x ∈ Ω) (hy : y ∈ Ω) (hxy : x ≠ y) :
    ∃ A ⊆ Ω, IsPolygonal A ∧ IsArcBetween A x y := by
  obtain ⟨vs, -, -, -, hsub, harc⟩ := exists_simple_poly_of_isPreconnected hΩ hconn hx hy hxy
  exact ⟨poly vs, hsub, ⟨vs, rfl⟩, harc⟩

end Schoenflies

end

