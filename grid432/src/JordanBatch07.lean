import JordanBatch01
import JordanBatch02
import JordanBatch03
import JordanBatch05
import JordanBatch06
import Schoenflies.UniformBound

-- Schoenflies.ArcComplementPrep
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/







/-!
# Scaffolding for the arc-complement theorem

`thm:arc-complement` — a simple arc does not separate the plane — is proved by covering the
arc with a chain of small axis-parallel squares, overlaying their boundaries into one plane
graph `G`, and showing that the two given points lie in the outer face of `G`, which is then
disjoint from the arc. This module builds everything in that proof that does **not** need the
outer-chain lemma (`lem:outer-chain`), so that the theorem itself becomes a short assembly.

## What is here

1. *The square boundary as a polygon.* `Schoenflies.squarePolygon c hr : ClosedPolygon 1` is
   the axis-parallel square of `ℓ^∞`-radius `r` about `c`, presented the way the parity and
   overlay machinery consume a polygon — as a `ClosedPolygon`, not as a set. Its carrier is
   `frontier (Plane.closedSquare c r)` (`carrier_squarePolygon`), and the polygonal Jordan
   curve theorem then hands over that this frontier is a Jordan curve, is polygonal, and is
   separating, with `inside` the open square and `outside` the complement of the closed one.

   `Schoenflies.modelCurve` is the case `c = 0`, `r = 1` as a *set*; nothing there is a
   `ClosedPolygon`, so nothing there could be fed to the overlay.

2. *Two nearby congruent squares meet twice.* The route taken is the coordinate one, not the
   blueprint's topological one, because the meeting points can be written down: a vertical
   side of one square crosses a horizontal side of the other, transversally, in a single
   point. That "single point" is exactly what `Schoenflies.MeetsAreCut` needs to turn a
   meeting point into a *vertex* of the overlay graph, which is what
   `Graph.IsTwoConnected.union` consumes. See `exists_two_common_vertices` and the discussion
   before it.

3. *The uniform-continuity partition.* `Schoenflies.sample n i = i / n` is the even partition
   of `[0,1]`; `exists_mesh` says that for `n` large enough — and `n` may be asked to be a
   multiple of any prescribed `k`, which is what makes the fine partition refine the coarse
   one — every point of `α '' [t i, t (i+1)]` is within `ε` of `α (t i)`.

4. *Nonadjacent subarcs are at positive distance.* `exists_pos_dist_nonadjacent`.

5. *The covering clause.* `image_subset_iUnion_closedSquare`: the closed squares of radius `ε`
   about the samples cover the arc.

## Blueprint

* `squarePolygon`, `carrier_squarePolygon` — the square boundary of the proof of
  `thm:arc-complement` ("around every sample draw the boundary of the axis-parallel square of
  `ℓ^∞`-radius `δ/4`"), as a polygon.
* `isJordanCurve_frontier_closedSquare`, `isPolygonal_frontier_closedSquare`,
  `isSeparating_frontier_closedSquare`, `inside_frontier_closedSquare`,
  `outside_frontier_closedSquare` — `thm:polygonal-jordan` specialised to the square.
* `exists_two_meets`, `exists_two_frontier_inter` — "their boundary cycles therefore meet in
  at least two points", `thm:arc-complement`; `exists_two_meets` is the sharp form, in which
  each meeting point is a transversal crossing of two sides.
* `exists_two_common_vertices`, `exists_two_cut_points`, `exists_overlayPiece_end_subset` —
  the bridge from "two common points" to the two common **vertices** that
  `lem:union-two-connected` (`Graph.IsTwoConnected.union`) consumes.
* `sample`, `exists_mesh` — "By uniform continuity, choose a partition …", used twice in
  `thm:arc-complement` and again in `prop:anchored-square-mesh`.
* `exists_pos_dist_nonadjacent` — "Nonadjacent compact subarcs are disjoint, hence at positive
  distance by `lem:compact-separation`(b)".
* `image_subset_iUnion_closedSquare` — "Every point of `A` lies in or on one of the small
  squares".
-/

open Metric Set unitInterval
open scoped Graph

namespace Schoenflies

/-! ## Part 1: the boundary of a square, as a polygon

Everything is done in coordinates. The four corners are named, the four sides are the four
segments between consecutive corners, and the two lemmas `Plane.mem_seg_horiz` and
`Plane.mem_seg_vert` of `Schoenflies/ModelCurve.lean` reduce membership of a side to a pair of
scalar conditions. -/

namespace Plane

variable {c z : Plane} {r : ℝ}

/-- The sup distance in coordinates. -/
theorem supDist_eq_max (z c : Plane) : supDist z c = max |z 0 - c 0| |z 1 - c 1| := rfl

theorem mem_frontier_closedSquare :
    z ∈ frontier (closedSquare c r) ↔ max |z 0 - c 0| |z 1 - c 1| = r := by
  rw [frontier_closedSquare]
  exact Iff.rfl

/-- A point whose first coordinate is extreme and whose second is dominated is on the
boundary. -/
theorem mem_frontier_closedSquare_of_fst (h0 : |z 0 - c 0| = r) (h1 : |z 1 - c 1| ≤ r) :
    z ∈ frontier (closedSquare c r) :=
  mem_frontier_closedSquare.2 (by rw [max_eq_left (h0 ▸ h1), h0])

/-- The same with the roles of the two coordinates exchanged. -/
theorem mem_frontier_closedSquare_of_snd (h1 : |z 1 - c 1| = r) (h0 : |z 0 - c 0| ≤ r) :
    z ∈ frontier (closedSquare c r) :=
  mem_frontier_closedSquare.2 (by rw [max_eq_right (h1 ▸ h0), h1])

/-- The north-east corner of the square of radius `r` about `c`. -/
def sqNE (c : Plane) (r : ℝ) : Plane := mk (c 0 + r) (c 1 + r)

/-- The north-west corner. -/
def sqNW (c : Plane) (r : ℝ) : Plane := mk (c 0 - r) (c 1 + r)

/-- The south-west corner. -/
def sqSW (c : Plane) (r : ℝ) : Plane := mk (c 0 - r) (c 1 - r)

/-- The south-east corner. -/
def sqSE (c : Plane) (r : ℝ) : Plane := mk (c 0 + r) (c 1 - r)

@[simp] theorem sqNE_zero : sqNE c r 0 = c 0 + r := rfl
@[simp] theorem sqNE_one : sqNE c r 1 = c 1 + r := rfl
@[simp] theorem sqNW_zero : sqNW c r 0 = c 0 - r := rfl
@[simp] theorem sqNW_one : sqNW c r 1 = c 1 + r := rfl
@[simp] theorem sqSW_zero : sqSW c r 0 = c 0 - r := rfl
@[simp] theorem sqSW_one : sqSW c r 1 = c 1 - r := rfl
@[simp] theorem sqSE_zero : sqSE c r 0 = c 0 + r := rfl
@[simp] theorem sqSE_one : sqSE c r 1 = c 1 - r := rfl

/-- A real number is within `r` of `a` exactly when it lies on the segment from `a - r` to
`a + r`, in either order. Stated through `uIcc` so that the two orders are one lemma. -/
theorem mem_segment_abs {a r x : ℝ} (hr : 0 ≤ r) :
    x ∈ segment ℝ (a - r) (a + r) ↔ |x - a| ≤ r := by
  rw [segment_eq_Icc (by linarith), mem_Icc, abs_le]
  constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem mem_segment_abs' {a r x : ℝ} (hr : 0 ≤ r) :
    x ∈ segment ℝ (a + r) (a - r) ↔ |x - a| ≤ r := by
  rw [segment_symm]; exact mem_segment_abs hr

/-- The top side. -/
theorem mem_seg_top (hr : 0 ≤ r) :
    z ∈ segment ℝ (sqNE c r) (sqNW c r) ↔ z 1 = c 1 + r ∧ |z 0 - c 0| ≤ r := by
  rw [sqNE, sqNW, mem_segment_horiz, mem_segment_abs' hr]

/-- The left side. -/
theorem mem_seg_left (hr : 0 ≤ r) :
    z ∈ segment ℝ (sqNW c r) (sqSW c r) ↔ z 0 = c 0 - r ∧ |z 1 - c 1| ≤ r := by
  rw [sqNW, sqSW, mem_segment_vert, mem_segment_abs' hr]

/-- The bottom side. -/
theorem mem_seg_bottom (hr : 0 ≤ r) :
    z ∈ segment ℝ (sqSW c r) (sqSE c r) ↔ z 1 = c 1 - r ∧ |z 0 - c 0| ≤ r := by
  rw [sqSW, sqSE, mem_segment_horiz, mem_segment_abs hr]

/-- The right side. -/
theorem mem_seg_right (hr : 0 ≤ r) :
    z ∈ segment ℝ (sqSE c r) (sqNE c r) ↔ z 0 = c 0 + r ∧ |z 1 - c 1| ≤ r := by
  rw [sqSE, sqNE, mem_segment_vert, mem_segment_abs hr]

/-- **The boundary of a square is the union of its four sides.** -/
theorem mem_frontier_closedSquare_iff_sides (hr : 0 ≤ r) :
    z ∈ frontier (closedSquare c r) ↔
      z ∈ segment ℝ (sqNE c r) (sqNW c r) ∨ z ∈ segment ℝ (sqNW c r) (sqSW c r) ∨
      z ∈ segment ℝ (sqSW c r) (sqSE c r) ∨ z ∈ segment ℝ (sqSE c r) (sqNE c r) := by
  rw [mem_seg_top hr, mem_seg_left hr, mem_seg_bottom hr, mem_seg_right hr,
    mem_frontier_closedSquare]
  constructor
  · intro h
    have h0 : |z 0 - c 0| ≤ r := h ▸ le_max_left _ _
    have h1 : |z 1 - c 1| ≤ r := h ▸ le_max_right _ _
    rcases max_choice |z 0 - c 0| |z 1 - c 1| with hm | hm
    · rcases (abs_eq hr).1 (hm ▸ h) with h' | h'
      · exact Or.inr (Or.inr (Or.inr ⟨by linarith, h1⟩))
      · exact Or.inr (Or.inl ⟨by linarith, h1⟩)
    · rcases (abs_eq hr).1 (hm ▸ h) with h' | h'
      · exact Or.inl ⟨by linarith, h0⟩
      · exact Or.inr (Or.inr (Or.inl ⟨by linarith, h0⟩))
  · rintro (⟨h1, h0⟩ | ⟨h0, h1⟩ | ⟨h1, h0⟩ | ⟨h0, h1⟩)
    · have hz : |z 1 - c 1| = r := by rw [h1, add_sub_cancel_left, abs_of_nonneg hr]
      rw [hz, max_eq_right h0]
    · have hz : |z 0 - c 0| = r := by
        rw [h0, sub_sub_cancel_left, abs_neg, abs_of_nonneg hr]
      rw [hz, max_eq_left h1]
    · have hz : |z 1 - c 1| = r := by
        rw [h1, sub_sub_cancel_left, abs_neg, abs_of_nonneg hr]
      rw [hz, max_eq_right h0]
    · have hz : |z 0 - c 0| = r := by rw [h0, add_sub_cancel_left, abs_of_nonneg hr]
      rw [hz, max_eq_left h1]

end Plane

open Plane

/-! ### The square as a `ClosedPolygon`

Four corners in counterclockwise order. `edges_meet` splits into the four adjacent pairs,
where `segment_inter_shared` applies because consecutive sides are perpendicular, and the two
opposite pairs, which are disjoint because opposite sides are pinned to different values of
one coordinate. -/

variable {c : Plane} {r : ℝ}

/-- **The boundary of the axis-parallel square of `ℓ^∞`-radius `r` about `c`, as a closed
polygon.**This is the presentation the overlay and parity machinery consume;
`Schoenflies.modelCurve` is the case `c = 0`, `r = 1` but only as a set. -/
def squarePolygon (c : Plane) {r : ℝ} (hr : 0 < r) : ClosedPolygon 1 where
  vertex := ![sqNE c r, sqNW c r, sqSW c r, sqSE c r]
  vertex_inj := by
    -- Any two of the four corners differ in a coordinate; `r > 0` is what makes them differ.
    have hfst : ∀ p q : Plane, p 0 ≠ q 0 → p ≠ q := fun _ _ h e => h (by rw [e])
    have hsnd : ∀ p q : Plane, p 1 ≠ q 1 → p ≠ q := fun _ _ h e => h (by rw [e])
    have h01 : sqNE c r ≠ sqNW c r := hfst _ _ (by simp; linarith)
    have h02 : sqNE c r ≠ sqSW c r := hfst _ _ (by simp; linarith)
    have h03 : sqNE c r ≠ sqSE c r := hsnd _ _ (by simp; linarith)
    have h12 : sqNW c r ≠ sqSW c r := hsnd _ _ (by simp; linarith)
    have h13 : sqNW c r ≠ sqSE c r := hfst _ _ (by simp; linarith)
    have h23 : sqSW c r ≠ sqSE c r := hfst _ _ (by simp; linarith)
    intro i j hij
    have hi : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases hi i with rfl | rfl | rfl | rfl <;> rcases hi j with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd hij h01
    · exact absurd hij h02
    · exact absurd hij h03
    · exact absurd hij.symm h01
    · rfl
    · exact absurd hij h12
    · exact absurd hij h13
    · exact absurd hij.symm h02
    · exact absurd hij.symm h12
    · rfl
    · exact absurd hij h23
    · exact absurd hij.symm h03
    · exact absurd hij.symm h13
    · exact absurd hij.symm h23
    · rfl
  edges_meet := by
    -- Consecutive sides are perpendicular, so they meet only at the corner they share.
    have mTL : segment ℝ (sqNE c r) (sqNW c r) ∩ segment ℝ (sqNW c r) (sqSW c r)
        ⊆ {sqNW c r} :=
      segment_inter_shared (by
        intro h; simp only [Plane.det, Plane.sub_apply, sqNE_zero, sqNE_one, sqNW_zero,
          sqNW_one, sqSW_zero, sqSW_one] at h; nlinarith)
    have mLB : segment ℝ (sqNW c r) (sqSW c r) ∩ segment ℝ (sqSW c r) (sqSE c r)
        ⊆ {sqSW c r} :=
      segment_inter_shared (by
        intro h; simp only [Plane.det, Plane.sub_apply, sqNW_zero, sqNW_one, sqSW_zero,
          sqSW_one, sqSE_zero, sqSE_one] at h; nlinarith)
    have mBR : segment ℝ (sqSW c r) (sqSE c r) ∩ segment ℝ (sqSE c r) (sqNE c r)
        ⊆ {sqSE c r} :=
      segment_inter_shared (by
        intro h; simp only [Plane.det, Plane.sub_apply, sqSW_zero, sqSW_one, sqSE_zero,
          sqSE_one, sqNE_zero, sqNE_one] at h; nlinarith)
    have mRT : segment ℝ (sqSE c r) (sqNE c r) ∩ segment ℝ (sqNE c r) (sqNW c r)
        ⊆ {sqNE c r} :=
      segment_inter_shared (by
        intro h; simp only [Plane.det, Plane.sub_apply, sqSE_zero, sqSE_one, sqNE_zero,
          sqNE_one, sqNW_zero, sqNW_one] at h; nlinarith)
    -- Opposite sides sit at different values of one coordinate, so they never meet.
    have mTB : ∀ z, z ∈ segment ℝ (sqNE c r) (sqNW c r) →
        z ∈ segment ℝ (sqSW c r) (sqSE c r) → False := by
      intro z h1 h2
      rw [mem_seg_top hr.le] at h1
      rw [mem_seg_bottom hr.le] at h2
      have := h1.1.symm.trans h2.1
      linarith
    have mLR : ∀ z, z ∈ segment ℝ (sqNW c r) (sqSW c r) →
        z ∈ segment ℝ (sqSE c r) (sqNE c r) → False := by
      intro z h1 h2
      rw [mem_seg_left hr.le] at h1
      rw [mem_seg_right hr.le] at h2
      have := h1.1.symm.trans h2.1
      linarith
    intro i j hij
    have hi : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases hi i with rfl | rfl | rfl | rfl <;> rcases hi j with rfl | rfl | rfl | rfl
    · exact absurd rfl hij
    · change segment ℝ (sqNE c r) (sqNW c r) ∩ segment ℝ (sqNW c r) (sqSW c r) ⊆
        {sqNE c r, sqNW c r}
      exact subset_trans mTL (by simp)
    · change segment ℝ (sqNE c r) (sqNW c r) ∩ segment ℝ (sqSW c r) (sqSE c r) ⊆
        {sqNE c r, sqNW c r}
      exact fun z hz => absurd hz.2 (fun h => mTB z hz.1 h)
    · change segment ℝ (sqNE c r) (sqNW c r) ∩ segment ℝ (sqSE c r) (sqNE c r) ⊆
        {sqNE c r, sqNW c r}
      rw [Set.inter_comm]
      exact subset_trans mRT (by simp)
    · change segment ℝ (sqNW c r) (sqSW c r) ∩ segment ℝ (sqNE c r) (sqNW c r) ⊆
        {sqNW c r, sqSW c r}
      rw [Set.inter_comm]
      exact subset_trans mTL (by simp)
    · exact absurd rfl hij
    · change segment ℝ (sqNW c r) (sqSW c r) ∩ segment ℝ (sqSW c r) (sqSE c r) ⊆
        {sqNW c r, sqSW c r}
      exact subset_trans mLB (by simp)
    · change segment ℝ (sqNW c r) (sqSW c r) ∩ segment ℝ (sqSE c r) (sqNE c r) ⊆
        {sqNW c r, sqSW c r}
      exact fun z hz => absurd hz.2 (fun h => mLR z hz.1 h)
    · change segment ℝ (sqSW c r) (sqSE c r) ∩ segment ℝ (sqNE c r) (sqNW c r) ⊆
        {sqSW c r, sqSE c r}
      exact fun z hz => absurd hz.1 (fun h => mTB z hz.2 h)
    · change segment ℝ (sqSW c r) (sqSE c r) ∩ segment ℝ (sqNW c r) (sqSW c r) ⊆
        {sqSW c r, sqSE c r}
      rw [Set.inter_comm]
      exact subset_trans mLB (by simp)
    · exact absurd rfl hij
    · change segment ℝ (sqSW c r) (sqSE c r) ∩ segment ℝ (sqSE c r) (sqNE c r) ⊆
        {sqSW c r, sqSE c r}
      exact subset_trans mBR (by simp)
    · change segment ℝ (sqSE c r) (sqNE c r) ∩ segment ℝ (sqNE c r) (sqNW c r) ⊆
        {sqSE c r, sqNE c r}
      exact subset_trans mRT (by simp)
    · change segment ℝ (sqSE c r) (sqNE c r) ∩ segment ℝ (sqNW c r) (sqSW c r) ⊆
        {sqSE c r, sqNE c r}
      exact fun z hz => absurd hz.1 (fun h => mLR z hz.2 h)
    · change segment ℝ (sqSE c r) (sqNE c r) ∩ segment ℝ (sqSW c r) (sqSE c r) ⊆
        {sqSE c r, sqNE c r}
      rw [Set.inter_comm]
      exact subset_trans mBR (by simp)
    · exact absurd rfl hij
  corner := by
    intro i
    -- The two edges at a corner are perpendicular, so the orientation form is `±4r²`.
    have hi : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases hi i with rfl | rfl | rfl | rfl
    · change det (sqSE c r - sqNE c r) (sqNW c r - sqNE c r) ≠ 0
      intro h
      simp only [Plane.det, Plane.sub_apply, sqNE_zero, sqNE_one, sqNW_zero, sqNW_one,
        sqSE_zero, sqSE_one] at h
      nlinarith
    · change det (sqNE c r - sqNW c r) (sqSW c r - sqNW c r) ≠ 0
      intro h
      simp only [Plane.det, Plane.sub_apply, sqNE_zero, sqNE_one, sqNW_zero, sqNW_one,
        sqSW_zero, sqSW_one] at h
      nlinarith
    · change det (sqNW c r - sqSW c r) (sqSE c r - sqSW c r) ≠ 0
      intro h
      simp only [Plane.det, Plane.sub_apply, sqNW_zero, sqNW_one, sqSW_zero, sqSW_one,
        sqSE_zero, sqSE_one] at h
      nlinarith
    · change det (sqSW c r - sqSE c r) (sqNE c r - sqSE c r) ≠ 0
      intro h
      simp only [Plane.det, Plane.sub_apply, sqSW_zero, sqSW_one, sqSE_zero, sqSE_one,
        sqNE_zero, sqNE_one] at h
      nlinarith

@[simp] theorem squarePolygon_vertex_zero (hr : 0 < r) :
    (squarePolygon c hr).vertex 0 = sqNE c r := rfl

@[simp] theorem squarePolygon_vertex_one (hr : 0 < r) :
    (squarePolygon c hr).vertex 1 = sqNW c r := rfl

@[simp] theorem squarePolygon_vertex_two (hr : 0 < r) :
    (squarePolygon c hr).vertex 2 = sqSW c r := rfl

@[simp] theorem squarePolygon_vertex_three (hr : 0 < r) :
    (squarePolygon c hr).vertex 3 = sqSE c r := rfl

theorem edge_squarePolygon_zero (hr : 0 < r) :
    (squarePolygon c hr).edge 0 = segment ℝ (sqNE c r) (sqNW c r) := rfl

theorem edge_squarePolygon_one (hr : 0 < r) :
    (squarePolygon c hr).edge 1 = segment ℝ (sqNW c r) (sqSW c r) := rfl

theorem edge_squarePolygon_two (hr : 0 < r) :
    (squarePolygon c hr).edge 2 = segment ℝ (sqSW c r) (sqSE c r) := rfl

theorem edge_squarePolygon_three (hr : 0 < r) :
    (squarePolygon c hr).edge 3 = segment ℝ (sqSE c r) (sqNE c r) := rfl

/-- **The polygon carries the boundary of the square.** This is the identification that lets
the polygonal Jordan curve theorem be read as a statement about `frontier (closedSquare c r)`,
and it is what the overlay consumes. -/
theorem carrier_squarePolygon (hr : 0 < r) :
    (squarePolygon c hr).carrier = frontier (closedSquare c r) := by
  ext z
  rw [Plane.mem_frontier_closedSquare_iff_sides hr.le]
  simp only [ClosedPolygon.carrier, mem_iUnion]
  constructor
  · rintro ⟨i, hz⟩
    have hi : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases hi i with rfl | rfl | rfl | rfl
    · exact Or.inl hz
    · exact Or.inr (Or.inl hz)
    · exact Or.inr (Or.inr (Or.inl hz))
    · exact Or.inr (Or.inr (Or.inr hz))
  · rintro (h | h | h | h)
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩]

/-! ### What the polygonal Jordan curve theorem says about a square

All four clauses come from `main`; only the identification of the two regions is new, and it
is `Plane.connectedComponentIn_eq_of_frontier_disjoint` twice: once for the open square and
once for its complement. -/

theorem isJordanCurve_frontier_closedSquare (c : Plane) (hr : 0 < r) :
    IsJordanCurve (frontier (closedSquare c r)) :=
  carrier_squarePolygon hr ▸ (squarePolygon c hr).isJordanCurve_carrier

theorem isPolygonal_frontier_closedSquare (c : Plane) (hr : 0 < r) :
    IsPolygonal (frontier (closedSquare c r)) :=
  carrier_squarePolygon hr ▸ (squarePolygon c hr).isPolygonal_carrier

theorem isSeparating_frontier_closedSquare (c : Plane) (hr : 0 < r) :
    IsSeparating (frontier (closedSquare c r)) :=
  carrier_squarePolygon hr ▸ (squarePolygon c hr).isSeparating_carrier

namespace Plane

/-- A closed square is bounded — the statement for an arbitrary centre.
`Graph.isBounded_closedSquare` is the same fact for the centre `0` only. -/
theorem isBounded_closedSquare (c : Plane) (r : ℝ) :
    Bornology.IsBounded (closedSquare c r) := by
  refine (Metric.isBounded_closedBall (x := c) (r := Real.sqrt 2 * r)).subset fun z hz => ?_
  have hsup : supNorm (z - c) ≤ r := hz
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact le_trans (norm_le_sqrt_two_mul_supNorm _)
    (mul_le_mul_of_nonneg_left hsup (Real.sqrt_nonneg 2))

/-- The outside of a square about `c` contains the outside of a large square about the
origin, hence is unbounded. -/
theorem beyondSquare_subset_compl_closedSquare (c : Plane) (r : ℝ) :
    beyondSquare (r + supNorm c) ⊆ (closedSquare c r)ᶜ := by
  intro x hx
  rw [beyondSquare_eq_compl] at hx
  have hx' : ¬ supNorm x ≤ r + supNorm c := by
    simpa [closedSquare] using hx
  intro hmem
  have hmem' : supDist x c ≤ r := hmem
  -- The triangle inequality against the centre, with `supDist · 0 = supNorm ·`.
  have h1 : supNorm x ≤ supDist x c + supNorm c := by simpa using supDist_triangle x c 0
  exact hx' (by linarith)

theorem not_isBounded_compl_closedSquare (c : Plane) (r : ℝ) :
    ¬ Bornology.IsBounded (closedSquare c r)ᶜ := fun h =>
  Graph.not_isBounded_beyondSquare (r + supNorm c)
    (h.subset (beyondSquare_subset_compl_closedSquare c r))

/-- Membership in the outside of a square, as membership in a translate of `beyondSquare`. -/
theorem mem_compl_closedSquare_iff (c : Plane) (r : ℝ) (x : Plane) :
    x ∈ (closedSquare c r)ᶜ ↔ x - c ∈ beyondSquare r := by
  rw [beyondSquare_eq_compl]
  simp only [mem_compl_iff, closedSquare, mem_setOf_eq, supDist_zero]
  exact Iff.rfl

theorem compl_closedSquare_eq_image (c : Plane) (r : ℝ) :
    (closedSquare c r)ᶜ = (fun x => x + c) '' beyondSquare r := by
  ext z
  rw [mem_compl_closedSquare_iff]
  constructor
  · intro hz
    exact ⟨z - c, hz, by simp⟩
  · rintro ⟨w, hw, rfl⟩
    simpa using hw

/-- The plane outside a closed square is connected: a translate of `beyondSquare`. -/
theorem isConnected_compl_closedSquare (c : Plane) (r : ℝ) :
    IsConnected (closedSquare c r)ᶜ := by
  rw [compl_closedSquare_eq_image]
  exact (isConnected_beyondSquare r).image _ (by fun_prop)

/-- The complement of the boundary is the open square together with the outside. -/
theorem compl_frontier_closedSquare (c : Plane) (r : ℝ) :
    (frontier (closedSquare c r))ᶜ = openSquare c r ∪ (closedSquare c r)ᶜ := by
  ext z
  rw [frontier_closedSquare]
  simp only [mem_compl_iff, mem_setOf_eq, mem_union, openSquare, closedSquare, not_le]
  constructor
  · intro h
    rcases lt_or_gt_of_ne h with h' | h'
    · exact Or.inl h'
    · exact Or.inr h'
  · rintro (h | h)
    · exact ne_of_lt h
    · exact ne_of_gt h

/-- `Plane.openSquare_subset_closedSquare` already exists on `main`, but in
`Schoenflies/Graph/Redrawing.lean`, which is far above this module in the import order (its
home should be `Schoenflies/Square.lean`).  Kept `private` here so that the two never collide;
delete it once the public one is moved down. -/
private theorem openSquare_subset_closedSquare' (c : Plane) (r : ℝ) :
    openSquare c r ⊆ closedSquare c r :=
  fun z hz => show supDist z c ≤ r from le_of_lt hz

/-- The frontier of the *open* square lies in the frontier of the closed one. That inclusion
is all `lem:recognizing-a-component` needs. -/
theorem frontier_openSquare_subset (c : Plane) (r : ℝ) :
    frontier (openSquare c r) ⊆ frontier (closedSquare c r) := by
  rw [(isOpen_openSquare c r).frontier_eq, frontier_closedSquare]
  rintro z ⟨hz1, hz2⟩
  have h1 : supDist z c ≤ r :=
    (isClosed_closedSquare c r).closure_subset_iff.2 (openSquare_subset_closedSquare' c r) hz1
  exact le_antisymm h1 (not_lt.1 hz2)

end Plane

/-- **The inside of a square boundary is the open square.** -/
theorem inside_frontier_closedSquare (c : Plane) (r : ℝ) :
    inside (frontier (closedSquare c r)) = openSquare c r := by
  have hcompl := Plane.compl_frontier_closedSquare c r
  -- Both pieces of the complement are whole components, by `lem:recognizing-a-component`.
  have hcomp₁ : ∀ x ∈ openSquare c r,
      connectedComponentIn (frontier (closedSquare c r))ᶜ x = openSquare c r := by
    intro x hx
    refine Plane.connectedComponentIn_eq_of_frontier_disjoint (Plane.isOpen_openSquare c r)
      (Plane.convex_openSquare c r).isPreconnected ?_ ?_ hx
    · rw [hcompl]; exact subset_union_left
    · rw [eq_empty_iff_forall_notMem]
      exact fun z hz => hz.2 (Plane.frontier_openSquare_subset c r hz.1)
  have hcomp₂ : ∀ x ∈ (closedSquare c r)ᶜ,
      connectedComponentIn (frontier (closedSquare c r))ᶜ x = (closedSquare c r)ᶜ := by
    intro x hx
    refine Plane.connectedComponentIn_eq_of_frontier_disjoint
      (Plane.isClosed_closedSquare c r).isOpen_compl
      (Plane.isConnected_compl_closedSquare c r).isPreconnected ?_ ?_ hx
    · rw [hcompl]; exact subset_union_right
    · rw [eq_empty_iff_forall_notMem]
      intro z hz
      rw [frontier_compl] at hz
      exact hz.2 hz.1
  ext x
  constructor
  · rintro ⟨hx, hb⟩
    have hx : x ∈ openSquare c r ∪ (closedSquare c r)ᶜ := by
      rw [← hcompl]; exact hx
    rcases hx with hx | hx
    · exact hx
    · rw [hcomp₂ x hx] at hb
      exact absurd hb (Plane.not_isBounded_compl_closedSquare c r)
  · intro hx
    have hxc : x ∈ (frontier (closedSquare c r))ᶜ := by rw [hcompl]; exact Or.inl hx
    refine ⟨hxc, ?_⟩
    rw [hcomp₁ x hx]
    exact (Plane.isBounded_closedSquare c r).subset (Plane.openSquare_subset_closedSquare' c r)

/-- **The outside of a square boundary is the complement of the closed square.** -/
theorem outside_frontier_closedSquare (c : Plane) (r : ℝ) :
    outside (frontier (closedSquare c r)) = (closedSquare c r)ᶜ := by
  have hin := inside_frontier_closedSquare c r
  have hcompl := Plane.compl_frontier_closedSquare c r
  ext x
  constructor
  · intro hx
    have hx' : x ∈ (frontier (closedSquare c r))ᶜ := hx.1
    rw [hcompl] at hx'
    rcases hx' with h | h
    · exact absurd (hin.symm.subset h) (Set.disjoint_right.1 disjoint_inside_outside hx)
    · exact h
  · intro hx
    have hx' : x ∈ (frontier (closedSquare c r))ᶜ := by rw [hcompl]; exact Or.inr hx
    have hmem : x ∈ inside (frontier (closedSquare c r)) ∪
        outside (frontier (closedSquare c r)) := by
      rw [inside_union_outside]; exact hx'
    rcases hmem with h | h
    · exact absurd (show supDist x c ≤ r from le_of_lt (hin.subset h)) hx
    · exact h


/-! ## Part 2: two nearby congruent squares meet twice

The blueprint (`thm:arc-complement`) argues topologically: neither congruent square contains
the other, so each boundary has nonempty relatively open parts inside the other open square and
outside the other closed square, and a single intersection point could not disconnect a
connected boundary curve.

**The route taken here is the coordinate one**, and it proves more than the blueprint asks.
Write the two centres as `c₁` and `c₂ = c₁ + (a, b)` with `|a|, |b| < r`. Then

* the vertical side of `S₁` on the side of `c₂` crosses the horizontal side of `S₂` away from
  `c₁`, in the single point `(c₁₀ ± r, c₂₁ ∓ r)`;
* the horizontal side of `S₁` away from `c₂` crosses the vertical side of `S₂` on the side of
  `c₁`, in the single point `(c₂₀ ∓ r, c₁₁ ± r)`;

and the two points differ because their first coordinates differ by `2r - |a| ≠ 0`. Each is a
*transversal* crossing — the meet of the two sides is a singleton, not a segment — which is
exactly what `MeetsAreCut` turns into a cut point and hence into a **vertex** of the overlay
graph. Two common points would not be enough for `Graph.IsTwoConnected.union`, which wants two
common vertices; see `exists_two_common_vertices`. -/

/-- The four sides of the square of `ℓ^∞`-radius `r` about `c`, as `Piece`s, in the same cyclic
order as `squarePolygon`. -/
def squarePieces (c : Plane) (r : ℝ) : List Piece :=
  [(sqNE c r, sqNW c r), (sqNW c r, sqSW c r), (sqSW c r, sqSE c r), (sqSE c r, sqNE c r)]

theorem cover_squarePieces (c : Plane) (hr : 0 ≤ r) :
    cover (squarePieces c r) = frontier (closedSquare c r) := by
  ext z
  rw [Plane.mem_frontier_closedSquare_iff_sides hr]
  simp only [squarePieces, cover_cons, cover_nil, Piece.seg, mem_union, mem_empty_iff_false,
    or_false]

theorem squarePieces_nondeg (c : Plane) (hr : 0 < r) :
    ∀ P ∈ squarePieces c r, P.Nondeg := by
  have hfst : ∀ p q : Plane, p 0 ≠ q 0 → p ≠ q := fun _ _ h e => h (by rw [e])
  have hsnd : ∀ p q : Plane, p 1 ≠ q 1 → p ≠ q := fun _ _ h e => h (by rw [e])
  intro P hP
  simp only [squarePieces, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact hfst _ _ (by simp; linarith)
  · exact hsnd _ _ (by simp; linarith)
  · exact hfst _ _ (by simp; linarith)
  · exact hsnd _ _ (by simp; linarith)

/-! ### A vertical side crosses a horizontal side in one point -/

/-- Membership in a real segment from two inequalities, in whichever order the ends come. -/
theorem mem_segment_of_bounds {u v y : ℝ} (h : u ≤ y ∧ y ≤ v ∨ v ≤ y ∧ y ≤ u) :
    y ∈ segment ℝ u v := by
  rw [segment_eq_uIcc, Set.mem_uIcc]
  exact h

/-- **A vertical segment and a horizontal segment that reach each other meet in exactly one
point.** Both coordinates are pinned, one by each segment. -/
theorem meetOf_vert_horiz {x₀ y₀ u v s t : ℝ}
    (hy : y₀ ∈ segment ℝ u v) (hx : x₀ ∈ segment ℝ s t) :
    meetOf (Plane.mk x₀ u, Plane.mk x₀ v) (Plane.mk s y₀, Plane.mk t y₀) =
      {Plane.mk x₀ y₀} := by
  ext z
  simp only [meetOf, Piece.seg, mem_inter_iff, mem_singleton_iff]
  rw [mem_segment_vert, mem_segment_horiz]
  constructor
  · rintro ⟨⟨hz0, -⟩, ⟨hz1, -⟩⟩
    ext i
    fin_cases i
    · simpa using hz0
    · simpa using hz1
  · rintro rfl
    exact ⟨⟨rfl, hy⟩, ⟨rfl, hx⟩⟩

/-- The same crossing with the two pieces in the other order. -/
theorem meetOf_horiz_vert {x₀ y₀ u v s t : ℝ}
    (hx : x₀ ∈ segment ℝ s t) (hy : y₀ ∈ segment ℝ u v) :
    meetOf (Plane.mk s y₀, Plane.mk t y₀) (Plane.mk x₀ u, Plane.mk x₀ v) =
      {Plane.mk x₀ y₀} := by
  rw [meetOf_comm]
  exact meetOf_vert_horiz hy hx

/-- **Two congruent axis-parallel squares whose centres are less than one radius apart have
boundaries meeting in at least two points**, and each meeting point is a *transversal*
crossing: the two sides that produce it meet in a singleton.

The two centres are not required to be distinct — for equal centres the two squares coincide
and the two points produced are two of the four corners, which is what the blueprint's "or
coincide" allows. -/
theorem exists_two_meets {c₁ c₂ : Plane} {r : ℝ} (hr : 0 < r)
    (hd : Plane.supDist c₁ c₂ < r) :
    ∃ p q : Plane, p ≠ q ∧
      (∃ P ∈ squarePieces c₁ r, ∃ Q ∈ squarePieces c₂ r, meetOf P Q = {p}) ∧
      (∃ P ∈ squarePieces c₁ r, ∃ Q ∈ squarePieces c₂ r, meetOf P Q = {q}) := by
  rw [Plane.supDist_eq_max, max_lt_iff, abs_lt, abs_lt] at hd
  obtain ⟨⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩⟩ := hd
  -- `ha₁ : -r < c₁ 0 - c₂ 0`, `ha₂ : c₁ 0 - c₂ 0 < r`, and likewise for the second
  -- coordinate.  The four cases are the four sign patterns of `c₂ - c₁`.
  have hfst : ∀ (x y u v : ℝ), x ≠ y → Plane.mk x u ≠ Plane.mk y v := by
    intro x y u v hxy hcon
    exact hxy (by simpa using congrArg (fun p : Plane => p 0) hcon)
  rcases le_or_gt (c₁ 0) (c₂ 0) with hA | hA <;> rcases le_or_gt (c₁ 1) (c₂ 1) with hB | hB
  · -- `c₂` is to the north-east: the right side of `S₁` meets the bottom side of `S₂`, and the
    -- top side of `S₁` meets the left side of `S₂`.
    refine ⟨Plane.mk (c₁ 0 + r) (c₂ 1 - r), Plane.mk (c₂ 0 - r) (c₁ 1 + r),
      hfst _ _ _ _ (by intro h; linarith), ?_, ?_⟩
    · refine ⟨(Plane.mk (c₁ 0 + r) (c₁ 1 - r), Plane.mk (c₁ 0 + r) (c₁ 1 + r)), by
        simp [squarePieces, Plane.sqNE, Plane.sqNW, Plane.sqSW, Plane.sqSE],
        (Plane.mk (c₂ 0 - r) (c₂ 1 - r), Plane.mk (c₂ 0 + r) (c₂ 1 - r)), by
        simp [squarePieces, Plane.sqNE, Plane.sqNW, Plane.sqSW, Plane.sqSE], ?_⟩
      exact meetOf_vert_horiz (mem_segment_of_bounds (Or.inl ⟨by linarith, by linarith⟩))
        (mem_segment_of_bounds (Or.inl ⟨by linarith, by linarith⟩))
    · refine ⟨(Plane.mk (c₁ 0 + r) (c₁ 1 + r), Plane.mk (c₁ 0 - r) (c₁ 1 + r)), by
        simp [squarePieces, Plane.sqNE, Plane.sqNW, Plane.sqSW, Plane.sqSE],
        (Plane.mk (c₂ 0 - r) (c₂ 1 + r), Plane.mk (c₂ 0 - r) (c₂ 1 - r)), by
        simp [squarePieces, Plane.sqNE, Plane.sqNW, Plane.sqSW, Plane.sqSE], ?_⟩
      exact meetOf_horiz_vert (mem_segment_of_bounds (Or.inr ⟨by linarith, by linarith⟩))
        (mem_segment_of_bounds (Or.inr ⟨by linarith, by linarith⟩))
  · -- `c₂` is to the south-east.
    refine ⟨Plane.mk (c₁ 0 + r) (c₂ 1 + r), Plane.mk (c₂ 0 - r) (c₁ 1 - r),
      hfst _ _ _ _ (by intro h; linarith), ?_, ?_⟩
    · refine ⟨(Plane.mk (c₁ 0 + r) (c₁ 1 - r), Plane.mk (c₁ 0 + r) (c₁ 1 + r)), by
        simp [squarePieces, Plane.sqNE, Plane.sqNW, Plane.sqSW, Plane.sqSE],
        (Plane.mk (c₂ 0 + r) (c₂ 1 + r), Plane.mk (c₂ 0 - r) (c₂ 1 + r)), by
        simp [squarePieces, Plane.sqNE, Plane.sqNW, Plane.sqSW, Plane.sqSE], ?_⟩
      exact meetOf_vert_horiz (mem_segment_of_bounds (Or.inl ⟨by linarith, by linarith⟩))
        (mem_segment_of_bounds (Or.inr ⟨by linarith, by linarith⟩))
    · refine ⟨(Plane.mk (c₁ 0 - r) (c₁ 1 - r), Plane.mk (c₁ 0 + r) (c₁ 1 - r)), by
        simp [squarePieces, Plane.sqNE, Plane.sqNW, Plane.sqSW, Plane.sqSE],
        (Plane.mk (c₂ 0 - r) (c₂ 1 + r), Plane.mk (c₂ 0 - r) (c₂ 1 - r)), by
        simp [squarePieces, Plane.sqNE, Plane.sqNW, Plane.sqSW, Plane.sqSE], ?_⟩
      exact meetOf_horiz_vert (mem_segment_of_bounds (Or.inl ⟨by linarith, by linarith⟩))
        (mem_segment_of_bounds (Or.inr ⟨by linarith, by linarith⟩))
  · -- `c₂` is to the north-west.
    refine ⟨Plane.mk (c₁ 0 - r) (c₂ 1 - r), Plane.mk (c₂ 0 + r) (c₁ 1 + r),
      hfst _ _ _ _ (by intro h; linarith), ?_, ?_⟩
    · refine ⟨(Plane.mk (c₁ 0 - r) (c₁ 1 + r), Plane.mk (c₁ 0 - r) (c₁ 1 - r)), by
        simp [squarePieces, Plane.sqNE, Plane.sqNW, Plane.sqSW, Plane.sqSE],
        (Plane.mk (c₂ 0 - r) (c₂ 1 - r), Plane.mk (c₂ 0 + r) (c₂ 1 - r)), by
        simp [squarePieces, Plane.sqNE, Plane.sqNW, Plane.sqSW, Plane.sqSE], ?_⟩
      exact meetOf_vert_horiz (mem_segment_of_bounds (Or.inr ⟨by linarith, by linarith⟩))
        (mem_segment_of_bounds (Or.inl ⟨by linarith, by linarith⟩))
    · refine ⟨(Plane.mk (c₁ 0 + r) (c₁ 1 + r), Plane.mk (c₁ 0 - r) (c₁ 1 + r)), by
        simp [squarePieces, Plane.sqNE, Plane.sqNW, Plane.sqSW, Plane.sqSE],
        (Plane.mk (c₂ 0 + r) (c₂ 1 - r), Plane.mk (c₂ 0 + r) (c₂ 1 + r)), by
        simp [squarePieces, Plane.sqNE, Plane.sqNW, Plane.sqSW, Plane.sqSE], ?_⟩
      exact meetOf_horiz_vert (mem_segment_of_bounds (Or.inr ⟨by linarith, by linarith⟩))
        (mem_segment_of_bounds (Or.inl ⟨by linarith, by linarith⟩))
  · -- `c₂` is to the south-west.
    refine ⟨Plane.mk (c₁ 0 - r) (c₂ 1 + r), Plane.mk (c₂ 0 + r) (c₁ 1 - r),
      hfst _ _ _ _ (by intro h; linarith), ?_, ?_⟩
    · refine ⟨(Plane.mk (c₁ 0 - r) (c₁ 1 + r), Plane.mk (c₁ 0 - r) (c₁ 1 - r)), by
        simp [squarePieces, Plane.sqNE, Plane.sqNW, Plane.sqSW, Plane.sqSE],
        (Plane.mk (c₂ 0 + r) (c₂ 1 + r), Plane.mk (c₂ 0 - r) (c₂ 1 + r)), by
        simp [squarePieces, Plane.sqNE, Plane.sqNW, Plane.sqSW, Plane.sqSE], ?_⟩
      exact meetOf_vert_horiz (mem_segment_of_bounds (Or.inr ⟨by linarith, by linarith⟩))
        (mem_segment_of_bounds (Or.inr ⟨by linarith, by linarith⟩))
    · refine ⟨(Plane.mk (c₁ 0 - r) (c₁ 1 - r), Plane.mk (c₁ 0 + r) (c₁ 1 - r)), by
        simp [squarePieces, Plane.sqNE, Plane.sqNW, Plane.sqSW, Plane.sqSE],
        (Plane.mk (c₂ 0 + r) (c₂ 1 - r), Plane.mk (c₂ 0 + r) (c₂ 1 + r)), by
        simp [squarePieces, Plane.sqNE, Plane.sqNW, Plane.sqSW, Plane.sqSE], ?_⟩
      exact meetOf_horiz_vert (mem_segment_of_bounds (Or.inl ⟨by linarith, by linarith⟩))
        (mem_segment_of_bounds (Or.inl ⟨by linarith, by linarith⟩))

/-! ### From a meeting point to a vertex of the overlay

`Graph.IsTwoConnected.union` needs two common **vertices**, not two common points.  The
overlay's cut-point condition `MeetsAreCut` says that both ends of the meet of two source
pieces are cut points; when the meet is a *singleton* both ends are that one point, so the
crossing point is a cut point, and `overlayGraph_mem_vertexSet_of_mem_cover` promotes a cut
point on the union to a vertex.  This is the whole bridge, and it is why `exists_two_meets` is
stated with singleton meets rather than with mere common points. -/

/-- A transversal crossing of two source pieces is a **cut point** of any overlay built on
them, hence a vertex of the overlay graph. -/
theorem overlayGraph_mem_vertexSet_of_meetOf_eq_singleton {pieces : List Piece}
    {points : List Plane} (hnd : ∀ P ∈ pieces, P.Nondeg) (hMeets : MeetsAreCut pieces points)
    {P Q : Piece} (hP : P ∈ pieces) (hQ : Q ∈ pieces) {p : Plane}
    (hmeet : meetOf P Q = {p}) : p ∈ V(overlayGraph pieces points) := by
  have hp : p ∈ meetOf P Q := by rw [hmeet]; exact rfl
  -- A piece never meets itself in a single point: its two ends are distinct.
  have hPQ : P ≠ Q := by
    rintro rfl
    have hseg : P.seg = {p} := by
      rw [← hmeet]
      exact (Set.inter_self _).symm
    have h1 : P.1 ∈ P.seg := left_mem_segment ℝ _ _
    have h2 : P.2 ∈ P.seg := right_mem_segment ℝ _ _
    rw [hseg, mem_singleton_iff] at h1 h2
    exact hnd P hP (h1.trans h2.symm)
  obtain ⟨u, v, huv, hu, -⟩ := hMeets P hP Q hQ hPQ ⟨p, hp⟩
  have hup : u = p := by
    have hmem : u ∈ segment ℝ u v := left_mem_segment ℝ _ _
    rw [← huv, hmeet, mem_singleton_iff] at hmem
    exact hmem
  exact overlayGraph_mem_vertexSet_of_mem_cover hnd (hup ▸ hu)
    (Set.mem_iUnion₂.2 ⟨P, hP, hp.1⟩)

/-- The crossing point lies on both square boundaries. -/
theorem mem_frontier_of_meetOf_eq_singleton {c₁ c₂ : Plane} {r : ℝ} (hr : 0 ≤ r)
    {P Q : Piece} {p : Plane} (hP : P ∈ squarePieces c₁ r) (hQ : Q ∈ squarePieces c₂ r)
    (h : meetOf P Q = {p}) :
    p ∈ frontier (closedSquare c₁ r) ∧ p ∈ frontier (closedSquare c₂ r) := by
  have hp : p ∈ meetOf P Q := by rw [h]; exact rfl
  constructor
  · rw [← cover_squarePieces c₁ hr]
    exact Set.mem_iUnion₂.2 ⟨P, hP, hp.1⟩
  · rw [← cover_squarePieces c₂ hr]
    exact Set.mem_iUnion₂.2 ⟨Q, hQ, hp.2⟩

/-- **The blueprint's statement**: the two boundaries meet in at least two points. -/
theorem exists_two_frontier_inter {c₁ c₂ : Plane} {r : ℝ} (hr : 0 < r)
    (hd : Plane.supDist c₁ c₂ < r) :
    ∃ p q : Plane, p ≠ q ∧
      p ∈ frontier (closedSquare c₁ r) ∩ frontier (closedSquare c₂ r) ∧
      q ∈ frontier (closedSquare c₁ r) ∩ frontier (closedSquare c₂ r) := by
  obtain ⟨p, q, hpq, ⟨P, hP, Q, hQ, hp⟩, ⟨P', hP', Q', hQ', hq⟩⟩ := exists_two_meets hr hd
  exact ⟨p, q, hpq, mem_frontier_of_meetOf_eq_singleton hr.le hP hQ hp,
    mem_frontier_of_meetOf_eq_singleton hr.le hP' hQ' hq⟩

/-- **Two nearby squares contribute two common vertices to any overlay containing both.**

This is the form `Graph.IsTwoConnected.union` consumes: `a ≠ b`, with both `a` and `b` vertices
of the graphs being joined.  What is *not* proved here — because it depends on how the next
wave splits one overlay into the pieces it unions — is that `p` and `q` are vertices of the two
*sub*graphs `Γ` and `Γ'` separately.  The extra fact needed for that is recorded by
`exists_two_cut_points` below: `p` and `q` are cut points lying on each of the two boundaries,
so `overlayGraph_mem_vertexSet_of_mem_cover` places them in the vertex set of whichever
sub-overlay covers the boundary in question. -/
theorem exists_two_common_vertices {pieces : List Piece} {points : List Plane}
    (hnd : ∀ P ∈ pieces, P.Nondeg) (hMeets : MeetsAreCut pieces points)
    {c₁ c₂ : Plane} {r : ℝ} (hr : 0 < r) (hd : Plane.supDist c₁ c₂ < r)
    (h₁ : ∀ P ∈ squarePieces c₁ r, P ∈ pieces) (h₂ : ∀ P ∈ squarePieces c₂ r, P ∈ pieces) :
    ∃ p q : Plane, p ≠ q ∧ p ∈ V(overlayGraph pieces points) ∧
      q ∈ V(overlayGraph pieces points) := by
  obtain ⟨p, q, hpq, ⟨P, hP, Q, hQ, hp⟩, ⟨P', hP', Q', hQ', hq⟩⟩ := exists_two_meets hr hd
  exact ⟨p, q, hpq,
    overlayGraph_mem_vertexSet_of_meetOf_eq_singleton hnd hMeets (h₁ P hP) (h₂ Q hQ) hp,
    overlayGraph_mem_vertexSet_of_meetOf_eq_singleton hnd hMeets (h₁ P' hP') (h₂ Q' hQ') hq⟩

/-! ### Localizing a cut point to one source piece

`overlayGraph_mem_vertexSet_of_mem_cover` says a cut point on the union is a vertex, but it
says nothing about *which* edge it is an end of.  The next wave has to place the two common
points of two neighbouring squares in the vertex sets of the two graphs being unioned, and for
that the edge must be pinned inside the boundary it came from.  The three lemmas below do that;
the first two are general facts about `subdivide` whose home is `Schoenflies/Subdivide.lean`. -/

/-- Subdividing is monotone in the piece list. -/
theorem subdivide_mono : ∀ (points : List Plane) {l pieces : List Piece},
    (∀ P ∈ l, P ∈ pieces) → ∀ Q ∈ subdivide l points, Q ∈ subdivide pieces points := by
  intro points
  induction points with
  | nil => intro l pieces h Q hQ; exact h Q hQ
  | cons p ps ih =>
    intro l pieces h Q hQ
    rw [subdivide_cons] at hQ ⊢
    refine ih ?_ Q hQ
    intro R hR
    simp only [splitAllAt, List.mem_flatMap] at hR ⊢
    obtain ⟨P, hP, hRP⟩ := hR
    exact ⟨P, h P hP, hRP⟩

/-- **A cut point on a source piece is an end of an overlay edge inside that source piece.**
This is `overlayGraph_mem_vertexSet_of_mem_cover` with the witnessing edge named and pinned:
the edge lies inside the prescribed source segment, so a subgraph spanned by the edges inside
that segment has the point among its vertices. -/
theorem exists_overlayPiece_end_subset {pieces : List Piece} {points : List Plane}
    (hnd : ∀ P ∈ pieces, P.Nondeg) {x : Plane} (hxp : x ∈ points)
    {P₀ : Piece} (hP₀ : P₀ ∈ pieces) (hx : x ∈ P₀.seg) :
    ∃ Q ∈ overlayPieces pieces points, (x = Q.1 ∨ x = Q.2) ∧ Q.seg ⊆ P₀.seg := by
  -- The pieces of the subdivision of `[P₀]` alone already cover `P₀.seg`.
  have hcov : x ∈ cover (subdivide [P₀] points) := by
    rw [subdivide_cover, cover_cons, cover_nil, union_empty]
    exact hx
  simp only [cover, mem_iUnion, exists_prop] at hcov
  obtain ⟨Q, hQ, hxQ⟩ := hcov
  have hQpieces : Q ∈ subdivide pieces points :=
    subdivide_mono points (by simpa using hP₀) Q hQ
  have hQsub : Q.seg ⊆ P₀.seg := by
    obtain ⟨R, hR, hseg, -⟩ := subdivide_subset [P₀] points Q hQ
    rw [List.mem_singleton] at hR
    exact hR ▸ hseg
  have hint : x ∉ Q.interior := subdivide_avoids points hnd x hxp Q hQpieces
  have hend : x = Q.1 ∨ x = Q.2 := by
    by_contra hcon
    push Not at hcon
    exact hint (mem_openSegment_of_ne_left_right (Ne.symm hcon.1) (Ne.symm hcon.2) hxQ)
  refine ⟨orientPiece Q, mem_overlayPieces.2 ⟨Q, hQpieces, rfl⟩, ?_, ?_⟩
  · exact (orientPiece_ends Q x).2 hend
  · rw [orientPiece_seg]
    exact hQsub

/-- The localizable form: two distinct **cut points**, each lying on both square boundaries.
Feed a cut point together with "it lies on the union carried by `Γ`" to
`overlayGraph_mem_vertexSet_of_mem_cover` to get a vertex of `Γ`. -/
theorem exists_two_cut_points {pieces : List Piece} {points : List Plane}
    (hnd : ∀ P ∈ pieces, P.Nondeg) (hMeets : MeetsAreCut pieces points)
    {c₁ c₂ : Plane} {r : ℝ} (hr : 0 < r) (hd : Plane.supDist c₁ c₂ < r)
    (h₁ : ∀ P ∈ squarePieces c₁ r, P ∈ pieces) (h₂ : ∀ P ∈ squarePieces c₂ r, P ∈ pieces) :
    ∃ p q : Plane, p ≠ q ∧ p ∈ points ∧ q ∈ points ∧
      p ∈ frontier (closedSquare c₁ r) ∩ frontier (closedSquare c₂ r) ∧
      q ∈ frontier (closedSquare c₁ r) ∩ frontier (closedSquare c₂ r) := by
  -- The cut-point half is `MeetsAreCut` at a singleton meet, exactly as in the vertex lemma.
  have key : ∀ {P Q : Piece} {z : Plane}, P ∈ pieces → Q ∈ pieces → meetOf P Q = {z} →
      z ∈ points := by
    intro P Q z hP hQ hmeet
    have hp : z ∈ meetOf P Q := by rw [hmeet]; exact rfl
    have hPQ : P ≠ Q := by
      rintro rfl
      have hseg : P.seg = {z} := by rw [← hmeet]; exact (Set.inter_self _).symm
      have h1 : P.1 ∈ P.seg := left_mem_segment ℝ _ _
      have h2 : P.2 ∈ P.seg := right_mem_segment ℝ _ _
      rw [hseg, mem_singleton_iff] at h1 h2
      exact hnd P hP (h1.trans h2.symm)
    obtain ⟨u, v, huv, hu, -⟩ := hMeets P hP Q hQ hPQ ⟨z, hp⟩
    have hmem : u ∈ segment ℝ u v := left_mem_segment ℝ _ _
    rw [← huv, hmeet, mem_singleton_iff] at hmem
    exact hmem ▸ hu
  obtain ⟨p, q, hpq, ⟨P, hP, Q, hQ, hp⟩, ⟨P', hP', Q', hQ', hq⟩⟩ := exists_two_meets hr hd
  exact ⟨p, q, hpq, key (h₁ P hP) (h₂ Q hQ) hp, key (h₁ P' hP') (h₂ Q' hQ') hq,
    mem_frontier_of_meetOf_eq_singleton hr.le hP hQ hp,
    mem_frontier_of_meetOf_eq_singleton hr.le hP' hQ' hq⟩

/-! ## Part 3: the uniform-continuity partition

The blueprint asks for "a partition `0 = t₀ < t₁ < ⋯ < t_k = 1`, with `k ≥ 3`, such that every
point of `α([t_{i-1}, t_i])` is at distance less than `ε` from `α(t_{i-1})`", and separately for
a refinement of it inside each piece.  Both are served by the **even** partition: nothing in
the proof uses anything about the partition beyond the mesh bound, and taking `t_i = i/n`
makes "the fine partition refines the coarse one" the arithmetic identity `sample (k*m) (i*m)
= sample k i` rather than a bookkeeping argument.  The number of pieces can be forced to be a
multiple of any prescribed `k` and hence as large as one likes, which covers the `k ≥ 3`
clause. -/

/-- The `i`-th point of the even partition of `[0,1]` into `n` pieces. -/
noncomputable def sample (n i : ℕ) : ℝ := (i : ℝ) / n

@[simp] theorem sample_zero (n : ℕ) : sample n 0 = 0 := by simp [sample]

theorem sample_last {n : ℕ} (hn : 0 < n) : sample n n = 1 := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [sample, div_self hne]

theorem sample_nonneg (n i : ℕ) : 0 ≤ sample n i :=
  div_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg n)

theorem sample_mono {n i j : ℕ} (h : i ≤ j) : sample n i ≤ sample n j := by
  have hij : (i : ℝ) ≤ j := by exact_mod_cast h
  have key : sample n j - sample n i = ((j : ℝ) - i) / n := by simp only [sample]; ring
  have hpos : 0 ≤ ((j : ℝ) - i) / n := div_nonneg (by linarith) (Nat.cast_nonneg n)
  linarith [key, hpos]

theorem sample_strictMono {n i j : ℕ} (hn : 0 < n) (h : i < j) :
    sample n i < sample n j := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hij : (i : ℝ) < j := by exact_mod_cast h
  have key : sample n j - sample n i = ((j : ℝ) - i) / n := by simp only [sample]; ring
  have hpos : 0 < ((j : ℝ) - i) / n := div_pos (by linarith) hnR
  linarith [key, hpos]

theorem sample_le_one {n i : ℕ} (h : i ≤ n) : sample n i ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sample, Nat.le_zero.1 h]
  · rw [← sample_last hn]; exact sample_mono h

theorem sample_mem_I {n i : ℕ} (h : i ≤ n) : sample n i ∈ I :=
  ⟨sample_nonneg n i, sample_le_one h⟩

/-- Consecutive samples are `1/n` apart. -/
theorem sample_succ_sub (n i : ℕ) :
    sample n (i + 1) - sample n i = 1 / n := by
  simp only [sample, Nat.cast_add, Nat.cast_one]
  rw [div_sub_div_same]
  norm_num

/-- The fine partition refines the coarse one: the multiples of `m` among the `k*m` samples
are the `k` samples. -/
theorem sample_mul {k m i : ℕ} (hm : 0 < m) : sample (k * m) (i * m) = sample k i := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  simp only [sample, Nat.cast_mul]
  rw [mul_comm (i : ℝ) (m : ℝ), mul_comm (k : ℝ) (m : ℝ), mul_div_mul_left _ _ hmR]

theorem Icc_sample_subset_I {n i : ℕ} (h : i + 1 ≤ n) :
    Icc (sample n i) (sample n (i + 1)) ⊆ I := fun _ hs =>
  ⟨le_trans (sample_nonneg n i) hs.1, le_trans hs.2 (sample_le_one h)⟩

/-- Every parameter lies in one of the `n` closed cells of the even partition. -/
theorem exists_mem_Icc_sample {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : s ∈ I) :
    ∃ i < n, s ∈ Icc (sample n i) (sample n (i + 1)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set j : ℕ := ⌊s * n⌋₊ with hj
  have hs0 : 0 ≤ s := hs.1
  have hjle : (j : ℝ) ≤ s * n := Nat.floor_le (mul_nonneg hs0 hnR.le)
  have hjlt : s * n < j + 1 := Nat.lt_floor_add_one _
  by_cases hjn : j < n
  · refine ⟨j, hjn, ?_, ?_⟩
    · rw [sample, div_le_iff₀ hnR]; exact hjle
    · rw [sample, le_div_iff₀ hnR]; push_cast; linarith
  · -- The floor can only reach `n` at `s = 1`; then the last cell contains `s`.
    have hjn' : n ≤ j := Nat.not_lt.1 hjn
    have hsn : s * n ≤ n := by nlinarith [hs.2, hnR.le]
    have hjeq : (j : ℝ) ≤ n := le_trans hjle hsn
    have hjn'' : j = n := le_antisymm (by exact_mod_cast hjeq) hjn'
    have hge : (n : ℝ) ≤ s * n := hjn'' ▸ hjle
    have hs1 : s = 1 := le_antisymm hs.2 (by nlinarith [hge, hnR])
    refine ⟨n - 1, by omega, ?_, ?_⟩
    · rw [hs1]; exact sample_le_one (by omega)
    · rw [show n - 1 + 1 = n from by omega, sample_last hn]; exact hs.2

/-- **The uniform-continuity partition.**  For every `ε > 0` and every prescribed `k > 0` there
is a multiple `k * m` of `k` such that on each cell of the even partition into `k * m` pieces
the map moves by less than `ε`.  Taking `k = 1` gives the plain statement; taking `k` to be the
size of a coarser partition makes this one a refinement of it, by `sample_mul`. -/
theorem exists_mesh {α : ℝ → Plane} (hα : ContinuousOn α I) {ε : ℝ} (hε : 0 < ε)
    (k : ℕ) (hk : 0 < k) :
    ∃ m : ℕ, 0 < m ∧ ∀ i < k * m, ∀ s ∈ Icc (sample (k * m) i) (sample (k * m) (i + 1)),
      dist (α s) (α (sample (k * m) i)) < ε := by
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_I.uniformContinuousOn_of_continuous hα) ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N + 1, Nat.succ_pos N, fun i hi s hs => ?_⟩
  set n : ℕ := k * (N + 1) with hn
  have hnpos : 0 < n := Nat.mul_pos hk (Nat.succ_pos N)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  -- `1/n < δ`, because `n ≥ N + 1 > 1/δ`.
  have hstep : 1 / (n : ℝ) < δ := by
    have h1 : (1 : ℝ) / δ < n := by
      refine lt_of_lt_of_le hN ?_
      have : N + 1 ≤ n := by
        calc N + 1 = 1 * (N + 1) := (one_mul _).symm
          _ ≤ k * (N + 1) := Nat.mul_le_mul_right _ hk
      exact_mod_cast le_trans (Nat.le_succ N) this
    rw [div_lt_iff₀ hδ] at h1
    rw [div_lt_iff₀ hnR]
    linarith
  have hiI : sample n i ∈ I := sample_mem_I (by omega)
  have hsI : s ∈ I := Icc_sample_subset_I (n := n) (by omega) hs
  refine hδ' s hsI (sample n i) hiI ?_
  rw [Real.dist_eq, abs_sub_lt_iff]
  have hd := sample_succ_sub n i
  constructor <;> [linarith [hs.1, hs.2]; linarith [hs.1, hs.2]]

/-! ## Part 4: nonadjacent subarcs are at positive distance -/

/-- The `i`-th subarc of the even partition of an arc into `n` pieces. -/
def subarcCell (α : ℝ → Plane) (n i : ℕ) : Set Plane :=
  α '' Icc (sample n i) (sample n (i + 1))

theorem isCompact_subarcCell {α : ℝ → Plane} (hα : ContinuousOn α I) {n i : ℕ}
    (h : i + 1 ≤ n) : IsCompact (subarcCell α n i) :=
  isCompact_image_of_subset_I hα (Icc_sample_subset_I h) isClosed_Icc

theorem subarcCell_nonempty {α : ℝ → Plane} {n i : ℕ} : (subarcCell α n i).Nonempty :=
  ⟨α (sample n i), ⟨sample n i, ⟨le_refl _, sample_mono (Nat.le_succ i)⟩, rfl⟩⟩

/-- Nonadjacent cells of an injective parametrisation are disjoint: their parameter intervals
are, and injectivity carries that to the images. -/
theorem disjoint_subarcCell {α : ℝ → Plane} (hinj : InjOn α I) {n i j : ℕ}
    (hi : i + 1 ≤ n) (hj : j + 1 ≤ n) (hij : i + 2 ≤ j) :
    Disjoint (subarcCell α n i) (subarcCell α n j) := by
  have hn : 0 < n := by omega
  rw [Set.disjoint_left]
  rintro x ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
  have huI : u ∈ I := Icc_sample_subset_I hi hu
  have hvI : v ∈ I := Icc_sample_subset_I hj hv
  have : v = u := hinj hvI huI hvu
  subst this
  have h1 : v ≤ sample n (i + 1) := hu.2
  have h2 : sample n j ≤ v := hv.1
  have hlt : sample n (i + 1) < sample n j := sample_strictMono hn (by omega)
  exact absurd (lt_of_le_of_lt h2 (lt_of_le_of_lt h1 hlt)) (lt_irrefl _)

/-- **Nonadjacent subarcs are at positive distance** — the blueprint's `δ'`.  A finite family
of positive separations, merged by `exists_pos_forall_of_finite`. -/
theorem exists_pos_dist_nonadjacent {α : ℝ → Plane} (hα : ContinuousOn α I) (hinj : InjOn α I)
    {n : ℕ} :
    ∃ ρ > 0, ∀ i < n, ∀ j < n, i + 2 ≤ j →
      ∀ x ∈ subarcCell α n i, ∀ y ∈ subarcCell α n j, ρ ≤ dist x y := by
  classical
  set S : Set (ℕ × ℕ) := {p | p.1 < n ∧ p.2 < n} with hS
  have hSfin : S.Finite := by
    refine Set.Finite.subset (Set.finite_Iio n |>.prod (Set.finite_Iio n)) ?_
    rintro ⟨i, j⟩ ⟨hi, hj⟩
    exact ⟨hi, hj⟩
  have hmono : ∀ p : ℕ × ℕ, ∀ ⦃δ ε : ℝ⦄, 0 < δ → δ ≤ ε →
      (p.1 + 2 ≤ p.2 → ∀ x ∈ subarcCell α n p.1, ∀ y ∈ subarcCell α n p.2, ε ≤ dist x y) →
      (p.1 + 2 ≤ p.2 → ∀ x ∈ subarcCell α n p.1, ∀ y ∈ subarcCell α n p.2, δ ≤ dist x y) :=
    fun _ _ _ _ hle h had x hx y hy => le_trans hle (h had x hx y hy)
  have hex : ∀ p ∈ S, ∃ ε > 0,
      (p.1 + 2 ≤ p.2 → ∀ x ∈ subarcCell α n p.1, ∀ y ∈ subarcCell α n p.2, ε ≤ dist x y) := by
    rintro ⟨i, j⟩ ⟨hi, hj⟩
    by_cases had : i + 2 ≤ j
    · have hcK : IsCompact (subarcCell α n i) := isCompact_subarcCell hα (by omega)
      have hcL : IsCompact (subarcCell α n j) := isCompact_subarcCell hα (by omega)
      obtain ⟨ρ, hρ, hbound⟩ := Plane.exists_dist_pos hcK hcL
        (disjoint_subarcCell hinj (by omega) (by omega) had)
      exact ⟨ρ, hρ, fun _ => hbound⟩
    · exact ⟨1, one_pos, fun h => absurd h had⟩
  obtain ⟨ρ, hρ, hall⟩ := exists_pos_forall_of_finite hSfin hmono hex
  exact ⟨ρ, hρ, fun i hi j hj had => hall (i, j) ⟨hi, hj⟩ had⟩

/-! ## Part 5: the covering clause -/

/-- **Every point of the arc lies in or on one of the small squares.**  This is what makes the
outer face of the assembled graph disjoint from the arc: a point of the arc is either inside
one of the squares — and then separated from the outer face by that square's boundary cycle —
or on one, and then it is a point of the graph. -/
theorem image_subset_iUnion_closedSquare {α : ℝ → Plane} {n : ℕ} (hn : 0 < n) {ε : ℝ}
    (hmesh : ∀ i < n, ∀ s ∈ Icc (sample n i) (sample n (i + 1)),
      dist (α s) (α (sample n i)) < ε) :
    α '' I ⊆ ⋃ i ∈ Finset.range n, closedSquare (α (sample n i)) ε := by
  rintro x ⟨s, hs, rfl⟩
  obtain ⟨i, hi, hmem⟩ := exists_mem_Icc_sample hn hs
  refine Set.mem_iUnion₂.2 ⟨i, Finset.mem_range.2 hi, ?_⟩
  have hd : dist (α s) (α (sample n i)) < ε := hmesh i hi s hmem
  change Plane.supDist (α s) (α (sample n i)) ≤ ε
  calc Plane.supDist (α s) (α (sample n i)) = Plane.supNorm (α s - α (sample n i)) := rfl
    _ ≤ ‖α s - α (sample n i)‖ := Plane.supNorm_le_norm _
    _ = dist (α s) (α (sample n i)) := (dist_eq_norm _ _).symm
    _ ≤ ε := le_of_lt hd

/-! ## The shape of `lem:outer-chain` this module expects to be handed

This is a note to the integrator, not a declaration.  `thm:arc-complement` consumes the
outer-chain lemma exactly once, and the form that makes the assembly short is the following.
`Γ : ℕ → Graph Plane Piece` are the chain graphs, all subgraphs of **one** overlay graph `G`
built from the concatenation of the `squarePieces` of every sample — so that "after subdividing
common points into vertices" is discharged by construction rather than assumed, and so that all
the `Γ i` are `Graph.Compatible` with each other for free (they share edge names because they
share the ambient edge type `Piece`).

```
theorem outer_chain {k : ℕ} (hk : 3 ≤ k) (Γ : ℕ → Graph Plane Piece)
    (drawing : Piece → ℝ → Plane)
    (hfin : ∀ i < k, (Γ i).Finite)
    (hdraw : ∀ i < k, Graph.IsDrawing (Γ i) drawing)
    (h2c : ∀ i < k, (Γ i).IsTwoConnected)
    (hshare : ∀ i, i + 1 < k → ∃ a b : Plane, a ≠ b ∧
      a ∈ V(Γ i) ∧ a ∈ V(Γ (i+1)) ∧ b ∈ V(Γ i) ∧ b ∈ V(Γ (i+1)))
    (hfar : ∀ i j, i < k → j < k → i + 2 ≤ j →
      Disjoint (Graph.pointSet (Γ i) drawing) (Graph.pointSet (Γ j) drawing))
    {x : Plane}
    (houter : ∀ i, i + 1 < k → ¬ Bornology.IsBounded
      (Graph.face ((Γ i).union (Γ (i+1))) drawing x)) :
    ¬ Bornology.IsBounded (Graph.face (chainUnion Γ k) drawing x)
```

with `chainUnion Γ k` the fold of `Graph.union` over `i < k`, exported as a `def` with
`vertexSet` / `edgeSet` / `IsLink` lemmas.  Three things matter for the join:

* **"outer face" must be stated as `¬ IsBounded (face …)`, not as `face … = face … base` for
  some chosen base point.**  `Graph.exists_unbounded_face` and `Graph.unbounded_face_unique`
  make the two equivalent, but the arc-complement proof gets its hypothesis from
  `Graph.beyondSquare_subset_face` applied to a containing square, which is naturally an
  unboundedness statement about `x`'s own face.
* **`hshare` must be about vertices**, which is what `exists_two_common_vertices` and
  `exists_two_cut_points` + `exists_overlayPiece_end_subset` above deliver.  Two common
  *points* would not compose with `Graph.IsTwoConnected.union`.
* **`hfar` is about point sets, not vertex sets.**  The arc-complement proof gets it from
  `exists_pos_dist_nonadjacent`: nonadjacent samples are at distance `≥ δ` while the squares
  have radius `δ/4`, so the two point sets are `δ/2` apart.
-/

end Schoenflies

end

-- Schoenflies.ParitySplitting
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/



/-!
# Parity splitting: a crosscut adds the two crossing counts

Lemma 2.7. A crosscut `P` of a simple closed polygon `C` cuts it into two arcs `A₁, A₂`, and
the two closed curves `Jᵢ = Aᵢ ∪ P` satisfy `π_C = π_{J₁} + π_{J₂}` off `C ∪ P`. The blueprint
calls this identity "the whole of the polygonal crosscut theorem": Lemma 2.6 exhibits two cells
of `Ω ∖ P`, and this is what says there are no others.

## Where the split is made, and why

The crossing count of `Schoenflies/Parity.lean` is a function of a `List Piece`, not of a set,
and not of a `ClosedPolygon`. Two edge lists with the same carrier can have different parity —
a list that traverses one segment twice is the obvious example — so the identity cannot be
stated for the sets `Aᵢ ∪ P`. It is stated, and proved, for **edge lists**:

    the edge list of `C` is `A₁ ++ A₂`, that of `Jᵢ` is `Aᵢ ++ K`,

where `K` is the edge list of the crosscut. Then `π_{J₁} + π_{J₂} = π_{A₁} + π_{A₂} + 2 π_K`
and the crosscut's contribution cancels mod `2`. That is `parity_split`, and it needs no
geometry at all — no simplicity, no direction, no separation. Everything the blueprint's
picture contributes is in the *hypothesis* that the lists decompose that way.

Two mismatches between "the edge list of `Jᵢ` is `Aᵢ` together with `K`" and literal list
equality have to be absorbed, because a consumer building `Jᵢ` as a `ClosedPolygon` controls
neither:

* the edges come in some cyclic order of that polygon's own choosing, and
* one of the two curves must traverse the crosscut backwards, so its pieces are the *reversed*
  pairs.

`SameEdges` is the equivalence that forgives exactly these two: a permutation of the lists
after each piece has been put in canonical order by `Schoenflies.orientPiece`. Parity, carrier,
closedness and non-levelness are all invariant under it (`SameEdges.parity_eq`,
`SameEdges.cover_eq`, `SameEdges.isChainFrom`, `SameEdges.hgt_ne`), so a consumer may hand over
its edge list in whatever order and orientation it happens to have —
`sameEdges_of_perm_reverse_swap` absorbs both mismatches in one step.

Nothing is assumed about the *sets*: `ClosedPolygon.carrier_eq_of_sameEdges` derives
`Jᵢ.carrier = Aᵢ ∪ P` from the edge lists alone, so the geometric hypothesis a consumer has to
discharge is only ever combinatorial.

## The construction

`ClosedPolygon.arcPieces C a k` is the edge list of the arc of `C` that leaves vertex `a` and
runs forward through `k` edges — the object the split produces, exported as an object rather
than hidden behind an existential. Its two governing facts are

* `ClosedPolygon.arcPieces_split_perm`: `arcPieces C a k ++ arcPieces C (a + k) (m + 3 - k)` is
  a permutation of `C.pieces` — the arcs really do partition the edges; and
* `ClosedPolygon.isChainFrom_arcPieces`: the arc's mod-`2` boundary is its two end vertices,
  which is what makes `Aᵢ ++ K` a *closed* chain and hence eligible for every parity theorem.

`IsChainFrom` is the open-path companion of `Schoenflies.IsClosedChain`, stated by the same
duality; `IsChainFrom.isClosedChain_append` is the one-line reason that an arc and a crosscut
with the same two ends close up. `pathPieces` turns a polyline into such a chain, which is how
the crosscut itself is normally presented.

The endpoints of the crosscut are taken to be **vertices** of `C`; the blueprint's opening
move, "subdivide `C` at `p` and `q`", is what puts them there, and is `parity_subdivide`
(Lemma 2.1) applied before any of this. Nothing below re-proves it. A consumer whose crosscut
lands in the interiors of edges rewrites with `parity_subdivide` first and then applies
`parity_split` to the subdivided list, whose hypotheses are about lists and not about polygons;
what such a consumer must supply for itself is the decomposition of the *subdivided* list into
two arcs, which `arcPieces` does not provide — `arcPieces` splits `C.pieces` at vertices.

## Blueprint

* `SameEdges`, `IsChainFrom`, `pathPieces`, `ClosedPolygon.arcPieces` — the definition of the
  split. "After the subdivision the edge set of `C` is the disjoint union of the edge sets of
  `A₁` and `A₂`, and the edge set of `Jᵢ` is that of `Aᵢ` together with that of `P`."
* `parity_split`, `ClosedPolygon.parity_splitting` — Lemma 2.7, equation (2.2)
  `π_C = π_{J₁} + π_{J₂}`.
* `ClosedPolygon.crosscut_inside_exactly_one`, `ClosedPolygon.crosscut_outside_agree` — the
  "Consequently" of Lemma 2.7, which is where Theorem 2.3 enters: a point of `Int(C)` off `P`
  lies inside exactly one of `J₁, J₂`, and a point of `Ext(C)` off `P` lies inside both or
  inside neither.
* `ClosedPolygon.parity_eq_one_iff` — the two halves of the last sentence of Theorem 2.3, read
  as a single criterion.
* `ClosedPolygon.carrier_eq_of_sameEdges`, `ClosedPolygon.notMem_carrier_of_sameEdges` — the
  bridge back to the sets: `Jᵢ` occupies `Aᵢ ∪ P`, so "off `C` and off `P`" is "off `Jᵢ`".

One lemma here strengthens one on `main`: `mark_swap'` drops the non-levelness hypothesis of
`Schoenflies.mark_swap`, because a level edge is crossed from nowhere and so contributes `0`
under either name. Its home is `Schoenflies/Parity.lean`.
-/

open Metric Set

namespace Schoenflies

variable {u p q r : Plane} {L L₁ L₂ L₃ : List Piece} {m : ℕ}

/-! ## Edge lists up to order and orientation

Parity, carrier and closedness are all functions of the *multiset of unoriented* edges. This
section says so, so that a consumer may present the edge list of a curve in any order and with
either name for each edge. -/

/-- A level edge is crossed from nowhere: the ray from `q` would have to leave at a height both
`≥` and `<` the common height of the two ends. -/
theorem not_crosses_of_level {c d : Plane} (h : hgt u c = hgt u d) (q : Plane) :
    ¬ Crosses u (c, d) q := by
  intro hcr
  obtain ⟨h1, h2, -⟩ := hcr
  have e1 : ((c, d) : Piece).1 = c := rfl
  have e2 : ((c, d) : Piece).2 = d := rfl
  rw [e1, e2, h, min_self] at h1
  rw [e1, e2, h, max_self] at h2
  linarith

/-- **The contribution of an edge does not depend on which end is named first.** This is
`Schoenflies.mark_swap` with its non-levelness hypothesis removed: a level edge contributes `0`
under either name. -/
theorem mark_swap' (u : Plane) (P : Piece) (q : Plane) : mark u (P.2, P.1) q = mark u P q := by
  obtain ⟨a, b⟩ := P
  by_cases h : hgt u a = hgt u b
  · rw [mark, mark, if_neg (not_crosses_of_level h.symm q), if_neg (not_crosses_of_level h q)]
  · exact mark_swap h q

/-- Reordering the edges does not change the count. -/
theorem parity_perm (h : L₁.Perm L₂) (u q : Plane) : parity u L₁ q = parity u L₂ q :=
  (h.map fun P => mark u P q).sum_eq

/-- Reordering the edges does not change what they occupy. -/
theorem cover_perm (h : L₁.Perm L₂) : cover L₁ = cover L₂ := by
  ext z
  simp only [cover, mem_iUnion, exists_prop]
  exact ⟨fun ⟨P, hP, hz⟩ => ⟨P, h.mem_iff.1 hP, hz⟩, fun ⟨P, hP, hz⟩ => ⟨P, h.mem_iff.2 hP, hz⟩⟩

/-- `orientPiece` either leaves a piece alone or reverses it; that is all this file uses. -/
theorem orientPiece_eq_or (P : Piece) : orientPiece P = P ∨ orientPiece P = (P.2, P.1) := by
  by_cases h : Precedes P.1 P.2
  · exact Or.inl (orientPiece_of_precedes h)
  · exact Or.inr (orientPiece_of_not_precedes h)

theorem mark_orientPiece (u : Plane) (P : Piece) (q : Plane) :
    mark u (orientPiece P) q = mark u P q := by
  rcases orientPiece_eq_or P with h | h
  · rw [h]
  · rw [h, mark_swap']

theorem parity_map_orientPiece (u : Plane) (L : List Piece) (q : Plane) :
    parity u (L.map orientPiece) q = parity u L q := by
  simp only [parity, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun P _ => mark_orientPiece u P q)

theorem hgt_ne_orientPiece {P : Piece} (h : hgt u P.1 ≠ hgt u P.2) :
    hgt u (orientPiece P).1 ≠ hgt u (orientPiece P).2 := by
  rcases orientPiece_eq_or P with e | e
  · rw [e]; exact h
  · rw [e]; exact fun hh => h hh.symm

theorem hgt_ne_of_orientPiece {P : Piece} (h : hgt u (orientPiece P).1 ≠ hgt u (orientPiece P).2) :
    hgt u P.1 ≠ hgt u P.2 := by
  rcases orientPiece_eq_or P with e | e
  · rw [e] at h; exact h
  · rw [e] at h; exact fun hh => h hh.symm

/-- Orienting a piece does not change its mod-`2` boundary. -/
theorem chainSum_map_orientPiece (f : Plane → ZMod 2) (L : List Piece) :
    ((L.map orientPiece).map fun P => f P.1 + f P.2).sum
      = (L.map fun P => f P.1 + f P.2).sum := by
  simp only [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun P _ => ?_)
  rcases orientPiece_eq_or P with e | e
  · rw [Function.comp_apply, e]
  · rw [Function.comp_apply, e]; exact add_comm _ _

/-- **Two edge lists carry the same edges**: they agree after reordering, each edge being free
to be named by either of its two ends first. This is the relation under which "the edge list of
`Jᵢ` is that of `Aᵢ` together with that of `P`" is true — a `ClosedPolygon` built on `Aᵢ ∪ P`
lists its edges in its own cyclic order, and traverses one of the two pieces backwards. -/
def SameEdges (L₁ L₂ : List Piece) : Prop := (L₁.map orientPiece).Perm (L₂.map orientPiece)

@[refl] theorem SameEdges.refl (L : List Piece) : SameEdges L L := List.Perm.refl _

theorem SameEdges.symm (h : SameEdges L₁ L₂) : SameEdges L₂ L₁ := List.Perm.symm h

theorem SameEdges.trans (h₁ : SameEdges L₁ L₂) (h₂ : SameEdges L₂ L₃) : SameEdges L₁ L₃ :=
  List.Perm.trans h₁ h₂

/-- A reordering is in particular the same edges. -/
theorem SameEdges.of_perm (h : L₁.Perm L₂) : SameEdges L₁ L₂ := h.map _

theorem SameEdges.append {L₁' L₂' : List Piece} (h₁ : SameEdges L₁ L₁') (h₂ : SameEdges L₂ L₂') :
    SameEdges (L₁ ++ L₂) (L₁' ++ L₂') := by
  simpa only [SameEdges, List.map_append] using List.Perm.append h₁ h₂

theorem sameEdges_reverse (L : List Piece) : SameEdges L.reverse L :=
  SameEdges.of_perm (List.reverse_perm L)

/-- **Reversing every edge changes nothing.** This is the clause a consumer needs when its
second curve traverses the crosscut backwards. -/
theorem sameEdges_map_swap (L : List Piece) : SameEdges (L.map fun P => (P.2, P.1)) L := by
  have : (L.map fun P => (P.2, P.1)).map orientPiece = L.map orientPiece := by
    rw [List.map_map]
    exact List.map_congr_left fun P _ => orientPiece_swap P
  rw [SameEdges, this]

/-- **The shape a consumer arrives with.** A `ClosedPolygon` built on `Aᵢ ∪ P` lists its edges
in a cyclic order of its own choosing — any permutation — and one of the two must run the
crosscut backwards, which reverses the list and names every piece the other way round. All of
that is forgiven at once. -/
theorem sameEdges_of_perm_reverse_swap {L A K : List Piece}
    (h : L.Perm (A ++ (K.map fun P => (P.2, P.1)).reverse)) : SameEdges L (A ++ K) :=
  (SameEdges.of_perm h).trans
    (SameEdges.append (SameEdges.refl A) ((sameEdges_reverse _).trans (sameEdges_map_swap K)))

theorem SameEdges.parity_eq (h : SameEdges L₁ L₂) (u q : Plane) :
    parity u L₁ q = parity u L₂ q := by
  rw [← parity_map_orientPiece u L₁ q, ← parity_map_orientPiece u L₂ q]
  exact parity_perm h u q

theorem SameEdges.cover_eq (h : SameEdges L₁ L₂) : cover L₁ = cover L₂ := by
  rw [← cover_map_orientPiece L₁, ← cover_map_orientPiece L₂]
  exact cover_perm h

/-- Every edge of `L₁` is an edge of `L₂`, up to the naming of its two ends. -/
theorem SameEdges.exists_mem (h : SameEdges L₁ L₂) {Q : Piece} (hQ : Q ∈ L₁) :
    ∃ R ∈ L₂, orientPiece R = orientPiece Q := by
  have hmem : orientPiece Q ∈ L₂.map orientPiece :=
    h.mem_iff.1 (List.mem_map_of_mem (f := orientPiece) hQ)
  obtain ⟨R, hR, hRQ⟩ := List.mem_map.1 hmem
  exact ⟨R, hR, hRQ⟩

/-- Non-levelness for a direction transfers: it is a property of the unoriented edge. -/
theorem SameEdges.hgt_ne (h : SameEdges L₁ L₂) (hL : ∀ Q ∈ L₂, hgt u Q.1 ≠ hgt u Q.2) :
    ∀ Q ∈ L₁, hgt u Q.1 ≠ hgt u Q.2 := by
  intro Q hQ
  obtain ⟨R, hR, hRQ⟩ := h.exists_mem hQ
  exact hgt_ne_of_orientPiece (hRQ ▸ hgt_ne_orientPiece (hL R hR))

theorem hgt_ne_append (h₁ : ∀ Q ∈ L₁, hgt u Q.1 ≠ hgt u Q.2)
    (h₂ : ∀ Q ∈ L₂, hgt u Q.1 ≠ hgt u Q.2) : ∀ Q ∈ L₁ ++ L₂, hgt u Q.1 ≠ hgt u Q.2 := by
  intro Q hQ
  rcases List.mem_append.1 hQ with h | h
  · exact h₁ Q h
  · exact h₂ Q h

/-! ## Chains with two ends

`Schoenflies.IsClosedChain` says the mod-`2` boundary of an edge list vanishes. An arc and a
crosscut are not closed; each has a boundary, namely its two ends, and closing them up is the
statement that the two boundaries agree. Stated by the same duality as `IsClosedChain`, so that
the two definitions compose with nothing but `List.sum_append`. -/

/-- `L` is a **chain from `p` to `q`**: its mod-`2` boundary is `p` together with `q`. Stated by
duality, exactly as `Schoenflies.IsClosedChain` is. -/
def IsChainFrom (L : List Piece) (p q : Plane) : Prop :=
  ∀ f : Plane → ZMod 2, (L.map fun P => f P.1 + f P.2).sum = f p + f q

/-- A chain whose two ends coincide is a closed chain, and conversely. -/
theorem isChainFrom_self_iff : IsChainFrom L p p ↔ IsClosedChain L := by
  constructor <;> intro h f
  · rw [h f]; exact add_self_zmod_two _
  · rw [h f]; exact (add_self_zmod_two _).symm

theorem isChainFrom_nil (p : Plane) : IsChainFrom [] p p := fun f => by
  simp [(add_self_zmod_two (f p)).symm]

/-- Chains compose end to end. -/
theorem IsChainFrom.append (h₁ : IsChainFrom L₁ p q) (h₂ : IsChainFrom L₂ q r) :
    IsChainFrom (L₁ ++ L₂) p r := by
  intro f
  rw [List.map_append, List.sum_append, h₁ f, h₂ f]
  linear_combination add_self_zmod_two (f q)

/-- **Two chains with the same two ends close up.** This is the whole reason `Aᵢ ∪ P` is a
closed curve as far as the crossing count is concerned. -/
theorem IsChainFrom.isClosedChain_append (h₁ : IsChainFrom L₁ p q) (h₂ : IsChainFrom L₂ p q) :
    IsClosedChain (L₁ ++ L₂) := by
  intro f
  rw [List.map_append, List.sum_append, h₁ f, h₂ f]
  exact add_self_zmod_two _

theorem SameEdges.isChainFrom (h : SameEdges L₁ L₂) (h₂ : IsChainFrom L₂ p q) :
    IsChainFrom L₁ p q := by
  intro f
  rw [← chainSum_map_orientPiece f L₁, (h.map fun P => f P.1 + f P.2).sum_eq,
    chainSum_map_orientPiece, h₂ f]

theorem SameEdges.isClosedChain (h : SameEdges L₁ L₂) (h₂ : IsClosedChain L₂) :
    IsClosedChain L₁ := by
  intro f
  rw [← chainSum_map_orientPiece f L₁, (h.map fun P => f P.1 + f P.2).sum_eq,
    chainSum_map_orientPiece, h₂ f]

/-! ### The edges of a polyline

How a crosscut is normally presented: a list of points. `pathPieces` reads off its edges, and
`isChainFrom_pathPieces` says its boundary is the two ends of the list. -/

/-- The edges of the polyline `v₀, v₁, …, v_k`. -/
def pathPieces : List Plane → List Piece
  | [] => []
  | [_] => []
  | v :: w :: rest => (v, w) :: pathPieces (w :: rest)

@[simp] theorem pathPieces_nil : pathPieces [] = [] := rfl

@[simp] theorem pathPieces_singleton (v : Plane) : pathPieces [v] = [] := rfl

@[simp] theorem pathPieces_cons_cons (v w : Plane) (rest : List Plane) :
    pathPieces (v :: w :: rest) = (v, w) :: pathPieces (w :: rest) := rfl

/-- **A polyline is a chain from its first point to its last.** -/
theorem isChainFrom_pathPieces (p : Plane) (mid : List Plane) (q : Plane) :
    IsChainFrom (pathPieces (p :: (mid ++ [q]))) p q := by
  induction mid generalizing p with
  | nil =>
    intro f
    simp
  | cons w ws ih =>
    intro f
    rw [List.cons_append, pathPieces_cons_cons, List.map_cons, List.sum_cons, ih w f]
    linear_combination add_self_zmod_two (f w)

/-- The edges of a polyline occupy the polyline. -/
theorem cover_pathPieces (p : Plane) (mid : List Plane) (q : Plane) :
    cover (pathPieces (p :: (mid ++ [q]))) = poly (p :: (mid ++ [q])) := by
  induction mid generalizing p with
  | nil =>
    rw [List.nil_append, pathPieces_cons_cons, pathPieces_singleton, cover_cons, cover_nil,
      poly_cons_cons, poly_singleton, union_empty]
    exact (union_eq_self_of_subset_right
      (singleton_subset_iff.2 (right_mem_segment ℝ p q))).symm
  | cons w ws ih =>
    rw [List.cons_append, pathPieces_cons_cons, cover_cons, ih w, poly_cons_cons]
    rfl

/-! ## The two arcs of a polygon

`arcPieces C a k` is the edge list of the arc of `C` that leaves vertex `a` and runs forward
through `k` edges. Its two ends are vertices `a` and `a + k`, and for `k ≤ m + 3` the two arcs
`arcPieces C a k` and `arcPieces C (a + k) (m + 3 - k)` between them use each edge of `C`
exactly once. -/

namespace ClosedPolygon

variable {C : ClosedPolygon m} {a : ZMod (m + 3)} {k : ℕ}

/-- The edge list of the arc of `C` that leaves vertex `a` and runs forward through `k` edges.
For `k ≤ m + 3` this is one of the two arcs a crosscut with endpoints `C.vertex a` and
`C.vertex (a + k)` cuts `C` into; the other is `arcPieces C (a + k) (m + 3 - k)`. -/
def arcPieces (C : ClosedPolygon m) (a : ZMod (m + 3)) (k : ℕ) : List Piece :=
  (List.range k).map fun t : ℕ => (C.vertex (a + t), C.vertex (a + t + 1))

@[simp] theorem arcPieces_zero (C : ClosedPolygon m) (a : ZMod (m + 3)) :
    C.arcPieces a 0 = [] := rfl

/-- Running through `k + l` edges is running through `k` and then through `l`. -/
theorem arcPieces_add (C : ClosedPolygon m) (a : ZMod (m + 3)) (k l : ℕ) :
    C.arcPieces a (k + l) = C.arcPieces a k ++ C.arcPieces (a + k) l := by
  rw [arcPieces, arcPieces, arcPieces, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply, Nat.cast_add, ← add_assoc]

/-- Running through all `m + 3` edges from vertex `0` is the whole edge list. -/
theorem arcPieces_full (C : ClosedPolygon m) : C.arcPieces 0 (m + 3) = C.pieces := by
  rw [arcPieces, pieces]
  exact List.map_congr_left fun t _ => by rw [zero_add]

/-- Every edge of an arc is an edge of the polygon; non-levelness and nondegeneracy follow. -/
theorem mem_pieces_of_mem_arcPieces {Q : Piece} (hQ : Q ∈ C.arcPieces a k) : Q ∈ C.pieces := by
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hQ
  exact C.mem_pieces _

theorem arcPieces_nondeg (C : ClosedPolygon m) (a : ZMod (m + 3)) (k : ℕ) :
    ∀ Q ∈ C.arcPieces a k, Q.Nondeg :=
  fun _ hQ => C.pieces_nondeg _ (mem_pieces_of_mem_arcPieces hQ)

theorem arcPieces_hgt_ne (hL : ∀ Q ∈ C.pieces, hgt u Q.1 ≠ hgt u Q.2) :
    ∀ Q ∈ C.arcPieces a k, hgt u Q.1 ≠ hgt u Q.2 :=
  fun _ hQ => hL _ (mem_pieces_of_mem_arcPieces hQ)

/-- **An arc is a chain from its first vertex to its last.** The telescoping sum of the
blueprint's "counting edge by edge", read off `Schoenflies.sum_range_boundary`. -/
theorem isChainFrom_arcPieces (C : ClosedPolygon m) (a : ZMod (m + 3)) (k : ℕ) :
    IsChainFrom (C.arcPieces a k) (C.vertex a) (C.vertex (a + k)) := by
  intro f
  have hmap : ((C.arcPieces a k).map fun P => f P.1 + f P.2)
      = (List.range k).map fun j : ℕ =>
          f (C.vertex (a + (j : ZMod (m + 3))))
            + f (C.vertex (a + ((j + 1 : ℕ) : ZMod (m + 3)))) := by
    rw [arcPieces, List.map_map]
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply, natCast_succ, ← add_assoc]
  have key := sum_range_boundary (fun i : ℕ => f (C.vertex (a + (i : ZMod (m + 3))))) k
  rw [hmap, key]
  simp

/-- **The two arcs from a vertex use every edge exactly once.** Cutting the cycle at `a` is a
rotation, and a rotation is a permutation: the list is `X ++ Y` and `C.pieces` is `Y ++ X`. -/
theorem arcPieces_full_perm (C : ClosedPolygon m) (a : ZMod (m + 3)) :
    (C.arcPieces a (m + 3)).Perm C.pieces := by
  have hlt : a.val < m + 3 := ZMod.val_lt a
  have hcast : ((a.val : ℕ) : ZMod (m + 3)) = a := ZMod.natCast_rightInverse a
  -- the tail of the cycle, from `a` back round to `0`
  have hzero : a + ((m + 3 - a.val : ℕ) : ZMod (m + 3)) = 0 := by
    rw [Nat.cast_sub hlt.le, hcast]
    simp
  have hsplit1 : C.arcPieces a (m + 3)
      = C.arcPieces a (m + 3 - a.val) ++ C.arcPieces 0 a.val := by
    have h1 : (m + 3 - a.val) + a.val = m + 3 := by omega
    have h2 := arcPieces_add C a (m + 3 - a.val) a.val
    rwa [h1, hzero] at h2
  have hsplit2 : C.pieces = C.arcPieces 0 a.val ++ C.arcPieces a (m + 3 - a.val) := by
    have h1 : a.val + (m + 3 - a.val) = m + 3 := by omega
    have h2 := arcPieces_add C 0 a.val (m + 3 - a.val)
    rw [h1, arcPieces_full, zero_add, hcast] at h2
    exact h2
  rw [hsplit1, hsplit2]
  exact List.perm_append_comm

/-- **The split.** For `k ≤ m + 3` the two arcs at `a` and `a + k` between them use every edge
of `C` exactly once. -/
theorem arcPieces_split_perm (C : ClosedPolygon m) (a : ZMod (m + 3)) (hk : k ≤ m + 3) :
    (C.arcPieces a k ++ C.arcPieces (a + k) (m + 3 - k)).Perm C.pieces := by
  rw [← arcPieces_add, Nat.add_sub_cancel' hk]
  exact arcPieces_full_perm C a

theorem sameEdges_arcPieces_split (C : ClosedPolygon m) (a : ZMod (m + 3)) (hk : k ≤ m + 3) :
    SameEdges C.pieces (C.arcPieces a k ++ C.arcPieces (a + k) (m + 3 - k)) :=
  SameEdges.of_perm (arcPieces_split_perm C a hk).symm

/-- The two arcs between them carry the polygon. -/
theorem cover_arcPieces_union (C : ClosedPolygon m) (a : ZMod (m + 3)) (hk : k ≤ m + 3) :
    cover (C.arcPieces a k) ∪ cover (C.arcPieces (a + k) (m + 3 - k)) = C.carrier := by
  rw [← cover_append, cover_perm (arcPieces_split_perm C a hk), cover_pieces]

theorem cover_arcPieces_subset (C : ClosedPolygon m) (a : ZMod (m + 3)) (k : ℕ) :
    cover (C.arcPieces a k) ⊆ C.carrier := by
  intro z hz
  obtain ⟨R, hR, hzR⟩ := exists_of_mem_cover hz
  rw [← cover_pieces]
  exact mem_cover (mem_pieces_of_mem_arcPieces hR) hzR

/-- **The two curves of the split are closed chains.** An arc from `C.vertex a` to
`C.vertex (a + k)` and a crosscut with the same two ends close up. -/
theorem isClosedChain_arcPieces_append {K : List Piece}
    (hK : IsChainFrom K (C.vertex a) (C.vertex (a + k))) :
    IsClosedChain (C.arcPieces a k ++ K) :=
  (isChainFrom_arcPieces C a k).isClosedChain_append hK

theorem arcPieces_append_hgt_ne {K : List Piece}
    (hC : ∀ Q ∈ C.pieces, hgt u Q.1 ≠ hgt u Q.2) (hK : ∀ Q ∈ K, hgt u Q.1 ≠ hgt u Q.2) :
    ∀ Q ∈ C.arcPieces a k ++ K, hgt u Q.1 ≠ hgt u Q.2 :=
  hgt_ne_append (arcPieces_hgt_ne hC) hK

/-- **A curve of the split occupies its arc together with the crosscut.** Only the edge list of
`J` is assumed related to the split; its carrier then is what the blueprint calls `Aᵢ ∪ P`. -/
theorem carrier_eq_of_sameEdges {m' : ℕ} {J : ClosedPolygon m'} {K : List Piece}
    (h : SameEdges J.pieces (C.arcPieces a k ++ K)) :
    J.carrier = cover (C.arcPieces a k) ∪ cover K := by
  rw [← cover_pieces, h.cover_eq, cover_append]

/-- Hence a point off `C` and off the crosscut is off `J`: the blueprint's "a point of
`Int(C)` off `P`" needs nothing else. -/
theorem notMem_carrier_of_sameEdges {m' : ℕ} {J : ClosedPolygon m'} {K : List Piece}
    (h : SameEdges J.pieces (C.arcPieces a k ++ K)) {x : Plane} (hxC : x ∉ C.carrier)
    (hxK : x ∉ cover K) : x ∉ J.carrier := by
  rw [carrier_eq_of_sameEdges h]
  rintro (hx | hx)
  · exact hxC (cover_arcPieces_subset C a k hx)
  · exact hxK hx

end ClosedPolygon

/-! ## The identity

Everything above was the definition. The identity itself is one line of `ZMod 2` arithmetic:
the crosscut is counted once in each of `π_{J₁}` and `π_{J₂}`, so its contribution cancels. -/

/-- **Parity splitting** (Lemma 2.7), in edge-list form and with no geometry whatever. If the
edge list of `C` is the two arcs `A₁, A₂` and the edge list of `Jᵢ` is `Aᵢ` together with the
crosscut's list `K` — in each case up to reordering and up to reversing individual edges — then
`π_{J₁} + π_{J₂} = π_C` at *every* point of the plane.

The hypotheses carry all of the blueprint's picture; the proof is that `K` is counted twice. -/
theorem parity_split (u : Plane) {LC A₁ A₂ K : List Piece}
    (hC : SameEdges LC (A₁ ++ A₂)) (h₁ : SameEdges L₁ (A₁ ++ K)) (h₂ : SameEdges L₂ (A₂ ++ K))
    (q : Plane) : parity u L₁ q + parity u L₂ q = parity u LC q := by
  rw [h₁.parity_eq u q, h₂.parity_eq u q, hC.parity_eq u q, parity_append, parity_append,
    parity_append]
  linear_combination add_self_zmod_two (parity u K q)

namespace ClosedPolygon

variable {C : ClosedPolygon m} {a : ZMod (m + 3)} {k : ℕ}

/-- **Parity splitting** (Lemma 2.7) for a simple closed polygon cut at two of its vertices.
`K` is the edge list of the crosscut, `L₁` and `L₂` the edge lists of the two curves
`Jᵢ = Aᵢ ∪ P`; each is required only to carry the right edges, in any order and with either
name for each edge.

No hypothesis on `K` is needed: whatever it is, it is counted once on each side and cancels. -/
theorem parity_splitting (C : ClosedPolygon m) (u : Plane) (a : ZMod (m + 3)) (hk : k ≤ m + 3)
    {K : List Piece} (h₁ : SameEdges L₁ (C.arcPieces a k ++ K))
    (h₂ : SameEdges L₂ (C.arcPieces (a + k) (m + 3 - k) ++ K)) (q : Plane) :
    parity u L₁ q + parity u L₂ q = parity u C.pieces q :=
  parity_split u (sameEdges_arcPieces_split C a hk) h₁ h₂ q

/-! ### What the identity says about the regions

Theorem 2.3 fixes the two values of `π` for each of the three curves — `1` on the bounded
region, `0` on the unbounded one — and the identity then reads off the blueprint's
"consequently". -/

/-- **The crossing count decides the region** (Theorem 2.3, last sentence, as a criterion).
Off the polygon, `π_C = 1` exactly on the bounded region. -/
theorem parity_eq_one_iff (C : ClosedPolygon m) {u : Plane} (hu : Plane.IsDirection u)
    (hL : ∀ Q ∈ C.pieces, hgt u Q.1 ≠ hgt u Q.2) {x : Plane} (hx : x ∉ C.carrier) :
    parity u C.pieces x = 1 ↔ x ∈ inside C.carrier := by
  have hmem : x ∈ inside C.carrier ∪ outside C.carrier := by
    rw [inside_union_outside]; exact hx
  refine ⟨fun h => ?_, C.parity_eq_one_of_mem_inside hu hL⟩
  rcases hmem with h' | h'
  · exact h'
  · rw [C.parity_eq_zero_of_mem_outside hu hL h'] at h
    exact absurd h (by decide)

/-- **A point inside `C` and off the crosscut is inside exactly one of `J₁, J₂`** — the first
half of the "Consequently" of Lemma 2.7. The left side of the splitting identity is `1`, so
exactly one of the two right-hand terms is.

"Off the crosscut" is `x ∉ cover K`; that `x` is off `J₁` and off `J₂` as well is not assumed
but derived, by `notMem_carrier_of_sameEdges`. -/
theorem crosscut_inside_exactly_one {m₁ m₂ : ℕ} (C : ClosedPolygon m) (J₁ : ClosedPolygon m₁)
    (J₂ : ClosedPolygon m₂) {u : Plane} (hu : Plane.IsDirection u)
    (hC : ∀ Q ∈ C.pieces, hgt u Q.1 ≠ hgt u Q.2) {K : List Piece}
    (hK : ∀ Q ∈ K, hgt u Q.1 ≠ hgt u Q.2) (hk : k ≤ m + 3)
    (h₁ : SameEdges J₁.pieces (C.arcPieces a k ++ K))
    (h₂ : SameEdges J₂.pieces (C.arcPieces (a + k) (m + 3 - k) ++ K))
    {x : Plane} (hx : x ∈ inside C.carrier) (hxK : x ∉ cover K) :
    x ∈ inside J₁.carrier ↔ x ∉ inside J₂.carrier := by
  have hJ₁ := h₁.hgt_ne (arcPieces_append_hgt_ne hC hK)
  have hJ₂ := h₂.hgt_ne (arcPieces_append_hgt_ne hC hK)
  have hsum := C.parity_splitting u a hk h₁ h₂ x
  rw [C.parity_eq_one_of_mem_inside hu hC hx] at hsum
  have harith : ∀ s t : ZMod 2, s + t = 1 → (s = 1 ↔ ¬ t = 1) := by decide
  rw [← J₁.parity_eq_one_iff hu hJ₁ (notMem_carrier_of_sameEdges h₁ hx.1 hxK),
    ← J₂.parity_eq_one_iff hu hJ₂ (notMem_carrier_of_sameEdges h₂ hx.1 hxK)]
  exact harith _ _ hsum

/-- **A point outside `C` and off the crosscut is inside both of `J₁, J₂` or inside neither** —
the second half of the "Consequently" of Lemma 2.7. The left side of the splitting identity is
`0`, so the two right-hand terms agree. -/
theorem crosscut_outside_agree {m₁ m₂ : ℕ} (C : ClosedPolygon m) (J₁ : ClosedPolygon m₁)
    (J₂ : ClosedPolygon m₂) {u : Plane} (hu : Plane.IsDirection u)
    (hC : ∀ Q ∈ C.pieces, hgt u Q.1 ≠ hgt u Q.2) {K : List Piece}
    (hK : ∀ Q ∈ K, hgt u Q.1 ≠ hgt u Q.2) (hk : k ≤ m + 3)
    (h₁ : SameEdges J₁.pieces (C.arcPieces a k ++ K))
    (h₂ : SameEdges J₂.pieces (C.arcPieces (a + k) (m + 3 - k) ++ K))
    {x : Plane} (hx : x ∈ outside C.carrier) (hxK : x ∉ cover K) :
    x ∈ inside J₁.carrier ↔ x ∈ inside J₂.carrier := by
  have hJ₁ := h₁.hgt_ne (arcPieces_append_hgt_ne hC hK)
  have hJ₂ := h₂.hgt_ne (arcPieces_append_hgt_ne hC hK)
  have hsum := C.parity_splitting u a hk h₁ h₂ x
  rw [C.parity_eq_zero_of_mem_outside hu hC hx] at hsum
  have harith : ∀ s t : ZMod 2, s + t = 0 → (s = 1 ↔ t = 1) := by decide
  rw [← J₁.parity_eq_one_iff hu hJ₁ (notMem_carrier_of_sameEdges h₁ hx.1 hxK),
    ← J₂.parity_eq_one_iff hu hJ₂ (notMem_carrier_of_sameEdges h₂ hx.1 hxK)]
  exact harith _ _ hsum

end ClosedPolygon

end Schoenflies

end

-- Schoenflies.SkeletonSectors
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/


/-!
# The sector decomposition of a local disk, and the branches that cut it

`Schoenflies/SkeletonLocal.lean` proves the *radial* half of Lemma "Local structure of a
polygonal skeleton" (`lem:local-skeleton-structure`): a point `x` of a finite polygonal plane
graph has a radius `r` at which the closed disk meets the point set exactly in `x` together with
the radii in the *local directions* `Schoenflies.localDirs`. Two things the blueprint proves are
missing there, and this module supplies them.

## 1. The sectors

"Consequently `B(x,r) \ |G|` is a finite union of open circular sectors" is proved here, in the
form the blueprint states it: the punctured disk is the union, over the **consecutive pairs** of
local directions, of the open sectors between them
(`Schoenflies.IsLocalRadius.ball_diff_eq_iUnion_cone`), each of which is open, connected,
nonempty and disjoint from the graph. The sector is `Plane.cone x (Plane.arcCCW d w) r`, the
object `Schoenflies/Strip.lean` already builds; nothing new is defined for it. The union is
disjoint (`Schoenflies.cone_disjoint_of_isSectorPair`), so each sector is exactly a connected
component of the punctured disk
(`Schoenflies.IsLocalRadius.connectedComponentIn_eq_cone`).

"Consecutive" is `Plane.IsSectorPair D d w`: both are in `D`, they are distinct, and no member
of `D` lies strictly inside `arcCCW d w`. **No angle and no sorting is visible in that
definition**, and none is used at a call site. The existence proof does sort, and this is the
piece with no analogue on `main`: read as a *ternary cyclic order*, `Plane.arcCCW` obeys
rotation (`Plane.mem_arcCCW_rotate`), asymmetry (`Plane.notMem_arcCCW_swap`,
`Plane.notMem_arcCCW_asymm`), two transitivity laws (`Plane.arcCCW_trans`,
`Plane.arcCCW_trans'`) and — for genuine directions — totality (`Plane.mem_arcCCW_total`). All
of them are pure sign-of-`det` facts, and the two transitivity laws are one instance each of the
Grassmann identity `Plane.det_mul_det_add`; none of them needs a nondegeneracy hypothesis. Cut
at any direction outside `D` and the cyclic order becomes a linear order; the greatest and the
least element of `D` in it bound the sector containing the cut (`Plane.exists_isSectorPair`).

## 2. The branches

On `main` nothing links `localDirs` to the edges of the graph, so "with pairwise distinct
directions" holds only because a *set* has distinct members. The blueprint derives it, and that
derivation is the mathematical content of the lemma. It is here:

* `Graph.IsDrawing.exists_edge_radial` and `Graph.IsDrawing.edge_radial_unique` — each radial
  segment lies inside exactly one edge arc. The relative interior of the segment is connected
  and contains no vertex, so `Graph.IsDrawing.unique_edge_at` makes "the edge through this
  point" locally constant on it, and the edge arcs being closed and finitely many makes it
  constant.
* `Graph.IsDrawing.not_three_localDirs_on_edge` — one edge carries at most two of them. The
  parametrization of an edge is a continuous injection of a compact interval, hence a closed
  map, so each radial segment pulls back to an *interval* of parameters; three such intervals
  all contain the parameter of `x`, all reach beyond it, and meet pairwise nowhere else, which
  is impossible on a line.
* `Graph.IsDrawing.localDirs_ncard_le` — the two together, counted: there are at most twice as
  many local directions as edges. This is what makes `localDirs` a count of *branches*.

Both steps need a radius at which the disk contains no vertex other than `x`, which
`Schoenflies.IsLocalRadius` does not record and does not imply — a local radius may perfectly
well contain other vertices, sitting out along the radial segments. `Graph.IsLocalDisk` adds
that clause and `Graph.IsDrawing.exists_isLocalDisk` produces it.

## What the consumer gets

`lem:polygonal-side-accessibility` wants, at once: the finitely many sectors, that each is
connected and misses the skeleton, one that meets the prescribed face, and a short straight
segment from `x` into it. `Graph.exists_access_sector` hands over all four about one named
sector, so nothing has to be composed at the call site. The straight segment needs no
shortening: a sector is star-shaped about its apex
(`Schoenflies.openSegment_subset_cone_arcCCW`), so `(x, y)` lies in the very sector `y` is in.

## The two-branch hypothesis

The sector decomposition and `Graph.exists_access_sector` assume that `x` has **at least two**
local directions. That is not cosmetic: with one local direction the complement of the ray in
the disk is a genuine sector of full turn, and `arcCCW d d` is empty, so it is not of the form
`arcCCW d w` for `d, w ∈ localDirs`; with none it is the punctured disk. The
consumer form is `Graph.IsDrawing.exists_access_region`, which returns the connected component
of `y` in the punctured disk — a set with every property of a sector that the accessibility
argument uses, but with no claim that it is bounded by two local directions. Whether the two
degenerate punctured disks are connected is not settled here; it is not needed, because the
component is connected by construction.

## Blueprint

* `Schoenflies.IsLocalRadius.ball_diff_eq_iUnion_cone`,
  `Schoenflies.IsLocalRadius.cone_subset_ball_diff`,
  `Schoenflies.IsLocalRadius.isConnected_cone`, `Schoenflies.isOpen_cone_arcCCW`,
  `Schoenflies.cone_disjoint_of_isSectorPair`,
  `Schoenflies.IsLocalRadius.connectedComponentIn_eq_cone` — "consequently `B(x,r) \ |G|` is a
  finite union of open circular sectors" of `lem:local-skeleton-structure`.
* `Graph.IsDrawing.exists_edge_radial`, `Graph.IsDrawing.edge_radial_unique`,
  `Graph.IsDrawing.not_three_localDirs_on_edge`, `Graph.IsDrawing.localDirs_ncard_le` — "two of
  these radial segments with a common direction would have overlapping relative interiors,
  which is impossible", the distinct-directions step of the same lemma.
* `Graph.IsLocalDisk`, `Graph.IsDrawing.exists_isLocalDisk` — the radius `r₀` of the same lemma,
  with the vertex clause the drawing axioms need.
* `Graph.exists_access_sector`, `Graph.IsDrawing.exists_access_region` — "each sector is
  connected and disjoint from the skeleton … at least one sector lies in `F` … a short straight
  segment from `x` into that sector is a polygonal access arc" of
  `lem:polygonal-side-accessibility`.
* `Plane.mem_arcCCW_rotate`, `Plane.notMem_arcCCW_swap`, `Plane.arcCCW_trans`,
  `Plane.arcCCW_trans'`, `Plane.mem_arcCCW_total`, `Plane.exists_isSectorPair`,
  `Plane.IsSectorPair.unique` — the cyclic order of finitely many directions.
  `app:background`, item 1 lists the two arcs bounded by two directions but not their cyclic
  order; this is the part of "pairwise distinct directions" that the background package does
  not cover.
-/

open Metric Set unitInterval
open scoped Graph

namespace Schoenflies

/-! ### An extreme element of a finite set

The counterclockwise order of directions is a bare relation, not an order instance, so the
sorting step is stated for a relation that is total and transitive *on the set in question*. -/

/-- A finite nonempty set on which a relation is total and transitive has a greatest element. -/
theorem exists_greatest_of_finite {α : Type*} {R : α → α → Prop} {D : Set α}
    (hfin : D.Finite) (hne : D.Nonempty)
    (htot : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → R a b ∨ R b a)
    (htr : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, R a b → R b c → R a c) :
    ∃ m ∈ D, ∀ a ∈ D, a ≠ m → R a m := by
  classical
  -- Induct over finite subsets of `D`, so that the two hypotheses stay attached to `D`.
  suffices H : ∀ T : Finset α, ↑T ⊆ D → T.Nonempty → ∃ m ∈ T, ∀ a ∈ T, a ≠ m → R a m by
    obtain ⟨m, hm, hmax⟩ := H hfin.toFinset (by simp) (by simpa using hne)
    exact ⟨m, by simpa using hm, fun a ha hane => hmax a (by simpa using ha) hane⟩
  intro T
  induction T using Finset.induction_on with
  | empty => intro _ h; simp at h
  | @insert a T ha ih =>
    intro hsub _
    have haD : a ∈ D := hsub (by simp)
    rcases T.eq_empty_or_nonempty with rfl | hTne
    · exact ⟨a, by simp, by intro b hb hbne; simp only [Finset.mem_insert,
        Finset.notMem_empty, or_false] at hb; exact absurd hb hbne⟩
    obtain ⟨m, hm, hmax⟩ := ih (fun x hx => hsub (by simp [hx])) hTne
    have hmD : m ∈ D := hsub (by simp [hm])
    have ham : a ≠ m := fun h => ha (h ▸ hm)
    rcases htot a haD m hmD ham with h | h
    · refine ⟨m, Finset.mem_insert_of_mem hm, fun b hb hbm => ?_⟩
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact h
      · exact hmax b hb hbm
    · refine ⟨a, Finset.mem_insert_self _ _, fun b hb hba => ?_⟩
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact absurd rfl hba
      · rcases eq_or_ne b m with rfl | hbm
        · exact h
        · exact htr b (hsub (by simp [hb])) m hmD a haD (hmax b hb hbm) h

namespace Plane

variable {u v w d z : Plane} {ρ : ℝ}

/-! ### The cyclic order of directions

`Plane.arcCCW u w` is, by definition, the set of `d` for which at least two of the three
consecutive orientation forms of the triple `(u, d, w)` are positive — Sedgewick's `ccw`
predicate on that triple. Reading it as a *ternary cyclic order* rather than as an arc is what
makes a finite set of directions sortable without an angle: the three lemmas below are exactly
the axioms of a cyclic order (rotation, asymmetry, transitivity), and they hold with no
nondegeneracy hypothesis at all. -/

/-- The Grassmann identity for four vectors of the plane: any three of them are linearly
dependent, and expanding that dependence against the fourth gives this relation among the six
orientation forms. Every transitivity below is one instance of it. -/
theorem det_mul_det_add (a b c e : Plane) :
    det a b * det c e - det a c * det b e + det a e * det b c = 0 := by
  simp only [det]; ring

/-- **Rotation.** The cyclic order is invariant under rotating its triple: `d` lies on the arc
counterclockwise from `u` to `w` exactly when `w` lies on the arc counterclockwise from `d` to
`u`. -/
theorem mem_arcCCW_rotate : d ∈ arcCCW u w ↔ w ∈ arcCCW d u := by
  simp only [arcCCW, mem_setOf_eq]
  tauto

/-- A bounding ray is not on its own arc. -/
theorem left_notMem_arcCCW (u w : Plane) : u ∉ arcCCW u w := by
  have h : det w u = -det u w := det_comm w u
  simp only [arcCCW, mem_setOf_eq, det_self, h]
  rintro (⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩) <;> linarith

/-- The other bounding ray is not on the arc either. -/
theorem right_notMem_arcCCW (u w : Plane) : w ∉ arcCCW u w := by
  have h : det w u = -det u w := det_comm w u
  simp only [arcCCW, mem_setOf_eq, det_self, h]
  rintro (⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩) <;> linarith

/-- **Asymmetry.** Transposing the first two entries of the triple negates the cyclic order:
if `v` is counterclockwise of `u` before `w`, then `u` is not counterclockwise of `v` before
`w`. Two of the three orientation forms would have to be positive and two negative. -/
theorem notMem_arcCCW_swap (h : v ∈ arcCCW u w) : u ∉ arcCCW v w := by
  have e1 : det v u = -det u v := det_comm v u
  have e2 : det u w = -det w u := det_comm u w
  have e3 : det w v = -det v w := det_comm w v
  simp only [arcCCW, mem_setOf_eq] at h ⊢
  rw [e1, e3]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rintro (⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩) <;> linarith

/-! #### The two transitivity laws

Both are the same real-arithmetic fact, extracted so that the `det` bookkeeping happens once.
Write `p₁ = det u w`, `p₂ = det w v`, `p₃ = det v u` for the triple `(u, w, v)`, and
`q₂ = det v d`, `q₃ = det d u` for the missing entries of `(u, v, d)`; note `det u v = -p₃`.
The Grassmann identity turns into `p₃ * s₂ = q₃ * p₂ - p₁ * q₂` with `s₂ = det w d`. -/

private theorem trans_aux₁ {p₁ p₂ p₃ q₂ q₃ s₂ : ℝ}
    (hid : p₃ * s₂ = q₃ * p₂ - p₁ * q₂)
    (h1 : (0 < p₁ ∧ 0 < p₂) ∨ (0 < p₂ ∧ 0 < p₃) ∨ (0 < p₃ ∧ 0 < p₁))
    (h2 : (0 < -p₃ ∧ 0 < q₂) ∨ (0 < q₂ ∧ 0 < q₃) ∨ (0 < q₃ ∧ 0 < -p₃)) :
    (0 < p₁ ∧ 0 < s₂) ∨ (0 < s₂ ∧ 0 < q₃) ∨ (0 < q₃ ∧ 0 < p₁) := by
  rcases le_or_gt p₃ 0 with hp₃ | hp₃
  · -- `p₃ ≤ 0` forces the first pair of `h1`, so `p₁` and `p₂` are both positive.
    have hp₁ : 0 < p₁ := by rcases h1 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
    have hp₂ : 0 < p₂ := by rcases h1 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
    rcases lt_or_ge 0 q₃ with hq₃ | hq₃
    · exact Or.inr (Or.inr ⟨hq₃, hp₁⟩)
    · -- `q₃ ≤ 0` forces the first pair of `h2`, and then the identity signs `s₂`.
      have hq₂ : 0 < q₂ := by rcases h2 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
      have hp₃' : p₃ < 0 := by rcases h2 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
      have : 0 < s₂ := by nlinarith
      exact Or.inl ⟨hp₁, this⟩
  · -- `0 < p₃` forces the middle pair of `h2`.
    have hq₂ : 0 < q₂ := by rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
    have hq₃ : 0 < q₃ := by rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
    rcases lt_or_ge 0 p₁ with hp₁ | hp₁
    · exact Or.inr (Or.inr ⟨hq₃, hp₁⟩)
    · have hp₂ : 0 < p₂ := by rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
      have : 0 < s₂ := by nlinarith
      exact Or.inr (Or.inl ⟨this, hq₃⟩)

private theorem trans_aux₂ {p₁ p₂ p₃ q₂ q₃ s₂ : ℝ}
    (hid : p₃ * s₂ = q₃ * p₂ - p₁ * q₂)
    (h1 : (0 < p₁ ∧ 0 < p₂) ∨ (0 < p₂ ∧ 0 < p₃) ∨ (0 < p₃ ∧ 0 < p₁))
    (h2 : (0 < -p₃ ∧ 0 < q₂) ∨ (0 < q₂ ∧ 0 < q₃) ∨ (0 < q₃ ∧ 0 < -p₃)) :
    (0 < p₂ ∧ 0 < q₂) ∨ (0 < q₂ ∧ 0 < -s₂) ∨ (0 < -s₂ ∧ 0 < p₂) := by
  rcases le_or_gt p₃ 0 with hp₃ | hp₃
  · have hp₁ : 0 < p₁ := by rcases h1 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
    have hp₂ : 0 < p₂ := by rcases h1 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
    rcases lt_or_ge 0 q₂ with hq₂ | hq₂
    · exact Or.inl ⟨hp₂, hq₂⟩
    · have hq₃ : 0 < q₃ := by rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
      have hp₃' : p₃ < 0 := by rcases h2 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
      have : s₂ < 0 := by nlinarith
      exact Or.inr (Or.inr ⟨by linarith, hp₂⟩)
  · have hq₂ : 0 < q₂ := by rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
    have hq₃ : 0 < q₃ := by rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
    rcases lt_or_ge 0 p₂ with hp₂ | hp₂
    · exact Or.inl ⟨hp₂, hq₂⟩
    · have hp₁ : 0 < p₁ := by rcases h1 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
      have : s₂ < 0 := by nlinarith
      exact Or.inr (Or.inl ⟨hq₂, by linarith⟩)

/-- The instance of `Plane.det_mul_det_add` that both transitivity laws run on. -/
private theorem grassmann (u w v d : Plane) :
    det v u * det w d = det d u * det w v - det u w * det v d := by
  simp only [det]; ring

/-- **Transitivity, first form.** Counterclockwise order seen from a fixed ray `u` is
transitive: if `w` comes before `v` and `v` before `d`, then `w` comes before `d`. This is what
makes a finite set of directions linearly ordered once a ray to cut at has been chosen. -/
theorem arcCCW_trans (h₁ : w ∈ arcCCW u v) (h₂ : v ∈ arcCCW u d) : w ∈ arcCCW u d := by
  simp only [arcCCW, mem_setOf_eq] at h₁ h₂ ⊢
  have hv : det u v = -det v u := det_comm u v
  rw [hv] at h₂
  exact trans_aux₁ (grassmann u w v d) h₁ h₂

/-- **Transitivity, second form.** The same three rays, read from `w` instead of from `u`: if
`w` comes before `v` and `v` before `d` as seen from `u`, then `v` lies on the arc
counterclockwise from `w` to `d`. This is the step that turns "nothing of the finite set lies
between `u` and the extreme rays" into "nothing lies inside the sector". -/
theorem arcCCW_trans' (h₁ : w ∈ arcCCW u v) (h₂ : v ∈ arcCCW u d) : v ∈ arcCCW w d := by
  simp only [arcCCW, mem_setOf_eq] at h₁ h₂ ⊢
  have hv : det u v = -det v u := det_comm u v
  have hd : det d w = -det w d := det_comm d w
  rw [hv] at h₂
  rw [hd]
  exact trans_aux₂ (grassmann u w v d) h₁ h₂

/-! #### Totality

Totality is the only one of the four order axioms that needs a hypothesis: the two rays being
compared must be genuine directions, distinct from each other and from the ray cut at. -/

/-- A unit vector parallel to `u` is one of the two unit vectors along the line of `u`. -/
theorem eq_dir_or_eq_neg_dir (hu : u ≠ 0) (hv : IsDirection v) (h : det u v = 0) :
    v = dir u ∨ v = -dir u := by
  obtain ⟨c, rfl⟩ := (det_eq_zero_iff_smul u v hu).1 h
  have hn : |c| * ‖u‖ = 1 := by
    have := hv.norm
    rwa [norm_smul, Real.norm_eq_abs] at this
  have hupos : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hc : c = ‖u‖⁻¹ ∨ c = -‖u‖⁻¹ := by
    rcases abs_cases c with ⟨he, _⟩ | ⟨he, _⟩
    · left; rw [he] at hn; field_simp; linarith
    · right; rw [he] at hn; field_simp; linarith
  rcases hc with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (by rw [dir]; module)

private theorem total_aux {A B C : ℝ} (hA : A = 0 → 0 < B * C) (hB : B = 0 → 0 < A * C)
    (hC : C = 0 → 0 < A * B) :
    ((0 < A ∧ 0 < B) ∨ (0 < B ∧ 0 < C) ∨ (0 < C ∧ 0 < A)) ∨
      ((0 < -C ∧ 0 < -B) ∨ (0 < -B ∧ 0 < -A) ∨ (0 < -A ∧ 0 < -C)) := by
  rcases eq_or_ne A 0 with rfl | hA0
  · have h := hA rfl
    rcases lt_trichotomy B 0 with hb | rfl | hb
    · exact Or.inr (Or.inl ⟨by nlinarith, by linarith⟩)
    · simp at h
    · exact Or.inl (Or.inr (Or.inl ⟨hb, by nlinarith⟩))
  rcases eq_or_ne B 0 with rfl | hB0
  · have h := hB rfl
    rcases lt_trichotomy A 0 with ha | rfl | ha
    · exact Or.inr (Or.inr (Or.inr ⟨by linarith, by nlinarith⟩))
    · exact absurd rfl hA0
    · exact Or.inl (Or.inr (Or.inr ⟨by nlinarith, ha⟩))
  rcases eq_or_ne C 0 with rfl | hC0
  · have h := hC rfl
    rcases lt_trichotomy A 0 with ha | rfl | ha
    · exact Or.inr (Or.inr (Or.inl ⟨by nlinarith, by linarith⟩))
    · exact absurd rfl hA0
    · exact Or.inl (Or.inl ⟨ha, by nlinarith⟩)
  -- All three nonzero: whatever the signs, one of the two triples has two positives.
  rcases lt_or_gt_of_ne hA0 with ha | ha <;> rcases lt_or_gt_of_ne hB0 with hb | hb <;>
    rcases lt_or_gt_of_ne hC0 with hc | hc
  all_goals first
    | exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)
    | exact Or.inl (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
    | exact Or.inl (Or.inr (Or.inr ⟨by linarith, by linarith⟩))
    | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩))

/-- **Totality.** Two distinct directions, neither of them the direction of `u`, are comparable
in the counterclockwise order seen from `u`. The three degenerate configurations — one of them
opposite to `u`, or the two opposite to each other — are exactly the three hypotheses of
`total_aux`. -/
theorem mem_arcCCW_total (hu : u ≠ 0) (hv : IsDirection v) (hw : IsDirection w) (hvw : v ≠ w)
    (hvu : v ≠ dir u) (hwu : w ≠ dir u) : v ∈ arcCCW u w ∨ w ∈ arcCCW u v := by
  have hupos : (0 : ℝ) < ‖u‖ := norm_pos_iff.2 hu
  have hdu : dir u = ‖u‖⁻¹ • u := rfl
  -- `A = det u v`, `B = det v w`, `C = det w u`.
  have hAB : det v u = -det u v := det_comm v u
  have hCB : det u w = -det w u := det_comm u w
  have hWV : det w v = -det v w := det_comm w v
  have key : ((0 < det u v ∧ 0 < det v w) ∨ (0 < det v w ∧ 0 < det w u) ∨
      (0 < det w u ∧ 0 < det u v)) ∨
      ((0 < -det w u ∧ 0 < -det v w) ∨ (0 < -det v w ∧ 0 < -det u v) ∨
        (0 < -det u v ∧ 0 < -det w u)) := by
    refine total_aux ?_ ?_ ?_
    · -- `det u v = 0`: then `v = -dir u`, so `det v w` and `det w u` agree up to `‖u‖ > 0`.
      intro h
      have hv' : v = -dir u := (eq_dir_or_eq_neg_dir hu hv h).resolve_left hvu
      have hne : det w u ≠ 0 := by
        intro h0
        have : det u w = 0 := by linarith [det_comm u w]
        rcases eq_dir_or_eq_neg_dir hu hw this with h1 | h1
        · exact hwu h1
        · exact hvw (by rw [hv', h1])
      have hsm : (-(‖u‖⁻¹ • u) : Plane) = (-‖u‖⁻¹) • u := by module
      have he : det v w = ‖u‖⁻¹ * det w u := by
        rw [hv', hdu, hsm, det_smul_left, det_comm u w]
        ring
      rw [he, mul_assoc]
      exact mul_pos (inv_pos.2 hupos) (mul_self_pos.2 hne)
    · -- `det v w = 0`: then `w = -v`, so `det w u = det u v`.
      intro h
      have hw' : w = -v := by
        have hvne : v ≠ 0 := hv.ne_zero
        rcases eq_dir_or_eq_neg_dir hvne hw h with h1 | h1
        · rw [dir, hv.norm] at h1; simp at h1; exact absurd h1.symm hvw
        · rw [dir, hv.norm] at h1; simpa using h1
      have hne : det u v ≠ 0 := by
        intro h0
        have hv' : v = -dir u := (eq_dir_or_eq_neg_dir hu hv h0).resolve_left hvu
        exact hwu (by rw [hw', hv']; module)
      have hsm : (-v : Plane) = (-1 : ℝ) • v := by module
      have he : det w u = det u v := by
        rw [hw', hsm, det_smul_left, det_comm v u]; ring
      rw [he]
      exact mul_self_pos.2 hne
    · -- `det w u = 0`: then `w = -dir u`, so `det v w` and `det u v` agree up to `‖u‖ > 0`.
      intro h
      have h' : det u w = 0 := by linarith [det_comm u w]
      have hw' : w = -dir u := (eq_dir_or_eq_neg_dir hu hw h').resolve_left hwu
      have hne : det u v ≠ 0 := by
        intro h0
        have hv' : v = -dir u := (eq_dir_or_eq_neg_dir hu hv h0).resolve_left hvu
        exact hvw (by rw [hv', hw'])
      have hsm : (-(‖u‖⁻¹ • u) : Plane) = (-‖u‖⁻¹) • u := by module
      have he : det v w = ‖u‖⁻¹ * det u v := by
        rw [hw', hdu, hsm, det_smul_right, det_comm v u]
        ring
      rw [he, mul_comm, mul_assoc]
      exact mul_pos (inv_pos.2 hupos) (mul_self_pos.2 hne)
  simp only [arcCCW, mem_setOf_eq]
  rw [hAB, hCB, hWV]
  rcases key with h | h
  · exact Or.inl h
  · refine Or.inr ?_
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

/-! ### Consecutive directions, and the sector they bound

A finite set `D` of directions cuts the circle of directions into arcs. A pair `(d, w)` of
members of `D` is *consecutive* when nothing of `D` lies strictly between them: that is the
whole of `Plane.IsSectorPair`, and it is stated with no reference to a sorting of `D`.

The existence proof does sort, but only relative to a *free* direction `u` — one that is not in
`D`. Seen from `u` the cyclic order becomes the linear order `v ≺ w ↔ v ∈ arcCCW u w`, whose
greatest and least elements are the two rays bounding the sector `u` lies in. -/

/-- **Asymmetry, transposing the last two entries.** -/
theorem notMem_arcCCW_asymm (h : v ∈ arcCCW u w) : w ∉ arcCCW u v := by
  rw [mem_arcCCW_rotate] at h
  rw [mem_arcCCW_rotate]
  exact notMem_arcCCW_swap h

/-- A unit vector is its own direction. -/
theorem dir_self (hu : IsDirection u) : dir u = u := by
  rw [dir, hu.norm, inv_one, one_smul]

/-- Two distinct directions killed by the orientation form are opposite. -/
theorem eq_neg_of_det_eq_zero (hu : IsDirection u) (hw : IsDirection w) (hne : u ≠ w)
    (h : det u w = 0) : w = -u := by
  rcases eq_dir_or_eq_neg_dir hu.ne_zero hw h with h1 | h1
  · rw [dir_self hu] at h1; exact absurd h1.symm hne
  · rwa [dir_self hu] at h1

/-- The arc counterclockwise from a ray to its opposite is the open half-plane on its left.
This is the sector of a point with exactly two local branches, in a straight line. -/
theorem arcCCW_neg (u : Plane) : arcCCW u (-u) = {v | 0 < det u v} := by
  have hsm : (-u : Plane) = (-1 : ℝ) • u := by module
  have e1 : ∀ v : Plane, det v (-u) = det u v := by
    intro v; rw [hsm, det_smul_right, det_comm v u]; ring
  have e2 : det (-u) u = 0 := by rw [hsm, det_smul_left, det_self, mul_zero]
  ext v
  simp only [arcCCW, mem_setOf_eq, e1, e2]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩) <;> linarith
  · exact fun h => Or.inl ⟨h, h⟩

/-- **The sector between two distinct directions is connected**, whether or not they are
opposite. `Plane.isConnected_arcCCW_ball` assumes `det u w ≠ 0`, which excludes the straight
case; there the arc is a half-plane, and convex. -/
theorem isConnected_arcCCW_ball_of_ne (hu : IsDirection u) (hw : IsDirection w) (hne : u ≠ w)
    (hρ : 0 < ρ) : IsConnected (arcCCW u w ∩ ball (0 : Plane) ρ) := by
  rcases eq_or_ne (det u w) 0 with h | h
  · rw [eq_neg_of_det_eq_zero hu hw hne h, arcCCW_neg]
    have hhalf : (0 : ℝ) < ρ / 2 := by linarith
    refine ⟨⟨(ρ / 2) • perp u, ?_, ?_⟩,
      ((convex_det_right_pos u).inter (convex_ball _ _)).isPreconnected⟩
    · simp only [mem_setOf_eq, det_smul_right, det_perp_self, hu.norm, one_pow, mul_one]
      exact hhalf
    · rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, norm_perp, hu.norm, mul_one,
        abs_of_pos hhalf]
      linarith
  · exact isConnected_arcCCW_ball h hρ

/-- The sector of radius `ρ` at `x` between two distinct directions is connected. -/
theorem isConnected_cone_arcCCW_of_ne (x : Plane) (hu : IsDirection u) (hw : IsDirection w)
    (hne : u ≠ w) (hρ : 0 < ρ) : IsConnected (cone x (arcCCW u w) ρ) := by
  rw [cone_eq_image]
  exact (isConnected_arcCCW_ball_of_ne hu hw hne hρ).image _
    ((continuous_const.add continuous_id).continuousOn)

/-- **`d` and `w` are consecutive in `D`**: both belong to `D`, they are distinct, and no member
of `D` lies strictly inside the arc counterclockwise from `d` to `w`. That arc is then a sector
of the complement of `D`. -/
def IsSectorPair (D : Set Plane) (d w : Plane) : Prop :=
  d ∈ D ∧ w ∈ D ∧ d ≠ w ∧ ∀ v ∈ D, v ∉ arcCCW d w

/-- The consecutive pairs of a finite set of directions, as a set. Indexing the sectors by this
set rather than by a chosen cyclic successor keeps the construction choice-free. -/
def sectorPairs (D : Set Plane) : Set (Plane × Plane) := {p | IsSectorPair D p.1 p.2}

theorem mem_sectorPairs_iff {D : Set Plane} {p : Plane × Plane} :
    p ∈ sectorPairs D ↔ IsSectorPair D p.1 p.2 := Iff.rfl

theorem sectorPairs_finite {D : Set Plane} (hfin : D.Finite) : (sectorPairs D).Finite :=
  (hfin.prod hfin).subset fun _ hp => ⟨hp.1, hp.2.1⟩

/-- **Every free direction lies in a sector.** Given a finite set `D` of at least two
directions and a direction not in `D`, there is a consecutive pair of `D` whose arc contains
it. The two bounding rays are the greatest and the least element of `D` in the counterclockwise
order seen from the free direction. -/
theorem exists_isSectorPair {D : Set Plane} (hfin : D.Finite) (hdir : ∀ v ∈ D, IsDirection v)
    (h2 : ∃ a ∈ D, ∃ b ∈ D, a ≠ b) (hu : u ≠ 0) (hud : dir u ∉ D) :
    ∃ d w, IsSectorPair D d w ∧ u ∈ arcCCW d w := by
  obtain ⟨a₀, ha₀, b₀, hb₀, hab⟩ := h2
  have hne : D.Nonempty := ⟨a₀, ha₀⟩
  have hnotdir : ∀ v ∈ D, v ≠ dir u := fun v hv h => hud (h ▸ hv)
  -- Totality and transitivity of `v ≺ w ↔ v ∈ arcCCW u w` on `D`.
  have htot : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → a ∈ arcCCW u b ∨ b ∈ arcCCW u a := fun a ha b hb hab =>
    mem_arcCCW_total hu (hdir a ha) (hdir b hb) hab (hnotdir a ha) (hnotdir b hb)
  obtain ⟨m, hm, hmax⟩ := exists_greatest_of_finite (R := fun a b => a ∈ arcCCW u b) hfin hne
    htot (fun _ _ _ _ _ _ h₁ h₂ => arcCCW_trans h₁ h₂)
  obtain ⟨n, hn, hmin⟩ := exists_greatest_of_finite (R := fun a b => b ∈ arcCCW u a) hfin hne
    (fun a ha b hb hab => (htot a ha b hb hab).symm)
    (fun _ _ _ _ _ _ h₁ h₂ => arcCCW_trans h₂ h₁)
  -- With two distinct members, the greatest and the least are distinct.
  have hmn : m ≠ n := by
    rintro rfl
    rcases eq_or_ne a₀ m with rfl | h
    · exact notMem_arcCCW_asymm (hmax b₀ hb₀ (Ne.symm hab)) (hmin b₀ hb₀ (Ne.symm hab))
    · exact notMem_arcCCW_asymm (hmax a₀ ha₀ h) (hmin a₀ ha₀ h)
  refine ⟨m, n, ⟨hm, hn, hmn, fun v hv => ?_⟩, ?_⟩
  · rcases eq_or_ne v m with rfl | hvm
    · exact left_notMem_arcCCW _ _
    rcases eq_or_ne v n with rfl | hvn
    · exact right_notMem_arcCCW _ _
    -- `v` is between the least and the greatest, hence outside the sector.
    rw [mem_arcCCW_rotate]
    exact notMem_arcCCW_swap (arcCCW_trans' (hmin v hv hvn) (hmax v hv hvm))
  · -- The least is inside the arc from the greatest back to it, so the free ray is too.
    have h := hmin m hm hmn
    rw [mem_arcCCW_rotate, mem_arcCCW_rotate] at h
    exact h


/-! #### The sector a direction lies in is unique

Distinct consecutive pairs bound disjoint arcs, so the sectors are a *partition* of the free
directions and not merely a cover. The proof is the same cyclic-order calculation as the
existence proof, run backwards: a free direction inside `arcCCW d w` forces `d` to be the
greatest and `w` the least element of `D` in the order seen from it. -/

/-- A positive multiple of a direction which is itself a direction is that direction. -/
private theorem eq_of_smul {c : ℝ} (hc : 0 < c) (hd : IsDirection d) (hz : IsDirection z)
    (h : z = c • d) : z = d := by
  have hc1 : c = 1 := by
    have hn := hz.norm
    rwa [h, norm_smul, Real.norm_eq_abs, abs_of_pos hc, hd.norm, mul_one] at hn
  rw [h, hc1, one_smul]

/-- A direction that is neither bounding ray of an arc and is not on it lies on the
complementary arc. Both the generic case and the straight case `w = -d` are covered. -/
theorem mem_arcCCW_rev_of_notMem {d w z : Plane} (hd : IsDirection d) (hw : IsDirection w)
    (hdw : d ≠ w) (hz : IsDirection z) (hzd : z ≠ d) (hzw : z ≠ w) (h : z ∉ arcCCW d w) :
    z ∈ arcCCW w d := by
  rcases eq_or_ne (det d w) 0 with hdet | hdet
  · -- Straight: the two arcs are the two open half-planes bounded by the line of `d`.
    have hwd : w = -d := eq_neg_of_det_eq_zero hd hw hdw hdet
    have harc : arcCCW d w = {v | 0 < det d v} := by rw [hwd]; exact arcCCW_neg d
    have harc' : arcCCW w d = {v | 0 < det w v} := by
      have hne := arcCCW_neg w
      rw [hwd, neg_neg] at hne
      rw [hwd]
      exact hne
    rw [harc, mem_setOf_eq, not_lt] at h
    rw [harc', mem_setOf_eq, hwd]
    have hdz : det d z ≠ 0 := by
      intro hzero
      rcases eq_dir_or_eq_neg_dir hd.ne_zero hz hzero with h1 | h1
      · exact hzd (by rwa [dir_self hd] at h1)
      · exact hzw (by rw [hwd]; rwa [dir_self hd] at h1)
    have hsm : (-d : Plane) = (-1 : ℝ) • d := by module
    rw [hsm, det_smul_left]
    have : det d z < 0 := lt_of_le_of_ne h hdz
    linarith
  · rcases mem_ray_or_mem_arcCCW' hdet hz.ne_zero with ⟨c, hc, hcz⟩ | ⟨c, hc, hcz⟩ | harc | harc
    · exact absurd (eq_of_smul hc hd hz hcz) hzd
    · exact absurd (eq_of_smul hc hw hz hcz) hzw
    · exact absurd harc h
    · exact harc

/-- **`d` is the greatest element of `D` seen from a direction of its sector.** -/
theorem IsSectorPair.mem_arcCCW_left {D : Set Plane} {d w v z : Plane} (hp : IsSectorPair D d w)
    (hdir : ∀ y ∈ D, IsDirection y) (hv : v ∈ arcCCW d w) (hz : z ∈ D) (hzd : z ≠ d) :
    z ∈ arcCCW v d := by
  have hrot : w ∈ arcCCW v d := mem_arcCCW_rotate.1 hv
  rcases eq_or_ne z w with rfl | hzw
  · exact hrot
  have hzarc : z ∈ arcCCW w d := mem_arcCCW_rev_of_notMem (hdir d hp.1) (hdir w hp.2.1)
    hp.2.2.1 (hdir z hz) hzd hzw (hp.2.2.2 z hz)
  rw [mem_arcCCW_rotate]
  exact arcCCW_trans' hzarc (mem_arcCCW_rotate.1 hrot)

/-- **`w` is the least element of `D` seen from a direction of its sector.** -/
theorem IsSectorPair.mem_arcCCW_right {D : Set Plane} {d w v z : Plane} (hp : IsSectorPair D d w)
    (hdir : ∀ y ∈ D, IsDirection y) (hv : v ∈ arcCCW d w) (hz : z ∈ D) (hzw : z ≠ w) :
    w ∈ arcCCW v z := by
  rcases eq_or_ne z d with rfl | hzd
  · exact mem_arcCCW_rotate.1 hv
  have hzarc : z ∈ arcCCW w d := mem_arcCCW_rev_of_notMem (hdir d hp.1) (hdir w hp.2.1)
    hp.2.2.1 (hdir z hz) hzd hzw (hp.2.2.2 z hz)
  exact arcCCW_trans' hv (mem_arcCCW_rotate.1 (mem_arcCCW_rotate.1 hzarc))

/-- **The sector containing a free direction is unique.** -/
theorem IsSectorPair.unique {D : Set Plane} {d w d' w' v : Plane} (hdir : ∀ y ∈ D, IsDirection y)
    (hp : IsSectorPair D d w) (hp' : IsSectorPair D d' w') (hv : v ∈ arcCCW d w)
    (hv' : v ∈ arcCCW d' w') : d = d' ∧ w = w' := by
  refine ⟨?_, ?_⟩
  · by_contra hne
    exact notMem_arcCCW_asymm (hp.mem_arcCCW_left hdir hv hp'.1 (Ne.symm hne))
      (hp'.mem_arcCCW_left hdir hv' hp.1 hne)
  · by_contra hne
    exact notMem_arcCCW_asymm (hp.mem_arcCCW_right hdir hv hp'.2.1 (Ne.symm hne))
      (hp'.mem_arcCCW_right hdir hv' hp.2.1 hne)

/-- **Distinct consecutive pairs bound disjoint arcs.** -/
theorem arcCCW_disjoint_of_isSectorPair {D : Set Plane} {d w d' w' : Plane}
    (hdir : ∀ y ∈ D, IsDirection y) (hp : IsSectorPair D d w) (hp' : IsSectorPair D d' w')
    (hne : d ≠ d' ∨ w ≠ w') : Disjoint (arcCCW d w) (arcCCW d' w') := by
  rw [Set.disjoint_left]
  intro v hv hv'
  obtain ⟨h1, h2⟩ := IsSectorPair.unique hdir hp hp' hv hv'
  exact hne.elim (fun h => h h1) fun h => h h2


end Plane

/-! ### The punctured local disk is a finite union of open sectors

This is the last clause of `lem:local-skeleton-structure`, "consequently `B(x,r) \ |G|` is a
finite union of open circular sectors". The sectors are indexed by the consecutive pairs of
local directions, and there are finitely many of them because there are finitely many local
directions. -/

variable {S : Set Plane} {x y z : Plane} {r : ℝ}

/-- A sector between two consecutive local directions misses `S` entirely: no point of it is
`x`, because the origin lies on no arc, and no point of it points along a local direction. -/
theorem IsLocalRadius.cone_subset_ball_diff (h : IsLocalRadius S x r) {d w : Plane}
    (hp : Plane.IsSectorPair (localDirs S x) d w) :
    Plane.cone x (Plane.arcCCW d w) r ⊆ ball x r \ S := by
  intro z hz
  obtain ⟨harc, hball⟩ := Plane.mem_cone_iff.1 hz
  -- The origin lies on no arc, so a point of a sector is never the apex.
  have h0 : (0 : Plane) ∉ Plane.arcCCW d w := by
    have := (Plane.notMem_arcCCW_smul d w (le_refl (0 : ℝ))).1
    rwa [zero_smul] at this
  have hne : z - x ≠ 0 := fun hzero => h0 (hzero ▸ harc)
  refine ⟨mem_ball.2 hball, fun hzS => ?_⟩
  rcases (h.2 z hball.le).1 hzS with hzx | hd
  · exact hne (by rw [hzx, sub_self])
  · exact hp.2.2.2 _ hd ((Plane.dir_mem_arcCCW_iff hne).2 harc)

/-- Each sector is connected — and in particular nonempty. -/
theorem IsLocalRadius.isConnected_cone (h : IsLocalRadius S x r) {d w : Plane}
    (hp : Plane.IsSectorPair (localDirs S x) d w) :
    IsConnected (Plane.cone x (Plane.arcCCW d w) r) :=
  Plane.isConnected_cone_arcCCW_of_ne x (isDirection_of_mem_localDirs hp.1)
    (isDirection_of_mem_localDirs hp.2.1) hp.2.2.1 h.pos

/-- Each sector is open. -/
theorem isOpen_cone_arcCCW (x d w : Plane) (r : ℝ) :
    IsOpen (Plane.cone x (Plane.arcCCW d w) r) :=
  Plane.isOpen_cone (Plane.isOpen_arcCCW d w)

/-- **A sector is star-shaped about the apex.** A straight segment from `x` towards a point of
a sector stays in that sector: this is the blueprint's "a short straight segment from `x` into
that sector is a polygonal access arc", with no shortening needed. -/
theorem openSegment_subset_cone_arcCCW {d w : Plane}
    (hz : z ∈ Plane.cone x (Plane.arcCCW d w) r) :
    openSegment ℝ x z ⊆ Plane.cone x (Plane.arcCCW d w) r := by
  obtain ⟨harc, hball⟩ := Plane.mem_cone_iff.1 hz
  intro v hv
  rw [openSegment_eq_image'] at hv
  obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hv
  have hsub : x + θ • (z - x) - x = θ • (z - x) := by module
  refine Plane.mem_cone_iff.2 ⟨?_, ?_⟩
  · rw [hsub]
    exact (Plane.smul_mem_arcCCW hθ0).2 harc
  · rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hθ0, ← dist_eq_norm]
    nlinarith [dist_nonneg (x := z) (y := x)]

/-- **The punctured local disk is the union of the sectors between consecutive local
directions.** The last clause of `lem:local-skeleton-structure`. The hypothesis is that `x` has
at least two local branches; with fewer, `B(x,r) \ S` is connected and is not an arc sector
(see the module note). -/
theorem IsLocalRadius.ball_diff_eq_iUnion_cone (h : IsLocalRadius S x r)
    (hfin : (localDirs S x).Finite)
    (h2 : ∃ a ∈ localDirs S x, ∃ b ∈ localDirs S x, a ≠ b) :
    ball x r \ S =
      ⋃ p ∈ Plane.sectorPairs (localDirs S x), Plane.cone x (Plane.arcCCW p.1 p.2) r := by
  ext z
  constructor
  · rintro ⟨hzb, hzS⟩
    have hzx : z ≠ x := fun hh =>
      hzS ((h.2 z (by rw [hh, dist_self]; exact h.pos.le)).2 (Or.inl hh))
    have hne : z - x ≠ 0 := sub_ne_zero.2 hzx
    have hd : Plane.dir (z - x) ∉ localDirs S x := fun hd =>
      hzS ((h.2 z (mem_ball.1 hzb).le).2 (Or.inr hd))
    obtain ⟨d, w, hp, hmem⟩ := Plane.exists_isSectorPair hfin
      (fun _ hv => isDirection_of_mem_localDirs hv) h2 hne hd
    exact Set.mem_biUnion (show (d, w) ∈ Plane.sectorPairs _ from hp)
      (Plane.mem_cone_iff.2 ⟨hmem, mem_ball.1 hzb⟩)
  · intro hz
    obtain ⟨p, hp, hzp⟩ := Set.mem_iUnion₂.1 hz
    exact h.cone_subset_ball_diff hp hzp


/-- **The sectors are pairwise disjoint**, so the decomposition of the punctured disk is a
partition and not merely a cover. -/
theorem cone_disjoint_of_isSectorPair {d w d' w' : Plane}
    (hp : Plane.IsSectorPair (localDirs S x) d w)
    (hp' : Plane.IsSectorPair (localDirs S x) d' w') (hne : d ≠ d' ∨ w ≠ w') :
    Disjoint (Plane.cone x (Plane.arcCCW d w) r) (Plane.cone x (Plane.arcCCW d' w') r) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  exact Set.disjoint_left.1 (Plane.arcCCW_disjoint_of_isSectorPair
    (fun _ hv => isDirection_of_mem_localDirs hv) hp hp' hne)
    (Plane.mem_cone_iff.1 hz).1 (Plane.mem_cone_iff.1 hz').1


/-- **Each sector is a connected component of the punctured disk.** The sectors are open,
connected, pairwise disjoint and cover, so each is exactly the component of any of its points.
This is what makes "the sector `y` lies in" and "the component of `y`" the same set, and hence
`Graph.exists_access_region` and `Graph.exists_access_sector` two readings of one theorem. -/
theorem IsLocalRadius.connectedComponentIn_eq_cone (h : IsLocalRadius S x r)
    (hfin : (localDirs S x).Finite)
    (h2 : ∃ a ∈ localDirs S x, ∃ b ∈ localDirs S x, a ≠ b) {d w : Plane}
    (hp : Plane.IsSectorPair (localDirs S x) d w) (hz : z ∈ Plane.cone x (Plane.arcCCW d w) r) :
    connectedComponentIn (ball x r \ S) z = Plane.cone x (Plane.arcCCW d w) r := by
  classical
  set U := Plane.cone x (Plane.arcCCW d w) r with hU
  -- The union of all the *other* sectors.
  set V := ⋃ p ∈ Plane.sectorPairs (localDirs S x) \ {(d, w)},
    Plane.cone x (Plane.arcCCW p.1 p.2) r with hV
  have hVopen : IsOpen V := isOpen_biUnion fun p _ => isOpen_cone_arcCCW _ _ _ _
  have hdisj : Disjoint U V := by
    rw [Set.disjoint_left]
    intro y hyU hyV
    obtain ⟨p, hp', hyp⟩ := Set.mem_iUnion₂.1 hyV
    have hne : d ≠ p.1 ∨ w ≠ p.2 := by
      by_contra hcon
      push Not at hcon
      exact hp'.2 (by simpa [Prod.ext_iff] using ⟨hcon.1.symm, hcon.2.symm⟩)
    exact Set.disjoint_left.1 (cone_disjoint_of_isSectorPair hp hp'.1 hne) hyU hyp
  have hcover : ball x r \ S ⊆ U ∪ V := by
    intro y hy
    obtain ⟨p, hp', hyp⟩ := Set.mem_iUnion₂.1 ((h.ball_diff_eq_iUnion_cone hfin h2) ▸ hy)
    rcases eq_or_ne p (d, w) with rfl | hpne
    · exact Or.inl hyp
    · exact Or.inr (Set.mem_biUnion ⟨hp', hpne⟩ hyp)
  refine subset_antisymm ?_ ?_
  · rcases (isPreconnected_connectedComponentIn (F := ball x r \ S) (x := z)).subset_or_subset
      (isOpen_cone_arcCCW _ _ _ _) hVopen hdisj
      ((connectedComponentIn_subset _ _).trans hcover) with hsub | hsub
    · exact hsub
    · exact absurd (hsub (mem_connectedComponentIn (h.cone_subset_ball_diff hp hz))) 
        (Set.disjoint_left.1 hdisj hz)
  · exact (h.isConnected_cone hp).isPreconnected.subset_connectedComponentIn hz
      (h.cone_subset_ball_diff hp)


/-! ### Radial segments, two at a time

Two radial segments with distinct directions meet only at the centre, and the relative interior
of a radial segment stays strictly inside the disk and off the centre. These are the two facts
that turn the drawing axioms into the distinct-directions clause of
`lem:local-skeleton-structure`. -/

/-- A radius in a local direction lies in the set. -/
theorem IsLocalRadius.radial_subset (h : IsLocalRadius S x r) {d : Plane}
    (hd : d ∈ localDirs S x) : segment ℝ x (x + r • d) ⊆ S := by
  intro z hz
  obtain ⟨hdist, hcase⟩ := (mem_radial_iff (isDirection_of_mem_localDirs hd) h.pos).1 hz
  refine (h.2 z hdist).2 ?_
  rcases hcase with hzx | hdir
  · exact Or.inl hzx
  · exact Or.inr (hdir ▸ hd)

/-- **Two radial segments with distinct directions meet only at the centre.** -/
theorem radial_inter_radial {d₁ d₂ : Plane} (hd₁ : Plane.IsDirection d₁)
    (hd₂ : Plane.IsDirection d₂) (hne : d₁ ≠ d₂) (hr : 0 < r) :
    segment ℝ x (x + r • d₁) ∩ segment ℝ x (x + r • d₂) ⊆ {x} := by
  rintro z ⟨h₁, h₂⟩
  obtain ⟨-, hc₁⟩ := (mem_radial_iff hd₁ hr).1 h₁
  obtain ⟨-, hc₂⟩ := (mem_radial_iff hd₂ hr).1 h₂
  rcases hc₁ with hzx | hdir₁
  · exact hzx
  rcases hc₂ with hzx | hdir₂
  · exact hzx
  exact absurd (hdir₁ ▸ hdir₂) hne

/-- The relative interior of a radius avoids the centre and stays strictly inside the disk. -/
theorem mem_openSegment_radial {d : Plane} (hd : Plane.IsDirection d) (hr : 0 < r)
    (hz : z ∈ openSegment ℝ x (x + r • d)) : z ≠ x ∧ dist z x < r := by
  rw [openSegment_eq_image'] at hz
  obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hz
  have hsub : x + θ • (x + r • d - x) - x = (θ * r) • d := by module
  have hdist : dist (x + θ • (x + r • d - x)) x = θ * r := by
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), hd.norm,
      mul_one]
  refine ⟨fun hh => ?_, by rw [hdist]; nlinarith⟩
  rw [← sub_eq_zero, hsub] at hh
  rcases smul_eq_zero.1 hh with h' | h'
  · nlinarith
  · exact hd.ne_zero h'


end Schoenflies

/-! ## Finite polygonal plane graphs

`Schoenflies/SkeletonLocal.lean` produces a local radius from the *point set* of the graph, and
never looks at the edges. The blueprint's proof does: it derives the pairwise distinctness of
the branch directions from the drawing axioms. That derivation is what follows, and it needs
one more thing from the radius than `IsLocalRadius` records — that the disk contains no vertex
other than `x` — because the drawing axioms only control edges away from the vertices. -/

namespace Graph

open Schoenflies

variable {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane} {x d : Plane} {r : ℝ}

/-- **A local disk of a plane graph at `x`**: a local radius for the point set whose closed disk
contains no vertex but possibly `x` itself.

The second clause is not a consequence of the first — a local radius may well contain other
vertices, sitting on the radial segments — and it is exactly what makes the relative interior of
each radial segment a set of *non-vertex* points, where `IsDrawing.unique_edge_at` applies. -/
structure IsLocalDisk (G : Graph Plane β) (drawing : β → ℝ → Plane) (x : Plane) (r : ℝ) :
    Prop where
  /-- The disk meets the point set exactly in the radial segments. -/
  isLocalRadius : IsLocalRadius (pointSet G drawing) x r
  /-- No vertex other than `x` is within `r` of `x`. -/
  vertex_eq : ∀ v ∈ V(G), dist v x ≤ r → v = x

theorem IsLocalDisk.pos (h : IsLocalDisk G drawing x r) : 0 < r := h.isLocalRadius.pos

theorem IsLocalDisk.mono (h : IsLocalDisk G drawing x r) {ε : ℝ} (hε : 0 < ε) (hle : ε ≤ r) :
    IsLocalDisk G drawing x ε :=
  ⟨h.isLocalRadius.mono hε hle, fun v hv hd => h.vertex_eq v hv (hd.trans hle)⟩

/-- **A local disk exists**, by shrinking a local radius below the distance to the other
vertices. -/
theorem IsDrawing.exists_isLocalDisk [G.Finite] (h : IsDrawing G drawing)
    (hpoly : ∀ e ∈ E(G), IsPolygonal (edgeArc drawing e)) (hx : x ∈ pointSet G drawing) :
    ∃ r, IsLocalDisk G drawing x r := by
  obtain ⟨r₀, hr₀⟩ := h.exists_isLocalRadius hpoly hx
  have hfinV : (V(G) \ {x}).Finite := (Graph.finite_vertexSet G).sdiff
  have hdisj : Disjoint ({x} : Set Plane) (V(G) \ {x}) :=
    Set.disjoint_singleton_left.2 (fun hmem => hmem.2 rfl)
  obtain ⟨ρ, hρ, hsep⟩ :=
    Schoenflies.Plane.exists_dist_pos isCompact_singleton hfinV.isCompact hdisj
  refine ⟨min r₀ (ρ / 2), hr₀.mono (lt_min hr₀.pos (by linarith)) (min_le_left _ _),
    fun v hv hdv => ?_⟩
  by_contra hne
  have hmem : v ∈ V(G) \ {x} := ⟨hv, by simpa using hne⟩
  have := hsep x rfl v hmem
  rw [dist_comm] at this
  have h2 : dist v x ≤ ρ / 2 := hdv.trans (min_le_right _ _)
  linarith

/-! ### Each radial segment lies on exactly one edge

The relative interior of a radial segment is connected and meets no vertex, so
`IsDrawing.unique_edge_at` makes "the edge through this point" a locally constant function on
it; the edge arcs being closed and finitely many turns local constancy into global constancy. -/

/-- **Existence.** At a local disk radius, a radial segment lies inside a single edge arc. -/
theorem IsDrawing.exists_edge_radial [G.Finite] (h : IsDrawing G drawing)
    (hr : IsLocalDisk G drawing x r) (hd : d ∈ localDirs (pointSet G drawing) x) :
    ∃ e ∈ E(G), segment ℝ x (x + r • d) ⊆ edgeArc drawing e := by
  classical
  have hdir : Plane.IsDirection d := isDirection_of_mem_localDirs hd
  have hpos : 0 < r := hr.pos
  set O := openSegment ℝ x (x + r • d) with hO
  -- The relative interior of the radius lies in the point set and misses every vertex.
  have hOS : O ⊆ pointSet G drawing :=
    (openSegment_subset_segment ℝ _ _).trans (hr.isLocalRadius.radial_subset hd)
  have hOV : ∀ z ∈ O, z ∉ V(G) := by
    intro z hz hzV
    obtain ⟨hzx, hzr⟩ := mem_openSegment_radial hdir hpos hz
    exact hzx (hr.vertex_eq z hzV hzr.le)
  have hOedge : ∀ z ∈ O, ∃ e ∈ E(G), z ∈ edgeArc drawing e := by
    intro z hz
    rcases hOS hz with hzV | hzE
    · exact absurd hzV (hOV z hz)
    · simpa only [mem_iUnion, exists_prop] using hzE
  -- A point to start from, and the edge through it.
  have hmid : x + (1 / 2 : ℝ) • (x + r • d - x) ∈ O := by
    rw [hO, openSegment_eq_image']
    exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  obtain ⟨e₀, he₀, hp₀⟩ := hOedge _ hmid
  refine ⟨e₀, he₀, ?_⟩
  -- The interior is covered by the arc of `e₀` and by the union of all the other arcs, two
  -- closed sets that cannot both meet it.
  have hrest : IsClosed (⋃ e ∈ E(G) \ {e₀}, edgeArc drawing e) :=
    ((Graph.finite_edgeSet G).sdiff (t := {e₀})).isClosed_biUnion
      fun e he => (h.isCompact_edgeArc he.1).isClosed
  have hcover : O ⊆ edgeArc drawing e₀ ∪ ⋃ e ∈ E(G) \ {e₀}, edgeArc drawing e := by
    intro z hz
    obtain ⟨e, he, hze⟩ := hOedge z hz
    rcases eq_or_ne e e₀ with rfl | hee
    · exact Or.inl hze
    · exact Or.inr (mem_biUnion ⟨he, by simpa using hee⟩ hze)
  have hOsub : O ⊆ edgeArc drawing e₀ := by
    by_contra hcon
    obtain ⟨z, hz, hzn⟩ := Set.not_subset.1 hcon
    have hz2 : z ∈ ⋃ e ∈ E(G) \ {e₀}, edgeArc drawing e := (hcover hz).resolve_left hzn
    obtain ⟨p, hpO, hp1, hp2⟩ :=
      isPreconnected_closed_iff.1 (convex_openSegment (𝕜 := ℝ) x (x + r • d)).isPreconnected
        (edgeArc drawing e₀) (⋃ e ∈ E(G) \ {e₀}, edgeArc drawing e)
        (h.isCompact_edgeArc he₀).isClosed hrest hcover ⟨_, hmid, hp₀⟩ ⟨z, hz, hz2⟩
    obtain ⟨e, he, hpe⟩ := mem_iUnion₂.1 hp2
    exact hOV p hpO (h.arcs_meet_at_vertex he₀ he.1 (Ne.symm (by simpa using he.2)) hp1 hpe)
  -- The arc is closed, so it also carries the two endpoints.
  exact (segment_subset_closure_openSegment).trans
    (closure_minimal hOsub (h.isCompact_edgeArc he₀).isClosed)

/-- **Uniqueness.** Two edges carrying the same radial segment are the same edge: the relative
interior of the segment is off the vertex set, and there a point lies on only one edge. -/
theorem IsDrawing.edge_radial_unique [G.Finite] (h : IsDrawing G drawing)
    (hr : IsLocalDisk G drawing x r) (hdir : Plane.IsDirection d) {e f : β}
    (he : e ∈ E(G)) (hf : f ∈ E(G)) (hse : segment ℝ x (x + r • d) ⊆ edgeArc drawing e)
    (hsf : segment ℝ x (x + r • d) ⊆ edgeArc drawing f) : e = f := by
  set p := x + (1 / 2 : ℝ) • (x + r • d - x) with hp
  have hmid : p ∈ openSegment ℝ x (x + r • d) := by
    rw [hp, openSegment_eq_image']
    exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  obtain ⟨hpx, hpr⟩ := mem_openSegment_radial hdir hr.pos hmid
  have hpV : p ∉ V(G) := fun hV => hpx (hr.vertex_eq p hV hpr.le)
  exact h.unique_edge_at he hf hpV (hse (openSegment_subset_segment ℝ _ _ hmid))
    (hsf (openSegment_subset_segment ℝ _ _ hmid))

/-! ### An edge carries at most two local branches

The parametrization of an edge is a continuous injection of a compact interval, hence a closed
map, so the preimage of a connected subset of its arc is connected
(`IsPreconnected.preimage_of_isClosedMap`). Three radial segments inside one edge arc therefore
pull back to three intervals of parameters, each containing the parameter of `x` and a point
other than it, and meeting pairwise in nothing else. Two of the three lie on the same side of
the parameter of `x`, and then the smaller of the two extra points belongs to both intervals. -/

/-- Two intervals through `t₀` reaching out on the same side must overlap beyond `t₀`. -/
private theorem two_same_side {J J' : Set ℝ} {t₀ a b : ℝ} (hc : IsPreconnected J)
    (hc' : IsPreconnected J') (h₀ : t₀ ∈ J) (h₀' : t₀ ∈ J') (ha : a ∈ J) (hb : b ∈ J')
    (hane : a ≠ t₀) (hbne : b ≠ t₀) (hi : J ∩ J' ⊆ {t₀})
    (hside : (t₀ < a ∧ t₀ < b) ∨ (a < t₀ ∧ b < t₀)) : False := by
  rcases hside with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · rcases le_total a b with hab | hab
    · exact hane (hi ⟨ha, hc'.Icc_subset h₀' hb ⟨hA.le, hab⟩⟩)
    · exact hbne (hi ⟨hc.Icc_subset h₀ ha ⟨hB.le, hab⟩, hb⟩)
  · rcases le_total a b with hab | hab
    · exact hbne (hi ⟨hc.Icc_subset ha h₀ ⟨hab, hB.le⟩, hb⟩)
    · exact hane (hi ⟨ha, hc'.Icc_subset hb h₀' ⟨hab, hA.le⟩⟩)

/-- Three such intervals are impossible: two of them reach out on the same side. -/
private theorem three_intervals {J₁ J₂ J₃ : Set ℝ} {t₀ t₁ t₂ t₃ : ℝ}
    (hc₁ : IsPreconnected J₁) (hc₂ : IsPreconnected J₂) (hc₃ : IsPreconnected J₃)
    (h₀₁ : t₀ ∈ J₁) (h₀₂ : t₀ ∈ J₂) (h₀₃ : t₀ ∈ J₃)
    (h₁ : t₁ ∈ J₁) (h₂ : t₂ ∈ J₂) (h₃ : t₃ ∈ J₃)
    (n₁ : t₁ ≠ t₀) (n₂ : t₂ ≠ t₀) (n₃ : t₃ ≠ t₀)
    (i₁₂ : J₁ ∩ J₂ ⊆ {t₀}) (i₁₃ : J₁ ∩ J₃ ⊆ {t₀}) (i₂₃ : J₂ ∩ J₃ ⊆ {t₀}) : False := by
  rcases lt_or_gt_of_ne n₁ with s₁ | s₁ <;> rcases lt_or_gt_of_ne n₂ with s₂ | s₂ <;>
    rcases lt_or_gt_of_ne n₃ with s₃ | s₃ <;>
  first
    | exact two_same_side hc₁ hc₂ h₀₁ h₀₂ h₁ h₂ n₁ n₂ i₁₂ (by tauto)
    | exact two_same_side hc₁ hc₃ h₀₁ h₀₃ h₁ h₃ n₁ n₃ i₁₃ (by tauto)
    | exact two_same_side hc₂ hc₃ h₀₂ h₀₃ h₂ h₃ n₂ n₃ i₂₃ (by tauto)

/-- **An edge carries at most two local branches at `x`** — the blueprint's "two of these radial
segments with a common direction would have overlapping relative interiors, which is
impossible", in the shape it is actually used: three distinct directions cannot all be carried
by one edge. Together with `IsDrawing.exists_edge_radial` and `IsDrawing.edge_radial_unique`
this says that the local directions at `x` are in bijection with the local branches, so the
radial segments of `lem:local-skeleton-structure` really do have pairwise distinct
directions. -/
theorem IsDrawing.not_three_localDirs_on_edge [G.Finite] (h : IsDrawing G drawing)
    (hr : IsLocalDisk G drawing x r) {e : β} (he : e ∈ E(G)) {d₁ d₂ d₃ : Plane}
    (hd₁ : Plane.IsDirection d₁) (hd₂ : Plane.IsDirection d₂) (hd₃ : Plane.IsDirection d₃)
    (h₁₂ : d₁ ≠ d₂) (h₁₃ : d₁ ≠ d₃) (h₂₃ : d₂ ≠ d₃)
    (hs₁ : segment ℝ x (x + r • d₁) ⊆ edgeArc drawing e)
    (hs₂ : segment ℝ x (x + r • d₂) ⊆ edgeArc drawing e)
    (hs₃ : segment ℝ x (x + r • d₃) ⊆ edgeArc drawing e) : False := by
  obtain ⟨hcont, hinj, -⟩ := h.edge_param he
  haveI : CompactSpace ↥(I : Set ℝ) := isCompact_iff_compactSpace.1 isCompact_I
  set φ : ↥(I : Set ℝ) → Plane := Set.restrict I (drawing e) with hφdef
  have hφi : Function.Injective φ := Set.injOn_iff_injective.1 hinj
  have hcm : IsClosedMap φ := (hcont.restrict).isClosedMap
  have hrange : Set.range φ = edgeArc drawing e := Set.range_restrict _ _
  -- The preimage of a radial segment is a connected set of parameters.
  have hpre : ∀ dd : Plane, segment ℝ x (x + r • dd) ⊆ edgeArc drawing e →
      IsPreconnected (Subtype.val '' (φ ⁻¹' segment ℝ x (x + r • dd))) := by
    intro dd hsub
    refine IsPreconnected.image ?_ _ continuous_subtype_val.continuousOn
    exact ((convex_segment x (x + r • dd)).isPreconnected).preimage_of_isClosedMap hφi hcm
      (by rw [hrange]; exact hsub)
  -- The parameter of `x`, and one parameter on each of the three branches.
  have hxr : x ∈ Set.range φ := by rw [hrange]; exact hs₁ (left_mem_segment ℝ _ _)
  obtain ⟨τ₀, hτ₀⟩ := hxr
  have hend : ∀ dd : Plane, Plane.IsDirection dd →
      segment ℝ x (x + r • dd) ⊆ edgeArc drawing e →
      ∃ τ : ↥(I : Set ℝ), φ τ = x + r • dd ∧ (τ : ℝ) ≠ (τ₀ : ℝ) := by
    intro dd hdd hsub
    have hmem : x + r • dd ∈ Set.range φ := by rw [hrange]; exact hsub (right_mem_segment ℝ _ _)
    obtain ⟨τ, hτ⟩ := hmem
    refine ⟨τ, hτ, fun hval => ?_⟩
    have : τ = τ₀ := Subtype.ext hval
    rw [this, hτ₀] at hτ
    have hz : r • dd = 0 := by
      have := sub_eq_zero.2 hτ.symm
      rwa [show x + r • dd - x = r • dd by module] at this
    rcases smul_eq_zero.1 hz with h' | h'
    · exact absurd h' hr.pos.ne'
    · exact hdd.ne_zero h'
  obtain ⟨τ₁, hτ₁, n₁⟩ := hend d₁ hd₁ hs₁
  obtain ⟨τ₂, hτ₂, n₂⟩ := hend d₂ hd₂ hs₂
  obtain ⟨τ₃, hτ₃, n₃⟩ := hend d₃ hd₃ hs₃
  -- Two branches share only the parameter of `x`.
  have hinter : ∀ dd dd' : Plane, Plane.IsDirection dd → Plane.IsDirection dd' → dd ≠ dd' →
      (Subtype.val '' (φ ⁻¹' segment ℝ x (x + r • dd))) ∩
        (Subtype.val '' (φ ⁻¹' segment ℝ x (x + r • dd'))) ⊆ {(τ₀ : ℝ)} := by
    rintro dd dd' hdd hdd' hne s ⟨⟨τ, hτ, rfl⟩, ⟨τ', hτ', hval⟩⟩
    have hττ : τ' = τ := Subtype.ext hval
    subst hττ
    have hx : φ τ' = x :=
      Set.mem_singleton_iff.1 (radial_inter_radial hdd hdd' hne hr.pos ⟨hτ, hτ'⟩)
    have hτ₀' : τ' = τ₀ := hφi (by rw [hx, hτ₀])
    exact Set.mem_singleton_iff.2 (by rw [hτ₀'])
  refine three_intervals (hpre d₁ hs₁) (hpre d₂ hs₂) (hpre d₃ hs₃)
    ⟨τ₀, by simpa [hτ₀] using left_mem_segment ℝ x (x + r • d₁), rfl⟩
    ⟨τ₀, by simpa [hτ₀] using left_mem_segment ℝ x (x + r • d₂), rfl⟩
    ⟨τ₀, by simpa [hτ₀] using left_mem_segment ℝ x (x + r • d₃), rfl⟩
    ⟨τ₁, by simpa [hτ₁] using right_mem_segment ℝ x (x + r • d₁), rfl⟩
    ⟨τ₂, by simpa [hτ₂] using right_mem_segment ℝ x (x + r • d₂), rfl⟩
    ⟨τ₃, by simpa [hτ₃] using right_mem_segment ℝ x (x + r • d₃), rfl⟩
    n₁ n₂ n₃ (hinter d₁ d₂ hd₁ hd₂ h₁₂) (hinter d₁ d₃ hd₁ hd₃ h₁₃) (hinter d₂ d₃ hd₂ hd₃ h₂₃)

/-- **The local directions are the local branches, counted.** Each local direction is carried by
exactly one edge and each edge carries at most two of them, so there are at most twice as many
local directions as edges. This is the quantitative packaging of the blueprint's
"finitely many straight segments from `x` with pairwise distinct directions": the count is a
count of *branches*, not of an unrelated set of rays. -/
theorem IsDrawing.localDirs_ncard_le [G.Finite] (h : IsDrawing G drawing)
    (hr : IsLocalDisk G drawing x r) (hfin : (localDirs (pointSet G drawing) x).Finite) :
    (localDirs (pointSet G drawing) x).ncard ≤ 2 * E(G).ncard := by
  classical
  rcases isEmpty_or_nonempty β with hβ | hβ
  · -- With no edges at all there is no local direction either.
    have hempty : localDirs (pointSet G drawing) x = ∅ := by
      ext d
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hd
      obtain ⟨e, -, -⟩ := h.exists_edge_radial hr hd
      exact hβ.false e
    simp [hempty]
  have hex : ∀ d : Plane, ∃ e, d ∈ localDirs (pointSet G drawing) x →
      e ∈ E(G) ∧ segment ℝ x (x + r • d) ⊆ edgeArc drawing e := by
    intro d
    by_cases hd : d ∈ localDirs (pointSet G drawing) x
    · obtain ⟨e, he, hs⟩ := h.exists_edge_radial hr hd
      exact ⟨e, fun _ => ⟨he, hs⟩⟩
    · exact ⟨Classical.arbitrary β, fun hc => absurd hc hd⟩
  choose f hf using hex
  have hmaps : ∀ d ∈ hfin.toFinset, f d ∈ G.edgeFinset := fun d hd =>
    Graph.mem_edgeFinset.2 (hf d (hfin.mem_toFinset.1 hd)).1
  have hfib : ∀ e ∈ G.edgeFinset,
      (Finset.filter (fun d => f d = e) hfin.toFinset).card ≤ 2 := by
    intro e he
    by_contra hcon
    push Not at hcon
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 hcon
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at ha hb hc
    exact h.not_three_localDirs_on_edge hr (Graph.mem_edgeFinset.1 he)
      (isDirection_of_mem_localDirs ha.1) (isDirection_of_mem_localDirs hb.1)
      (isDirection_of_mem_localDirs hc.1) hab hac hbc
      (ha.2 ▸ (hf a ha.1).2) (hb.2 ▸ (hf b hb.1).2) (hc.2 ▸ (hf c hc.1).2)
  have hcard := Finset.card_le_mul_card_image_of_maps_to hmaps 2 hfib
  have hE : E(G).ncard = (G.edgeFinset).card :=
    Set.ncard_eq_toFinset_card _ (Graph.finite_edgeSet G)
  have hD : (localDirs (pointSet G drawing) x).ncard = (hfin.toFinset).card :=
    Set.ncard_eq_toFinset_card _ hfin
  rw [hD, hE]
  exact hcard

/-! ### The access sector

`lem:polygonal-side-accessibility` needs four things at once: the finitely many sectors, that
each is connected and misses the skeleton, one that meets the prescribed face, and a short
straight segment from `x` into it. `IsDrawing.exists_access_sector` delivers all four about a
single named sector, so that the consumer never has to compose three lemmas. -/

/-- **The access sector** (`lem:polygonal-side-accessibility`, the local step). A point `y` of
the exterior inside a local disk about `x` lies in one of the sectors between consecutive local
directions, and that sector is open, connected, nonempty, disjoint from the graph, contained in
`y`'s own face, and reached from `x` by the straight segment `(x, y)`. -/
theorem exists_access_sector {y : Plane}
    (hr : IsLocalRadius (pointSet G drawing) x r)
    (hfin : (localDirs (pointSet G drawing) x).Finite)
    (h2 : ∃ a ∈ localDirs (pointSet G drawing) x,
      ∃ b ∈ localDirs (pointSet G drawing) x, a ≠ b)
    (hy : y ∈ ball x r) (hyE : y ∈ exterior G drawing) :
    ∃ d w, Plane.IsSectorPair (localDirs (pointSet G drawing) x) d w ∧
      y ∈ Plane.cone x (Plane.arcCCW d w) r ∧
      IsOpen (Plane.cone x (Plane.arcCCW d w) r) ∧
      IsConnected (Plane.cone x (Plane.arcCCW d w) r) ∧
      Plane.cone x (Plane.arcCCW d w) r ⊆ ball x r \ pointSet G drawing ∧
      Plane.cone x (Plane.arcCCW d w) r ⊆ face G drawing y ∧
      openSegment ℝ x y ⊆ Plane.cone x (Plane.arcCCW d w) r := by
  have hyS : y ∉ pointSet G drawing := hyE
  have hyx : y ≠ x := fun hh =>
    hyS ((hr.2 y (by rw [hh, dist_self]; exact hr.pos.le)).2 (Or.inl hh))
  have hne : y - x ≠ 0 := sub_ne_zero.2 hyx
  have hdy : Plane.dir (y - x) ∉ localDirs (pointSet G drawing) x := fun hd =>
    hyS ((hr.2 y (mem_ball.1 hy).le).2 (Or.inr hd))
  obtain ⟨d, w, hp, hmem⟩ := Plane.exists_isSectorPair hfin
    (fun _ hv => isDirection_of_mem_localDirs hv) h2 hne hdy
  have hycone : y ∈ Plane.cone x (Plane.arcCCW d w) r :=
    Plane.mem_cone_iff.2 ⟨hmem, mem_ball.1 hy⟩
  have hsub : Plane.cone x (Plane.arcCCW d w) r ⊆ ball x r \ pointSet G drawing :=
    hr.cone_subset_ball_diff hp
  refine ⟨d, w, hp, hycone, isOpen_cone_arcCCW _ _ _ _, hr.isConnected_cone hp, hsub, ?_,
    openSegment_subset_cone_arcCCW hycone⟩
  -- A connected subset of the exterior through `y` lies in `y`'s face.
  exact (hr.isConnected_cone hp).isPreconnected.subset_connectedComponentIn hycone
    (fun z hz => (hsub hz).2)

/-- **The access region, with no hypothesis on the number of branches.** The connected component
of `y` in the punctured disk has every property `lem:polygonal-side-accessibility` asks of the
sector: it is open, connected, misses the graph, lies in `y`'s face, and contains the straight
segment from `x` to `y`. When `x` has at least two local branches it *is* a sector, by
`Graph.exists_access_sector`; with fewer it is the whole punctured disk, which is not an arc
sector, and this is the form to use. -/
theorem IsDrawing.exists_access_region [G.Finite] (h : IsDrawing G drawing) {y : Plane}
    (hr : IsLocalRadius (pointSet G drawing) x r) (hy : y ∈ ball x r)
    (hyE : y ∈ exterior G drawing) :
    ∃ N : Set Plane, y ∈ N ∧ IsOpen N ∧ IsConnected N ∧
      N ⊆ ball x r \ pointSet G drawing ∧ N ⊆ face G drawing y ∧ openSegment ℝ x y ⊆ N := by
  have hyS : y ∉ pointSet G drawing := hyE
  have hyd : y ∈ ball x r \ pointSet G drawing := ⟨hy, hyS⟩
  have hopen : IsOpen (ball x r \ pointSet G drawing) := isOpen_ball.sdiff h.isClosed_pointSet
  refine ⟨connectedComponentIn (ball x r \ pointSet G drawing) y, mem_connectedComponentIn hyd,
    Schoenflies.Plane.isOpen_connectedComponentIn hopen,
    ⟨⟨y, mem_connectedComponentIn hyd⟩, isPreconnected_connectedComponentIn⟩,
    connectedComponentIn_subset _ _, ?_, ?_⟩
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hyd) fun z hz => (connectedComponentIn_subset _ _ hz).2
  · -- The half-open segment `(x, y]` is connected, misses the graph and contains `y`.
    have hTsub : AffineMap.lineMap x y '' Ioc (0 : ℝ) 1 ⊆ ball x r \ pointSet G drawing := by
      rintro w ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      rcases eq_or_lt_of_le hθ1 with rfl | hlt
      · rwa [AffineMap.lineMap_apply_one]
      · exact hr.openSegment_subset_ball_diff hy hyS
          (by rw [openSegment_eq_image_lineMap]; exact ⟨θ, ⟨hθ0, hlt⟩, rfl⟩)
    have hconn : IsPreconnected (AffineMap.lineMap x y '' Ioc (0 : ℝ) 1) :=
      ((convex_Ioc (0 : ℝ) 1).affine_image (AffineMap.lineMap x y)).isPreconnected
    have hyT : y ∈ AffineMap.lineMap x y '' Ioc (0 : ℝ) 1 :=
      ⟨1, ⟨zero_lt_one, le_refl 1⟩, AffineMap.lineMap_apply_one x y⟩
    refine subset_trans ?_ (hconn.subset_connectedComponentIn hyT hTsub)
    rw [openSegment_eq_image_lineMap]
    exact Set.image_mono Ioo_subset_Ioc_self

end Graph

end

-- Schoenflies.SquareMeshFixed
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/



/-!
# The anchored square mesh: the three gaps an audit found

`Schoenflies/SquareMesh.lean` and `Schoenflies/SquareMeshConnected.lean` deliver
`prop:anchored-square-mesh` between them. An adversarial audit of the second found three real
gaps; this module closes what can be closed and states, as explicit hypotheses, what cannot.

## Gap 3 — the dropped subdivision step

The blueprint proves the inner grid 2-connected "by the same ear construction used for `K`,
together with `lem:subdivision-ear-preserve`". `SquareMeshConnected.gridGraph_isTwoConnected`
supplies the ear half (as a chain of `Graph.IsTwoConnected.union`s) and **drops the
subdivision half entirely** — yet the mesh subdivides the grid, at the four corners of the
inner square, at every point `λ zᵢ`, and at every crossing the overlay finds. A grid that is
2-connected before subdivision and unproved after it is of no use to the proposition.

`pieceListGraph_subdivide_isTwoConnected` is the missing half, in the vocabulary of
`Schoenflies/Subdivide.lean`: subdividing a list of segments whose graph is 2-connected, at
any list of points that cut it *cleanly* (`CleanCut`: each point interior to at most one
segment, and interior to none once it is an end of one), leaves the graph 2-connected. It is
`Graph.IsTwoConnected.replace_edge_by_path` — `lem:subdivision-ear-preserve` (a) — iterated,
with the two-edge replacement path built by `isPathGraph_pair`.

For a grid the cleanliness hypothesis is **free**: two distinct grid edges meet only at a grid
point, and a grid point interior to a grid edge does not exist. So
`gridGraph_subdivide_isTwoConnected` has no hypothesis on the points at all.

## Gap 2 — the outer cycle was instantiated at the wrong square

`SquareMeshConnected.edgesCover_gridBoundary_modelCurve` pins the grid to `xc 0 = -1`,
`xc m = 1`, `yc 0 = -1`, `yc n = 1`: a grid spanning **all** of `Q`, whose boundary cycle is
`S`. The audit says such a grid cannot be the mesh, and it is right. The obstruction is
`gridGraph_full_square_aligned_ends` below: for `0 < i < m` the two grid points `(xc i, -1)`
and `(xc i, 1)` both lie on `S` and both carry an internal edge — the vertical edges at the
bottom and top of the column `i` — neither of which lies on `S`. Clause 3 of the proposition
then demands that *both* be fresh points of `u(𝒜)`, and clause 2 demands a grid line through
every old boundary vertex, which manufactures such a pair on the opposite side. Nothing about
`u(𝒜)` supplies pairs of points with a common coordinate: it is merely dense. The theorem is
true; the *instantiation* is wrong.

The blueprint's grid fills the **inner** square `λQ`, `λ < 1`, which touches `S` nowhere;
`edgesCover_gridBoundary_ringSet` is the corrected statement — the boundary cycle of a grid on
`[-r, r]²` occupies `ringSet r` — and `gridGraph_inner_cycle` packages it with the
disjointness from `S` that makes the freshness clauses vacuous for the grid.

## Gap 1 — nothing was proved about `squareMesh` itself

`squareMesh δ fresh anchors` is `overlayGraph` applied to the mesh segments and to a list of
cut points obtained from `exists_cut_points` **by choice**. Its edges are the pieces of a
subdivision nobody can enumerate, so no clause about *its* combinatorics follows from the grid
results, which are about a different graph.

One general fact about `overlayGraph` is missing, and it is stated here as the explicit
hypothesis `SubdividesToPath`: *the overlay edges lying inside a source segment are exactly the
edges of a path of the overlay from one end of that segment to the other.* That is a statement
about `Schoenflies.overlayGraph` and `Schoenflies.subdivide` alone — believed, and
dischargeable, since the pieces of the subdivision of a segment have pairwise disjoint interiors
and cover it, so the distance from one end orders them into a chain. It is not a restatement of
any goal here: the whole content below is the *assembly*, which the hypothesis does not contain.

From it:

* `meshGraph_outer_cycle` / `squareMesh_outer_cycle_of_subdividesToPath` — clause 3 **as a
  cycle**, for the mesh
  itself. The four sides of the outer ring are four overlay paths; three concatenations
  (`Graph.IsPath.append_of_disjoint`) glue them into one path once round `S`, and the first step
  of the *reversed* fourth side is peeled off to close the cycle. The result is a
  `Graph.IsLongCycle` of the mesh whose edges occupy exactly `modelCurve`.
* `squareMesh_outer_cycleGraph_isTwoConnected_of_subdividesToPath` — hence the outer ring is a
  2-connected subgraph
  of the mesh, which is the first step of the blueprint's assembly of clause 5.

**Full 2-connectivity of `squareMesh` is NOT proved here, and is not assumed either.** What
remains is the rest of that assembly: the inner rings as cycles (the same argument, with
`ringPieces r` in place of `ringPieces 1`), the crossing points `r • z` as vertices (which needs
the `MeetsAreCut` clause of `meshPoints`), and then each spoke segment between consecutive rings
attached as an ear — for which one also needs the two arcs of an already-built cycle between two
of its vertices. None of that is short.

The degeneracy the audit asked about is settled, with a proof rather than an assertion:
`not_isTwoConnected_squareMesh_of_fresh_nil`. With no fresh point the mesh is
`meshCount δ ≥ 2` disjoint concentric frames and is not even connected, so clause 5 is **false**
as stated for `squareMesh δ [] anchors`. With exactly one fresh point it is connected but every
interior vertex of the single spoke is a cut vertex; that case is discussed in the section
docstring and not formalised. Every statement of clause 5 for the mesh must therefore carry a
hypothesis giving two distinct fresh points.

## Blueprint

* `lem:subdivision-ear-preserve` — `isPathGraph_pair`, `pieceListGraph_splitAllAt_eq`,
  `pieceListGraph_splitAllAt_isTwoConnected`, `pieceListGraph_subdivide_isTwoConnected`.
* `prop:anchored-square-mesh`, clause 5 for the inner grid, **after** subdivision —
  `gridGraph_subdivide_isTwoConnected`.
* `prop:anchored-square-mesh`, clause 3 for the inner grid at the right radius —
  `edgesCover_gridBoundary_ringSet`, `gridGraph_inner_cycle`.
* `prop:anchored-square-mesh`, clauses 3 and 4, the obstruction to a grid on all of `Q` —
  `gridGraph_full_square_aligned_ends`.
* `prop:anchored-square-mesh`, clause 3 as a cycle, for the mesh — `SubdividesToPath`,
  `meshGraph_outer_cycle`, `squareMesh_outer_cycle_of_subdividesToPath`.
* `prop:anchored-square-mesh`, clause 5, the first step for the mesh and the degenerate case —
  `squareMesh_outer_cycleGraph_isTwoConnected_of_subdividesToPath`,
  `not_isTwoConnected_squareMesh_of_fresh_nil`.
* `lem:union-two-connected` is *not* used here; the assembly that would use it is the part left
  open.
-/

open Metric Set
open scoped Graph

namespace Schoenflies

/-! ### A two-edge path graph

The replacement path of a single subdivision: one new vertex `q` between the two ends of the
segment being cut. `Graph.IsTwoConnected.replace_edge_by_path` takes a path of any length, so
this is the only shape needed. -/

theorem pieceListGraph_inc_iff {l : List Piece} {P : Piece} {v : Plane} :
    (pieceListGraph l).Inc P v ↔ P ∈ l ∧ (v = P.1 ∨ v = P.2) := by
  constructor
  · rintro ⟨y, hP, h⟩
    exact ⟨hP, by tauto⟩
  · rintro ⟨hP, h⟩
    exact pieceListGraph_inc hP h

theorem endSet_pair (a q b : Plane) : endSet [((a, q) : Piece), (q, b)] = {a, q, b} := by
  ext x
  simp only [endSet, mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false, mem_insert_iff,
    mem_singleton_iff]
  constructor
  · rintro ⟨P, hP, hx⟩
    rcases hP with rfl | rfl <;> simp only [] at hx <;> tauto
  · intro hx
    rcases hx with hx | hx | hx
    exacts [⟨(a, q), Or.inl rfl, Or.inl hx⟩, ⟨(a, q), Or.inl rfl, Or.inr hx⟩,
      ⟨(q, b), Or.inr rfl, Or.inr hx⟩]

theorem coveredVertices_pair (a q b : Plane) :
    (pieceListGraph [((a, q) : Piece), (q, b)]).coveredVertices [((a, q) : Piece), (q, b)]
      = {a, q, b} := by
  ext x
  simp only [Graph.mem_coveredVertices_iff, List.mem_cons, List.not_mem_nil, or_false,
    mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨e, he, hinc⟩
    obtain ⟨-, hx⟩ := pieceListGraph_inc_iff.1 hinc
    rcases he with rfl | rfl <;> simp only [] at hx <;> tauto
  · intro hx
    have h₁ : ((a, q) : Piece) ∈ [((a, q) : Piece), (q, b)] := by simp
    have h₂ : ((q, b) : Piece) ∈ [((a, q) : Piece), (q, b)] := by simp
    rcases hx with hx | hx | hx
    exacts [⟨(a, q), Or.inl rfl, pieceListGraph_inc h₁ (Or.inl hx)⟩,
      ⟨(a, q), Or.inl rfl, pieceListGraph_inc h₁ (Or.inr hx)⟩,
      ⟨(q, b), Or.inr rfl, pieceListGraph_inc h₂ (Or.inr hx)⟩]

/-- **The two halves of a cut segment form a path graph.** -/
theorem isPathGraph_pair {a q b : Plane} (haq : a ≠ q) (hqb : q ≠ b) (hab : a ≠ b) :
    (pieceListGraph [(a, q), (q, b)]).IsPathGraph a [(a, q), (q, b)] b := by
  have h₁ : ((a, q) : Piece) ∈ [((a, q) : Piece), (q, b)] := by simp
  have h₂ : ((q, b) : Piece) ∈ [((a, q) : Piece), (q, b)] := by simp
  have hlink₁ := pieceListGraph_isLink_self h₁
  have hlink₂ := pieceListGraph_isLink_self h₂
  -- the vertices the second step visits are exactly `q` and `b`
  have hcov : (pieceListGraph [((a, q) : Piece), (q, b)]).coveredVertices [((q, b) : Piece)]
      = {q, b} := by
    ext x
    simp only [Graph.mem_coveredVertices_iff, List.mem_singleton, mem_insert_iff,
      mem_singleton_iff]
    constructor
    · rintro ⟨e, rfl, hinc⟩
      obtain ⟨-, hx⟩ := pieceListGraph_inc_iff.1 hinc
      simpa only [] using hx
    · intro hx
      rcases hx with hx | hx
      exacts [⟨(q, b), rfl, pieceListGraph_inc h₂ (Or.inl hx)⟩,
        ⟨(q, b), rfl, pieceListGraph_inc h₂ (Or.inr hx)⟩]
  have hpath : (pieceListGraph [((a, q) : Piece), (q, b)]).IsPath a [(a, q), (q, b)] b := by
    refine Graph.IsPath.cons hlink₁ (Graph.IsPath.single hlink₂ hqb) ?_
    rw [Graph.walkVertices, hcov]
    simp only [mem_insert_iff, mem_singleton_iff]
    push Not
    exact ⟨haq, haq, hab⟩
  refine ⟨hpath, rfl, ?_⟩
  rw [pieceListGraph_vertexSet, endSet_pair, Graph.walkVertices, coveredVertices_pair]
  simp

/-! ### Cutting a list of segments cleanly

`splitAllAt q l` cuts **every** piece of `l` that has `q` in its interior. To read the result
as one subdivision of one edge — which is what `lem:subdivision-ear-preserve` is about — the
point must be interior to at most one piece; and to keep the replacement path's middle vertex
new, the point must not already be an end. A point that is interior to no piece cuts nothing
at all, and is harmless. -/

/-- `q` cuts the list `l` cleanly: it is interior to at most one piece, and either it is
interior to none or it is an end of none.

Both branches of the disjunction occur in the intended use: a point of the cut list that has
already been cut out is interior to nothing, and a point not yet used is an end of nothing. -/
def CleanCut (l : List Piece) (q : Plane) : Prop :=
  (∀ R ∈ l, ∀ S ∈ l, q ∈ R.interior → q ∈ S.interior → R = S) ∧
    ((∀ R ∈ l, q ∉ R.interior) ∨ q ∉ endSet l)

theorem CleanCut.of_no_interior {l : List Piece} {q : Plane} (h : ∀ R ∈ l, q ∉ R.interior) :
    CleanCut l q :=
  ⟨fun R hR _ _ hq _ => absurd hq (h R hR), Or.inl h⟩

/-- **The two halves of a cut segment have disjoint interiors.** The distance from the left
end is a faithful coordinate along the segment (`Schoenflies/SegmentOrder.lean`), and it is
`< dist a p` on one half and `> dist a p` on the other. -/
theorem openSegment_halves_disjoint {a b p x : Plane} (hab : a ≠ b)
    (hp : p ∈ openSegment ℝ a b) (h₁ : x ∈ openSegment ℝ a p) (h₂ : x ∈ openSegment ℝ p b) :
    False := by
  have hpseg : p ∈ segment ℝ a b := openSegment_subset_segment ℝ _ _ hp
  have hap : a ≠ p := by
    rintro rfl
    exact hab (left_mem_openSegment_iff.1 hp)
  have hpb : p ≠ b := by
    rintro rfl
    exact hab (right_mem_openSegment_iff.1 hp)
  have hle : dist a p ≤ dist a b :=
    (dist_le_of_mem_segment hab (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
      (by simp) hpseg).2
  have hlt₁ := dist_lt_of_mem_openSegment hab (left_mem_segment ℝ a b) hpseg hap (by simp) h₁
  have hlt₂ :=
    dist_lt_of_mem_openSegment hab hpseg (right_mem_segment ℝ a b) hpb hle h₂
  linarith [hlt₁.2, hlt₂.1]

/-- Splitting at a point that is interior to nothing changes the list not at all. -/
theorem splitAllAt_eq_self {l : List Piece} {q : Plane} (h : ∀ R ∈ l, q ∉ R.interior) :
    splitAllAt q l = l := by
  induction l with
  | nil => rfl
  | cons R l ih =>
    rw [splitAllAt, List.flatMap_cons, splitAt, if_neg (h R (List.mem_cons_self ..))]
    rw [show l.flatMap (splitAt q) = splitAllAt q l from rfl,
      ih fun S hS => h S (List.mem_cons_of_mem _ hS)]
    rfl

/-- The members of a split list: everything but the cut piece, and the cut piece's two
halves. -/
theorem mem_splitAllAt_iff {l : List Piece} {P R : Piece} {q : Plane} (hP : P ∈ l)
    (hq : q ∈ P.interior) (huniq : ∀ S ∈ l, q ∈ S.interior → S = P) :
    R ∈ splitAllAt q l ↔ (R ∈ l ∧ R ≠ P) ∨ R ∈ [((P.1, q) : Piece), (q, P.2)] := by
  classical
  constructor
  · intro hR
    obtain ⟨S, hS, hRS⟩ := List.mem_flatMap.1 hR
    by_cases hqS : q ∈ S.interior
    · obtain rfl := huniq S hS hqS
      rw [splitAt, if_pos hqS] at hRS
      exact Or.inr hRS
    · rw [splitAt, if_neg hqS] at hRS
      obtain rfl : R = S := List.mem_singleton.1 hRS
      exact Or.inl ⟨hS, fun h => hqS (h ▸ hq)⟩
  · rintro (⟨hR, hRP⟩ | hR)
    · have hqR : q ∉ R.interior := fun h => hRP (huniq R hR h)
      exact List.mem_flatMap.2 ⟨R, hR, by rw [splitAt, if_neg hqR]; simp⟩
    · exact List.mem_flatMap.2 ⟨P, hP, by rw [splitAt, if_pos hq]; exact hR⟩

/-- The ends of a split list: the old ends and the cut point. -/
theorem endSet_splitAllAt {l : List Piece} {P : Piece} {q : Plane} (hP : P ∈ l)
    (hq : q ∈ P.interior) (huniq : ∀ S ∈ l, q ∈ S.interior → S = P) :
    endSet (splitAllAt q l) = endSet l ∪ {q} := by
  ext v
  simp only [endSet, mem_setOf_eq, mem_union, mem_singleton_iff]
  constructor
  · rintro ⟨R, hR, hv⟩
    rcases (mem_splitAllAt_iff hP hq huniq).1 hR with ⟨hRl, -⟩ | hR2
    · exact Or.inl ⟨R, hRl, hv⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hR2
      rcases hR2 with rfl | rfl <;> rcases hv with rfl | rfl
      exacts [Or.inl ⟨P, hP, Or.inl rfl⟩, Or.inr rfl, Or.inr rfl, Or.inl ⟨P, hP, Or.inr rfl⟩]
  · have hleft : ((P.1, q) : Piece) ∈ splitAllAt q l :=
      (mem_splitAllAt_iff hP hq huniq).2 (Or.inr (by simp))
    have hright : ((q, P.2) : Piece) ∈ splitAllAt q l :=
      (mem_splitAllAt_iff hP hq huniq).2 (Or.inr (by simp))
    rintro (⟨R, hR, hv⟩ | hvq)
    · by_cases hRP : R = P
      · subst hRP
        rcases hv with rfl | rfl
        exacts [⟨(R.1, q), hleft, Or.inl rfl⟩, ⟨(q, R.2), hright, Or.inr rfl⟩]
      · exact ⟨R, (mem_splitAllAt_iff hP hq huniq).2 (Or.inl ⟨hR, hRP⟩), hv⟩
    · exact ⟨(P.1, q), hleft, Or.inr hvq⟩

/-- **One cut, as a replacement of one edge by a two-edge path.** -/
theorem pieceListGraph_splitAllAt_eq {l : List Piece} {P : Piece} {q : Plane} (hP : P ∈ l)
    (hq : q ∈ P.interior) (huniq : ∀ S ∈ l, q ∈ S.interior → S = P) :
    pieceListGraph (splitAllAt q l)
      = ((pieceListGraph l).deleteEdges {P}).union (pieceListGraph [(P.1, q), (q, P.2)]) := by
  have hVsplit : endSet (splitAllAt q l) = endSet l ∪ {q} := endSet_splitAllAt hP hq huniq
  have hqmem : q ∈ endSet (splitAllAt q l) := by rw [hVsplit]; exact Or.inr rfl
  refine (Graph.eq_of_le_of_subset_subset (Graph.union_le ?_ ?_) ?_ ?_).symm
  · -- the untouched edges
    refine ⟨?_, ?_⟩
    · intro v hv
      rw [Graph.vertexSet_deleteEdges, pieceListGraph_vertexSet] at hv
      rw [pieceListGraph_vertexSet, hVsplit]
      exact mem_union_left _ hv
    · intro R x y hlink
      obtain ⟨⟨hRl, hends⟩, hRP⟩ :
          ((R ∈ l ∧ ((x = R.1 ∧ y = R.2) ∨ (x = R.2 ∧ y = R.1))) ∧ R ∉ ({P} : Set Piece)) := hlink
      exact ⟨(mem_splitAllAt_iff hP hq huniq).2
        (Or.inl ⟨hRl, by simpa using hRP⟩), hends⟩
  · exact pieceListGraph_mono fun R hR => (mem_splitAllAt_iff hP hq huniq).2 (Or.inr hR)
  · intro v hv
    rw [pieceListGraph_vertexSet, hVsplit] at hv
    rw [Graph.vertexSet_union, Graph.vertexSet_deleteEdges, pieceListGraph_vertexSet,
      pieceListGraph_vertexSet]
    rcases hv with hv | hv
    · exact Or.inl hv
    · exact Or.inr ⟨(P.1, q), by simp, Or.inr hv⟩
  · intro R hR
    rw [pieceListGraph_mem_edgeSet] at hR
    rcases (mem_splitAllAt_iff hP hq huniq).1 hR with ⟨hRl, hRP⟩ | hR2
    · exact Or.inl (Graph.mem_edgeSet_deleteEdges_iff.2 ⟨hRl, by simpa using hRP⟩)
    · exact Or.inr hR2

/-- **`lem:subdivision-ear-preserve`, one cut.** Cutting one segment of a 2-connected list of
segments at an interior point that is interior to no other segment and is an end of none
leaves the graph 2-connected. -/
theorem pieceListGraph_splitAllAt_isTwoConnected {l : List Piece} {P : Piece} {q : Plane}
    (hP : P ∈ l) (hnd : P.Nondeg) (hq : q ∈ P.interior)
    (huniq : ∀ S ∈ l, q ∈ S.interior → S = P) (hnew : q ∉ endSet l)
    (h2 : (pieceListGraph l).IsTwoConnected) :
    (pieceListGraph (splitAllAt q l)).IsTwoConnected := by
  have h1q : P.1 ≠ q := by
    intro h
    rw [← h] at hq
    exact hnd (left_mem_openSegment_iff.1 hq)
  have hq2 : q ≠ P.2 := by
    intro h
    rw [h] at hq
    exact hnd (right_mem_openSegment_iff.1 hq)
  rw [pieceListGraph_splitAllAt_eq hP hq huniq]
  refine h2.replace_edge_by_path (pieceListGraph_isLink_self hP) hnd ?_
    (isPathGraph_pair h1q hq2 hnd) ?_
  · -- no edge is shared: a half of `P` has `q` as an end, and `q` is an end of nothing in `l`
    intro R hR hR' x y
    exfalso
    simp only [pieceListGraph_mem_edgeSet, List.mem_cons, List.not_mem_nil, or_false] at hR'
    rw [Graph.mem_edgeSet_deleteEdges_iff, pieceListGraph_mem_edgeSet] at hR
    rcases hR' with rfl | rfl
    exacts [hnew ⟨_, hR.1, Or.inr rfl⟩, hnew ⟨_, hR.1, Or.inl rfl⟩]
  · rintro x ⟨R, hR, hx⟩ hx1 hx2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl <;> rcases hx with rfl | rfl
    exacts [absurd rfl hx1, hnew, hnew, absurd rfl hx2]

/-- Cleanliness survives a cut: interiors only shrink, and the only new end is the cut
point — which, after its own cut, is interior to nothing. -/
theorem CleanCut.splitAllAt {l : List Piece} {q q' : Plane} (hnd : ∀ R ∈ l, R.Nondeg)
    (hq : CleanCut l q) (hq' : CleanCut l q') : CleanCut (splitAllAt q' l) q := by
  classical
  by_cases hsame : q = q'
  · subst hsame
    exact CleanCut.of_no_interior (Schoenflies.splitAllAt_avoids q hnd)
  refine ⟨?_, ?_⟩
  · -- two pieces of the split list with `q` inside come from one piece of `l` …
    intro R hR S hS hqR hqS
    obtain ⟨R₀, hR₀, hRR₀⟩ := List.mem_flatMap.1 hR
    obtain ⟨S₀, hS₀, hSS₀⟩ := List.mem_flatMap.1 hS
    obtain rfl : R₀ = S₀ :=
      hq.1 R₀ hR₀ S₀ hS₀ (splitAt_interior_subset q' R₀ R hRR₀ hqR)
        (splitAt_interior_subset q' S₀ S hSS₀ hqS)
    -- … and the two halves of one piece have disjoint interiors
    by_cases hq'R : q' ∈ R₀.interior
    · rw [splitAt, if_pos hq'R] at hRR₀ hSS₀
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hRR₀ hSS₀
      have hnd₀ : R₀.Nondeg := hnd R₀ hR₀
      rcases hRR₀ with rfl | rfl <;> rcases hSS₀ with rfl | rfl
      · rfl
      · exact absurd (openSegment_halves_disjoint hnd₀ hq'R hqR hqS) not_false
      · exact absurd (openSegment_halves_disjoint hnd₀ hq'R hqS hqR) not_false
      · rfl
    · rw [splitAt, if_neg hq'R] at hRR₀ hSS₀
      rw [List.mem_singleton.1 hRR₀, List.mem_singleton.1 hSS₀]
  · rcases hq.2 with hnone | hend
    · exact Or.inl fun R hR => by
        obtain ⟨R₀, hR₀, hRR₀⟩ := List.mem_flatMap.1 hR
        exact fun hmem => hnone R₀ hR₀ (splitAt_interior_subset q' R₀ R hRR₀ hmem)
    · refine Or.inr fun hmem => ?_
      obtain ⟨R, hR, hv⟩ := hmem
      obtain ⟨R₀, hR₀, hRR₀⟩ := List.mem_flatMap.1 hR
      rcases splitAt_ends q' R₀ R hRR₀ q hv with h | h
      exacts [hsame h, hend ⟨R₀, hR₀, h⟩]

/-- **`lem:subdivision-ear-preserve`, the whole subdivision.** A list of segments whose graph
is 2-connected, subdivided at any list of points that cut it cleanly, still has a 2-connected
graph.

This is the half of the blueprint's inner-grid argument that `Schoenflies/SquareMeshConnected.lean`
dropped. -/
theorem pieceListGraph_subdivide_isTwoConnected : ∀ (points : List Plane) (l : List Piece),
    (∀ P ∈ l, P.Nondeg) → (∀ q ∈ points, CleanCut l q) →
      (pieceListGraph l).IsTwoConnected →
      (pieceListGraph (subdivide l points)).IsTwoConnected := by
  classical
  intro points
  induction points with
  | nil => exact fun l _ _ h2 => h2
  | cons q qs ih =>
    intro l hnd hclean h2
    rw [subdivide_cons]
    refine ih (splitAllAt q l) (splitAllAt_ne q hnd) ?_ ?_
    · exact fun q' hq' => (hclean q' (List.mem_cons_of_mem _ hq')).splitAllAt hnd
        (hclean q (List.mem_cons_self ..))
    · obtain ⟨huniq, hor⟩ := hclean q (List.mem_cons_self ..)
      rcases hor with hnone | hend
      · rw [splitAllAt_eq_self hnone]; exact h2
      · by_cases hex : ∃ P ∈ l, q ∈ P.interior
        · obtain ⟨P, hP, hqP⟩ := hex
          exact pieceListGraph_splitAllAt_isTwoConnected hP (hnd P hP) hqP
            (fun S hS hqS => huniq S hS P hP hqS hqP) hend h2
        · push Not at hex
          rw [splitAllAt_eq_self hex]; exact h2

/-! ### The inner grid, subdivided

For a grid the cleanliness hypothesis costs nothing. Two distinct grid edges meet only at a
grid point (`gridPt_of_mem_two_edges`), a grid point on a grid edge is an end of it
(`end_of_gridPt_mem_seg`), and an end of a nondegenerate segment is not interior to it. So
*every* point cuts the grid cleanly, and the subdivision theorem applies with no hypothesis on
the cut points at all. -/

/-- An end of a nondegenerate segment is not interior to it. -/
theorem notMem_interior_of_end {R : Piece} (hnd : R.Nondeg) {q : Plane} (h : q = R.1 ∨ q = R.2) :
    q ∉ R.interior := by
  rcases h with rfl | rfl
  · exact fun hmem => hnd (left_mem_openSegment_iff.1 hmem)
  · exact fun hmem => hnd (right_mem_openSegment_iff.1 hmem)

variable {xc yc : ℕ → ℝ} {m n : ℕ}

/-- **Every point cuts the grid cleanly.** -/
theorem cleanCut_gridEdges (hxs : StrictMonoOn xc (Set.Iic m))
    (hys : StrictMonoOn yc (Set.Iic n)) (hm : 1 ≤ m) (hn : 1 ≤ n) (q : Plane) :
    CleanCut (gridEdges xc yc m n) q := by
  have hnd : ∀ P ∈ gridEdges xc yc m n, P.Nondeg :=
    fun P hP => gridEdges_nondeg hxs hys hm hn hP
  -- a point interior to a grid edge is not a grid point
  have hgrid : ∀ R ∈ gridEdges xc yc m n, q ∈ R.interior →
      ∀ a ≤ m, ∀ b ≤ n, q ≠ gridPt xc yc a b := by
    intro R hR hqR a ha b hb hab
    refine notMem_interior_of_end (hnd R hR) ?_ hqR
    rw [hab]
    exact end_of_gridPt_mem_seg hxs hys hm hn hR ha hb
      (hab ▸ openSegment_subset_segment ℝ _ _ hqR)
  refine ⟨fun R hR S hS hqR hqS => ?_, ?_⟩
  · by_contra hRS
    obtain ⟨a, ha, b, hb, hq⟩ := gridPt_of_mem_two_edges hxs hys hm hn hR hS hRS
      (openSegment_subset_segment ℝ _ _ hqR) (openSegment_subset_segment ℝ _ _ hqS)
    exact hgrid R hR hqR a ha b hb hq
  · by_cases hq : q ∈ endSet (gridEdges xc yc m n)
    · refine Or.inl fun R hR hqR => ?_
      obtain ⟨a, ha, b, hb, hab⟩ := (mem_vertexSet_gridGraph_iff hm hn).1 hq
      exact hgrid R hR hqR a ha b hb hab
    · exact Or.inr hq

/-- **`prop:anchored-square-mesh`, clause 5 for the inner grid, after subdivision.** This is
the half of the blueprint's argument — `lem:subdivision-ear-preserve` — that
`Schoenflies/SquareMeshConnected.lean` dropped. It needs nothing of the cut points: the grid is
in general position with itself, so any list of points cuts it cleanly. -/
theorem gridGraph_subdivide_isTwoConnected (hxs : StrictMonoOn xc (Set.Iic m))
    (hys : StrictMonoOn yc (Set.Iic n)) (hm : 1 ≤ m) (hn : 1 ≤ n) (points : List Plane) :
    (pieceListGraph (subdivide (gridEdges xc yc m n) points)).IsTwoConnected := by
  refine pieceListGraph_subdivide_isTwoConnected points _
    (fun P hP => gridEdges_nondeg hxs hys hm hn hP)
    (fun q _ => cleanCut_gridEdges hxs hys hm hn q) ?_
  exact gridGraph_isTwoConnected hm hn
    (fun i hi => ne_of_lt (hxs (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) (by omega)))
    (fun j hj => ne_of_lt (hys (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) (by omega)))

/-! ### The outer cycle of the inner grid, at the right radius

`SquareMeshConnected.edgesCover_gridBoundary_modelCurve` is the `r = 1` case of the theorem
below, and `r = 1` is exactly the case the mesh cannot use. See the module docstring, and
`gridGraph_full_square_aligned_ends` for the obstruction made explicit. -/

/-- **What the grid's outer cycle occupies, at any radius.** For a grid on `[-r, r]²` the
boundary cycle occupies the frame `ringSet r`. The blueprint's inner grid is the case
`r = λ < 1`, and then the cycle misses `S` entirely. -/
theorem edgesCover_gridBoundary_ringSet {r : ℝ} (hr : 0 ≤ r) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hxmono : ∀ i, i < m → xc i ≤ xc (i + 1)) (hymono : ∀ j, j < n → yc j ≤ yc (j + 1))
    (hx0 : xc 0 = -r) (hxm : xc m = r) (hy0 : yc 0 = -r) (hyn : yc n = r) :
    Graph.edgesCover segmentDrawing
        (gridBoundaryLast xc yc m n :: gridBoundaryDetour xc yc m n) = ringSet r := by
  rw [edgesCover_gridBoundary hm hn hxmono hymono, ← cover_ringPieces hr]
  simp only [ringPieces, cover_cons, cover_nil, Set.union_empty, Piece.seg, gridPt, hx0, hxm,
    hy0, hyn]
  rw [segment_symm ℝ (Plane.mk r r) (Plane.mk (-r) r),
    segment_symm ℝ (Plane.mk (-r) r) (Plane.mk (-r) (-r))]
  ext z
  simp only [Set.mem_union]
  tauto

/-- **The distinguished cycle of the blueprint's inner grid.** The grid fills `λQ` for some
`0 ≤ λ < 1`; its boundary is a cycle of the grid graph, occupies the frame of `λQ`, and misses
`S`. The last clause is why the inner grid is exempt from the mesh's freshness clauses 3 and 4:
no edge of it reaches `S` at all. -/
theorem gridGraph_inner_cycle {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≠ 1) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hxs : StrictMonoOn xc (Set.Iic m)) (hys : StrictMonoOn yc (Set.Iic n))
    (hx0 : xc 0 = -r) (hxm : xc m = r) (hy0 : yc 0 = -r) (hyn : yc n = r) :
    (gridGraph xc yc m n).IsCycleThrough (gridBoundaryLast xc yc m n)
        (gridBoundaryPt xc yc m n 0) (gridBoundaryPt xc yc m n (2 * m + 2 * n - 1))
        (gridBoundaryDetour xc yc m n) ∧
      Graph.edgesCover segmentDrawing
          (gridBoundaryLast xc yc m n :: gridBoundaryDetour xc yc m n) = ringSet r ∧
      Graph.edgesCover segmentDrawing
          (gridBoundaryLast xc yc m n :: gridBoundaryDetour xc yc m n) ∩ modelCurve = ∅ := by
  have hcov := edgesCover_gridBoundary_ringSet (xc := xc) (yc := yc) hr hm hn
    (fun i hi => (coord_le_of_idx_le hxs (by omega) (by omega) (by omega)))
    (fun j hj => (coord_le_of_idx_le hys (by omega) (by omega) (by omega))) hx0 hxm hy0 hyn
  exact ⟨gridGraph_isCycleThrough_boundary hm hn hxs.injOn hys.injOn, hcov,
    by rw [hcov]; exact ringSet_disjoint_modelCurve hr1⟩

/-! ### Why the grid may not span all of `Q`

The audit's second finding, made explicit. -/

theorem mem_modelCurve_of_supNorm {z : Plane} (h : Plane.supNorm z = 1) : z ∈ modelCurve := h

theorem supNorm_mk (a b : ℝ) : Plane.supNorm (Plane.mk a b) = max |a| |b| := rfl

/-- A vertical grid edge inside the open strip `|x| < 1` and inside `|y| ≤ 1` does not lie on
`S`: its midpoint has sup norm `< 1`. -/
theorem gridVEdge_not_subset_modelCurve {i j : ℕ} (hxi : |xc i| < 1) (h1 : -1 ≤ yc j)
    (h2 : yc (j + 1) ≤ 1) (hlt : yc j < yc (j + 1)) :
    ¬ (gridVEdge xc yc i j).seg ⊆ modelCurve := by
  intro hsub
  set t : ℝ := (yc j + yc (j + 1)) / 2 with ht
  have hmem : Plane.mk (xc i) t ∈ (gridVEdge xc yc i j).seg := by
    refine mem_gridVEdge_seg_iff.2 ⟨Plane.mk_zero _ _, ?_⟩
    rw [Plane.mk_one, segment_eq_Icc hlt.le]
    constructor <;> (rw [ht]; linarith)
  have hone : Plane.supNorm (Plane.mk (xc i) t) = 1 := hsub hmem
  rw [supNorm_mk] at hone
  have habs : |t| < 1 := by
    rw [abs_lt]
    constructor <;> (rw [ht]; linarith)
  rcases max_cases |xc i| |t| with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he] at hone <;> linarith

/-- **The obstruction to a grid spanning all of `Q`.** For a strictly increasing grid on
`[-1,1]²` and any interior column `0 < i < m`, the two grid points `(xc i, -1)` and
`(xc i, 1)` both lie on `S`, they share their first coordinate, and each is an end of a grid
edge that does *not* lie on `S`.

Clause 3 of `prop:anchored-square-mesh` says every internal edge meeting `S` ends at a fresh
point of `u(𝒜)`. Applied to such a grid it therefore demands that `u(𝒜)` contain **both**
points of a vertically aligned pair, for every interior column — and, by the same argument on
rows, for every interior row. Density of `u(𝒜)` in `S` supplies no aligned pair, and clause 2
makes the demand unavoidable: an old boundary vertex on the bottom side forces a coordinate
`xc i`, and that coordinate forces the point `(xc i, 1)` opposite it.

The blueprint's grid therefore fills the *inner* square `λQ` with `λ < 1`, where the clauses
are vacuous by `gridGraph_inner_cycle`; the collar between `λQ` and `S`, not the grid, carries
the fresh points and their single spokes. -/
theorem gridGraph_full_square_aligned_ends (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hxs : StrictMonoOn xc (Set.Iic m)) (hys : StrictMonoOn yc (Set.Iic n))
    (hx0 : xc 0 = -1) (hxm : xc m = 1) (hy0 : yc 0 = -1) (hyn : yc n = 1)
    {i : ℕ} (hi0 : 0 < i) (him : i < m) :
    gridPt xc yc i 0 ∈ modelCurve ∧ gridPt xc yc i n ∈ modelCurve ∧
      gridPt xc yc i 0 0 = gridPt xc yc i n 0 ∧
      (∃ P ∈ E(gridGraph xc yc m n),
        (gridPt xc yc i 0 = P.1 ∨ gridPt xc yc i 0 = P.2) ∧ ¬ P.seg ⊆ modelCurve) ∧
      (∃ P ∈ E(gridGraph xc yc m n),
        (gridPt xc yc i n = P.1 ∨ gridPt xc yc i n = P.2) ∧ ¬ P.seg ⊆ modelCurve) := by
  have hxi_lo : -1 < xc i := by
    rw [← hx0]; exact hxs (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) (by omega)
  have hxi_hi : xc i < 1 := by
    rw [← hxm]; exact hxs (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) (by omega)
  have hxi : |xc i| < 1 := abs_lt.2 ⟨hxi_lo, hxi_hi⟩
  have hymono : ∀ a b : ℕ, a ≤ b → b ≤ n → yc a ≤ yc b := fun a b hab hb =>
    coord_le_of_idx_le hys (by omega) (Set.mem_Iic.2 hb) hab
  -- the two boundary points, on `S`
  have hbot : gridPt xc yc i 0 ∈ modelCurve := by
    refine mem_modelCurve_of_supNorm ?_
    rw [gridPt, supNorm_mk, hy0]
    simp only [abs_neg, abs_one]
    exact max_eq_right hxi.le
  have htop : gridPt xc yc i n ∈ modelCurve := by
    refine mem_modelCurve_of_supNorm ?_
    rw [gridPt, supNorm_mk, hyn, abs_one]
    exact max_eq_right hxi.le
  refine ⟨hbot, htop, by simp only [gridPt, Plane.mk_zero], ?_, ?_⟩
  · -- the bottom of column `i`
    refine ⟨gridVEdge xc yc i 0, gridVEdge_mem_gridEdges (by omega) (by omega) hm,
      Or.inl rfl, ?_⟩
    refine gridVEdge_not_subset_modelCurve hxi (by rw [hy0]) ?_ ?_
    · rw [← hyn]; exact hymono 1 n (by omega) le_rfl
    · exact hys (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) (by omega)
  · -- the top of column `i`
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    refine ⟨gridVEdge xc yc i k, gridVEdge_mem_gridEdges (by omega) (by omega) hm,
      Or.inr rfl, ?_⟩
    refine gridVEdge_not_subset_modelCurve hxi ?_ (by rw [hyn]) ?_
    · rw [← hy0]; exact hymono 0 k (by omega) (by omega)
    · exact hys (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) (by omega)

/-! ### The mesh needs at least two fresh points

The audit asks whether the plan for clause 5 is false when the fresh set is small. It is, and
this section proves the extreme case rather than asserting it: with no fresh point there is no
spoke, the mesh is `meshCount δ ≥ 2` pairwise disjoint concentric frames, and the graph is not
even connected.

The invariant is the sup norm. Every mesh segment other than a spoke lies on one ring, so with
`fresh = []` both ends of every edge have the same sup norm and a walk cannot change it. The
corner of the outer ring has sup norm `1`, the corner of the innermost ring has `N⁻¹ ≠ 1`.

**With exactly one fresh point `z` the mesh is connected but still not 2-connected**: the spoke
at `z` is the only thing joining the rings, so each of its interior vertices — the crossing
points `(k/N) • z` for `0 < k < N` — is a cut vertex, separating the rings inside it from the
rings outside. That case is *not* formalised here; it needs the crossing points to be vertices,
which needs the `MeetsAreCut` clause of the mesh's cut points, and then a separation argument.
It is recorded so that no consumer states clause 5 for `squareMesh` without a hypothesis
guaranteeing two distinct fresh points. -/

/-- An end of a source segment of the mesh is a vertex of the mesh graph. -/
theorem end_mem_vertexSet_meshGraph {N : ℕ} {fresh anchors : List Plane} {R : Piece}
    (hR : R ∈ meshSegments N fresh) {z : Plane} (hz : z = R.1 ∨ z = R.2) :
    z ∈ V(meshGraph N fresh anchors) := by
  obtain ⟨Q, hQ, -, hend⟩ :=
    subdivide_preserves_end (meshPoints N fresh anchors) ⟨R, hR, subset_rfl, hz⟩
  exact ⟨orientPiece Q, mem_overlayPieces.2 ⟨Q, hQ, rfl⟩, (orientPiece_ends Q z).2 hend⟩

/-- With no spoke, every edge of the mesh keeps the sup norm: it is a subsegment of a side of
one ring. -/
theorem supNorm_eq_of_isLink_of_fresh_nil {N : ℕ} (hN : 2 ≤ N) {anchors : List Plane}
    {P : Piece} {x y : Plane} (h : (meshGraph N [] anchors).IsLink P x y) :
    Plane.supNorm x = Plane.supNorm y := by
  obtain ⟨R, hR, hsub⟩ := meshGraph_edge_source h.1
  rcases mem_meshSegments.1 hR with ⟨r, hr, hRr⟩ | ⟨z, hz, -⟩
  · have hring : P.seg ⊆ ringSet r :=
      hsub.trans (ringPieces_seg_subset (meshRadii_pos hN hr).le hRr)
    have h1 : Plane.supNorm P.1 = r := hring (left_mem_segment ℝ _ _)
    have h2 : Plane.supNorm P.2 = r := hring (right_mem_segment ℝ _ _)
    rcases h.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h1.trans h2.symm, h2.trans h1.symm]
  · exact absurd hz (by simp)

/-- **With no fresh point the mesh is disconnected.** -/
theorem not_connected_meshGraph_of_fresh_nil {N : ℕ} (hN : 2 ≤ N) (anchors : List Plane) :
    ¬ (meshGraph N [] anchors).Connected := by
  intro hconn
  have hinv : ∀ {u v : Plane}, (meshGraph N [] anchors).Reaches u v →
      Plane.supNorm u = Plane.supNorm v := by
    rintro u v ⟨W, hW⟩
    induction hW with
    | nil => rfl
    | cons hl _ ih => exact (supNorm_eq_of_isLink_of_fresh_nil hN hl).trans ih
  -- the outer corner and the innermost corner, at sup norms `1` and `N⁻¹`
  have houter : (Plane.mk 1 1 : Plane) ∈ V(meshGraph N [] anchors) :=
    end_mem_vertexSet_meshGraph (R := (Plane.mk 1 1, Plane.mk (-1) 1))
      (outer_ringPieces_mem hN (by simp [ringPieces])) (Or.inl rfl)
  have hinner : (Plane.mk ((N : ℝ)⁻¹) ((N : ℝ)⁻¹) : Plane) ∈ V(meshGraph N [] anchors) :=
    end_mem_vertexSet_meshGraph
      (R := (Plane.mk ((N : ℝ)⁻¹) ((N : ℝ)⁻¹), Plane.mk (-(N : ℝ)⁻¹) ((N : ℝ)⁻¹)))
      (mem_meshSegments.2 (Or.inl ⟨(N : ℝ)⁻¹, inv_mem_meshRadii hN, by simp [ringPieces]⟩))
      (Or.inl rfl)
  have heq := hinv (hconn.reaches houter hinner)
  rw [supNorm_mk, supNorm_mk, abs_one, max_self, abs_of_nonneg (inv_cast_pos hN).le,
    max_self] at heq
  exact absurd heq.symm (ne_of_lt (inv_cast_lt_one hN))

/-- **`prop:anchored-square-mesh` clause 5 is false for a mesh with no fresh point.** Every
statement of 2-connectivity for `squareMesh` must therefore carry a hypothesis on `fresh`; see
the section docstring for the one-fresh-point case, which is connected but has a cut vertex. -/
theorem not_isTwoConnected_squareMesh_of_fresh_nil (δ : ℝ) (anchors : List Plane) :
    ¬ (squareMesh δ [] anchors).IsTwoConnected := fun h =>
  not_connected_meshGraph_of_fresh_nil (two_le_meshCount δ) anchors h.connected

end Schoenflies

/-! ### Concatenating two paths

`Schoenflies/Graph/Walk.lean` has `Graph.IsWalk.append` and no path analogue, because nothing
before this needed one. The general lemma is here; the integrator should hoist it. -/

namespace Graph

variable {α β : Type*} {G : Graph α β}

/-- **Two paths that meet only at the vertex they share concatenate to a path.** -/
theorem IsPath.append_of_disjoint : ∀ {u v : α} {W₁ : List β}, G.IsPath u W₁ v →
    ∀ {w : α} {W₂ : List β}, G.IsPath v W₂ w →
      (∀ x ∈ G.walkVertices u W₁, x ∈ G.walkVertices v W₂ → x = v) →
      G.IsPath u (W₁ ++ W₂) w := by
  intro u v W₁ h₁
  induction h₁ with
  | nil hx => intro w W₂ h₂ _; simpa using h₂
  | @cons u₀ w₀ v₀ e W hl hW hfresh ih =>
    intro w W₂ h₂ hdisj
    refine IsPath.cons hl (ih h₂ fun x hx hx2 =>
      hdisj x (mem_walkVertices_cons_of_mem hl hx) hx2) ?_
    intro hmem
    rw [walkVertices] at hmem
    simp only [List.append_eq, coveredVertices_append, Set.mem_insert_iff,
      Set.mem_union] at hmem
    rcases hmem with hu | hcov
    · exact hfresh (hu ▸ mem_walkVertices_self)
    rcases hcov with hcov | hcov
    · exact hfresh (mem_walkVertices_of_mem_covered hcov)
    · -- the second path returns to the source of the first, so the first path is closed
      have : u₀ = v₀ :=
        hdisj u₀ mem_walkVertices_self (mem_walkVertices_of_mem_covered hcov)
      exact absurd (IsPath.eq_nil_of_eq (this ▸ IsPath.cons hl hW hfresh)) (by simp)

/-- Reading a path off its first step. `cases` on `Graph.IsPath` needs the edge list to be a
literal cons before it can discard the `nil` constructor; this packages that. -/
theorem IsPath.cons_cases {u v : α} {e : β} {W : List β} (h : G.IsPath u (e :: W) v) :
    ∃ w, G.IsLink e u w ∧ G.IsPath w W v ∧ u ∉ G.walkVertices w W := by
  cases h with
  | cons hl hW hfresh => exact ⟨_, hl, hW, hfresh⟩

end Graph

namespace Schoenflies

/-! ### The subdivision hypothesis

The one general fact about `overlayGraph` that `Schoenflies/SquareMeshConnected.lean` names as
missing, stated as a `Prop` so that the axiom audit stays a real guarantee and the defect shows
up at the consumer. It is *believed*: the pieces of the subdivision of a nondegenerate segment
have pairwise disjoint interiors and cover it, so the distance from `P.1` orders them into a
chain running from `P.1` to `P.2`. Nothing about the mesh appears in it. -/

/-- **The overlay subdivides each source segment into a path.** For each nondegenerate source
segment `P` there is an ordering `W` of *exactly* the overlay edges lying inside `P` which is a
path of the overlay from `P.1` to `P.2`. -/
def SubdividesToPath (pieces : List Piece) (points : List Plane) : Prop :=
  ∀ P ∈ pieces, P.Nondeg → ∃ W : List Piece,
    (overlayGraph pieces points).IsPath P.1 W P.2 ∧
      ∀ Q, Q ∈ W ↔ (Q ∈ E(overlayGraph pieces points) ∧ Q.seg ⊆ P.seg)

/-- A vertex an overlay walk visits lies wherever its source and its edges lie. -/
theorem walkVertices_subset_of_edges {pieces : List Piece} {points : List Plane}
    {A : Set Plane} {u : Plane} {W : List Piece} (hu : u ∈ A) (hW : ∀ Q ∈ W, Q.seg ⊆ A)
    {x : Plane} (hx : x ∈ (overlayGraph pieces points).walkVertices u W) : x ∈ A := by
  rcases Graph.mem_walkVertices_iff.1 hx with rfl | ⟨Q, hQ, hinc⟩
  · exact hu
  · obtain ⟨y, -, hends⟩ := hinc
    rcases hends with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [hW Q hQ (left_mem_segment ℝ _ _), hW Q hQ (right_mem_segment ℝ _ _)]

/-- The edges of an overlay path along `P` occupy all of `P`. -/
theorem edgesCover_eq_seg {pieces : List Piece} {points : List Plane} {P : Piece}
    (hP : P ∈ pieces) {W : List Piece}
    (hW : ∀ Q, Q ∈ W ↔ (Q ∈ E(overlayGraph pieces points) ∧ Q.seg ⊆ P.seg)) :
    Graph.edgesCover segmentDrawing W = P.seg := by
  refine subset_antisymm ?_ ?_
  · intro z hz
    obtain ⟨Q, hQ, hzQ⟩ := Graph.mem_edgesCover_iff.1 hz
    rw [edgeArc_segmentDrawing] at hzQ
    exact ((hW Q).1 hQ).2 hzQ
  · intro z hz
    obtain ⟨Q, hQ, hzQ, hsub⟩ := subdivide_covers_source points pieces P hP z hz
    refine Graph.mem_edgesCover ((hW (orientPiece Q)).2
      ⟨mem_overlayPieces.2 ⟨Q, hQ, rfl⟩, by rwa [orientPiece_seg]⟩) ?_
    rw [edgeArc_segmentDrawing, orientPiece_seg]
    exact hzQ

/-! ### The four sides of the outer ring

Names for the four sides of `ringPieces 1` and the six pairwise intersections. Two opposite
sides are disjoint; two adjacent ones meet in their common corner. Everything is
`mem_segment_horiz` / `mem_segment_vert` and `plane_eq_of_coords`. -/

/-- The top side of `S`, from the north-east corner to the north-west one. -/
def sideT : Piece := (Plane.mk 1 1, Plane.mk (-1) 1)

/-- The left side of `S`. -/
def sideL : Piece := (Plane.mk (-1) 1, Plane.mk (-1) (-1))

/-- The bottom side of `S`. -/
def sideB : Piece := (Plane.mk (-1) (-1), Plane.mk 1 (-1))

/-- The right side of `S`, from the south-east corner back to the north-east one. -/
def sideR : Piece := (Plane.mk 1 (-1), Plane.mk 1 1)

theorem sideT_mem_ringPieces : sideT ∈ ringPieces 1 := by simp [ringPieces, sideT]
theorem sideL_mem_ringPieces : sideL ∈ ringPieces 1 := by simp [ringPieces, sideL]
theorem sideB_mem_ringPieces : sideB ∈ ringPieces 1 := by simp [ringPieces, sideB]
theorem sideR_mem_ringPieces : sideR ∈ ringPieces 1 := by simp [ringPieces, sideR]

theorem mem_sideT {x : Plane} (h : x ∈ sideT.seg) : x 1 = 1 := (mem_segment_horiz.1 h).1
theorem mem_sideB {x : Plane} (h : x ∈ sideB.seg) : x 1 = -1 := (mem_segment_horiz.1 h).1
theorem mem_sideL {x : Plane} (h : x ∈ sideL.seg) : x 0 = -1 := (mem_segment_vert.1 h).1
theorem mem_sideR {x : Plane} (h : x ∈ sideR.seg) : x 0 = 1 := (mem_segment_vert.1 h).1

theorem sideT_inter_sideL {x : Plane} (h : x ∈ sideT.seg) (h' : x ∈ sideL.seg) :
    x = Plane.mk (-1) 1 :=
  plane_eq_of_coords (by rw [mem_sideL h', Plane.mk_zero]) (by rw [mem_sideT h, Plane.mk_one])

theorem sideL_inter_sideB {x : Plane} (h : x ∈ sideL.seg) (h' : x ∈ sideB.seg) :
    x = Plane.mk (-1) (-1) :=
  plane_eq_of_coords (by rw [mem_sideL h, Plane.mk_zero]) (by rw [mem_sideB h', Plane.mk_one])

theorem sideB_inter_sideR {x : Plane} (h : x ∈ sideB.seg) (h' : x ∈ sideR.seg) :
    x = Plane.mk 1 (-1) :=
  plane_eq_of_coords (by rw [mem_sideR h', Plane.mk_zero]) (by rw [mem_sideB h, Plane.mk_one])

theorem sideT_inter_sideR {x : Plane} (h : x ∈ sideT.seg) (h' : x ∈ sideR.seg) :
    x = Plane.mk 1 1 :=
  plane_eq_of_coords (by rw [mem_sideR h', Plane.mk_zero]) (by rw [mem_sideT h, Plane.mk_one])

theorem sideT_disjoint_sideB {x : Plane} (h : x ∈ sideT.seg) (h' : x ∈ sideB.seg) : False := by
  have := (mem_sideT h).symm.trans (mem_sideB h'); norm_num at this

theorem sideL_disjoint_sideR {x : Plane} (h : x ∈ sideL.seg) (h' : x ∈ sideR.seg) : False := by
  have := (mem_sideL h).symm.trans (mem_sideR h'); norm_num at this

/-- The four sides occupy `S`. -/
theorem sides_cover : sideT.seg ∪ sideL.seg ∪ sideB.seg ∪ sideR.seg = modelCurve := by
  rw [← ringSet_one, ← cover_ringPieces zero_le_one]
  simp only [ringPieces, cover_cons, cover_nil, Set.union_empty, sideT, sideL, sideB, sideR]
  ext z
  simp only [Set.mem_union]
  tauto

theorem side_seg_subset_modelCurve {P : Piece}
    (h : P = sideT ∨ P = sideL ∨ P = sideB ∨ P = sideR) : P.seg ⊆ modelCurve := by
  rw [← sides_cover]
  rcases h with rfl | rfl | rfl | rfl
  exacts [fun x hx => Or.inl (Or.inl (Or.inl hx)), fun x hx => Or.inl (Or.inl (Or.inr hx)),
    fun x hx => Or.inl (Or.inr hx), fun x hx => Or.inr hx]

/-! ### The outer cycle of the mesh

The four sides of the outer ring are four overlay paths; three concatenations glue them into
one path once round `S`, and the last edge of the fourth is peeled off to close the cycle.
Peeling is why the fourth side is reversed: `Graph.IsPath` is built at the *source* end, so its
first step is the one that can be split off, and the first step of the reversed side is the
last edge of the side. -/

/-- **`prop:anchored-square-mesh`, clause 3 as a cycle, for the mesh graph itself.** The edges
of the mesh lying on `S` form a cycle of the mesh graph, and they occupy exactly `S`.

`Schoenflies.cover_outerEdges` proves only the point-set half of this, and
`SquareMeshConnected.gridGraph_outer_cycle` proves the cycle for a *different* graph. This is
the statement for `Schoenflies.meshGraph`.

The conclusion is existential because the hypothesis `SubdividesToPath` is: nothing here can
name the edge list of a side without choosing it. Once that hypothesis is discharged by a
theorem exporting the chain as a `def`, this should be restated with the cycle as data. -/
theorem meshGraph_outer_cycle {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) (anchors : List Plane)
    (hsub : SubdividesToPath (meshSegments N fresh) (meshPoints N fresh anchors)) :
    ∃ (e : Piece) (u v x : Plane) (D : List Piece),
      (meshGraph N fresh anchors).IsLongCycle e u v D x ∧
        (∀ Q ∈ e :: D, Q.seg ⊆ modelCurve) ∧
        Graph.edgesCover segmentDrawing (e :: D) = modelCurve := by
  have hmemT := outer_ringPieces_mem (fresh := fresh) hN sideT_mem_ringPieces
  have hmemL := outer_ringPieces_mem (fresh := fresh) hN sideL_mem_ringPieces
  have hmemB := outer_ringPieces_mem (fresh := fresh) hN sideB_mem_ringPieces
  have hmemR := outer_ringPieces_mem (fresh := fresh) hN sideR_mem_ringPieces
  obtain ⟨WT, hpT, hcT⟩ := hsub _ hmemT (ringPieces_nondeg one_pos _ sideT_mem_ringPieces)
  obtain ⟨WL, hpL, hcL⟩ := hsub _ hmemL (ringPieces_nondeg one_pos _ sideL_mem_ringPieces)
  obtain ⟨WB, hpB, hcB⟩ := hsub _ hmemB (ringPieces_nondeg one_pos _ sideB_mem_ringPieces)
  obtain ⟨WR, hpR, hcR⟩ := hsub _ hmemR (ringPieces_nondeg one_pos _ sideR_mem_ringPieces)
  have hsegT : ∀ Q ∈ WT, Q.seg ⊆ sideT.seg := fun Q hQ => ((hcT Q).1 hQ).2
  have hsegL : ∀ Q ∈ WL, Q.seg ⊆ sideL.seg := fun Q hQ => ((hcL Q).1 hQ).2
  have hsegB : ∀ Q ∈ WB, Q.seg ⊆ sideB.seg := fun Q hQ => ((hcB Q).1 hQ).2
  have hsegR : ∀ Q ∈ WR, Q.seg ⊆ sideR.seg := fun Q hQ => ((hcR Q).1 hQ).2
  -- the vertices each side path visits stay on that side
  have hVT : ∀ x ∈ (overlayGraph (meshSegments N fresh)
      (meshPoints N fresh anchors)).walkVertices sideT.1 WT, x ∈ sideT.seg := fun x hx =>
    walkVertices_subset_of_edges (left_mem_segment ℝ _ _) hsegT hx
  have hVL : ∀ x ∈ (overlayGraph (meshSegments N fresh)
      (meshPoints N fresh anchors)).walkVertices sideL.1 WL, x ∈ sideL.seg := fun x hx =>
    walkVertices_subset_of_edges (left_mem_segment ℝ _ _) hsegL hx
  have hVB : ∀ x ∈ (overlayGraph (meshSegments N fresh)
      (meshPoints N fresh anchors)).walkVertices sideB.1 WB, x ∈ sideB.seg := fun x hx =>
    walkVertices_subset_of_edges (left_mem_segment ℝ _ _) hsegB hx
  -- top, then left
  have hp1 : (overlayGraph (meshSegments N fresh) (meshPoints N fresh anchors)).IsPath
      sideT.1 (WT ++ WL) sideL.2 :=
    hpT.append_of_disjoint hpL fun x hx hx2 => sideT_inter_sideL (hVT x hx) (hVL x hx2)
  have hV1 : ∀ x ∈ (overlayGraph (meshSegments N fresh) (meshPoints N fresh anchors)).walkVertices
      sideT.1 (WT ++ WL), x ∈ sideT.seg ∪ sideL.seg := by
    refine fun x hx => walkVertices_subset_of_edges (Or.inl (left_mem_segment ℝ _ _))
      (fun Q hQ => ?_) hx
    rcases List.mem_append.1 hQ with h | h
    exacts [(hsegT Q h).trans Set.subset_union_left, (hsegL Q h).trans Set.subset_union_right]
  -- … then the bottom
  have hp2 : (overlayGraph (meshSegments N fresh) (meshPoints N fresh anchors)).IsPath
      sideT.1 ((WT ++ WL) ++ WB) sideB.2 := by
    refine hp1.append_of_disjoint hpB fun x hx hx2 => ?_
    rcases hV1 x hx with h | h
    · exact absurd (sideT_disjoint_sideB h (hVB x hx2)) not_false
    · exact sideL_inter_sideB h (hVB x hx2)
  have hV2 : ∀ x ∈ (overlayGraph (meshSegments N fresh) (meshPoints N fresh anchors)).walkVertices
      sideT.1 ((WT ++ WL) ++ WB), x ∈ sideT.seg ∪ sideL.seg ∪ sideB.seg := by
    refine fun x hx => walkVertices_subset_of_edges
      (Or.inl (Or.inl (left_mem_segment ℝ _ _))) (fun Q hQ => ?_) hx
    rcases List.mem_append.1 hQ with h | h
    · rcases List.mem_append.1 h with h' | h'
      exacts [(hsegT Q h').trans (Set.subset_union_left.trans Set.subset_union_left),
        (hsegL Q h').trans (Set.subset_union_right.trans Set.subset_union_left)]
    · exact (hsegB Q h).trans Set.subset_union_right
  -- the right side, read backwards, so that its last edge is its first step
  have hRne : sideR.1 ≠ sideR.2 := ringPieces_nondeg one_pos _ sideR_mem_ringPieces
  have hWRne : WR ≠ [] := by
    rintro rfl
    exact hRne hpR.isWalk.eq_of_nil
  obtain ⟨eR, L, hL⟩ := List.exists_cons_of_ne_nil
    (show WR.reverse ≠ [] by simpa using hWRne)
  have hpRrev := hpR.reverse
  rw [hL] at hpRrev
  obtain ⟨w, hlink, htail, hfr⟩ := hpRrev.cons_cases
  have heRmem : eR ∈ WR := by
    rw [← List.mem_reverse, hL]; exact List.mem_cons_self ..
  have hLmem : ∀ Q ∈ L, Q ∈ WR := fun Q hQ => by
    rw [← List.mem_reverse, hL]; exact List.mem_cons_of_mem _ hQ
  have hwR : w ∈ sideR.seg := by
    rcases hlink.2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [hsegR eR heRmem (right_mem_segment ℝ _ _),
      hsegR eR heRmem (left_mem_segment ℝ _ _)]
  have hVRtail : ∀ x ∈ (overlayGraph (meshSegments N fresh)
      (meshPoints N fresh anchors)).walkVertices w L, x ∈ sideR.seg := fun x hx =>
    walkVertices_subset_of_edges hwR (fun Q hQ => hsegR Q (hLmem Q hQ)) hx
  have hrevV : (overlayGraph (meshSegments N fresh)
        (meshPoints N fresh anchors)).walkVertices sideB.2 L.reverse
      = (overlayGraph (meshSegments N fresh) (meshPoints N fresh anchors)).walkVertices w L :=
    htail.isWalk.reverse_walkVertices
  -- the fourth append: what is left of the right side, from the south-east corner
  have hp3 : (overlayGraph (meshSegments N fresh) (meshPoints N fresh anchors)).IsPath
      sideT.1 (((WT ++ WL) ++ WB) ++ L.reverse) w := by
    refine hp2.append_of_disjoint htail.reverse fun x hx hx2 => ?_
    rw [hrevV] at hx2
    have hxR : x ∈ sideR.seg := hVRtail x hx2
    rcases hV2 x hx with (h | h) | h
    · refine absurd (show sideR.2 ∈ (overlayGraph (meshSegments N fresh)
        (meshPoints N fresh anchors)).walkVertices w L from ?_) hfr
      rwa [show sideR.2 = x from (sideT_inter_sideR h hxR).symm]
    · exact absurd (sideL_disjoint_sideR h hxR) not_false
    · exact sideB_inter_sideR h hxR
  -- the closing edge is not one of the others
  have hnondegR : eR.Nondeg :=
    meshGraph_edge_nondeg (anchors := anchors) hN hfresh ((hcR eR).1 heRmem).1
  have hnotT : eR ∉ WT := fun hmem => hnondegR (by
    have h1 := sideT_inter_sideR (hsegT eR hmem (left_mem_segment ℝ _ _))
      (hsegR eR heRmem (left_mem_segment ℝ _ _))
    have h2 := sideT_inter_sideR (hsegT eR hmem (right_mem_segment ℝ _ _))
      (hsegR eR heRmem (right_mem_segment ℝ _ _))
    exact h1.trans h2.symm)
  have hnotL : eR ∉ WL := fun hmem =>
    sideL_disjoint_sideR (hsegL eR hmem (left_mem_segment ℝ _ _))
      (hsegR eR heRmem (left_mem_segment ℝ _ _))
  have hnotB : eR ∉ WB := fun hmem => hnondegR (by
    have h1 := sideB_inter_sideR (hsegB eR hmem (left_mem_segment ℝ _ _))
      (hsegR eR heRmem (left_mem_segment ℝ _ _))
    have h2 := sideB_inter_sideR (hsegB eR hmem (right_mem_segment ℝ _ _))
      (hsegR eR heRmem (right_mem_segment ℝ _ _))
    exact h1.trans h2.symm)
  have hnotLrev : eR ∉ L.reverse := by
    have hnodup : (eR :: L).Nodup := hL ▸ hpR.reverse.nodup
    rw [List.mem_reverse]
    exact (List.nodup_cons.1 hnodup).1
  have hnotD : eR ∉ ((WT ++ WL) ++ WB) ++ L.reverse := by
    intro hmem
    rcases List.mem_append.1 hmem with h | h
    · rcases List.mem_append.1 h with h' | h'
      · rcases List.mem_append.1 h' with h'' | h''
        exacts [hnotT h'', hnotL h'']
      · exact hnotB h'
    · exact hnotLrev h
  -- every edge of the cycle lies on `S`
  have hmT : sideT.seg ⊆ modelCurve := side_seg_subset_modelCurve (Or.inl rfl)
  have hmL : sideL.seg ⊆ modelCurve := side_seg_subset_modelCurve (Or.inr (Or.inl rfl))
  have hmB : sideB.seg ⊆ modelCurve := side_seg_subset_modelCurve (Or.inr (Or.inr (Or.inl rfl)))
  have hmR : sideR.seg ⊆ modelCurve := side_seg_subset_modelCurve (Or.inr (Or.inr (Or.inr rfl)))
  have hsegsAll : ∀ Q ∈ eR :: (((WT ++ WL) ++ WB) ++ L.reverse), Q.seg ⊆ modelCurve := by
    intro Q hQ
    rcases List.mem_cons.1 hQ with rfl | h
    · exact (hsegR Q heRmem).trans hmR
    rcases List.mem_append.1 h with h' | h'
    · rcases List.mem_append.1 h' with h'' | h''
      · rcases List.mem_append.1 h'' with h3 | h3
        exacts [(hsegT Q h3).trans hmT, (hsegL Q h3).trans hmL]
      · exact (hsegB Q h'').trans hmB
    · exact (hsegR Q (hLmem Q (List.mem_reverse.1 h'))).trans hmR
  -- a third vertex on the cycle: the north-west corner, where the top side meets the left one
  have hthird : sideT.2 ∈ (overlayGraph (meshSegments N fresh)
      (meshPoints N fresh anchors)).walkVertices sideT.1 (((WT ++ WL) ++ WB) ++ L.reverse) :=
    Graph.walkVertices_mono
      (List.Subset.trans (List.subset_append_left _ _)
        (List.Subset.trans (List.subset_append_left _ _) (List.subset_append_left _ _)))
      hpT.isWalk.target_mem_walkVertices
  have hne₁ : sideT.2 ≠ sideT.1 := mk_ne_mk_of_fst (by norm_num)
  have hne₂ : sideT.2 ≠ w := by
    intro h
    have := mem_sideR (h ▸ hwR)
    rw [sideT, Plane.mk_zero] at this
    norm_num at this
  refine ⟨eR, sideT.1, w, sideT.2, ((WT ++ WL) ++ WB) ++ L.reverse,
    ⟨⟨hlink, hp3, hnotD⟩, hthird, hne₁, hne₂⟩, hsegsAll, ?_⟩
  have hcovT : Graph.edgesCover segmentDrawing WT = sideT.seg := edgesCover_eq_seg hmemT hcT
  have hcovL : Graph.edgesCover segmentDrawing WL = sideL.seg := edgesCover_eq_seg hmemL hcL
  have hcovB : Graph.edgesCover segmentDrawing WB = sideB.seg := edgesCover_eq_seg hmemB hcB
  have hcovR : Graph.edgesCover segmentDrawing WR = sideR.seg := edgesCover_eq_seg hmemR hcR
  refine subset_antisymm (fun z hz => ?_) (fun z hz => ?_)
  · obtain ⟨Q, hQ, hzQ⟩ := Graph.mem_edgesCover_iff.1 hz
    rw [edgeArc_segmentDrawing] at hzQ
    exact hsegsAll Q hQ hzQ
  · rw [← sides_cover] at hz
    rcases hz with ((hz | hz) | hz) | hz
    · rw [← hcovT] at hz
      obtain ⟨Q, hQ, hzQ⟩ := Graph.mem_edgesCover_iff.1 hz
      exact Graph.mem_edgesCover (List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hQ)))) hzQ
    · rw [← hcovL] at hz
      obtain ⟨Q, hQ, hzQ⟩ := Graph.mem_edgesCover_iff.1 hz
      exact Graph.mem_edgesCover (List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hQ)))) hzQ
    · rw [← hcovB] at hz
      obtain ⟨Q, hQ, hzQ⟩ := Graph.mem_edgesCover_iff.1 hz
      exact Graph.mem_edgesCover (List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_append_right _ hQ))) hzQ
    · rw [← hcovR] at hz
      obtain ⟨Q, hQ, hzQ⟩ := Graph.mem_edgesCover_iff.1 hz
      rw [← List.mem_reverse, hL] at hQ
      rcases List.mem_cons.1 hQ with rfl | hQ'
      · exact Graph.mem_edgesCover List.mem_cons_self hzQ
      · exact Graph.mem_edgesCover (List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_reverse.2 hQ'))) hzQ

/-- **`prop:anchored-square-mesh`, clause 3 as a cycle, for `squareMesh`.** -/
theorem squareMesh_outer_cycle_of_subdividesToPath {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (δ : ℝ) (anchors : List Plane)
    (hsub : SubdividesToPath (meshSegments (meshCount δ) fresh)
      (meshPoints (meshCount δ) fresh anchors)) :
    ∃ (e : Piece) (u v x : Plane) (D : List Piece),
      (squareMesh δ fresh anchors).IsLongCycle e u v D x ∧
        (∀ Q ∈ e :: D, Q.seg ⊆ modelCurve) ∧
        Graph.edgesCover segmentDrawing (e :: D) = modelCurve :=
  meshGraph_outer_cycle (two_le_meshCount δ) hfresh anchors hsub


/-- **The outer ring of the mesh is a 2-connected subgraph of the mesh.** The first step of the
blueprint's assembly of clause 5, for `squareMesh` itself: the cycle carrying `S` is 2-connected
by `lem:face-cycles`'s `Graph.IsLongCycle.isTwoConnected`. What is still missing is the rest of
the assembly — the inner rings as cycles, and the spokes attached as ears at their crossings
with each ring. -/
theorem squareMesh_outer_cycleGraph_isTwoConnected_of_subdividesToPath {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) (δ : ℝ) (anchors : List Plane)
    (hsub : SubdividesToPath (meshSegments (meshCount δ) fresh)
      (meshPoints (meshCount δ) fresh anchors)) :
    ∃ (e : Piece) (u : Plane) (D : List Piece),
      ((squareMesh δ fresh anchors).cycleGraph u e D).IsTwoConnected ∧
        Graph.edgesCover segmentDrawing (e :: D) = modelCurve := by
  obtain ⟨e, u, v, x, D, hlc, -, hcov⟩ :=
    squareMesh_outer_cycle_of_subdividesToPath hfresh δ anchors hsub
  exact ⟨e, u, D, Graph.IsLongCycle.isTwoConnected hlc, hcov⟩

end Schoenflies

end

