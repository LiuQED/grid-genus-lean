import JordanBatch01
import JordanBatch02
import JordanBatch05
import JordanBatch06
import JordanBatch07
import Schoenflies.Square

-- Schoenflies.PolygonalCrosscut
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/


/-!
# Theorem 2.8: two-sided polygonal crosscuts

A crosscut `P` of a simple closed polygon `C` cuts one of the two regions of `ℝ² ∖ C` into
exactly two, bounded by the two curves `Jᵢ = Aᵢ ∪ P`; and `ℝ² ∖ (C ∪ P)` then has exactly three
regions, with boundaries `C, J₁, J₂`.

## One theorem, not two

The blueprint splits the statement into case (a), the crosscut inside `C`, and case (b), the
crosscut outside. The two cases differ only in *which* region of `ℝ² ∖ Jᵢ` is the new cell: in
case (a) it is `Int(Jᵢ)` for both `i`, while in case (b) it is `Ext(J₁)` for one index and
`Int(J₂)` for the other, and which is which is not determined by the data. What *is* uniform is
the description "the region of `ℝ² ∖ Jᵢ` on the far side from a point `y` of the region of
`ℝ² ∖ C` that the crosscut does not enter". So the whole theorem is proved once, for

    farRegion J y  =  the region of `ℝ² ∖ J` that does not contain `y`,

and the two cases of the blueprint are then read off by identifying `farRegion` with `inside`
or with `outside` (`IsSeparating.farRegion_eq_inside`, `…_eq_outside`). A reference point `y`
in the untouched region is the one extra datum this costs, and it is exactly the datum the
blueprint hides in the phrase "let `Ω` be the region containing `P ∖ {p, q}`".

## Exhaustion is pure parity, in both cases at once

Lemma 2.6 (`Schoenflies.crosscut_cells`) already exhibits the two cells as components of
`Ω ∖ P`. All that Theorem 2.8 adds is that there are no others, and the blueprint reads this
off Lemma 2.7. Here the reading is uniform. Write `πJ` for the crossing count of a curve `J`.
For points `x, y` off `J` — Theorem 2.3 —

    `x` and `y` lie in different regions of `ℝ² ∖ J`  ↔  `πJ(x) ≠ πJ(y)`,

which is `ClosedPolygon.parity_ne_iff_mem_farRegion`. Lemma 2.7 gives
`πJ₁ + πJ₂ = πC` at every point, so subtracting the identity at `y` from the identity at `x`
turns "`x` is separated from `y` by `C`" into "`x` is separated from `y` by exactly one of
`J₁, J₂`" — `IsPolygonalCrosscut.separates_xor`, whose entire proof is sixteen cases of `ZMod 2`
arithmetic. No case distinction on inside/outside is made anywhere.

## The hypotheses, bundled

`IsPolygonalCrosscut C J₁ J₂ K a k y` collects the seven hypotheses of the theorem: the two
curves of the split carry the right edges (`Schoenflies.SameEdges`, from Lemma 2.7), the
crosscut meets `C` only in points common to both arcs, and the reference point `y` lies off `C`
in a region the crosscut does not enter. It is closed under swapping the two arcs
(`IsPolygonalCrosscut.symm`), which is why every statement below is proved for index `1` only.

Realizing `J₁` and `J₂` as `ClosedPolygon`s is the consumer's job, exactly as in Lemma 2.7 —
see the note there about the `corner` field. Nothing in this file inspects `corner`.

## Blueprint

* `farRegion`, `IsSeparating.isRegionPair_farRegion`, `IsSeparating.farRegion_eq_inside`,
  `IsSeparating.farRegion_eq_outside` — the blueprint's `Ω`, `Ω†`, `Vᵢ` and `Wᵢ` named as
  functions of a reference point instead of by an existential.
* `ClosedPolygon.arc` — the arcs `A₁, A₂` of Theorem 2.8, as sets; `…vertex_mem_arc`,
  `…vertex_add_mem_arc`, `…endpoints_subset_arc`, `…endpoints_subset_arc'` — the two cut
  vertices lie on both arcs, which is what "the crosscut meets `C` only in its endpoints" has
  to say to be usable.
* `ClosedPolygon.parity_ne_iff_mem_farRegion` — Theorem 2.3 read as a separation criterion.
* `IsPolygonalCrosscut` — the hypotheses of Theorem 2.8; `IsPolygonalCrosscut.of_endpoints` is
  the constructor a consumer should use, and `IsPolygonalCrosscut.symm` swaps the two arcs.
* `IsPolygonalCrosscut.separates_xor` — Lemma 2.7's "consequently", in the uniform form.
* `IsPolygonalCrosscut.region_eq`, `…cells_disjoint`, `…cells_ne`, `…cell_isComponent₁/₂`,
  `…frontier_cell₁/₂`, `…closure_cell_inter₁/₂` — the two cells of `Ω ∖ P`.
* `IsPolygonalCrosscut.inside_diff_eq` — Theorem 2.8(a).
* `IsPolygonalCrosscut.outside_diff_eq`, `…inside_exactly_one` — Theorem 2.8(b).
* `IsPolygonalCrosscut.compl_eq`, `…isComponent`, `…near_isComponent`,
  `…cell_isComponent_compl₁/₂`, `…cell_ne_near₁/₂`, `…frontier_near` — "in either case
  `ℝ² ∖ (C ∪ P)` has exactly three regions, with boundaries `C, J₁, J₂`".
* `polygonal_crosscut` — Theorem 2.8, bundled.
-/

open Bornology Set

namespace Schoenflies

variable {C J P Ω Ω' W V : Set Plane} {x y z : Plane}

/-! ## The region on the far side of a point

The blueprint names the four regions in play — `Ω`, `Ω†`, `Wᵢ`, `Vᵢ` — by their relation to one
another: `Ω†` is the region of `ℝ² ∖ C` the crosscut does not enter, and `Vᵢ` is the region of
`ℝ² ∖ Jᵢ` on the other side of `Jᵢ` from `Ω†`. Fixing a point `y ∈ Ω†` turns all four into
functions of the data. -/

/-- The region of `ℝ² ∖ C` that does **not** contain `y`: everything off `C` except the
component of `y`. For a separating curve this really is the other region
(`IsSeparating.isRegionPair_farRegion`); no hypothesis is needed to define it. -/
def farRegion (C : Set Plane) (y : Plane) : Set Plane := Cᶜ \ connectedComponentIn Cᶜ y

theorem mem_farRegion_iff : x ∈ farRegion C y ↔ x ∉ C ∧ x ∉ connectedComponentIn Cᶜ y := Iff.rfl

theorem farRegion_subset_compl : farRegion C y ⊆ Cᶜ := fun _ hx => hx.1

theorem notMem_farRegion_self (hy : y ∉ C) : y ∉ farRegion C y :=
  fun h => h.2 (mem_connectedComponentIn hy)

/-- Off the curve, being in the far region is exactly being in another component. -/
theorem mem_farRegion_iff_connectedComponentIn_ne (hx : x ∉ C) :
    x ∈ farRegion C y ↔ connectedComponentIn Cᶜ x ≠ connectedComponentIn Cᶜ y := by
  refine ⟨fun h hEq => h.2 (hEq ▸ mem_connectedComponentIn hx), fun h => ⟨hx, fun hmem => ?_⟩⟩
  exact h (connectedComponentIn_eq hmem).symm

/-- The crosscut misses the region of `y`, so all of it off the curve is in the far region. -/
theorem diff_subset_farRegion (hdis : Disjoint P (connectedComponentIn Cᶜ y)) :
    P \ C ⊆ farRegion C y :=
  fun _ hz => ⟨hz.2, fun hmem => Set.disjoint_left.1 hdis hz.1 hmem⟩

theorem compl_diff_inside (C : Set Plane) : Cᶜ \ inside C = outside C := by
  ext w
  constructor
  · rintro ⟨hw, hwin⟩
    have hcov : w ∈ inside C ∪ outside C := by rw [inside_union_outside]; exact hw
    exact hcov.resolve_left hwin
  · exact fun hw => ⟨hw.1, fun h => Set.disjoint_left.1 disjoint_inside_outside h hw⟩

theorem compl_diff_outside (C : Set Plane) : Cᶜ \ outside C = inside C := by
  ext w
  constructor
  · rintro ⟨hw, hwout⟩
    have hcov : w ∈ inside C ∪ outside C := by rw [inside_union_outside]; exact hw
    exact hcov.resolve_right hwout
  · exact fun hw => ⟨hw.1, fun h => Set.disjoint_left.1 disjoint_inside_outside hw h⟩

/-- The component of `y` and the far region are *the* two regions of `ℝ² ∖ C`. -/
theorem IsSeparating.isRegionPair_farRegion (hC : IsSeparating C) (hy : y ∉ C) :
    IsRegionPair C (connectedComponentIn Cᶜ y) (farRegion C y) := by
  rcases hC.isRegionOf_connectedComponentIn hy with hc | hc
  · exact Or.inl ⟨hc, by rw [farRegion, hc, compl_diff_inside]⟩
  · exact Or.inr ⟨hc, by rw [farRegion, hc, compl_diff_outside]⟩

theorem IsSeparating.isRegionOf_farRegion (hC : IsSeparating C) (hy : y ∉ C) :
    IsRegionOf C (farRegion C y) := (hC.isRegionPair_farRegion hy).right

/-- Seen from the unbounded region, the far region is the bounded one — the blueprint's case
(a), where `Vᵢ = Int(Jᵢ)`. -/
theorem IsSeparating.farRegion_eq_inside (hC : IsSeparating C) (hy : y ∈ outside C) :
    farRegion C y = inside C := by
  rw [farRegion, hC.connectedComponentIn_eq_outside hy, compl_diff_outside]

/-- Seen from the bounded region, the far region is the unbounded one. -/
theorem IsSeparating.farRegion_eq_outside (hC : IsSeparating C) (hy : y ∈ inside C) :
    farRegion C y = outside C := by
  rw [farRegion, hC.connectedComponentIn_eq_inside hy, compl_diff_inside]

/-! ## The three regions of `ℝ² ∖ (C ∪ P)`, abstractly

Lemma 2.6 places the two cells inside `Ω ∖ P`; the last paragraph of the proof of Theorem 2.8
places all three regions inside `ℝ² ∖ (C ∪ P)`, and the argument is the same each time: an open
connected set whose frontier misses the ambient open set is a component of it (Lemma 1.7). -/

/-- `ℝ² ∖ (C ∪ P)` is `Ω ∖ P` together with the untouched region `Ω'`. -/
theorem compl_union_eq_of_isRegionPair (hΩ : IsRegionPair C Ω Ω') (hdis : Disjoint P Ω') :
    (C ∪ P)ᶜ = (Ω \ P) ∪ Ω' := by
  ext w
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff, not_or]
  constructor
  · rintro ⟨hwC, hwP⟩
    have hcov : w ∈ Ω ∪ Ω' := by rw [hΩ.union_eq]; exact hwC
    exact hcov.imp (fun h => ⟨h, hwP⟩) id
  · rintro (⟨hwΩ, hwP⟩ | hwΩ')
    · exact ⟨hΩ.left.subset_compl hwΩ, hwP⟩
    · exact ⟨hΩ.right.subset_compl hwΩ', fun hwP => Set.disjoint_left.1 hdis hwP hwΩ'⟩

/-- The untouched region is a component of `ℝ² ∖ (C ∪ P)`: its frontier is `C`. -/
theorem far_isComponent (hC : IsSeparating C) (hΩ : IsRegionPair C Ω Ω')
    (hdis : Disjoint P Ω') (hz : z ∈ Ω') : connectedComponentIn (C ∪ P)ᶜ z = Ω' := by
  refine Plane.connectedComponentIn_eq_of_frontier_disjoint (hΩ.right.isOpen hC)
    (hΩ.right.isConnected hC).isPreconnected (fun w hw => ?_) ?_ hz
  · rintro (h | h)
    · exact hΩ.right.subset_compl hw h
    · exact Set.disjoint_left.1 hdis h hw
  · rw [hΩ.right.frontier_eq hC]
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro w ⟨hwC, hw⟩
    exact hw (Or.inl hwC)

/-- A cell is a component of `ℝ² ∖ (C ∪ P)`: its frontier is `J ⊆ C ∪ P`. -/
theorem cell_isComponent_compl (hJ : IsSeparating J) (hWV : IsRegionPair J W V)
    (hJCP : J ⊆ C ∪ P) (hV : V ⊆ (C ∪ P)ᶜ) (hz : z ∈ V) :
    connectedComponentIn (C ∪ P)ᶜ z = V := by
  refine Plane.connectedComponentIn_eq_of_frontier_disjoint (hWV.right.isOpen hJ)
    (hWV.right.isConnected hJ).isPreconnected hV ?_ hz
  rw [hWV.right.frontier_eq hJ]
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro w ⟨hwJ, hw⟩
  exact hw (hJCP hwJ)

/-! ## The arcs of a polygon, and parity as a separation criterion -/

/-- Going `k` steps forward and then the remaining `m + 3 - k` returns to where one started:
the second arc of a split ends at the first arc's starting vertex. -/
theorem zmod_add_sub_cancel {m k : ℕ} (hk : k ≤ m + 3) (a : ZMod (m + 3)) :
    a + (k : ZMod (m + 3)) + ((m + 3 - k : ℕ) : ZMod (m + 3)) = a := by
  have hcast : ((k : ℕ) : ZMod (m + 3)) + ((m + 3 - k : ℕ) : ZMod (m + 3)) = 0 := by
    rw [← Nat.cast_add, show k + (m + 3 - k) = m + 3 by omega]
    exact ZMod.natCast_self _
  rw [add_assoc, hcast, add_zero]

namespace ClosedPolygon

variable {m : ℕ} {C : ClosedPolygon m} {a : ZMod (m + 3)} {k : ℕ}

/-- The arc of `C` that leaves vertex `a` and runs forward through `k` edges, as a set: the
blueprint's `A₁` for `k` edges and `A₂` for the remaining `m + 3 - k`. -/
def arc (C : ClosedPolygon m) (a : ZMod (m + 3)) (k : ℕ) : Set Plane := cover (C.arcPieces a k)

theorem arc_subset_carrier (C : ClosedPolygon m) (a : ZMod (m + 3)) (k : ℕ) :
    C.arc a k ⊆ C.carrier := cover_arcPieces_subset C a k

/-- The two arcs cover the polygon. -/
theorem arc_union (C : ClosedPolygon m) (a : ZMod (m + 3)) (hk : k ≤ m + 3) :
    C.arc a k ∪ C.arc (a + k) (m + 3 - k) = C.carrier := cover_arcPieces_union C a hk

/-- A curve of the split occupies its arc together with the crosscut. -/
theorem carrier_eq_arc_union {m' : ℕ} {J : ClosedPolygon m'} {K : List Piece}
    (h : SameEdges J.pieces (C.arcPieces a k ++ K)) : J.carrier = C.arc a k ∪ cover K :=
  carrier_eq_of_sameEdges h

/-- **The crossing count separates points exactly as the polygon does** (Theorem 2.3, read as a
criterion). Two points off the polygon lie in different regions precisely when their crossing
counts differ: equal components force equal counts by Lemma 2.2, and different components are
the bounded and the unbounded one, whose counts are `1` and `0`. -/
theorem parity_ne_iff_mem_farRegion (C : ClosedPolygon m) {u : Plane} (hu : Plane.IsDirection u)
    (hL : ∀ Q ∈ C.pieces, hgt u Q.1 ≠ hgt u Q.2) {x y : Plane}
    (hx : x ∉ C.carrier) (hy : y ∉ C.carrier) :
    parity u C.pieces x ≠ parity u C.pieces y ↔ x ∈ farRegion C.carrier y := by
  rw [mem_farRegion_iff_connectedComponentIn_ne hx]
  constructor
  · intro hne heq
    exact hne (C.parity_eq_of_mem_connectedComponentIn_carrier hu hL hy
      (heq ▸ mem_connectedComponentIn hx))
  · intro hne
    rcases C.connectedComponentIn_eq_inside_or_outside hx with hxr | hxr <;>
      rcases C.connectedComponentIn_eq_inside_or_outside hy with hyr | hyr
    · exact absurd (hxr.trans hyr.symm) hne
    · rw [C.parity_eq_one_of_mem_inside hu hL (hxr ▸ mem_connectedComponentIn hx),
        C.parity_eq_zero_of_mem_outside hu hL (hyr ▸ mem_connectedComponentIn hy)]
      decide
    · rw [C.parity_eq_zero_of_mem_outside hu hL (hxr ▸ mem_connectedComponentIn hx),
        C.parity_eq_one_of_mem_inside hu hL (hyr ▸ mem_connectedComponentIn hy)]
      decide
    · exact absurd (hxr.trans hyr.symm) hne

/-- The first vertex of a nonempty arc lies on it. -/
theorem vertex_mem_arc (C : ClosedPolygon m) (a : ZMod (m + 3)) (hk : 1 ≤ k) :
    C.vertex a ∈ C.arc a k := by
  have h0 : a + ((0 : ℕ) : ZMod (m + 3)) = a := by rw [Nat.cast_zero, add_zero]
  refine mem_cover (P := (C.vertex a, C.vertex (a + 1))) ?_ ?_
  · exact List.mem_map.2 ⟨0, List.mem_range.2 hk, by rw [h0]⟩
  · exact left_mem_segment ℝ _ _

/-- The last vertex of a nonempty arc lies on it. -/
theorem vertex_add_mem_arc (C : ClosedPolygon m) (a : ZMod (m + 3)) (hk : 1 ≤ k) :
    C.vertex (a + k) ∈ C.arc a k := by
  have hlast : a + ((k - 1 : ℕ) : ZMod (m + 3)) + 1 = a + (k : ZMod (m + 3)) := by
    have : ((k - 1 : ℕ) : ZMod (m + 3)) + 1 = ((k : ℕ) : ZMod (m + 3)) := by
      rw [show ((k : ℕ) : ZMod (m + 3)) = (((k - 1) + 1 : ℕ) : ZMod (m + 3)) by
        congr 1; omega, Nat.cast_add, Nat.cast_one]
    rw [add_assoc, this]
  refine mem_cover (P := (C.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3))),
    C.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3)) + 1))) ?_ ?_
  · exact List.mem_map.2 ⟨k - 1, List.mem_range.2 (by omega), rfl⟩
  · rw [Piece.seg, hlast]
    exact right_mem_segment ℝ _ _

/-- **The two cut vertices lie on both arcs.** This is what turns the blueprint's "the crosscut
meets `C` only in its two endpoints" into the hypotheses `meets₁` and `meets₂`. -/
theorem endpoints_subset_arc (C : ClosedPolygon m) (a : ZMod (m + 3)) (hk : 1 ≤ k) :
    ({C.vertex a, C.vertex (a + k)} : Set Plane) ⊆ C.arc a k := by
  rintro w (rfl | rfl)
  · exact C.vertex_mem_arc a hk
  · exact C.vertex_add_mem_arc a hk

/-- The same for the complementary arc, whose two ends are the same two vertices in the other
order. -/
theorem endpoints_subset_arc' (C : ClosedPolygon m) (a : ZMod (m + 3)) (hk2 : k ≤ m + 2) :
    ({C.vertex a, C.vertex (a + k)} : Set Plane) ⊆ C.arc (a + k) (m + 3 - k) := by
  have hpos : 1 ≤ m + 3 - k := by omega
  have hwrap := zmod_add_sub_cancel (k := k) (by omega) a
  rintro w (rfl | rfl)
  · have hm := C.vertex_add_mem_arc (a + k) hpos
    rwa [hwrap] at hm
  · exact C.vertex_mem_arc (a + k) hpos

end ClosedPolygon

/-! ## The hypotheses of Theorem 2.8 -/

variable {m m₁ m₂ : ℕ} {C : ClosedPolygon m} {J₁ : ClosedPolygon m₁} {J₂ : ClosedPolygon m₂}
  {K : List Piece} {a : ZMod (m + 3)} {k : ℕ}

/-- **The setting of Theorem 2.8.** `K` is the edge list of a polygonal crosscut of the polygon
`C`, cutting it at the vertices `a` and `a + k`; `J₁` and `J₂` are the two closed curves formed
by the crosscut with each of the two arcs; and `y` is a point of the region of `ℝ² ∖ C` that the
crosscut does not enter, which is what fixes which side of `C` the crosscut is on.

The blueprint's "`P` is a simple arc meeting `C` exactly in its two endpoints" appears here in
two pieces: `meets₁` and `meets₂` say that whatever the crosscut has in common with `C` lies on
*both* arcs, which for a genuine crosscut is the two cut vertices (`ClosedPolygon.vertex_mem_arc`,
`ClosedPolygon.vertex_add_mem_arc`); and simplicity is carried by the assumption that `J₁` and
`J₂` really are `ClosedPolygon`s. Nothing else about `K` is assumed — not even that its pieces
are nondegenerate, which follows from `edges₁`. -/
structure IsPolygonalCrosscut (C : ClosedPolygon m) (J₁ : ClosedPolygon m₁)
    (J₂ : ClosedPolygon m₂) (K : List Piece) (a : ZMod (m + 3)) (k : ℕ) (y : Plane) : Prop where
  /-- The first arc runs forward through at most a full turn. -/
  le : k ≤ m + 3
  /-- `J₁` carries the edges of the first arc together with those of the crosscut. -/
  edges₁ : SameEdges J₁.pieces (C.arcPieces a k ++ K)
  /-- `J₂` carries the edges of the second arc together with those of the crosscut. -/
  edges₂ : SameEdges J₂.pieces (C.arcPieces (a + k) (m + 3 - k) ++ K)
  /-- The crosscut meets the polygon only in points of the first arc … -/
  meets₁ : cover K ∩ C.carrier ⊆ C.arc a k
  /-- … and only in points of the second arc. -/
  meets₂ : cover K ∩ C.carrier ⊆ C.arc (a + k) (m + 3 - k)
  /-- The reference point lies off the polygon … -/
  notMem : y ∉ C.carrier
  /-- … and the crosscut does not enter its region. -/
  avoids : Disjoint (cover K) (connectedComponentIn C.carrierᶜ y)

/-- **The front door.** A crosscut is normally presented by saying that it meets `C` exactly in
its two endpoints, and that those endpoints are the two cut vertices; `meets₁` and `meets₂`
follow, because both cut vertices lie on both arcs. The bound `k ≤ m + 2` says the second arc is
nonempty, as `1 ≤ k` says the first one is. -/
theorem IsPolygonalCrosscut.of_endpoints {y : Plane} (hk1 : 1 ≤ k) (hk2 : k ≤ m + 2)
    (edges₁ : SameEdges J₁.pieces (C.arcPieces a k ++ K))
    (edges₂ : SameEdges J₂.pieces (C.arcPieces (a + k) (m + 3 - k) ++ K))
    (meets : cover K ∩ C.carrier ⊆ ({C.vertex a, C.vertex (a + k)} : Set Plane))
    (notMem : y ∉ C.carrier)
    (avoids : Disjoint (cover K) (connectedComponentIn C.carrierᶜ y)) :
    IsPolygonalCrosscut C J₁ J₂ K a k y :=
  ⟨by omega, edges₁, edges₂, meets.trans (C.endpoints_subset_arc a hk1),
    meets.trans (C.endpoints_subset_arc' a hk2), notMem, avoids⟩

namespace IsPolygonalCrosscut

variable {y : Plane} (h : IsPolygonalCrosscut C J₁ J₂ K a k y)
include h

/-- **The two arcs may be swapped.** Every statement below is therefore proved for `J₁` only. -/
theorem symm : IsPolygonalCrosscut C J₂ J₁ K (a + k) (m + 3 - k) y := by
  have hk : k ≤ m + 3 := h.le
  have hnat : m + 3 - (m + 3 - k) = k := by omega
  have hzmod := zmod_add_sub_cancel (k := k) hk a
  refine ⟨by omega, h.edges₂, ?_, h.meets₂, ?_, h.notMem, h.avoids⟩
  · rw [hzmod, hnat]; exact h.edges₁
  · rw [hzmod, hnat]; exact h.meets₁

/-! ### The elementary consequences -/

theorem notMem_cover : y ∉ cover K :=
  fun hy => Set.disjoint_left.1 h.avoids hy (mem_connectedComponentIn h.notMem)

theorem carrier₁ : J₁.carrier = C.arc a k ∪ cover K :=
  ClosedPolygon.carrier_eq_arc_union h.edges₁

theorem notMem_carrier₁ : y ∉ J₁.carrier :=
  ClosedPolygon.notMem_carrier_of_sameEdges h.edges₁ h.notMem h.notMem_cover

theorem cover_subset_carrier₁ : cover K ⊆ J₁.carrier := by
  rw [h.carrier₁]; exact Set.subset_union_right

theorem carrier₁_subset : J₁.carrier ⊆ C.carrier ∪ cover K := by
  rw [h.carrier₁]
  exact Set.union_subset_union_left _ (C.arc_subset_carrier a k)

/-- The edges of the crosscut are nondegenerate, because they are edges of `J₁`. -/
theorem nondeg : ∀ Q ∈ K, Q.Nondeg := by
  intro Q hQ
  obtain ⟨R, hR, hRQ⟩ := h.edges₁.symm.exists_mem (List.mem_append_right _ hQ)
  have hRn : (orientPiece R).Nondeg := orientPiece_nondeg (J₁.pieces_nondeg R hR)
  rw [hRQ] at hRn
  rcases orientPiece_eq_or Q with e | e
  · rw [e] at hRn; exact hRn
  · rw [e] at hRn; exact fun hh => hRn hh.symm

/-- A ray direction transverse to every edge of `C` and of the crosscut at once. -/
theorem exists_direction : ∃ u : Plane, Plane.IsDirection u ∧
    (∀ Q ∈ C.pieces, hgt u Q.1 ≠ hgt u Q.2) ∧ (∀ Q ∈ K, hgt u Q.1 ≠ hgt u Q.2) := by
  obtain ⟨u, hu, hlev⟩ := exists_direction_hgt_ne (C.pieces ++ K) (by
    intro Q hQ
    rcases List.mem_append.1 hQ with hQ' | hQ'
    · exact C.pieces_nondeg Q hQ'
    · exact h.nondeg Q hQ')
  exact ⟨u, hu, fun Q hQ => hlev Q (List.mem_append_left _ hQ),
    fun Q hQ => hlev Q (List.mem_append_right _ hQ)⟩

/-! ### The two cells

Lemma 2.6 applies with `Ω = farRegion C.carrier y`, `Ω' = connectedComponentIn C.carrierᶜ y`,
`Wᵢ = connectedComponentIn Jᵢ.carrierᶜ y` and `Vᵢ = farRegion Jᵢ.carrier y`. The inclusion
`Ω' ⊆ Wᵢ` — the blueprint's "being connected it lies in one region of `ℝ² ∖ Jᵢ`" — is
`near_subset₁`, and needs no separation hypothesis at all. -/

theorem regionPairC :
    IsRegionPair C.carrier (farRegion C.carrier y) (connectedComponentIn C.carrierᶜ y) :=
  (C.isSeparating_carrier.isRegionPair_farRegion h.notMem).symm

theorem regionPair₁ :
    IsRegionPair J₁.carrier (connectedComponentIn J₁.carrierᶜ y) (farRegion J₁.carrier y) :=
  J₁.isSeparating_carrier.isRegionPair_farRegion h.notMem_carrier₁

/-- The untouched region of `ℝ² ∖ C` lies in one region of `ℝ² ∖ J₁`, namely the one of `y`. -/
theorem near_subset₁ :
    connectedComponentIn C.carrierᶜ y ⊆ connectedComponentIn J₁.carrierᶜ y := by
  refine IsPreconnected.subset_connectedComponentIn isPreconnected_connectedComponentIn
    (mem_connectedComponentIn h.notMem) (fun w hw => ?_)
  have hwC : w ∉ C.carrier := connectedComponentIn_subset _ _ hw
  have hwK : w ∉ cover K := fun hK => Set.disjoint_left.1 h.avoids hK hw
  exact ClosedPolygon.notMem_carrier_of_sameEdges h.edges₁ hwC hwK

/-- **Lemma 2.6(a), first half**: the cell lies in `Ω ∖ P`. -/
theorem cell_subset₁ : farRegion J₁.carrier y ⊆ farRegion C.carrier y \ cover K :=
  cell_subset_region_diff (P := cover K) C.isSeparating_carrier J₁.isSeparating_carrier
    h.regionPairC h.regionPair₁ h.near_subset₁ h.cover_subset_carrier₁

theorem cell_subset₂ : farRegion J₂.carrier y ⊆ farRegion C.carrier y \ cover K :=
  h.symm.cell_subset₁

/-- **Lemma 2.6(a)**: the cell is a connected component of `Ω ∖ P`. -/
theorem cell_isComponent₁ : ∀ z ∈ farRegion J₁.carrier y,
    connectedComponentIn (farRegion C.carrier y \ cover K) z = farRegion J₁.carrier y :=
  cell_isComponent (P := cover K) C.isSeparating_carrier J₁.isSeparating_carrier
    h.regionPairC h.regionPair₁ h.near_subset₁ h.cover_subset_carrier₁ h.carrier₁_subset

theorem cell_isComponent₂ : ∀ z ∈ farRegion J₂.carrier y,
    connectedComponentIn (farRegion C.carrier y \ cover K) z = farRegion J₂.carrier y :=
  h.symm.cell_isComponent₁

/-- **Lemma 2.6(c)**: the closure of the cell meets the polygon exactly in its arc. -/
theorem closure_cell_inter₁ : closure (farRegion J₁.carrier y) ∩ C.carrier = C.arc a k := by
  rw [closure_cell_inter_curve C.isSeparating_carrier J₁.isSeparating_carrier
    h.regionPairC.right h.regionPair₁ h.near_subset₁, h.carrier₁]
  refine Set.Subset.antisymm ?_ (fun w hw => ⟨Or.inl hw, C.arc_subset_carrier a k hw⟩)
  rintro w ⟨hw | hw, hwC⟩
  · exact hw
  · exact h.meets₁ ⟨hw, hwC⟩

theorem closure_cell_inter₂ :
    closure (farRegion J₂.carrier y) ∩ C.carrier = C.arc (a + k) (m + 3 - k) :=
  h.symm.closure_cell_inter₁

/-- The cell has `J₁` as its frontier. -/
theorem frontier_cell₁ : frontier (farRegion J₁.carrier y) = J₁.carrier :=
  h.regionPair₁.right.frontier_eq J₁.isSeparating_carrier

theorem frontier_cell₂ : frontier (farRegion J₂.carrier y) = J₂.carrier :=
  h.symm.frontier_cell₁

theorem cell_nonempty₁ : (farRegion J₁.carrier y).Nonempty :=
  (h.regionPair₁.right.isConnected J₁.isSeparating_carrier).nonempty

/-! ### Exhaustion: the crossing counts add up

This is the whole of Theorem 2.8 beyond Lemma 2.6, and it is one `ZMod 2` computation. -/

/-- **A point off `C ∪ P` is separated from `y` by `C` exactly when it is separated from `y` by
exactly one of `J₁, J₂`.** Lemma 2.7 gives `πJ₁ + πJ₂ = πC` at every point; evaluating it at `x`
and at `y` and subtracting turns the three "different region" statements — which Theorem 2.3
reads off the three crossing counts — into the exclusive disjunction. -/
theorem separates_xor {x : Plane} (hxC : x ∉ C.carrier) (hxK : x ∉ cover K) :
    x ∈ farRegion C.carrier y ↔
      (x ∈ farRegion J₁.carrier y ↔ ¬ x ∈ farRegion J₂.carrier y) := by
  obtain ⟨u, hu, hlevC, hlevK⟩ := h.exists_direction
  have hlev₁ := h.edges₁.hgt_ne (ClosedPolygon.arcPieces_append_hgt_ne hlevC hlevK)
  have hlev₂ := h.edges₂.hgt_ne (ClosedPolygon.arcPieces_append_hgt_ne hlevC hlevK)
  have hxJ₁ := ClosedPolygon.notMem_carrier_of_sameEdges h.edges₁ hxC hxK
  have hxJ₂ := ClosedPolygon.notMem_carrier_of_sameEdges h.edges₂ hxC hxK
  rw [← C.parity_ne_iff_mem_farRegion hu hlevC hxC h.notMem,
    ← J₁.parity_ne_iff_mem_farRegion hu hlev₁ hxJ₁ h.notMem_carrier₁,
    ← J₂.parity_ne_iff_mem_farRegion hu hlev₂ hxJ₂ h.symm.notMem_carrier₁]
  have hsx := C.parity_splitting u a h.le h.edges₁ h.edges₂ x
  have hsy := C.parity_splitting u a h.le h.edges₁ h.edges₂ y
  have key : ∀ s₁ s₂ s t₁ t₂ t : ZMod 2, s₁ + s₂ = s → t₁ + t₂ = t →
      (s ≠ t ↔ ((s₁ ≠ t₁) ↔ ¬ (s₂ ≠ t₂))) := by decide
  exact key _ _ _ _ _ _ hsx hsy

/-- **Theorem 2.8, the two cells.** The region the crosscut enters, with the crosscut removed,
is the disjoint union of the two cells. -/
theorem region_eq :
    farRegion C.carrier y \ cover K = farRegion J₁.carrier y ∪ farRegion J₂.carrier y := by
  refine Set.Subset.antisymm ?_ (Set.union_subset h.cell_subset₁ h.cell_subset₂)
  rintro w ⟨hwΩ, hwK⟩
  by_cases hw₁ : w ∈ farRegion J₁.carrier y
  · exact Or.inl hw₁
  · refine Or.inr ?_
    by_contra hw₂
    exact hw₁ (((h.separates_xor hwΩ.1 hwK).1 hwΩ).2 hw₂)

theorem cells_disjoint : Disjoint (farRegion J₁.carrier y) (farRegion J₂.carrier y) := by
  rw [Set.disjoint_left]
  intro w hw₁ hw₂
  obtain ⟨hwΩ, hwK⟩ := h.cell_subset₁ hw₁
  exact ((h.separates_xor hwΩ.1 hwK).1 hwΩ).1 hw₁ hw₂

theorem cells_ne : farRegion J₁.carrier y ≠ farRegion J₂.carrier y := by
  intro heq
  obtain ⟨w, hw⟩ := h.cell_nonempty₁
  exact Set.disjoint_left.1 h.cells_disjoint hw (heq ▸ hw)

/-- A cell is not the untouched region: it lies on the other side of `C`. -/
theorem cell_ne_near₁ : farRegion J₁.carrier y ≠ connectedComponentIn C.carrierᶜ y := by
  intro heq
  obtain ⟨w, hw⟩ := h.cell_nonempty₁
  exact Set.disjoint_left.1 h.regionPairC.disjoint (h.cell_subset₁ hw).1 (heq ▸ hw)

theorem cell_ne_near₂ : farRegion J₂.carrier y ≠ connectedComponentIn C.carrierᶜ y :=
  h.symm.cell_ne_near₁

/-! ### The three regions of `ℝ² ∖ (C ∪ P)` -/

theorem cell_subset_compl₁ : farRegion J₁.carrier y ⊆ (C.carrier ∪ cover K)ᶜ := by
  intro w hw
  obtain ⟨hwΩ, hwK⟩ := h.cell_subset₁ hw
  rintro (hw' | hw')
  · exact hwΩ.1 hw'
  · exact hwK hw'

/-- The three regions together are the whole of `ℝ² ∖ (C ∪ P)`. -/
theorem compl_eq : (C.carrier ∪ cover K)ᶜ =
    (farRegion J₁.carrier y ∪ farRegion J₂.carrier y) ∪ connectedComponentIn C.carrierᶜ y := by
  rw [← h.region_eq]
  exact compl_union_eq_of_isRegionPair h.regionPairC h.avoids

/-- The untouched region is a component of `ℝ² ∖ (C ∪ P)`, with frontier `C`. -/
theorem near_isComponent {z : Plane} (hz : z ∈ connectedComponentIn C.carrierᶜ y) :
    connectedComponentIn (C.carrier ∪ cover K)ᶜ z = connectedComponentIn C.carrierᶜ y :=
  far_isComponent C.isSeparating_carrier h.regionPairC h.avoids hz

theorem frontier_near :
    frontier (connectedComponentIn C.carrierᶜ y) = C.carrier :=
  h.regionPairC.right.frontier_eq C.isSeparating_carrier

/-- The first cell is a component of `ℝ² ∖ (C ∪ P)`, with frontier `J₁`. -/
theorem cell_isComponent_compl₁ {z : Plane} (hz : z ∈ farRegion J₁.carrier y) :
    connectedComponentIn (C.carrier ∪ cover K)ᶜ z = farRegion J₁.carrier y :=
  cell_isComponent_compl J₁.isSeparating_carrier h.regionPair₁ h.carrier₁_subset
    h.cell_subset_compl₁ hz

theorem cell_isComponent_compl₂ {z : Plane} (hz : z ∈ farRegion J₂.carrier y) :
    connectedComponentIn (C.carrier ∪ cover K)ᶜ z = farRegion J₂.carrier y :=
  h.symm.cell_isComponent_compl₁ hz

/-- **"`ℝ² ∖ (C ∪ P)` has exactly three regions."** Every component is one of the three named
sets, and each of the three is a component (`cell_isComponent_compl₁`, `…₂`,
`near_isComponent`). Their frontiers are `J₁`, `J₂` and `C`. -/
theorem isComponent {z : Plane} (hz : z ∉ C.carrier ∪ cover K) :
    connectedComponentIn (C.carrier ∪ cover K)ᶜ z = farRegion J₁.carrier y ∨
      connectedComponentIn (C.carrier ∪ cover K)ᶜ z = farRegion J₂.carrier y ∨
      connectedComponentIn (C.carrier ∪ cover K)ᶜ z = connectedComponentIn C.carrierᶜ y := by
  have hmem : z ∈ (C.carrier ∪ cover K)ᶜ := hz
  rw [h.compl_eq] at hmem
  rcases hmem with (h₁ | h₂) | h₃
  · exact Or.inl (h.cell_isComponent_compl₁ h₁)
  · exact Or.inr (Or.inl (h.cell_isComponent_compl₂ h₂))
  · exact Or.inr (Or.inr (h.near_isComponent h₃))

/-! ### The blueprint's two cases -/

/-- Seen from the unbounded region of `C`, `J₁` too has `y` outside it: otherwise the unbounded
`Ext(C)` would sit inside the bounded `Int(J₁)`. -/
theorem mem_outside₁ (hy : y ∈ outside C.carrier) : y ∈ outside J₁.carrier := by
  rcases J₁.isSeparating_carrier.isRegionOf_connectedComponentIn h.notMem_carrier₁ with hc | hc
  · refine absurd ?_ C.isSeparating_carrier.not_isBounded_outside
    refine J₁.isSeparating_carrier.isBounded_inside.subset ?_
    rw [← hc, ← C.isSeparating_carrier.connectedComponentIn_eq_outside hy]
    exact h.near_subset₁
  · exact hc ▸ mem_connectedComponentIn h.notMem_carrier₁

theorem cell₁_eq_inside (hy : y ∈ outside C.carrier) :
    farRegion J₁.carrier y = inside J₁.carrier :=
  J₁.isSeparating_carrier.farRegion_eq_inside (h.mem_outside₁ hy)

theorem cell₂_eq_inside (hy : y ∈ outside C.carrier) :
    farRegion J₂.carrier y = inside J₂.carrier :=
  h.symm.cell₁_eq_inside hy

/-- **Theorem 2.8(a).** If the crosscut runs inside `C` — that is, if the reference point `y`
lies in `Ext(C)` — then `Int(C) ∖ P` is exactly the union of the two bounded regions of `J₁` and
`J₂`, and those two are disjoint. -/
theorem inside_diff_eq (hy : y ∈ outside C.carrier) :
    inside C.carrier \ cover K = inside J₁.carrier ∪ inside J₂.carrier := by
  rw [← C.isSeparating_carrier.farRegion_eq_inside hy, ← h.cell₁_eq_inside hy,
    ← h.cell₂_eq_inside hy]
  exact h.region_eq

/-- **Theorem 2.8(b).** If the crosscut runs outside `C` — that is, if `y ∈ Int(C)` — then
`Ext(C) ∖ P` has exactly the two regions `farRegion Jᵢ.carrier y`, whose frontiers are `J₁` and
`J₂` (`frontier_cell₁`, `frontier_cell₂`) and which are components of it
(`cell_isComponent₁`, `…₂`). Which of the two is `Int(Jᵢ)` and which `Ext(Jᵢ)` is settled by
`inside_exactly_one`. -/
theorem outside_diff_eq (hy : y ∈ inside C.carrier) :
    outside C.carrier \ cover K = farRegion J₁.carrier y ∪ farRegion J₂.carrier y := by
  rw [← C.isSeparating_carrier.farRegion_eq_outside hy]
  exact h.region_eq

/-- In case (b), `Int(C)` lies inside exactly one of `J₁, J₂` — the blueprint's "relabel so that
it lies inside `J₁`". -/
theorem inside_exactly_one (hy : y ∈ inside C.carrier) :
    y ∈ inside J₁.carrier ↔ y ∉ inside J₂.carrier := by
  obtain ⟨u, hu, hlevC, hlevK⟩ := h.exists_direction
  exact C.crosscut_inside_exactly_one J₁ J₂ hu hlevC hlevK h.le h.edges₁ h.edges₂ hy
    h.notMem_cover

end IsPolygonalCrosscut

/-- **Theorem 2.8 (two-sided polygonal crosscuts).** Let `C` be a simple closed polygon, `K` the
edge list of a polygonal crosscut cutting it at the vertices `a` and `a + k`, and `J₁, J₂` the
two closed polygons formed by the crosscut with the two arcs. Let `y` be a point of the region
of `ℝ² ∖ C` that the crosscut does not enter, and write `Ω = farRegion C.carrier y` for the
other region and `Vᵢ = farRegion Jᵢ.carrier y` for the region of `ℝ² ∖ Jᵢ` on the far side from
`y`. Then

* `Ω ∖ P` is the disjoint union of `V₁` and `V₂`, which are its two connected components;
* their frontiers are `J₁` and `J₂`, and the closure of `Vᵢ` meets `C` exactly in the arc `Aᵢ`;
* `ℝ² ∖ (C ∪ P)` has exactly three regions, `V₁`, `V₂` and the region of `y`.

Case (a) of the blueprint is `IsPolygonalCrosscut.inside_diff_eq`, which rewrites `Ω` as
`Int(C)` and `Vᵢ` as `Int(Jᵢ)`; case (b) is `IsPolygonalCrosscut.outside_diff_eq`. -/
theorem polygonal_crosscut {y : Plane} (h : IsPolygonalCrosscut C J₁ J₂ K a k y) :
    farRegion C.carrier y \ cover K = farRegion J₁.carrier y ∪ farRegion J₂.carrier y ∧
      Disjoint (farRegion J₁.carrier y) (farRegion J₂.carrier y) ∧
      (∀ z ∈ farRegion J₁.carrier y,
        connectedComponentIn (farRegion C.carrier y \ cover K) z = farRegion J₁.carrier y) ∧
      (∀ z ∈ farRegion J₂.carrier y,
        connectedComponentIn (farRegion C.carrier y \ cover K) z = farRegion J₂.carrier y) ∧
      frontier (farRegion J₁.carrier y) = J₁.carrier ∧
      frontier (farRegion J₂.carrier y) = J₂.carrier ∧
      closure (farRegion J₁.carrier y) ∩ C.carrier = C.arc a k ∧
      closure (farRegion J₂.carrier y) ∩ C.carrier = C.arc (a + k) (m + 3 - k) ∧
      (∀ z ∉ C.carrier ∪ cover K,
        connectedComponentIn (C.carrier ∪ cover K)ᶜ z = farRegion J₁.carrier y ∨
          connectedComponentIn (C.carrier ∪ cover K)ᶜ z = farRegion J₂.carrier y ∨
          connectedComponentIn (C.carrier ∪ cover K)ᶜ z = connectedComponentIn C.carrierᶜ y) :=
  ⟨h.region_eq, h.cells_disjoint, h.cell_isComponent₁, h.cell_isComponent₂, h.frontier_cell₁,
    h.frontier_cell₂, h.closure_cell_inter₁, h.closure_cell_inter₂, fun _ hz => h.isComponent hz⟩

end Schoenflies

end

-- Schoenflies.SkeletonAccess
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/




/-!
# The sector decomposition at every point, and polygonal-side accessibility

Two things are done here. First, the last clause of Lemma "Local structure of a polygonal
skeleton" (`lem:local-skeleton-structure`) is closed: `Schoenflies/SkeletonSectors.lean` proves
it only at a point with **at least two** local branches, and the blueprint states it for every
point. Second, its consumer, Lemma "Polygonal-side accessibility"
(`lem:polygonal-side-accessibility`), is proved.

## 1. The two degenerate points

`Schoenflies.IsLocalRadius.ball_diff_eq_iUnion_cone` writes the punctured local disk as the
union of the sectors `Plane.cone x (Plane.arcCCW d w) r` between *consecutive* local directions
`d, w`. With fewer than two local directions there is no consecutive pair, and the two missing
configurations are genuinely different sets:

* **one** local direction `d` — the disk slit along the radius in direction `d`, a sector of
  full turn (`Schoenflies.IsLocalRadius.ball_diff_eq_slit`);
* **no** local direction — the punctured disk, `x` being an isolated point of the skeleton
  (`Schoenflies.IsLocalRadius.ball_diff_eq_punctured`).

Both are connected (`Schoenflies.isConnected_ball_diff_radial`,
`Schoenflies.isConnected_ball_diff_singleton`), which is everything the decomposition claims
about a sector, so the blueprint's clause holds at every point with a single sector. Both proofs
cut the set into convex pieces cut out by the sign of `Plane.det` and glue them along explicit
overlaps: no angle, no arctangent, no cyclic order.

The sectors are then named, for every point at once, as what
`Schoenflies.IsLocalRadius.connectedComponentIn_eq_cone` already proves them to be — the
connected components of the punctured disk:

  `Schoenflies.localSectors S x r : Set (Set Plane)`

with `Schoenflies.localSectors_finite`, `Schoenflies.sUnion_localSectors`,
`Schoenflies.localSectors_pairwiseDisjoint`, `Schoenflies.isOpen_of_mem_localSectors` and
`Schoenflies.isConnected_of_mem_localSectors`. In the generic case the members are exactly the
cones (`Schoenflies.cone_mem_localSectors`); in the degenerate cases there is exactly one
member (`Schoenflies.localSectors_eq_of_subsingleton`). A set of sets rather than an indexed
family, because the natural index — a consecutive pair of local directions — does not exist at
the two degenerate points.

## 2. Polygonal-side accessibility

`Graph.exists_access_segment` is the theorem, and it exports the *construction*: a point `y` of
the 2-cell `F`, as close to `x` as prescribed, whose straight segment from `x` lies in `F` apart
from `x` itself. `Graph.polygonal_side_accessibility` packages it as
`Schoenflies.PolyAccessible F x`. The length bound is not in the blueprint statement; the
shrinking-star arguments downstream need it, and it is free.

The blueprint's proof is followed step by step. Shrink the disk at `x` below the distance to the
compact wild curve `C` (`lem:compact-separation`(c)), so that inside it the whole skeleton
`K = |G| ∪ C` is just `|G|`; the punctured disk is then the union of the sectors; the sector
containing `y` is connected and misses `K`, so it lies in a single 2-cell, and that cell is `F`
because the sector meets `F` at `y` (`Graph.localSector_subset_cell` — this is the clause the
audit found missing from `Graph.exists_access_sector`); the straight segment from `x` to `y`
lies in that sector
(`Schoenflies.IsLocalRadius.openSegment_subset_connectedComponentIn`).

The case `x ∉ |G|` — not excluded by the statement, since `x` need only lie on the boundary of
`F` — is the degenerate configuration of part 1: the disk misses the skeleton entirely, is
itself the only sector, and `x` turns out to lie in `F`.

The sector is taken throughout as the connected component of `y` in the punctured disk, so the
*number* of local branches at `x` never enters the accessibility proof. Part 1 is what makes
that component a sector in the blueprint's sense — at a point with one branch or none there is
no consecutive pair of local directions to name it by, and the component is the whole punctured
disk.

## The one hypothesis

`Schoenflies.CellsAbsorb K cells` is `lem:cellulation-invariants`(i), *a connected set disjoint
from the skeleton lies in a single open 2-cell*, in the "meets, hence contained" reading. It is
the only thing assumed; two dischargers are supplied
(`Schoenflies.cellsAbsorb_of_isComponent`, `Schoenflies.cellsAbsorb_of_isComponent_in`), the
second of which covers the target side, where the 2-cells only fill an ambient region `Q` whose
frontier belongs to the skeleton.

## The target side

`Graph.polygonal_side_accessibility_target` and `Graph.polygonal_side_accessibility_square`.
The blueprint keeps a sector from leaking out of the square by applying `thm:polygonal-jordan`
to the square boundary; that is not needed here. The corresponding step is
`Schoenflies.subset_of_isPreconnected_of_frontier_disjoint` — a connected set missing the
frontier of an open set and meeting it lies inside it — together with
`Schoenflies.frontier_openSquare_subset`. Both are elementary, so the target side rests on
nothing beyond the shared hypothesis.

## Blueprint

* `Schoenflies.isConnected_ball_diff_radial`, `Schoenflies.isConnected_ball_diff_singleton`,
  `Schoenflies.IsLocalRadius.ball_diff_eq_slit`,
  `Schoenflies.IsLocalRadius.ball_diff_eq_punctured`,
  `Schoenflies.IsLocalRadius.isConnected_ball_diff_of_subsingleton` — "consequently
  `B(x,r) \ |G|` is a finite union of open circular sectors" of `lem:local-skeleton-structure`,
  at the two points where `Schoenflies/SkeletonSectors.lean` leaves it open.
* `Schoenflies.localSectors` and its API, `Graph.IsDrawing.localSectors_finite`,
  `Graph.IsDrawing.isOpen_of_mem_localSectors` — the same clause for a finite
  plane graph with polygonal edges.
* `Schoenflies.localDirs_union_of_disjoint`, `Schoenflies.IsLocalRadius.union_of_disjoint`,
  `Graph.IsDrawing.exists_isLocalRadius_union` — "shrink the disk at `x` until it also misses
  the compact set `C`; the disk then meets the whole skeleton in the finitely many radial
  segments" of `lem:polygonal-side-accessibility`.
* `Schoenflies.CellsAbsorb`, `Schoenflies.cellsAbsorb_of_isComponent`,
  `Schoenflies.cellsAbsorb_of_isComponent_in` — `lem:cellulation-invariants`(i), assumed, and
  the two ways a cellulation discharges it.
* `Graph.localSector_subset_face`, `Graph.localSector_subset_cell`,
  `Schoenflies.IsLocalRadius.openSegment_subset_connectedComponentIn` — "each sector is
  connected and disjoint from the skeleton, so … lies in a single open 2-cell; and at least one
  sector lies in `F` … a short straight segment from `x` into that sector is a polygonal access
  arc" of `lem:polygonal-side-accessibility`.
* `Graph.exists_access_segment`, `Graph.polygonal_side_accessibility` —
  `lem:polygonal-side-accessibility`, source side.
* `Graph.polygonal_side_accessibility_target`, `Graph.polygonal_side_accessibility_square`,
  `Schoenflies.subset_of_isPreconnected_of_frontier_disjoint`,
  `Schoenflies.frontier_openSquare_subset` — "the analogous assertion holds at every boundary
  point of a target face" of the same lemma.
-/

open Metric Set
open scoped Graph

namespace Schoenflies

variable {S F Q K N : Set Plane} {x y z d : Plane} {r ε : ℝ}

/-! ### Bilinearity conveniences -/

private theorem det_sub_right (a b c : Plane) :
    Plane.det a (b - c) = Plane.det a b - Plane.det a c := by
  rw [show b - c = b + (-1 : ℝ) • c by module, Plane.det_add_right, Plane.det_smul_right]; ring

private theorem det_neg_right (a b : Plane) : Plane.det a (-b) = -Plane.det a b := by
  rw [show (-b : Plane) = (-1 : ℝ) • b by module, Plane.det_smul_right]; ring

private theorem det_zero_right (a : Plane) : Plane.det a 0 = 0 := by
  rw [show (0 : Plane) = (0 : ℝ) • (0 : Plane) by module, Plane.det_smul_right, zero_mul]

/-! ### Two ways to miss a radius

A point of the disk fails to lie on the radius at `x` in direction `d` for one of two reasons:
it is off the line of `d` altogether, or it is on that line but on the far side. Both are sign
conditions on `Plane.det`, and both are used three times below. -/

/-- A point off the line of `d` through `x` is not on the radius at `x` in direction `d`. -/
theorem notMem_radial_of_det_ne_zero (hd : Plane.IsDirection d) (hr : 0 < r)
    (h : Plane.det d (z - x) ≠ 0) : z ∉ segment ℝ x (x + r • d) := by
  intro hseg
  rcases ((mem_radial_iff hd hr).1 hseg).2 with hzx | hdir
  · exact h (by rw [hzx, sub_self, det_zero_right])
  · have hne : z - x ≠ 0 := fun h0 => h (by rw [h0, det_zero_right])
    have hrep : ‖z - x‖ • d = z - x := by rw [← hdir]; exact smul_norm_dir hne
    exact h (by rw [← hrep, Plane.det_smul_right, Plane.det_self, mul_zero])

/-- A point on the *far* side of `x` along the line of `d` is not on the radius at `x` in
direction `d`. The hypothesis `0 < det (perp d) (z - x)` is `⟪d, z - x⟫ < 0` written without an
inner product (`Plane.det_perp_left`). -/
theorem notMem_radial_of_det_perp_pos (hd : Plane.IsDirection d) (hr : 0 < r)
    (h : 0 < Plane.det (Plane.perp d) (z - x)) : z ∉ segment ℝ x (x + r • d) := by
  have hpd : Plane.det (Plane.perp d) d = -1 := by
    rw [Plane.det_comm, Plane.det_perp_self, hd.norm, one_pow]
  intro hseg
  rcases ((mem_radial_iff hd hr).1 hseg).2 with hzx | hdir
  · rw [hzx, sub_self, det_zero_right] at h; exact lt_irrefl 0 h
  · have hne : z - x ≠ 0 := by
      intro h0
      rw [h0, det_zero_right] at h
      exact lt_irrefl 0 h
    have hrep : ‖z - x‖ • d = z - x := by rw [← hdir]; exact smul_norm_dir hne
    rw [← hrep, Plane.det_smul_right, hpd] at h
    nlinarith [norm_nonneg (z - x)]

/-! ### The disk minus one radius, and the punctured disk

`Schoenflies/SkeletonSectors.lean` decomposes the punctured local disk into the open sectors
between *consecutive* local directions, and that decomposition says nothing when there are fewer
than two directions to be consecutive. The two missing configurations are settled here: with one
local direction the punctured disk is the disk slit along a single radius, and with none it is
the punctured disk itself. Both are connected, which is everything the decomposition claims
about a sector, so the blueprint's clause holds at every point with the number of sectors equal
to one. -/

/-- A cone over a *convex* set of directions is connected as soon as it is nonempty: it is the
translate of an intersection of two convex sets. -/
theorem isConnected_cone_of_convex {A : Set Plane} (hA : Convex ℝ A)
    (hne : (Plane.cone x A r).Nonempty) : IsConnected (Plane.cone x A r) := by
  rw [Plane.cone_eq_image] at hne ⊢
  exact ⟨hne, ((hA.inter (convex_ball (0 : Plane) r)).isPreconnected).image _
    ((continuous_const.add continuous_id).continuousOn)⟩

/-- A witness inside a cone: a quarter of the radius along any vector of length at most `2`. -/
private theorem mem_cone_quarter {A : Set Plane} (hr : 0 < r) (v : Plane) (hv : ‖v‖ ≤ 2)
    (hvA : (r / 4) • v ∈ A) : x + (r / 4) • v ∈ Plane.cone x A r := by
  refine Plane.mem_cone_iff.2 ⟨?_, ?_⟩
  · rw [show x + (r / 4) • v - x = (r / 4) • v by module]; exact hvA
  · rw [dist_eq_norm, show x + (r / 4) • v - x = (r / 4) • v by module, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < r / 4)]
    nlinarith [norm_nonneg v]

/-- **The disk slit along one radius is connected.** When `d` is the only local direction at
`x`, this single set is the "sector of full turn" that `lem:local-skeleton-structure` claims;
it is *not* of the form `arcCCW d w` for two local directions, which is why
`Schoenflies.IsLocalRadius.ball_diff_eq_iUnion_cone` has to assume two branches.

The proof cuts the slit disk into three convex half-disks — the two open sides of the line of
`d`, and the open half-disk pointing away from `d` — and glues them along their two overlaps.
No angle and no cyclic order enters. -/
theorem isConnected_ball_diff_radial (hd : Plane.IsDirection d) (hr : 0 < r) :
    IsConnected (ball x r \ segment ℝ x (x + r • d)) := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have hdp : Plane.det d (Plane.perp d) = 1 := by rw [Plane.det_perp_self, hd.norm, one_pow]
  have hpd : Plane.det (Plane.perp d) d = -1 := by rw [Plane.det_comm, hdp]
  have hnd : ‖d‖ = 1 := hd.norm
  have hnp : ‖Plane.perp d‖ = 1 := by rw [Plane.norm_perp, hnd]
  -- The three convex half-disks.
  set A : Set Plane := Plane.cone x {u | 0 < Plane.det d u} r with hAdef
  set B : Set Plane := Plane.cone x {u | Plane.det d u < 0} r with hBdef
  set E : Set Plane := Plane.cone x {u | 0 < Plane.det (Plane.perp d) u} r with hEdef
  -- Witnesses in each piece and in each overlap.
  have hAne : x + (r / 4) • Plane.perp d ∈ A :=
    mem_cone_quarter hr _ (by rw [hnp]; norm_num)
      (by change 0 < Plane.det d _; rw [Plane.det_smul_right, hdp]; positivity)
  have hEne : x + (r / 4) • (-d) ∈ E :=
    mem_cone_quarter hr _ (by rw [norm_neg, hnd]; norm_num)
      (by
        change 0 < Plane.det (Plane.perp d) _
        rw [Plane.det_smul_right, det_neg_right, hpd]
        norm_num
        positivity)
  have hBne : x + (r / 4) • (-Plane.perp d) ∈ B :=
    mem_cone_quarter hr _ (by rw [norm_neg, hnp]; norm_num)
      (by
        change Plane.det d _ < 0
        rw [Plane.det_smul_right, det_neg_right, hdp]
        nlinarith)
  have hAE : x + (r / 4) • (Plane.perp d - d) ∈ A ∩ E := by
    have hvn : ‖Plane.perp d - d‖ ≤ 2 := by
      refine le_trans (norm_sub_le _ _) ?_
      rw [hnp, hnd]; norm_num
    refine ⟨mem_cone_quarter hr _ hvn ?_, mem_cone_quarter hr _ hvn ?_⟩
    · change 0 < Plane.det d _
      rw [Plane.det_smul_right, det_sub_right, hdp, Plane.det_self]
      norm_num
      positivity
    · change 0 < Plane.det (Plane.perp d) _
      rw [Plane.det_smul_right, det_sub_right, Plane.det_self, hpd]
      norm_num
      positivity
  have hBE : x + (r / 4) • (-Plane.perp d - d) ∈ B ∩ E := by
    have hvn : ‖-Plane.perp d - d‖ ≤ 2 := by
      refine le_trans (norm_sub_le _ _) ?_
      rw [norm_neg, hnp, hnd]; norm_num
    refine ⟨mem_cone_quarter hr _ hvn ?_, mem_cone_quarter hr _ hvn ?_⟩
    · change Plane.det d _ < 0
      rw [Plane.det_smul_right, det_sub_right, det_neg_right, hdp, Plane.det_self]
      nlinarith
    · change 0 < Plane.det (Plane.perp d) _
      rw [Plane.det_smul_right, det_sub_right, det_neg_right, Plane.det_self, hpd]
      norm_num
      positivity
  -- The three pieces are exactly the slit disk.
  have hsplit : ball x r \ segment ℝ x (x + r • d) = (A ∪ E) ∪ (B ∪ E) := by
    ext w
    constructor
    · rintro ⟨hzb, hzs⟩
      have hdist : dist w x < r := mem_ball.1 hzb
      have hz : w ≠ x ∧ Plane.dir (w - x) ≠ d := by
        by_contra hcon
        push Not at hcon
        exact hzs ((mem_radial_iff hd hr).2 ⟨hdist.le,
          by rcases eq_or_ne w x with h | h; exacts [Or.inl h, Or.inr (hcon h)]⟩)
      rcases lt_trichotomy (Plane.det d (w - x)) 0 with hlt | heq | hgt
      · exact Or.inr (Or.inl (Plane.mem_cone_iff.2 ⟨hlt, hdist⟩))
      · -- On the line of `d`: the point must be on the far side, since it is not on the radius.
        obtain ⟨c, hc⟩ := (Plane.det_eq_zero_iff_smul d (w - x) hd0).1 heq
        have hcne : c ≠ 0 := by
          rintro rfl
          refine hz.1 (sub_eq_zero.1 ?_)
          rw [hc]; module
        have hcneg : c < 0 := by
          rcases lt_or_gt_of_ne hcne with h | h
          · exact h
          · exact absurd (by rw [hc, dir_smul_of_isDirection hd h]) hz.2
        refine Or.inl (Or.inr (Plane.mem_cone_iff.2 ⟨?_, hdist⟩))
        change 0 < Plane.det (Plane.perp d) (w - x)
        rw [hc, Plane.det_smul_right, hpd]
        nlinarith
      · exact Or.inl (Or.inl (Plane.mem_cone_iff.2 ⟨hgt, hdist⟩))
    · rintro ((hz | hz) | (hz | hz))
      · exact ⟨Plane.cone_subset_ball hz,
          notMem_radial_of_det_ne_zero hd hr (ne_of_gt (Plane.mem_cone_iff.1 hz).1)⟩
      · exact ⟨Plane.cone_subset_ball hz,
          notMem_radial_of_det_perp_pos hd hr (Plane.mem_cone_iff.1 hz).1⟩
      · exact ⟨Plane.cone_subset_ball hz,
          notMem_radial_of_det_ne_zero hd hr (ne_of_lt (Plane.mem_cone_iff.1 hz).1)⟩
      · exact ⟨Plane.cone_subset_ball hz,
          notMem_radial_of_det_perp_pos hd hr (Plane.mem_cone_iff.1 hz).1⟩
  rw [hsplit]
  have hAc : IsConnected A :=
    isConnected_cone_of_convex (Plane.convex_det_right_pos d) ⟨_, hAne⟩
  have hBc : IsConnected B :=
    isConnected_cone_of_convex (Plane.convex_det_right_neg d) ⟨_, hBne⟩
  have hEc : IsConnected E :=
    isConnected_cone_of_convex (Plane.convex_det_right_pos (Plane.perp d)) ⟨_, hEne⟩
  exact IsConnected.union ⟨_, Or.inr hEne, Or.inr hEne⟩
    (IsConnected.union ⟨_, hAE.1, hAE.2⟩ hAc hEc) (IsConnected.union ⟨_, hBE.1, hBE.2⟩ hBc hEc)

/-- The horizontal unit vector, used only to have *some* direction to slit along. -/
theorem isDirection_mk_one_zero : Plane.IsDirection (Plane.mk 1 0) := by
  rw [Plane.IsDirection, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two]

/-- **The punctured disk is connected.** Two disks slit along opposite radii cover it and
overlap off the line of the slit. This is the "sector" at a point of the skeleton with *no*
local direction — an isolated vertex. -/
theorem isConnected_ball_diff_singleton (hr : 0 < r) : IsConnected (ball x r \ {x}) := by
  set d : Plane := Plane.mk 1 0 with hddef
  have hd : Plane.IsDirection d := isDirection_mk_one_zero
  have hnd : Plane.IsDirection (-d) := by rw [Plane.IsDirection, norm_neg]; exact hd.norm
  have hne : d ≠ -d := by
    intro h
    refine hd.ne_zero ?_
    have h2 : (2 : ℝ) • d = 0 := by
      rw [two_smul]
      nth_rewrite 2 [h]
      module
    rcases smul_eq_zero.1 h2 with h' | h'
    · norm_num at h'
    · exact h'
  have hsplit : ball x r \ {x} =
      (ball x r \ segment ℝ x (x + r • d)) ∪ (ball x r \ segment ℝ x (x + r • (-d))) := by
    ext w
    constructor
    · rintro ⟨hzb, hzx⟩
      by_cases h : w ∈ segment ℝ x (x + r • d)
      · exact Or.inr ⟨hzb, fun h' => hzx (radial_inter_radial hd hnd hne hr ⟨h, h'⟩)⟩
      · exact Or.inl ⟨hzb, h⟩
    · have key : ∀ (e : Plane) (w : Plane), w ∉ segment ℝ x (x + r • e) → w ∉ ({x} : Set Plane) :=
        fun e w h hw => h (by rw [mem_singleton_iff] at hw; rw [hw]; exact left_mem_segment ℝ _ _)
      rintro (⟨hzb, h⟩ | ⟨hzb, h⟩)
      · exact ⟨hzb, key d w h⟩
      · exact ⟨hzb, key (-d) w h⟩
  rw [hsplit]
  refine IsConnected.union ?_ (isConnected_ball_diff_radial hd hr)
    (isConnected_ball_diff_radial hnd hr)
  -- Off the line of the slit the two slit disks agree; `perp d` points there.
  have hnp : ‖Plane.perp d‖ = 1 := by rw [Plane.norm_perp, hd.norm]
  have hdp : Plane.det d (Plane.perp d) = 1 := by rw [Plane.det_perp_self, hd.norm, one_pow]
  have hmem : x + (r / 2) • Plane.perp d ∈ ball x r := by
    rw [mem_ball, dist_eq_norm, show x + (r / 2) • Plane.perp d - x = (r / 2) • Plane.perp d by
      module, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < r / 2), hnp]
    linarith
  have hsub : x + (r / 2) • Plane.perp d - x = (r / 2) • Plane.perp d := by module
  have hdet : Plane.det d (x + (r / 2) • Plane.perp d - x) = r / 2 := by
    rw [hsub, Plane.det_smul_right, hdp, mul_one]
  refine ⟨x + (r / 2) • Plane.perp d, ⟨hmem, ?_⟩, hmem, ?_⟩
  · exact notMem_radial_of_det_ne_zero hd hr (by rw [hdet]; positivity)
  · refine notMem_radial_of_det_ne_zero hnd hr ?_
    rw [show Plane.det (-d) (x + (r / 2) • Plane.perp d - x)
        = -Plane.det d (x + (r / 2) • Plane.perp d - x) by
      rw [show (-d : Plane) = (-1 : ℝ) • d by module, Plane.det_smul_left]; ring, hdet]
    have : (0 : ℝ) < r / 2 := by positivity
    linarith

/-! ### The degenerate local disks

With `Schoenflies.isConnected_ball_diff_radial` and
`Schoenflies.isConnected_ball_diff_singleton` in hand, the two configurations that
`Schoenflies/SkeletonSectors.lean` had to exclude are read off the membership criterion. -/

/-- A local radius is a radius *at a point of the set*: take `z = x` in the criterion. -/
theorem IsLocalRadius.center_mem (h : IsLocalRadius S x r) : x ∈ S :=
  (h.2 x (by rw [dist_self]; exact h.pos.le)).2 (Or.inl rfl)

/-- **No local branch**: inside the disk the set is the single point `x`. -/
theorem IsLocalRadius.ball_diff_eq_punctured (h : IsLocalRadius S x r)
    (hzero : localDirs S x = ∅) : ball x r \ S = ball x r \ {x} := by
  ext z
  simp only [mem_sdiff, mem_ball, mem_singleton_iff]
  refine and_congr_right fun hz => not_congr ?_
  rw [h.2 z hz.le, hzero]
  simp

/-- **One local branch**: inside the disk the set is the single radius in that direction. -/
theorem IsLocalRadius.ball_diff_eq_slit (h : IsLocalRadius S x r)
    (hone : localDirs S x = {d}) : ball x r \ S = ball x r \ segment ℝ x (x + r • d) := by
  have hdmem : d ∈ localDirs S x := by rw [hone]; rfl
  have hd : Plane.IsDirection d := isDirection_of_mem_localDirs hdmem
  ext z
  simp only [mem_sdiff, mem_ball]
  refine and_congr_right fun hz => not_congr ?_
  rw [h.2 z hz.le, hone, mem_radial_iff hd h.pos]
  simp [hz.le]

/-- **The punctured local disk is connected when `x` has fewer than two branches.** This closes
the two configurations `Schoenflies.IsLocalRadius.ball_diff_eq_iUnion_cone` excludes: there is
one sector, and it is the whole punctured disk. -/
theorem IsLocalRadius.isConnected_ball_diff_of_subsingleton (h : IsLocalRadius S x r)
    (hsub : (localDirs S x).Subsingleton) : IsConnected (ball x r \ S) := by
  rcases hsub.eq_empty_or_singleton with hzero | ⟨e, hone⟩
  · rw [h.ball_diff_eq_punctured hzero]
    exact isConnected_ball_diff_singleton h.pos
  · rw [h.ball_diff_eq_slit hone]
    exact isConnected_ball_diff_radial
      (isDirection_of_mem_localDirs (show e ∈ localDirs S x by rw [hone]; rfl)) h.pos

/-- The punctured local disk is open. `IsLocalRadius` does not say that `S` is closed, and does
not have to: inside the disk, `S` is a point together with finitely many closed segments. -/
theorem IsLocalRadius.isOpen_ball_diff (h : IsLocalRadius S x r)
    (hfin : (localDirs S x).Finite) : IsOpen (ball x r \ S) := by
  have hclosed : IsClosed (closedBall x r ∩ S) := by
    rw [h.closedBall_inter h.center_mem, insert_eq]
    exact isClosed_singleton.union
      (hfin.isClosed_biUnion fun e _ => (isCompact_segment _ _).isClosed)
  have heq : ball x r \ S = ball x r ∩ (closedBall x r ∩ S)ᶜ := by
    ext z
    simp only [mem_sdiff, mem_inter_iff, mem_compl_iff, mem_ball, mem_closedBall, not_and]
    exact and_congr_right fun hz => ⟨fun hnS _ => hnS, fun hf hS => hf hz.le hS⟩
  rw [heq]
  exact isOpen_ball.inter hclosed.isOpen_compl

/-! ### Adding a set the disk misses

The blueprint's "shrink the disk at `x` until it also misses the compact set `C`; the disk then
meets the *whole* skeleton in the finitely many radial segments". Once the disk is clear of `C`,
neither the membership criterion nor the set of local directions can tell `S` from `S ∪ C`. -/

/-- A set the closed disk misses contributes no local direction. -/
theorem localDirs_union_of_disjoint {C : Set Plane} (hr : 0 < r)
    (hC : Disjoint (closedBall x r) C) : localDirs (S ∪ C) x = localDirs S x := by
  refine subset_antisymm ?_ (localDirs_mono subset_union_left)
  rintro e ⟨he, t, ht, hsub⟩
  refine ⟨he, min t r, lt_min ht hr, fun w hw => ?_⟩
  -- Shorten the germ to fit inside the disk; there it cannot meet `C`.
  rw [← radial_inter_closedBall he (lt_min ht hr) (min_le_left t r)] at hw
  rcases hsub hw.1 with hwS | hwC
  · exact hwS
  · exact absurd hwC (Set.disjoint_left.1 hC
      (Metric.closedBall_subset_closedBall (min_le_right t r) hw.2))

/-- **A local radius survives adjoining a set the closed disk misses.** This is the step that
turns a local radius for the polygonal part of a skeleton into one for the whole skeleton. -/
theorem IsLocalRadius.union_of_disjoint {C : Set Plane} (h : IsLocalRadius S x r)
    (hC : Disjoint (closedBall x r) C) : IsLocalRadius (S ∪ C) x r := by
  refine ⟨h.pos, fun w hw => ?_⟩
  rw [localDirs_union_of_disjoint h.pos hC]
  refine ⟨?_, fun hcase => Or.inl ((h.2 w hw).2 hcase)⟩
  rintro (hwS | hwC)
  · exact (h.2 w hw).1 hwS
  · exact absurd hwC (Set.disjoint_left.1 hC (mem_closedBall.2 hw))

/-! ### The sectors of a local disk, at every point

The blueprint's "`B(x,r) \ |G|` is a finite union of open circular sectors" is delivered here
without the two-branch hypothesis, by naming the sectors as what they are proved to be in
`Schoenflies.IsLocalRadius.connectedComponentIn_eq_cone`: the connected components of the
punctured disk. With at least two branches each component *is* one of the cones
(`Schoenflies.cone_mem_localSectors`); with fewer there is exactly one component, the whole
punctured disk (`Schoenflies.localSectors_eq_of_subsingleton`). -/

/-- **The sectors of the punctured local disk at `x`**: its connected components.

Defined as a set of sets rather than as an indexed family, because the two degenerate
configurations have no natural index — the index in the generic case is a consecutive pair of
local directions, and there is no such pair when there are fewer than two of them. -/
def localSectors (S : Set Plane) (x : Plane) (r : ℝ) : Set (Set Plane) :=
  (fun z => connectedComponentIn (ball x r \ S) z) '' (ball x r \ S)

theorem mem_localSectors (hz : z ∈ ball x r \ S) :
    connectedComponentIn (ball x r \ S) z ∈ localSectors S x r := ⟨z, hz, rfl⟩

theorem subset_ball_diff_of_mem_localSectors (hN : N ∈ localSectors S x r) :
    N ⊆ ball x r \ S := by
  obtain ⟨z, -, rfl⟩ := hN
  exact connectedComponentIn_subset _ _

/-- Each sector is connected — in particular nonempty. -/
theorem isConnected_of_mem_localSectors (hN : N ∈ localSectors S x r) : IsConnected N := by
  obtain ⟨z, hz, rfl⟩ := hN
  exact ⟨⟨z, mem_connectedComponentIn hz⟩, isPreconnected_connectedComponentIn⟩

/-- Each sector is open. -/
theorem isOpen_of_mem_localSectors (h : IsLocalRadius S x r) (hfin : (localDirs S x).Finite)
    (hN : N ∈ localSectors S x r) : IsOpen N := by
  obtain ⟨z, -, rfl⟩ := hN
  exact Plane.isOpen_connectedComponentIn (h.isOpen_ball_diff hfin)

/-- **The sectors cover the punctured disk.** No hypothesis: this is true of components. -/
theorem sUnion_localSectors : ⋃₀ localSectors S x r = ball x r \ S := by
  refine subset_antisymm ?_ fun w hw => ⟨_, mem_localSectors hw, mem_connectedComponentIn hw⟩
  rintro w ⟨N, hN, hw⟩
  exact subset_ball_diff_of_mem_localSectors hN hw

/-- **The sectors are pairwise disjoint**, so the cover is a partition. -/
theorem localSectors_pairwiseDisjoint : (localSectors S x r).PairwiseDisjoint id := by
  rintro _ ⟨z₁, -, rfl⟩ _ ⟨z₂, -, rfl⟩ hne
  simp only [Function.onFun, id]
  rw [Set.disjoint_left]
  intro w hw₁ hw₂
  exact hne ((connectedComponentIn_eq hw₁).trans (connectedComponentIn_eq hw₂).symm)

/-- **There are finitely many sectors.** With at least two branches each is a cone between a
consecutive pair of local directions, and there are finitely many such pairs; with fewer there
is exactly one sector. -/
theorem localSectors_finite (h : IsLocalRadius S x r) (hfin : (localDirs S x).Finite) :
    (localSectors S x r).Finite := by
  by_cases hsub : (localDirs S x).Subsingleton
  · refine Set.Finite.subset (Set.finite_singleton (ball x r \ S)) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact mem_singleton_iff.2 (subset_antisymm (connectedComponentIn_subset _ _)
      ((h.isConnected_ball_diff_of_subsingleton hsub).isPreconnected.subset_connectedComponentIn
        hz (subset_refl _)))
  · obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.1 hsub
    have h2 : ∃ a ∈ localDirs S x, ∃ b ∈ localDirs S x, a ≠ b := ⟨a, ha, b, hb, hab⟩
    refine Set.Finite.subset (Set.Finite.image
      (fun p : Plane × Plane => Plane.cone x (Plane.arcCCW p.1 p.2) r)
      (Plane.sectorPairs_finite hfin)) ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨p, hp, hzp⟩ := Set.mem_iUnion₂.1 ((h.ball_diff_eq_iUnion_cone hfin h2) ▸ hz)
    exact ⟨p, hp, (h.connectedComponentIn_eq_cone hfin h2 (Plane.mem_sectorPairs_iff.1 hp)
      hzp).symm⟩

/-- With at least two branches, every cone between consecutive local directions is a sector. -/
theorem cone_mem_localSectors (h : IsLocalRadius S x r) (hfin : (localDirs S x).Finite)
    (h2 : ∃ a ∈ localDirs S x, ∃ b ∈ localDirs S x, a ≠ b) {e w : Plane}
    (hp : Plane.IsSectorPair (localDirs S x) e w) :
    Plane.cone x (Plane.arcCCW e w) r ∈ localSectors S x r := by
  obtain ⟨z, hz⟩ := (h.isConnected_cone hp).nonempty
  exact ⟨z, h.cone_subset_ball_diff hp hz, h.connectedComponentIn_eq_cone hfin h2 hp hz⟩

/-- With fewer than two branches there is exactly one sector: the whole punctured disk. -/
theorem localSectors_eq_of_subsingleton (h : IsLocalRadius S x r)
    (hfin : (localDirs S x).Finite) (hsub : (localDirs S x).Subsingleton) :
    localSectors S x r = {ball x r \ S} := by
  obtain ⟨w, hwb, hwS⟩ := h.exists_mem_ball_diff hfin
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact mem_singleton_iff.2 (subset_antisymm (connectedComponentIn_subset _ _)
      ((h.isConnected_ball_diff_of_subsingleton hsub).isPreconnected.subset_connectedComponentIn
        hz (subset_refl _)))
  · rintro _ rfl
    refine ⟨w, ⟨hwb, hwS⟩, subset_antisymm (connectedComponentIn_subset _ _) ?_⟩
    exact (h.isConnected_ball_diff_of_subsingleton hsub).isPreconnected.subset_connectedComponentIn
      ⟨hwb, hwS⟩ (subset_refl _)

/-- **The access sector, with no hypothesis on the number of branches.** The straight segment
from `x` to a point `y` of the punctured disk lies in `y`'s own sector, so the sector is reached
from `x` without leaving it.

The sector is named — it is `connectedComponentIn (ball x r \ S) y`, a member of
`Schoenflies.localSectors` by `Schoenflies.mem_localSectors` — rather than packaged in an `∃`,
so a consumer can speak about it before producing it. -/
theorem IsLocalRadius.openSegment_subset_connectedComponentIn (h : IsLocalRadius S x r)
    (hy : y ∈ ball x r) (hyS : y ∉ S) :
    openSegment ℝ x y ⊆ connectedComponentIn (ball x r \ S) y := by
  -- The half-open segment `(x, y]` is connected, contains `y`, and misses `S`.
  have hTsub : AffineMap.lineMap x y '' Ioc (0 : ℝ) 1 ⊆ ball x r \ S := by
    rintro w ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    rcases eq_or_lt_of_le hθ1 with rfl | hlt
    · rw [AffineMap.lineMap_apply_one]; exact ⟨hy, hyS⟩
    · exact h.openSegment_subset_ball_diff hy hyS
        (by rw [openSegment_eq_image_lineMap]; exact ⟨θ, ⟨hθ0, hlt⟩, rfl⟩)
  have hconn : IsPreconnected (AffineMap.lineMap x y '' Ioc (0 : ℝ) 1) :=
    ((convex_Ioc (0 : ℝ) 1).affine_image (AffineMap.lineMap x y)).isPreconnected
  have hyT : y ∈ AffineMap.lineMap x y '' Ioc (0 : ℝ) 1 :=
    ⟨1, ⟨zero_lt_one, le_refl 1⟩, AffineMap.lineMap_apply_one x y⟩
  refine subset_trans ?_ (hconn.subset_connectedComponentIn hyT hTsub)
  rw [openSegment_eq_image_lineMap]
  exact Set.image_mono Ioo_subset_Ioc_self

/-! ### `lem:cellulation-invariants`(i), as a hypothesis

The only thing assumed in this module. It is *not* a restatement of the goal: it speaks about
the cells of a cellulation, an object that has no Lean definition yet, and it is exactly the
invariant that another module is proving by induction over the two elementary operations. -/

/-- **`lem:cellulation-invariants`(i)** for a family `cells` of open 2-cells whose skeleton is
`K`: *a connected set disjoint from the skeleton lies in a single open 2-cell.*

Stated in the "meets, hence contained" reading, which is the form the proof of
`lem:polygonal-side-accessibility` uses and which packages the word *single* — with the usual
`∃`-reading one still has to know that distinct 2-cells are disjoint before concluding that the
cell found is the prescribed one. It is discharged by
`Schoenflies.cellsAbsorb_of_isComponent` (each 2-cell is a connected component of the
complement of the skeleton, which is what invariant (i) asserts) or, when the cells live inside
an ambient region whose frontier belongs to the skeleton, by
`Schoenflies.cellsAbsorb_of_isComponent_in`. -/
def CellsAbsorb (K : Set Plane) (cells : Set (Set Plane)) : Prop :=
  ∀ N : Set Plane, IsPreconnected N → Disjoint N K → ∀ R ∈ cells, (N ∩ R).Nonempty → N ⊆ R

/-- A connected set that misses the frontier of an open set and meets it lies inside it. -/
theorem subset_of_isPreconnected_of_frontier_disjoint (hQ : IsOpen Q) (hN : IsPreconnected N)
    (hfr : Disjoint N (frontier Q)) (hmeet : (N ∩ Q).Nonempty) : N ⊆ Q := by
  have hcover : N ⊆ Q ∪ (closure Q)ᶜ := by
    intro w hw
    by_cases hwQ : w ∈ Q
    · exact Or.inl hwQ
    · refine Or.inr fun hcl => Set.disjoint_left.1 hfr hw ?_
      rw [hQ.frontier_eq]
      exact ⟨hcl, hwQ⟩
  have hempty : ¬ (N ∩ (closure Q)ᶜ).Nonempty := by
    intro hne
    obtain ⟨w, -, hwQ, hwc⟩ :=
      hN Q (closure Q)ᶜ hQ isClosed_closure.isOpen_compl hcover hmeet hne
    exact hwc (subset_closure hwQ)
  intro w hw
  rcases hcover hw with hq | hc
  · exact hq
  · exact absurd ⟨w, hw, hc⟩ hempty

/-- **The discharger for `Schoenflies.CellsAbsorb`**: the 2-cells are the connected components
of the complement of the skeleton. That is the content of `lem:cellulation-invariants`(i). -/
theorem cellsAbsorb_of_isComponent {cells : Set (Set Plane)}
    (h : ∀ R ∈ cells, ∃ z, R = connectedComponentIn Kᶜ z) : CellsAbsorb K cells := by
  rintro N hN hdisj R hR ⟨w, hwN, hwR⟩
  obtain ⟨z, rfl⟩ := h R hR
  have hNK : N ⊆ Kᶜ := fun v hv => Set.disjoint_left.1 hdisj hv
  rw [connectedComponentIn_eq hwR]
  exact hN.subset_connectedComponentIn hwN hNK

/-- **The discharger on the target side**: the 2-cells are the connected components of what is
left of an ambient open region `Q` after the skeleton is removed, and the frontier of `Q`
belongs to the skeleton. The second clause is what stops a sector from leaking out of `Q`; in
the blueprint it is `thm:polygonal-jordan` applied to the square boundary, and here it is
`Schoenflies.subset_of_isPreconnected_of_frontier_disjoint`. -/
theorem cellsAbsorb_of_isComponent_in (hQ : IsOpen Q) (hQK : frontier Q ⊆ K)
    {cells : Set (Set Plane)}
    (h : ∀ R ∈ cells, R ⊆ Q ∧ ∃ z, R = connectedComponentIn (Q \ K) z) : CellsAbsorb K cells := by
  rintro N hN hdisj R hR ⟨w, hwN, hwR⟩
  obtain ⟨hRQ, z, rfl⟩ := h R hR
  have hNQ : N ⊆ Q := subset_of_isPreconnected_of_frontier_disjoint hQ hN
    (hdisj.mono_right hQK) ⟨w, hwN, hRQ hwR⟩
  rw [connectedComponentIn_eq hwR]
  exact hN.subset_connectedComponentIn hwN
    fun v hv => ⟨hNQ hv, Set.disjoint_left.1 hdisj hv⟩

/-- The frontier of an open axis-parallel square lies in the square's boundary. This is how the
hypothesis "the boundary of `Q` is part of the skeleton" is checked on the target side. -/
theorem frontier_openSquare_subset (c : Plane) (s : ℝ) :
    frontier (Plane.openSquare c s) ⊆ Plane.closedSquare c s \ Plane.openSquare c s := by
  have hsub : Plane.openSquare c s ⊆ Plane.closedSquare c s := by
    intro w hw
    simp only [Plane.openSquare, mem_setOf_eq] at hw
    simp only [Plane.closedSquare, mem_setOf_eq]
    exact hw.le
  rw [(Plane.isOpen_openSquare c s).frontier_eq]
  exact Set.sdiff_subset_sdiff_left
    ((Plane.isClosed_closedSquare c s).closure_subset_iff.2 hsub)

end Schoenflies

/-! ## `lem:polygonal-side-accessibility` -/

namespace Graph

open Schoenflies

variable {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane}
variable {C F K Q : Set Plane} {cells : Set (Set Plane)} {x y : Plane} {r ε : ℝ}

/-! ### The sector decomposition for a finite polygonal plane graph

`lem:local-skeleton-structure`'s last clause, "consequently `B(x,r) \ |G|` is a finite union of
open circular sectors", now holds at *every* point of `|G|`: at a point with at least two local
branches the sectors are the cones of `Schoenflies.IsLocalRadius.ball_diff_eq_iUnion_cone`, and
at the two degenerate points there is a single one. -/

/-- **The disk meets the whole skeleton in the finitely many radial segments.** The blueprint's
first step in `lem:polygonal-side-accessibility`: at a point of the polygonal graph off the
compact wild set `C`, a small enough disk is a local disk for `|G| ∪ C`, not merely for `|G|`.

Not used below — the accessibility proof works with `|G|` inside the disk and disposes of `C`
by disjointness — but it is the blueprint sentence, and a consumer wanting the sectors of the
*whole* skeleton wants this. -/
theorem IsDrawing.exists_isLocalRadius_union [G.Finite] (h : IsDrawing G drawing)
    (hpoly : ∀ e ∈ E(G), IsPolygonal (edgeArc drawing e)) (hC : IsCompact C)
    (hx : x ∈ pointSet G drawing) (hxC : x ∉ C) :
    ∃ r, IsLocalRadius (pointSet G drawing ∪ C) x r := by
  obtain ⟨r₀, hr₀⟩ := h.exists_isLocalRadius hpoly hx
  obtain ⟨ρ, hρ, hballC⟩ :=
    Schoenflies.Plane.exists_ball_subset_diff isOpen_univ hC ⟨mem_univ x, hxC⟩
  refine ⟨min r₀ (ρ / 2),
    (hr₀.mono (lt_min hr₀.pos (by linarith)) (min_le_left _ _)).union_of_disjoint ?_⟩
  refine Set.disjoint_left.2 fun w hw => ?_
  refine (hballC (mem_ball.2 ?_)).2
  have h1 := mem_closedBall.1 hw
  have h2 : min r₀ (ρ / 2) ≤ ρ / 2 := min_le_right _ _
  linarith

/-- **There are finitely many sectors at every point of `|G|`.** -/
theorem IsDrawing.localSectors_finite [G.Finite] (h : IsDrawing G drawing)
    (hpoly : ∀ e ∈ E(G), IsPolygonal (edgeArc drawing e))
    (hr : IsLocalRadius (pointSet G drawing) x r) :
    (localSectors (pointSet G drawing) x r).Finite :=
  Schoenflies.localSectors_finite hr (h.finite_localDirs hpoly x)

/-- **Every sector at a point of `|G|` is open.** -/
theorem IsDrawing.isOpen_of_mem_localSectors [G.Finite] (h : IsDrawing G drawing)
    (hpoly : ∀ e ∈ E(G), IsPolygonal (edgeArc drawing e))
    (hr : IsLocalRadius (pointSet G drawing) x r) {N : Set Plane}
    (hN : N ∈ localSectors (pointSet G drawing) x r) : IsOpen N :=
  Schoenflies.isOpen_of_mem_localSectors hr (h.finite_localDirs hpoly x) hN

/-- **Each sector lies in a single face**, namely the face of any of its points. This is the
clause `Graph.exists_access_sector` proves under the two-branch hypothesis, here with none — and
in fact with no hypothesis on the radius either, since a component of the punctured disk is a
connected subset of the exterior whatever the radius. -/
theorem localSector_subset_face (hy : y ∈ ball x r) (hyE : y ∈ exterior G drawing) :
    connectedComponentIn (ball x r \ pointSet G drawing) y ⊆ face G drawing y :=
  isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn ⟨hy, hyE⟩)
    fun _ hw => (connectedComponentIn_subset _ _ hw).2

/-- **At least one sector lies in `F`.** The clause of `lem:polygonal-side-accessibility` that
`Graph.exists_access_sector` was credited with and does not prove: the sector containing a point
`y` of the 2-cell `F` lies wholly inside `F`.

The reasoning is the blueprint's, once the disk has been shrunk below the distance to the wild
set `C`: the sector is connected and misses the whole skeleton `K = |G| ∪ C`, so by
`lem:cellulation-invariants`(i) it lies in a single 2-cell, and that cell is `F` because the
sector meets `F` at `y`. -/
theorem localSector_subset_cell (hK : K = pointSet G drawing ∪ C)
    (hcells : CellsAbsorb K cells) (hF : F ∈ cells)
    (hballC : Disjoint (ball x r) C) (hy : y ∈ ball x r) (hyF : y ∈ F)
    (hyS : y ∉ pointSet G drawing) :
    connectedComponentIn (ball x r \ pointSet G drawing) y ⊆ F := by
  refine hcells _ isPreconnected_connectedComponentIn ?_ F hF
    ⟨y, mem_connectedComponentIn ⟨hy, hyS⟩, hyF⟩
  rw [Set.disjoint_left]
  intro w hw hwK
  have hwd := connectedComponentIn_subset _ _ hw
  rcases hK ▸ hwK with hwP | hwC
  · exact hwd.2 hwP
  · exact Set.disjoint_left.1 hballC hwd.1 hwC

/-- **The access segment of `lem:polygonal-side-accessibility`, with a prescribed length
bound.** Let `G` be a finite plane graph with polygonal edges, `C` a compact set — the wild
outer curve — and `K = |G| ∪ C` the whole skeleton. Let `F` be an open 2-cell, and `x` a point
at which `F` accumulates, lying off `C`. Then arbitrarily near `x` there is a point `y` of `F`
whose straight segment from `x` lies, apart from `x` itself, inside `F`.

The straight segment is exported rather than the accessibility predicate, because the later
shrinking-star arguments need the access arc to be short; `PolyAccessible` follows in
`Graph.polygonal_side_accessibility`.

The proof is the blueprint's. Shrink the disk at `x` below the distance to `C`, so that inside
it the whole skeleton is `|G|`; then the punctured disk is the union of the sectors of
`Schoenflies.localSectors`, each of them connected and disjoint from the skeleton, and the one
containing `y` lies in a single 2-cell by the assumed `lem:cellulation-invariants`(i). That cell
is `F`, because the sector meets `F` at `y`. When `x` is not on `|G|` at all — which the
statement does not exclude, since `x` need only be a limit of points of `F` — the disk misses
the skeleton entirely and is itself the access region.

The sector is named as the connected component of `y` in the punctured disk, so no hypothesis
on the number of local branches at `x` is needed anywhere. -/
theorem exists_access_segment [G.Finite] (h : IsDrawing G drawing)
    (hpoly : ∀ e ∈ E(G), IsPolygonal (edgeArc drawing e))
    (hC : IsCompact C) (hK : K = pointSet G drawing ∪ C)
    (hcells : CellsAbsorb K cells) (hF : F ∈ cells) (hFK : Disjoint F K)
    (hx : x ∈ closure F) (hxC : x ∉ C) (hε : 0 < ε) :
    ∃ y, y ∈ F ∧ y ≠ x ∧ dist y x < ε ∧ openSegment ℝ x y ⊆ F := by
  -- A disk about `x` missing the wild curve (`lem:compact-separation`(c)).
  obtain ⟨ρ, hρ, hballC⟩ :=
    Schoenflies.Plane.exists_ball_subset_diff isOpen_univ hC ⟨mem_univ x, hxC⟩
  by_cases hxP : x ∈ pointSet G drawing
  · -- `x` is on the polygonal skeleton: shrink to a local radius as well.
    obtain ⟨r₀, hr₀⟩ := h.exists_isLocalRadius hpoly hxP
    have hrpos : 0 < min (min r₀ ρ) ε := lt_min (lt_min hr₀.pos hρ) hε
    have hr : IsLocalRadius (pointSet G drawing) x (min (min r₀ ρ) ε) :=
      hr₀.mono hrpos ((min_le_left _ _).trans (min_le_left _ _))
    -- `x` lies on the skeleton, so it is not in the 2-cell.
    have hxF : x ∉ F := fun hmem =>
      Set.disjoint_left.1 hFK hmem (by rw [hK]; exact Or.inl hxP)
    obtain ⟨y, hyF, hdist⟩ := Metric.mem_closure_iff.1 hx _ hrpos
    have hyx : y ≠ x := fun hh => hxF (hh ▸ hyF)
    have hyball : y ∈ ball x (min (min r₀ ρ) ε) := by rw [mem_ball, dist_comm]; exact hdist
    have hyS : y ∉ pointSet G drawing := fun hmem =>
      Set.disjoint_left.1 hFK hyF (by rw [hK]; exact Or.inl hmem)
    -- The sector of `y`: its component in the punctured disk.
    have hdisjC : Disjoint (ball x (min (min r₀ ρ) ε)) C :=
      Set.disjoint_left.2 fun w hw =>
        (hballC (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hw)).2
    have hNF : connectedComponentIn (ball x (min (min r₀ ρ) ε) \ pointSet G drawing) y ⊆ F :=
      localSector_subset_cell hK hcells hF hdisjC hyball hyF hyS
    exact ⟨y, hyF, hyx,
      lt_of_lt_of_le (by rw [dist_comm]; exact hdist) (min_le_right _ _),
      (hr.openSegment_subset_connectedComponentIn hyball hyS).trans hNF⟩
  · -- `x` is off the polygonal skeleton: a whole disk about it misses the skeleton.
    obtain ⟨ρ', hρ', hballP⟩ := Schoenflies.Plane.exists_ball_subset_diff isOpen_univ
      h.isCompact_pointSet ⟨mem_univ x, hxP⟩
    have hrpos : 0 < min (min ρ ρ') ε := lt_min (lt_min hρ hρ') hε
    have hbK : Disjoint (ball x (min (min ρ ρ') ε)) K := by
      rw [Set.disjoint_left]
      intro w hw hwK
      rcases hK ▸ hwK with hwP | hwC
      · exact (hballP (Metric.ball_subset_ball
          ((min_le_left _ _).trans (min_le_right _ _)) hw)).2 hwP
      · exact (hballC (Metric.ball_subset_ball
          ((min_le_left _ _).trans (min_le_left _ _)) hw)).2 hwC
    obtain ⟨w, hwF, hwdist⟩ := Metric.mem_closure_iff.1 hx _ hrpos
    have hsub : ball x (min (min ρ ρ') ε) ⊆ F :=
      hcells _ (convex_ball x _).isPreconnected hbK F hF
        ⟨w, by rw [mem_ball, dist_comm]; exact hwdist, hwF⟩
    -- Any short segment out of `x` will do.
    set d : Plane := Plane.mk 1 0 with hddef
    have hd : Plane.IsDirection d := isDirection_mk_one_zero
    have hsm : x + (min (min ρ ρ') ε / 2) • d - x = (min (min ρ ρ') ε / 2) • d := by module
    have hdd : dist (x + (min (min ρ ρ') ε / 2) • d) x = min (min ρ ρ') ε / 2 := by
      rw [dist_eq_norm, hsm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < min (min ρ ρ') ε / 2), hd.norm, mul_one]
    have hyball : x + (min (min ρ ρ') ε / 2) • d ∈ ball x (min (min ρ ρ') ε) := by
      rw [mem_ball, hdd]; linarith
    have hshort : dist (x + (min (min ρ ρ') ε / 2) • d) x < ε := by
      have h1 : min (min ρ ρ') ε ≤ ε := min_le_right _ _
      rw [hdd]; linarith
    refine ⟨x + (min (min ρ ρ') ε / 2) • d, hsub hyball, ?_, hshort, ?_⟩
    · intro hh
      have h0 : (min (min ρ ρ') ε / 2) • d = 0 := by rw [← hsm, hh, sub_self]
      rcases smul_eq_zero.1 h0 with h' | h'
      · exact absurd h' (by positivity)
      · exact hd.ne_zero h'
    · exact ((openSegment_subset_segment ℝ _ _).trans
        ((convex_ball x _).segment_subset (mem_ball_self hrpos) hyball)).trans hsub

/-- **`lem:polygonal-side-accessibility`, source side.** A boundary point of a 2-cell `F` of a
finite cellulation, lying off the wild outer curve `C`, is polygonally accessible from `F`.

`x ∈ closure F` is assumed rather than `x ∈ frontier F`: the proof never uses `x ∉ F`, and the
weaker hypothesis is what a consumer holding a limit of points of `F` actually has. -/
theorem polygonal_side_accessibility [G.Finite] (h : IsDrawing G drawing)
    (hpoly : ∀ e ∈ E(G), IsPolygonal (edgeArc drawing e))
    (hC : IsCompact C) (hK : K = pointSet G drawing ∪ C)
    (hcells : CellsAbsorb K cells) (hF : F ∈ cells) (hFK : Disjoint F K)
    (hx : x ∈ closure F) (hxC : x ∉ C) :
    PolyAccessible F x := by
  obtain ⟨y, hyF, -, -, hseg⟩ :=
    exists_access_segment h hpoly hC hK hcells hF hFK hx hxC one_pos
  exact PolyAccessible.of_openSegment hyF hseg

/-- **`lem:polygonal-side-accessibility`, target side.** On the target every edge is polygonal,
including every outer edge, so there is no wild set to avoid; but the 2-cells only fill an
ambient region `Q` whose frontier belongs to the skeleton, and a sector at a boundary point of
`Q` may lie outside `Q` and belong to no cell. That is exactly what
`Schoenflies.cellsAbsorb_of_isComponent_in` handles. -/
theorem polygonal_side_accessibility_target [G.Finite] (h : IsDrawing G drawing)
    (hpoly : ∀ e ∈ E(G), IsPolygonal (edgeArc drawing e))
    (hQ : IsOpen Q) (hQK : frontier Q ⊆ pointSet G drawing)
    (hcell : ∀ R ∈ cells, R ⊆ Q ∧
      ∃ z, R = connectedComponentIn (Q \ pointSet G drawing) z)
    (hF : F ∈ cells) (hx : x ∈ closure F) :
    PolyAccessible F x := by
  have hFK : Disjoint F (pointSet G drawing) := by
    obtain ⟨-, z, hz⟩ := hcell F hF
    exact Set.disjoint_left.2 fun w hw => (connectedComponentIn_subset _ _ (hz ▸ hw)).2
  exact polygonal_side_accessibility h hpoly isCompact_empty (union_empty _).symm
    (cellsAbsorb_of_isComponent_in hQ hQK hcell) hF hFK hx (notMem_empty x)

/-- `Graph.polygonal_side_accessibility_target` with the ambient region the open square. The
blueprint gets "a sector meeting `F` lies in `Q°`" from `thm:polygonal-jordan` applied to the
square boundary; here it comes from `Schoenflies.frontier_openSquare_subset` and the clopen
argument in `Schoenflies.subset_of_isPreconnected_of_frontier_disjoint`, so the polygonal Jordan
theorem is not needed. -/
theorem polygonal_side_accessibility_square [G.Finite] (h : IsDrawing G drawing)
    (hpoly : ∀ e ∈ E(G), IsPolygonal (edgeArc drawing e)) (c : Plane) (s : ℝ)
    (hS : Plane.closedSquare c s \ Plane.openSquare c s ⊆ pointSet G drawing)
    (hcell : ∀ R ∈ cells, R ⊆ Plane.openSquare c s ∧
      ∃ z, R = connectedComponentIn (Plane.openSquare c s \ pointSet G drawing) z)
    (hF : F ∈ cells) (hx : x ∈ closure F) :
    PolyAccessible F x :=
  polygonal_side_accessibility_target h hpoly (Plane.isOpen_openSquare c s)
    ((frontier_openSquare_subset c s).trans hS) hcell hF hx

end Graph

end

-- Schoenflies.LocalGrid
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/



/-!
# The local source grid, and the missing hypothesis of the anchored square mesh

Two things, and the second is the more important.

## 1. `prop:anchored-square-mesh` clause 5 — which hypothesis repairs it

`docs/ROADMAP.md` records clause 5, *the skeleton of `T` is 2-connected*, as **false** for
`Schoenflies.squareMesh` when the fresh-point set is too small, and names
`Schoenflies.FreshDense` as "the shape the missing hypothesis should take". The first section
of this module checks that, and the answer is **no: `FreshDense` alone does not repair
clause 5.**

* `Schoenflies.freshDense_of_four_sqrt_two_le` — for `4√2 ≤ δ`, `FreshDense fresh δ` holds for
  **every** list `fresh`, the empty one included, because `S` itself has diameter `2√2`. So
  `FreshDense fresh δ` is vacuous at large `δ` and excludes nothing.
* `Schoenflies.freshDense_not_isTwoConnected` — the counterexample made formal: at
  `δ = 4√2` the hypotheses `0 < δ` and `FreshDense [] δ` both hold and
  `squareMesh δ [] anchors` is still not 2-connected.

What does repair it is `FreshDense` **together with a bound on `δ`**:

* `Schoenflies.exists_two_distinct_fresh_of_freshDense` — `FreshDense fresh δ` and `δ < 4`
  force two distinct fresh points. (`4` is not the sharp constant — `4√2` is — but it is the
  one a side of `S`, whose two ends are `2` apart, gives with no work. The blueprint's own
  `δ = ε_n = 2^{-n}` is far below either.)

and two distinct fresh points is exactly the right amount, because *fewer* is always fatal:

* `Schoenflies.not_isTwoConnected_meshGraph_of_fresh_subsingleton` — a mesh whose fresh points
  are not two distinct points is **never** 2-connected. This closes the case
  `SquareMeshFixed.lean` left open in prose: with exactly one fresh point `z` the mesh is
  connected, but `z` is a cut vertex, because the spoke at `z` is the only edge of the mesh
  that changes the sup norm and every other edge preserves it.

So the correct statement of clause 5 carries the hypothesis `∃ z ∈ fresh, ∃ w ∈ fresh, z ≠ w`,
which `FreshDense fresh δ ∧ δ < 4` supplies, and which is necessary as well as sufficient in
the degenerate range.

## 2. `prop:local-grid-attachment` — the grid

The blueprint's proof begins: *"Choose sufficiently fine finite horizontal and vertical
coordinate sets in `W`, with at least two intervals in each direction. Begin with the outer
rectangle of the resulting grid `K` … By `lem:subdivision-ear-preserve`, `K` is 2-connected."*

`Schoenflies.localGrid` is that `K`, as a `def`: the uniform `k × k` grid on the closed square
`W` of centre `p` and radius `s`. `Schoenflies/SquareMeshConnected.lean` and
`Schoenflies/SquareMeshFixed.lean` supply everything combinatorial about a grid, so what is
added here is the *quantitative* clause the proposition needs — every closed grid rectangle has
diameter `< ε` — together with the instantiation of the general grid lemmas at these
coordinates.

The rest of `prop:local-grid-attachment` — the overlay of `K` with the polygonal nonboundary
skeleton of `Γ`, the three cases, and the component-joining loop — is **not** here; see the
report.

## Blueprint

* `prop:anchored-square-mesh`, clause 5 — `freshDense_of_four_sqrt_two_le`,
  `freshDense_not_isTwoConnected`, `exists_two_distinct_fresh_of_freshDense`,
  `not_isTwoConnected_meshGraph_of_fresh_subsingleton`,
  `not_isTwoConnected_squareMesh_of_fresh_subsingleton`.
* `prop:local-grid-attachment`, the grid `K` — `localGrid`, `localGrid_isTwoConnected`,
  `localGrid_subdivide_isTwoConnected`, `localGrid_isDrawing`, `localGrid_outer_cycle`.
* `prop:local-grid-attachment`, clause 3 — `dist_le_of_mem_localGridCell` (the closed grid
  rectangle), `dist_lt_of_avoiding_localGrid` (a connected subset of `W` missing the grid),
  `localGridCount`, `localGridCount_spec`, `localGrid_fine`.
* `lem:union-two-connected` — used through `Graph.IsTwoConnected.union` and
  `Graph.IsTwoConnected.ear`; `Graph.IsTwoConnected.of_le_of_vertexSet_subset` is the
  "spanning 2-connected subgraph" form the assembly needs.
-/

open Metric Set
open scoped Graph

namespace Schoenflies

/-! ### The diameter of `S`

`S = modelCurve` is the frame of `[-1,1]²`, so any two of its points are at sup distance at
most `2` and hence at Euclidean distance at most `2√2`. That single bound is what makes
`FreshDense fresh δ` vacuous once `δ ≥ 4√2`. -/

/-- The sup distance is at most the Euclidean distance. -/
theorem supDist_le_dist (x y : Plane) : Plane.supDist x y ≤ dist x y := by
  rw [dist_eq_norm]
  exact Plane.supNorm_le_norm _

/-- **Any two points of `S` are within `2√2`.** -/
theorem dist_le_of_mem_modelCurve {x y : Plane} (hx : x ∈ modelCurve) (hy : y ∈ modelCurve) :
    dist x y ≤ 2 * Real.sqrt 2 := by
  have hsq : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  calc dist x y ≤ Real.sqrt 2 * Plane.supNorm (x - y) := dist_le_sqrt_two_mul_supNorm x y
    _ ≤ Real.sqrt 2 * (Plane.supNorm x + Plane.supNorm y) :=
        mul_le_mul_of_nonneg_left (supNorm_sub_le x y) hsq.le
    _ = 2 * Real.sqrt 2 := by
        rw [show Plane.supNorm x = 1 from hx, show Plane.supNorm y = 1 from hy]; ring

/-- **`FreshDense` is vacuous at large `δ`.** For `δ ≥ 4√2` *every* list of fresh points is
`δ`-dense, the empty one included: the whole of `S` has diameter `2√2 ≤ δ/2`.

This is the first half of the finding: `FreshDense` alone cannot be the missing hypothesis of
`prop:anchored-square-mesh` clause 5, because it does not exclude `fresh = []`. -/
theorem freshDense_of_four_sqrt_two_le {fresh : List Plane} {δ : ℝ}
    (hδ : 4 * Real.sqrt 2 ≤ δ) : FreshDense fresh δ := by
  intro A hA _ x hx y hy
  have := dist_le_of_mem_modelCurve (hA hx).1 (hA hy).1
  linarith

/-- **The counterexample, formally.** There is a positive `δ` for which `FreshDense [] δ`
holds and the mesh is still not 2-connected. So clause 5 is not repaired by adding
`FreshDense` alone. -/
theorem freshDense_not_isTwoConnected (anchors : List Plane) :
    ∃ δ : ℝ, 0 < δ ∧ FreshDense [] δ ∧ ¬ (squareMesh δ [] anchors).IsTwoConnected := by
  have hsq : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  exact ⟨4 * Real.sqrt 2, by linarith, freshDense_of_four_sqrt_two_le le_rfl,
    not_isTwoConnected_squareMesh_of_fresh_nil _ _⟩

/-! ### What does repair clause 5

A side of `S` is a connected subset of `S` whose two ends are `2` apart. If no two fresh points
are distinct then some side avoids all of them — a single point cannot lie on both the top and
the bottom side — and `FreshDense fresh δ` applied to that side forces `4 ≤ δ`. -/

/-- The two ends of the top or the bottom side of `S` are at distance at least `2`. -/
theorem two_le_dist_side {P : Piece} (h : P = sideT ∨ P = sideB) : (2 : ℝ) ≤ dist P.1 P.2 := by
  refine le_trans (le_of_eq ?_) (supDist_le_dist P.1 P.2)
  rcases h with rfl | rfl <;>
    · simp only [sideT, sideB, Plane.supDist, Plane.supNorm, Plane.sub_apply]
      norm_num

/-- A single point cannot lie on both horizontal sides of `S`, so one of them avoids a
one-point set. -/
theorem exists_side_avoiding (fresh : List Plane) (hsub : ∀ z ∈ fresh, ∀ w ∈ fresh, z = w) :
    ∃ P : Piece, (P = sideT ∨ P = sideB) ∧ ∀ z ∈ fresh, z ∉ P.seg := by
  by_cases hex : ∃ z, z ∈ fresh
  · obtain ⟨z, hz⟩ := hex
    by_cases hzT : z ∈ sideT.seg
    · refine ⟨sideB, Or.inr rfl, fun w hw hwB => ?_⟩
      have : w = z := hsub w hw z hz
      subst this
      exact sideT_disjoint_sideB hzT hwB
    · exact ⟨sideT, Or.inl rfl, fun w hw hwT => hzT (by rwa [← hsub w hw z hz])⟩
  · push Not at hex
    exact ⟨sideT, Or.inl rfl, fun z hz _ => absurd hz (hex z)⟩

/-- **`FreshDense` with a small `δ` gives two distinct fresh points.** This is the hypothesis
`prop:anchored-square-mesh` clause 5 actually needs, and the blueprint supplies it: its
`δ = ε_n = 2^{-n}` is well below `4`. -/
theorem exists_two_distinct_fresh_of_freshDense {fresh : List Plane} {δ : ℝ}
    (hdense : FreshDense fresh δ) (hδ : δ < 4) : ∃ z ∈ fresh, ∃ w ∈ fresh, z ≠ w := by
  by_contra hcon
  push Not at hcon
  obtain ⟨P, hP, havoid⟩ := exists_side_avoiding fresh hcon
  have hseg : P.seg ⊆ modelCurve \ {x | x ∈ fresh} := by
    intro x hx
    refine ⟨side_seg_subset_modelCurve ?_ hx, fun hmem => havoid x hmem hx⟩
    rcases hP with rfl | rfl
    exacts [Or.inl rfl, Or.inr (Or.inr (Or.inl rfl))]
  have := hdense P.seg hseg (convex_segment P.1 P.2).isPreconnected
    P.1 (left_mem_segment ℝ _ _) P.2 (right_mem_segment ℝ _ _)
  have := two_le_dist_side hP
  linarith

/-! ### Fewer than two distinct fresh points is always fatal

`SquareMeshFixed.not_isTwoConnected_squareMesh_of_fresh_nil` settles `fresh = []` by showing
the mesh disconnected. The remaining degenerate case — exactly one fresh point — is settled
here, and by the same invariant.

Every edge of the mesh is a subsegment of a source segment, and a source segment is either a
side of a ring, on which the sup norm is constant, or the spoke at a fresh point `z`, along
which the only point of sup norm `1` is `z` itself. So once `z` is deleted, **no** edge of the
mesh joins a vertex of sup norm `1` to a vertex of smaller sup norm: `z` is a cut vertex. -/

/-- Along an edge of the mesh whose ends are both different from the one fresh point `z`, the
predicate "sup norm is `1`" is constant. -/
theorem supNorm_eq_one_iff_of_isLink {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ u ∈ fresh, u ∈ modelCurve) (hsub : ∀ u ∈ fresh, ∀ w ∈ fresh, u = w)
    {anchors : List Plane} {z : Plane} (hz : z ∈ fresh) {P : Piece} {x y : Plane}
    (h : (meshGraph N fresh anchors).IsLink P x y) (hx : x ≠ z) (hy : y ≠ z) :
    (Plane.supNorm x = 1 ↔ Plane.supNorm y = 1) := by
  obtain ⟨R, hR, hRsub⟩ := meshGraph_edge_source h.1
  -- the ends of `P`, in whichever order the link presents them
  have hends : (x = P.1 ∧ y = P.2) ∨ (x = P.2 ∧ y = P.1) := h.2
  rcases mem_meshSegments.1 hR with ⟨r, hr, hRr⟩ | ⟨u, hu, rfl⟩
  · -- a side of a ring: both ends have sup norm `r`
    have hring : P.seg ⊆ ringSet r :=
      hRsub.trans (ringPieces_seg_subset (meshRadii_pos hN hr).le hRr)
    have h1 : Plane.supNorm P.1 = r := hring (left_mem_segment ℝ _ _)
    have h2 : Plane.supNorm P.2 = r := hring (right_mem_segment ℝ _ _)
    rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [by rw [h1, h2], by rw [h1, h2]]
  · -- the spoke at the single fresh point: sup norm `1` only at its outer end
    rw [hsub u hu z hz] at hRsub
    have hspoke : ∀ q ∈ (spokePiece N z).seg, Plane.supNorm q = 1 → q = z := by
      intro q hq hq1
      have : q ∈ (spokePiece N z).seg ∩ modelCurve := ⟨hq, hq1⟩
      rwa [spokePiece_inter_modelCurve hN (hfresh z hz)] at this
    have hne : ∀ q, (q = P.1 ∨ q = P.2) → q ≠ z → Plane.supNorm q ≠ 1 := by
      rintro q (rfl | rfl) hqz hq1
      exacts [hqz (hspoke _ (hRsub (left_mem_segment ℝ _ _)) hq1),
        hqz (hspoke _ (hRsub (right_mem_segment ℝ _ _)) hq1)]
    rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun hc => absurd hc (hne _ (Or.inl rfl) hx),
        fun hc => absurd hc (hne _ (Or.inr rfl) hy)⟩
    · exact ⟨fun hc => absurd hc (hne _ (Or.inr rfl) hx),
        fun hc => absurd hc (hne _ (Or.inl rfl) hy)⟩

/-- An end of a side of the outer ring is a vertex of the mesh. -/
theorem corner_mem_vertexSet_meshGraph {N : ℕ} (hN : 2 ≤ N) {fresh anchors : List Plane}
    {R : Piece} (hR : R ∈ ringPieces 1) : R.1 ∈ V(meshGraph N fresh anchors) :=
  end_mem_vertexSet_meshGraph (outer_ringPieces_mem hN hR) (Or.inl rfl)

theorem supNorm_corner_pp : Plane.supNorm (Plane.mk (1 : ℝ) (1 : ℝ)) = 1 := by
  simp [Plane.supNorm]

theorem supNorm_corner_mm : Plane.supNorm (Plane.mk (-1 : ℝ) (-1 : ℝ)) = 1 := by
  simp [Plane.supNorm]

/-- Whichever point `z` is, one of the two corners `(1,1)`, `(-1,-1)` differs from it and is a
vertex of the mesh of sup norm `1`. -/
theorem exists_outer_vertex_ne {N : ℕ} (hN : 2 ≤ N) {fresh anchors : List Plane} (z : Plane) :
    ∃ c : Plane, c ∈ V(meshGraph N fresh anchors) ∧ Plane.supNorm c = 1 ∧ c ≠ z := by
  by_cases h : (Plane.mk (1 : ℝ) (1 : ℝ)) = z
  · refine ⟨Plane.mk (-1 : ℝ) (-1 : ℝ), corner_mem_vertexSet_meshGraph (fresh := fresh)
      (anchors := anchors) hN (R := (Plane.mk (-1) (-1), Plane.mk 1 (-1))) (by simp [ringPieces]),
      supNorm_corner_mm, ?_⟩
    rw [← h]
    exact mk_ne_mk_of_fst (by norm_num)
  · exact ⟨Plane.mk (1 : ℝ) (1 : ℝ), corner_mem_vertexSet_meshGraph (fresh := fresh)
      (anchors := anchors) hN (R := (Plane.mk 1 1, Plane.mk (-1) 1)) (by simp [ringPieces]),
      supNorm_corner_pp, h⟩

/-- The corner of the innermost ring is a vertex of the mesh, and its sup norm is not `1`. -/
theorem exists_inner_vertex {N : ℕ} (hN : 2 ≤ N) {fresh anchors : List Plane} :
    ∃ c : Plane, c ∈ V(meshGraph N fresh anchors) ∧ Plane.supNorm c ≠ 1 := by
  refine ⟨Plane.mk ((N : ℝ)⁻¹) ((N : ℝ)⁻¹),
    end_mem_vertexSet_meshGraph
      (R := (Plane.mk ((N : ℝ)⁻¹) ((N : ℝ)⁻¹), Plane.mk (-(N : ℝ)⁻¹) ((N : ℝ)⁻¹)))
      (mem_meshSegments.2 (Or.inl ⟨(N : ℝ)⁻¹, inv_mem_meshRadii hN, by simp [ringPieces]⟩))
      (Or.inl rfl), ?_⟩
  rw [supNorm_mk, abs_of_nonneg (inv_cast_pos hN).le, max_self]
  exact ne_of_lt (inv_cast_lt_one hN)

/-- **A mesh whose fresh points are not two distinct points is never 2-connected.** With none
the mesh is disconnected (`not_connected_meshGraph_of_fresh_nil`); with one, `z`, the point `z`
is a cut vertex.

This is the second half of the finding: two distinct fresh points is not merely a convenient
hypothesis for clause 5, it is a *necessary* one. -/
theorem not_isTwoConnected_meshGraph_of_fresh_subsingleton {N : ℕ} (hN : 2 ≤ N)
    {fresh : List Plane} (hfresh : ∀ u ∈ fresh, u ∈ modelCurve)
    (hsub : ∀ u ∈ fresh, ∀ w ∈ fresh, u = w) (anchors : List Plane) :
    ¬ (meshGraph N fresh anchors).IsTwoConnected := by
  by_cases hex : ∃ z, z ∈ fresh
  swap
  · push Not at hex
    obtain rfl : fresh = [] := List.eq_nil_iff_forall_not_mem.2 hex
    exact fun h => not_connected_meshGraph_of_fresh_nil hN anchors h.connected
  obtain ⟨z, hz⟩ := hex
  intro h2
  -- after deleting `z`, no edge changes the truth of "the sup norm is `1`"
  have hinv : ∀ {u v : Plane}, ((meshGraph N fresh anchors).deleteVerts {z}).Reaches u v →
      (Plane.supNorm u = 1 ↔ Plane.supNorm v = 1) := by
    rintro u v ⟨W, hW⟩
    induction hW with
    | nil => exact Iff.rfl
    | @cons a b c e W hl _ ih =>
      rw [Graph.deleteVerts_isLink] at hl
      exact (supNorm_eq_one_iff_of_isLink hN hfresh hsub hz hl.1
        (by simpa using hl.2.1) (by simpa using hl.2.2)).trans ih
  obtain ⟨c, hcV, hc1, hcz⟩ := exists_outer_vertex_ne (fresh := fresh) (anchors := anchors) hN z
  obtain ⟨d, hdV, hd1⟩ := exists_inner_vertex (fresh := fresh) (anchors := anchors) hN
  have hdz : d ≠ z := by
    rintro rfl
    exact hd1 (hfresh d hz)
  have := hinv ((h2.deleteVerts_connected' z).reaches
    (Graph.mem_deleteVerts_singleton_of_ne hcV hcz)
    (Graph.mem_deleteVerts_singleton_of_ne hdV hdz))
  exact hd1 (this.1 hc1)

/-- **`prop:anchored-square-mesh` clause 5 needs two distinct fresh points**, for
`Schoenflies.squareMesh` itself. -/
theorem not_isTwoConnected_squareMesh_of_fresh_subsingleton {fresh : List Plane}
    (hfresh : ∀ u ∈ fresh, u ∈ modelCurve) (hsub : ∀ u ∈ fresh, ∀ w ∈ fresh, u = w)
    (δ : ℝ) (anchors : List Plane) : ¬ (squareMesh δ fresh anchors).IsTwoConnected :=
  not_isTwoConnected_meshGraph_of_fresh_subsingleton (two_le_meshCount δ) hfresh hsub anchors

end Schoenflies

/-! ### A spanning 2-connected subgraph makes the whole graph 2-connected

The form in which every assembly out of `lem:union-two-connected` is finished: a chain of
unions produces *some* graph, and what the consumer wants is 2-connectivity of the graph it
started from. As long as the assembled graph is a subgraph that misses no vertex, the two
coincide — extra edges can only help connectivity. -/

namespace Graph

variable {α β : Type*} {H K : Graph α β}

/-- Connectedness passes up to a graph with the same vertices. -/
theorem Connected.of_spanning_le (hH : H.Connected) (hHK : H ≤ K) (hV : V(K) ⊆ V(H)) :
    K.Connected := by
  obtain ⟨u, hu⟩ := hH.nonempty
  exact Connected.of_hub (hHK.vertexSet_mono hu) fun x hx => (hH.reaches hu (hV hx)).mono hHK

/-- **2-connectivity passes up to a graph with the same vertices.** -/
theorem IsTwoConnected.of_le_of_vertexSet_subset (hH : H.IsTwoConnected) (hHK : H ≤ K)
    (hV : V(K) ⊆ V(H)) : K.IsTwoConnected where
  hasThreeVertices := hH.hasThreeVertices.mono hHK.vertexSet_mono
  connected := hH.connected.of_spanning_le hHK hV
  deleteVerts_connected := fun x _ =>
    (hH.deleteVerts_connected' x).of_spanning_le (deleteVerts_mono hHK _) (by
      simp only [vertexSet_deleteVerts]
      exact Set.sdiff_subset_sdiff_left hV)

end Graph

namespace Schoenflies

/-! ### Uniform coordinates

`prop:local-grid-attachment` asks for "sufficiently fine finite horizontal and vertical
coordinate sets in `W`, with at least two intervals in each direction". Equally spaced ones
serve, and they make the fineness a single division. -/

/-- The `i`-th of the equally spaced coordinates starting at `a` with step `h`. -/
noncomputable def uniformCoord (a h : ℝ) (i : ℕ) : ℝ := a + i * h

@[simp] theorem uniformCoord_zero (a h : ℝ) : uniformCoord a h 0 = a := by
  simp [uniformCoord]

theorem uniformCoord_strictMono {h : ℝ} (hh : 0 < h) (a : ℝ) :
    StrictMono (uniformCoord a h) := by
  intro i j hij
  have hlt : (i : ℝ) < j := by exact_mod_cast hij
  have := mul_lt_mul_of_pos_right hlt hh
  simp only [uniformCoord]
  linarith

theorem uniformCoord_le {h : ℝ} (hh : 0 < h) (a : ℝ) {i j : ℕ} (hij : i ≤ j) :
    uniformCoord a h i ≤ uniformCoord a h j := (uniformCoord_strictMono hh a).monotone hij

/-- **A preconnected set of reals inside `[a, a + k·h]` that avoids every coordinate
`a + i·h` has diameter less than `h`.** Two of its points more than `h` apart would straddle
one of the coordinates, and a preconnected subset of `ℝ` contains the interval between any two
of its points. -/
theorem abs_sub_lt_of_avoiding {a h : ℝ} (hh : 0 < h) {k : ℕ} {I : Set ℝ}
    (hI : IsPreconnected I) (hIsub : I ⊆ Set.Icc a (a + k * h))
    (havoid : ∀ i ≤ k, uniformCoord a h i ∉ I) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    |x - y| < h := by
  -- one direction suffices, and the other is the same with `x` and `y` exchanged
  have key : ∀ u ∈ I, ∀ v ∈ I, u ≤ v → v - u < h := by
    intro u hu v hv huv
    by_contra hcon
    push Not at hcon
    have hua : a ≤ u := (hIsub hu).1
    have hq0 : 0 ≤ (u - a) / h := div_nonneg (by linarith) hh.le
    set i : ℕ := ⌈(u - a) / h⌉₊ with hi
    have hile : (u - a) / h ≤ (i : ℝ) := Nat.le_ceil _
    have hilt : (i : ℝ) < (u - a) / h + 1 := Nat.ceil_lt_add_one hq0
    have hcu : u ≤ uniformCoord a h i := by
      have := (div_le_iff₀ hh).1 hile
      simp only [uniformCoord]; linarith
    have hcv : uniformCoord a h i ≤ v := by
      have : (i : ℝ) * h < (u - a) + h := by
        have := mul_lt_mul_of_pos_right hilt hh
        rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hh), one_mul] at this
        linarith
      simp only [uniformCoord]; linarith
    have hik : i ≤ k := by
      have hvk : v ≤ a + k * h := (hIsub hv).2
      have : (i : ℝ) * h ≤ (k : ℝ) * h := by
        simp only [uniformCoord] at hcv; linarith
      have : (i : ℝ) ≤ (k : ℝ) := le_of_mul_le_mul_right this hh
      exact_mod_cast this
    exact havoid i hik (hI.Icc_subset hu hv (Set.mem_Icc.2 ⟨hcu, hcv⟩))
  rcases le_total x y with hxy | hxy
  · rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    exact key x hx y hy hxy
  · rw [abs_of_nonneg (by linarith)]
    exact key y hy x hx hxy

/-! ### The local grid

`prop:local-grid-attachment` clauses 2 and 3: a rectangular grid on the window `W`, all of
whose closed rectangles are smaller than `ε`. Everything combinatorial about it — that it is
2-connected, that it stays 2-connected after subdivision, that it is a plane graph and that its
boundary is a distinguished cycle — comes from `Schoenflies/SquareMeshConnected.lean` and
`Schoenflies/SquareMeshFixed.lean`; the content added here is the fineness. -/

variable {p : Plane} {s ε : ℝ} {k : ℕ}

/-- The `x`-coordinates of the local grid on the closed square of centre `p` and radius `s`,
cut into `k` intervals. -/
noncomputable def localGridX (p : Plane) (s : ℝ) (k : ℕ) : ℕ → ℝ :=
  uniformCoord (p 0 - s) (2 * s / k)

/-- The `y`-coordinates of the local grid. -/
noncomputable def localGridY (p : Plane) (s : ℝ) (k : ℕ) : ℕ → ℝ :=
  uniformCoord (p 1 - s) (2 * s / k)

/-- The edges of the local grid, as a list of segments. -/
noncomputable def localGridEdges (p : Plane) (s : ℝ) (k : ℕ) : List Piece :=
  gridEdges (localGridX p s k) (localGridY p s k) k k

/-- **The local grid** of `prop:local-grid-attachment`: the uniform `k × k` rectangular grid on
the closed square `W` of centre `p` and radius `s`. -/
noncomputable def localGrid (p : Plane) (s : ℝ) (k : ℕ) : Graph Plane Piece :=
  gridGraph (localGridX p s k) (localGridY p s k) k k

theorem localGrid_eq (p : Plane) (s : ℝ) (k : ℕ) :
    localGrid p s k = pieceListGraph (localGridEdges p s k) := rfl

theorem localGrid_step_pos (hs : 0 < s) (hk : 1 ≤ k) : 0 < 2 * s / (k : ℝ) := by
  have : (0 : ℝ) < k := by exact_mod_cast hk
  positivity

theorem localGridX_strictMono (hs : 0 < s) (hk : 1 ≤ k) :
    StrictMono (localGridX p s k) := uniformCoord_strictMono (localGrid_step_pos hs hk) _

theorem localGridY_strictMono (hs : 0 < s) (hk : 1 ≤ k) :
    StrictMono (localGridY p s k) := uniformCoord_strictMono (localGrid_step_pos hs hk) _

@[simp] theorem localGridX_zero (p : Plane) (s : ℝ) (k : ℕ) :
    localGridX p s k 0 = p 0 - s := uniformCoord_zero _ _

@[simp] theorem localGridY_zero (p : Plane) (s : ℝ) (k : ℕ) :
    localGridY p s k 0 = p 1 - s := uniformCoord_zero _ _

theorem localGridX_last (hk : 1 ≤ k) : localGridX p s k k = p 0 + s := by
  have hkR : (k : ℝ) ≠ 0 := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    exact ne_of_gt this
  simp only [localGridX, uniformCoord]
  field_simp
  ring

theorem localGridY_last (hk : 1 ≤ k) : localGridY p s k k = p 1 + s := by
  have hkR : (k : ℝ) ≠ 0 := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    exact ne_of_gt this
  simp only [localGridY, uniformCoord]
  field_simp
  ring

/-- **`prop:local-grid-attachment`: the grid `K` is 2-connected.** -/
theorem localGrid_isTwoConnected (hs : 0 < s) (hk : 1 ≤ k) :
    (localGrid p s k).IsTwoConnected :=
  gridGraph_isTwoConnected hk hk
    (fun i _ => ne_of_lt ((localGridX_strictMono hs hk) (Nat.lt_succ_self i)))
    (fun j _ => ne_of_lt ((localGridY_strictMono hs hk) (Nat.lt_succ_self j)))

/-- **The grid stays 2-connected after subdivision** — the `lem:subdivision-ear-preserve` half
of the blueprint's argument, at these coordinates. The overlay of `K` with the skeleton of `Γ`
subdivides `K` at the crossing points, and no hypothesis on those points is needed. -/
theorem localGrid_subdivide_isTwoConnected (hs : 0 < s) (hk : 1 ≤ k) (points : List Plane) :
    (pieceListGraph (subdivide (localGridEdges p s k) points)).IsTwoConnected :=
  gridGraph_subdivide_isTwoConnected ((localGridX_strictMono hs hk).strictMonoOn _)
    ((localGridY_strictMono hs hk).strictMonoOn _) hk hk points

/-- **The grid is a plane graph**, drawn with straight edges. -/
theorem localGrid_isDrawing (hs : 0 < s) (hk : 1 ≤ k) :
    Graph.IsDrawing (localGrid p s k) segmentDrawing :=
  gridGraph_isDrawing ((localGridX_strictMono hs hk).strictMonoOn _)
    ((localGridY_strictMono hs hk).strictMonoOn _) hk hk

/-- **The outer boundary of the local grid is a cycle**, and it occupies the frame of `W`. -/
theorem localGrid_outer_cycle (hs : 0 < s) (hk : 1 ≤ k) :
    (localGrid p s k).IsCycleThrough
        (gridBoundaryLast (localGridX p s k) (localGridY p s k) k k)
        (gridBoundaryPt (localGridX p s k) (localGridY p s k) k k 0)
        (gridBoundaryPt (localGridX p s k) (localGridY p s k) k k (2 * k + 2 * k - 1))
        (gridBoundaryDetour (localGridX p s k) (localGridY p s k) k k) ∧
      Graph.edgesCover segmentDrawing
          (gridBoundaryLast (localGridX p s k) (localGridY p s k) k k ::
            gridBoundaryDetour (localGridX p s k) (localGridY p s k) k k)
        = (segment ℝ (Plane.mk (p 0 - s) (p 1 - s)) (Plane.mk (p 0 + s) (p 1 - s)) ∪
            segment ℝ (Plane.mk (p 0 + s) (p 1 - s)) (Plane.mk (p 0 + s) (p 1 + s))) ∪
          (segment ℝ (Plane.mk (p 0 - s) (p 1 + s)) (Plane.mk (p 0 + s) (p 1 + s)) ∪
            segment ℝ (Plane.mk (p 0 - s) (p 1 - s)) (Plane.mk (p 0 - s) (p 1 + s))) := by
  have hxmono : ∀ i, i < k → localGridX p s k i ≤ localGridX p s k (i + 1) :=
    fun i _ => (localGridX_strictMono hs hk).monotone (Nat.le_succ i)
  have hymono : ∀ j, j < k → localGridY p s k j ≤ localGridY p s k (j + 1) :=
    fun j _ => (localGridY_strictMono hs hk).monotone (Nat.le_succ j)
  refine ⟨gridGraph_isCycleThrough_boundary hk hk
    (((localGridX_strictMono hs hk).strictMonoOn _).injOn)
    (((localGridY_strictMono hs hk).strictMonoOn _).injOn), ?_⟩
  rw [edgesCover_gridBoundary hk hk hxmono hymono]
  simp only [gridPt, localGridX_zero, localGridY_zero, localGridX_last hk, localGridY_last hk]

/-! ### Fineness

The one quantitative clause: every closed grid rectangle is smaller than `ε`. Stated twice —
for the closed rectangle itself, which is the blueprint's wording, and for any connected subset
of `W` that avoids the grid, which is the form a face of the overlay arrives in. -/

/-- The closed grid rectangle with lower-left index `(i, j)`. -/
def localGridCell (p : Plane) (s : ℝ) (k i j : ℕ) : Set Plane :=
  {z | z 0 ∈ Set.Icc (localGridX p s k i) (localGridX p s k (i + 1)) ∧
    z 1 ∈ Set.Icc (localGridY p s k j) (localGridY p s k (j + 1))}

theorem dist_le_of_supNorm_bounds {x y : Plane} {c : ℝ} (h0 : |x 0 - y 0| ≤ c)
    (h1 : |x 1 - y 1| ≤ c) : dist x y ≤ Real.sqrt 2 * c := by
  have hsq : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  refine le_trans (dist_le_sqrt_two_mul_supNorm x y) (mul_le_mul_of_nonneg_left ?_ hsq.le)
  simp only [Plane.supNorm, Plane.sub_apply]
  exact max_le h0 h1

theorem dist_lt_of_supNorm_bounds {x y : Plane} {c : ℝ} (h0 : |x 0 - y 0| < c)
    (h1 : |x 1 - y 1| < c) : dist x y < Real.sqrt 2 * c := by
  have hsq : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  refine lt_of_le_of_lt (dist_le_sqrt_two_mul_supNorm x y) (mul_lt_mul_of_pos_left ?_ hsq)
  simp only [Plane.supNorm, Plane.sub_apply]
  exact max_lt h0 h1

/-- **`prop:local-grid-attachment` clause 3.** Every closed grid rectangle has diameter at most
`√2 · (2s/k)`. -/
theorem dist_le_of_mem_localGridCell {i j : ℕ} {x y : Plane}
    (hx : x ∈ localGridCell p s k i j) (hy : y ∈ localGridCell p s k i j) :
    dist x y ≤ Real.sqrt 2 * (2 * s / k) := by
  have hstep : localGridX p s k (i + 1) - localGridX p s k i = 2 * s / k := by
    simp only [localGridX, uniformCoord]; push_cast; ring
  have hstep' : localGridY p s k (j + 1) - localGridY p s k j = 2 * s / k := by
    simp only [localGridY, uniformCoord]; push_cast; ring
  refine dist_le_of_supNorm_bounds ?_ ?_
  · rw [abs_le]
    constructor <;> [linarith [hx.1.1, hy.1.2]; linarith [hx.1.2, hy.1.1]]
  · rw [abs_le]
    constructor <;> [linarith [hx.2.1, hy.2.2]; linarith [hx.2.2, hy.2.1]]

/-- The grid line at index `i` is part of the grid: a point of `W` whose first coordinate is a
grid coordinate lies on the grid. -/
theorem mem_cover_of_coord_eq (hs : 0 < s) (hk : 1 ≤ k) {z : Plane} {i : ℕ} (hi : i ≤ k)
    (hz : z ∈ Plane.closedSquare p s) (hz0 : z 0 = localGridX p s k i) :
    z ∈ cover (localGridEdges p s k) := by
  have hymono : ∀ j, j < k → localGridY p s k j ≤ localGridY p s k (j + 1) :=
    fun j _ => (localGridY_strictMono hs hk).monotone (Nat.le_succ j)
  have hbounds := Plane.closedSquare_eq_inter p s ▸ hz
  obtain ⟨-, h3, h4⟩ : _ ∧ (p 1 - s ≤ z 1) ∧ (z 1 ≤ p 1 + s) := hbounds
  have hmem : z ∈ segment ℝ (gridPt (localGridX p s k) (localGridY p s k) i 0)
      (gridPt (localGridX p s k) (localGridY p s k) i k) := by
    refine mem_segment_vert.2 ⟨hz0, ?_⟩
    rw [segment_eq_Icc ((localGridY_strictMono hs hk).monotone (Nat.zero_le k))]
    rw [localGridY_zero, localGridY_last hk]
    exact ⟨h3, h4⟩
  rw [← iUnion_gridVEdge_seg hk hymono i] at hmem
  simp only [Set.mem_iUnion, Set.mem_Iio, exists_prop] at hmem
  obtain ⟨j, hj, hzj⟩ := hmem
  exact mem_cover_iff.2 ⟨_, gridVEdge_mem_gridEdges hi hj hk, hzj⟩

/-- The same for the second coordinate. -/
theorem mem_cover_of_coord_eq' (hs : 0 < s) (hk : 1 ≤ k) {z : Plane} {j : ℕ} (hj : j ≤ k)
    (hz : z ∈ Plane.closedSquare p s) (hz1 : z 1 = localGridY p s k j) :
    z ∈ cover (localGridEdges p s k) := by
  have hxmono : ∀ i, i < k → localGridX p s k i ≤ localGridX p s k (i + 1) :=
    fun i _ => (localGridX_strictMono hs hk).monotone (Nat.le_succ i)
  have hbounds := Plane.closedSquare_eq_inter p s ▸ hz
  obtain ⟨⟨h1, h2⟩, -⟩ : ((p 0 - s ≤ z 0) ∧ (z 0 ≤ p 0 + s)) ∧ _ := hbounds
  have hmem : z ∈ segment ℝ (gridPt (localGridX p s k) (localGridY p s k) 0 j)
      (gridPt (localGridX p s k) (localGridY p s k) k j) := by
    refine mem_segment_horiz.2 ⟨hz1, ?_⟩
    rw [segment_eq_Icc ((localGridX_strictMono hs hk).monotone (Nat.zero_le k))]
    rw [localGridX_zero, localGridX_last hk]
    exact ⟨h1, h2⟩
  rw [← iUnion_gridHEdge_seg hk hxmono j] at hmem
  simp only [Set.mem_iUnion, Set.mem_Iio, exists_prop] at hmem
  obtain ⟨i, hi, hzi⟩ := hmem
  exact mem_cover_iff.2 ⟨_, gridHEdge_mem_gridEdges hi hj hk, hzi⟩

/-- **`prop:local-grid-attachment` clause 3, in the form the overlay consumes.** A connected
subset of the window `W` that avoids the grid has diameter less than `√2 · (2s/k)`: it is
trapped inside one open grid rectangle, coordinate by coordinate. -/
theorem dist_lt_of_avoiding_localGrid (hs : 0 < s) (hk : 1 ≤ k) {F : Set Plane}
    (hF : IsPreconnected F) (hFW : F ⊆ Plane.closedSquare p s)
    (havoid : ∀ z ∈ F, z ∉ cover (localGridEdges p s k)) {x y : Plane}
    (hx : x ∈ F) (hy : y ∈ F) : dist x y < Real.sqrt 2 * (2 * s / k) := by
  have hstep := localGrid_step_pos hs hk
  have hcoord : ∀ (m : Fin 2) (a : ℝ), (∀ i ≤ k, uniformCoord a (2 * s / k) i ∉
      ((fun z : Plane => z m) '' F)) →
      (∀ z ∈ F, a ≤ z m ∧ z m ≤ a + k * (2 * s / k)) →
      |x m - y m| < 2 * s / k := by
    intro m a havd hbd
    refine abs_sub_lt_of_avoiding hstep (hF.image _ (Plane.continuous_coord m).continuousOn)
      ?_ havd ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    rintro _ ⟨z, hz, rfl⟩
    exact Set.mem_Icc.2 (hbd z hz)
  have hbdX : ∀ z ∈ F, (p 0 - s) ≤ z 0 ∧ z 0 ≤ (p 0 - s) + k * (2 * s / k) := by
    intro z hz
    have hbounds := Plane.closedSquare_eq_inter p s ▸ hFW hz
    obtain ⟨⟨h1, h2⟩, -⟩ : ((p 0 - s ≤ z 0) ∧ (z 0 ≤ p 0 + s)) ∧ _ := hbounds
    refine ⟨h1, ?_⟩
    have := localGridX_last (p := p) (s := s) hk
    simp only [localGridX, uniformCoord] at this
    linarith
  have hbdY : ∀ z ∈ F, (p 1 - s) ≤ z 1 ∧ z 1 ≤ (p 1 - s) + k * (2 * s / k) := by
    intro z hz
    have hbounds := Plane.closedSquare_eq_inter p s ▸ hFW hz
    obtain ⟨-, h3, h4⟩ : _ ∧ (p 1 - s ≤ z 1) ∧ (z 1 ≤ p 1 + s) := hbounds
    refine ⟨h3, ?_⟩
    have := localGridY_last (p := p) (s := s) hk
    simp only [localGridY, uniformCoord] at this
    linarith
  refine dist_lt_of_supNorm_bounds (hcoord 0 (p 0 - s) ?_ hbdX) (hcoord 1 (p 1 - s) ?_ hbdY)
  · rintro i hi ⟨z, hz, hzeq⟩
    exact havoid z hz (mem_cover_of_coord_eq hs hk hi (hFW hz)
      (by simpa [localGridX] using hzeq))
  · rintro j hj ⟨z, hz, hzeq⟩
    exact havoid z hz (mem_cover_of_coord_eq' hs hk hj (hFW hz)
      (by simpa [localGridY] using hzeq))

/-! ### Choosing the mesh

`prop:local-grid-attachment` clause 3 asks for rectangles of diameter `< ε`. -/

/-- The number of intervals per side of `W` that makes every grid rectangle smaller than
`ε`. -/
noncomputable def localGridCount (s ε : ℝ) : ℕ := max 1 (⌈2 * Real.sqrt 2 * s / ε⌉₊ + 1)

theorem one_le_localGridCount (s ε : ℝ) : 1 ≤ localGridCount s ε := le_max_left _ _

theorem localGridCount_spec (hε : 0 < ε) :
    Real.sqrt 2 * (2 * s / (localGridCount s ε : ℕ)) < ε := by
  have hN : (1 : ℝ) ≤ (localGridCount s ε : ℕ) := by
    exact_mod_cast one_le_localGridCount s ε
  have hN0 : (0 : ℝ) < (localGridCount s ε : ℕ) := by linarith
  have h1 : 2 * Real.sqrt 2 * s / ε < ((localGridCount s ε : ℕ) : ℝ) := by
    calc 2 * Real.sqrt 2 * s / ε ≤ (⌈2 * Real.sqrt 2 * s / ε⌉₊ : ℝ) := Nat.le_ceil _
      _ < (⌈2 * Real.sqrt 2 * s / ε⌉₊ : ℝ) + 1 := by linarith
      _ ≤ ((localGridCount s ε : ℕ) : ℝ) := by
          exact_mod_cast le_max_right 1 (⌈2 * Real.sqrt 2 * s / ε⌉₊ + 1)
  rw [div_lt_iff₀ hε] at h1
  rw [mul_div_assoc', div_lt_iff₀ hN0]
  linarith

/-- **`prop:local-grid-attachment` clauses 2 and 3, packaged.** On the window `W` of centre `p`
and radius `s` there is a rectangular grid — 2-connected, still 2-connected after any
subdivision, a plane graph — every closed rectangle of which has diameter `< ε`. -/
theorem localGrid_fine (hs : 0 < s) (hε : 0 < ε) :
    (localGrid p s (localGridCount s ε)).IsTwoConnected ∧
      Graph.IsDrawing (localGrid p s (localGridCount s ε)) segmentDrawing ∧
      ∀ i j : ℕ, ∀ x ∈ localGridCell p s (localGridCount s ε) i j,
        ∀ y ∈ localGridCell p s (localGridCount s ε) i j, dist x y < ε := by
  have hk := one_le_localGridCount s ε
  refine ⟨localGrid_isTwoConnected hs hk, localGrid_isDrawing hs hk, fun i j x hx y hy => ?_⟩
  exact lt_of_le_of_lt (dist_le_of_mem_localGridCell hx hy) (localGridCount_spec hε)

end Schoenflies

end

-- Schoenflies.Realization
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/




/-!
# Realizing a polygonal Jordan curve as a `ClosedPolygon`

The blueprint's "simple closed polygonal curve" is set-theoretic: an `IsJordanCurve` that is
also `IsPolygonal`, with no condition on vertices at all. The development works instead with
`Schoenflies.ClosedPolygon`, a cyclic vertex list carrying a `corner` field — no three
consecutive vertices collinear. That field is a *presentation* condition, strictly stronger than
the blueprint's notion, and until now nothing said that a set-level polygonal Jordan curve
admits such a presentation. This module proves it.

## How the vertex list is found

The curve is *not* read off the vertex list `IsPolygonal` hands over: that list may retrace
itself, cross itself, and repeat segments, and it carries no order along the curve. Two
structures are laid over the point set instead and then matched.

* **From the plane side**, the overlay of `Schoenflies/OverlayGraph.lean`, with the graph
  discarded: `Schoenflies.IsClean` is a finite list of nondegenerate segments occupying the
  curve, with pairwise disjoint interiors and no end interior to any of them. Around an interior
  point of a piece the curve *is* that piece (`IsClean.exists_ball_subset_seg`), so the piece
  interiors are separated by honest open sets of the plane (`Schoenflies.nearPiece`) and a
  connected subset of the curve away from the ends lies inside a single piece.
* **From the curve side**, the loop's parameters at which it reaches an end of a piece. They
  form a finite subset of `[0, 1)` containing `0` — `0` because the loop's start is put on the
  cut list, so that the last gap is the one that closes the curve — and, listed in increasing
  order, they cut `[0, 1)` into gaps.

The two match: a gap image is connected and misses the ends, so it lies in one piece interior;
and the interior is connected and covered by the *closed* gap images, so it lies in that one
gap. Gaps and pieces therefore correspond one to one, the ends of a gap are the ends of its
piece, and the ends listed in the loop's order are a cyclic vertex list whose edges are the
pieces. That list satisfies `vertex_inj` and `edges_meet` but not `corner`, which is what
`Schoenflies.PrePolygon` is for; `corner` is then arranged by deleting redundant vertices.

## Blueprint

* `Schoenflies.PrePolygon` — a `ClosedPolygon` less the `corner` field: the blueprint's simple
  closed polygonal curve *presented by a vertex list*, redundant vertices allowed.
* `Schoenflies.PrePolygon.deleteLast`, `Schoenflies.PrePolygon.exists_closedPolygon_of_prePolygon`
  — the blueprint's opening move in Lemma 1.8, "delete redundant vertices at which two
  consecutive edges are collinear", as an operation rather than an invariant.
* `Schoenflies.IsClean`, `Schoenflies.exists_isClean` — Lemma 3.7 (polygonal overlay) with the
  combinatorics dropped: what the overlay says about the point set alone.
* `Schoenflies.par`, `Schoenflies.parNext`, `Schoenflies.exists_mem_gap` — the parameters in
  increasing order, and that their gaps tile `[0, 1)`.
* `Schoenflies.exists_prePolygon_of_isJordanCurve`, `Schoenflies.exists_closedPolygon` — §1:
  every simple closed polygonal curve, in the blueprint's set-level sense, is the carrier of a
  `ClosedPolygon`.
* `Schoenflies.IsStraightAt`, `Schoenflies.IsCornerAt`,
  `Schoenflies.ClosedPolygon.exists_vertex_eq_of_isCornerAt`,
  `Schoenflies.ClosedPolygon.isCornerAt_vertex` — the vertex set of a realization is *exactly*
  the set of points at which the curve does not run straight. So a named point can be required
  to be a vertex precisely when it is a corner, and no realization has any choice about it.
* `Schoenflies.ClosedPolygon.rotate`, `…isArcBetween_arc`, `…arc_inter` — the two arcs of a
  splitting, as arcs between the two cut vertices meeting exactly there.
* `Schoenflies.two_arcs_unique` — two points cut a Jordan curve into two arcs in only one way.
* `Schoenflies.exists_closedPolygon_corners`, `Schoenflies.exists_closedPolygon_split`,
  `Schoenflies.exists_closedPolygon_arcs`, `Schoenflies.exists_closedPolygon_arcs_ordered` — the
  realization with named corners, with the splitting indices, and with the two arcs identified.
  The last is the shape `Graph.IsHexRealization` asks for.

## The corner hypothesis is not an artefact

`exists_closedPolygon_arcs` requires the two cut points to be corners.
`ClosedPolygon.isCornerAt_vertex` shows that this cannot be dropped: every vertex of every
realization is a corner, so a cut point at which the curve runs straight is a vertex of *no*
realization, and no `ClosedPolygon` with that carrier has an arc ending there. A consumer that
needs to cut at a straight point has to change the curve — bend it there — which is a different
theorem, and is exactly the freedom `Graph.IsK33Config.not_isDrawing` reserves for itself.
-/

open Metric Set unitInterval

namespace Schoenflies

open Plane

/-! ## Polygons before normalization

`PrePolygon` is `ClosedPolygon` with the `corner` field removed. Everything the curve bridge of
`Schoenflies/PolygonBridge.lean` proves about a `ClosedPolygon` — that its carrier is a Jordan
curve, that it is polygonal — uses only `vertex_inj` and `edges_meet`, so it is already true
here; what `corner` buys is the germ argument of the strip lemma, and nothing else. -/

/-- A simple closed polygonal curve presented by its cyclic vertex list, with redundant
vertices allowed: `ClosedPolygon` less its `corner` field. -/
structure PrePolygon (m : ℕ) where
  /-- The vertices, in cyclic order. -/
  vertex : ZMod (m + 3) → Plane
  /-- The vertices are distinct. -/
  vertex_inj : Function.Injective vertex
  /-- Simplicity: an edge meets any other edge only at one of its own endpoints. -/
  edges_meet : ∀ i j : ZMod (m + 3), i ≠ j →
    segment ℝ (vertex i) (vertex (i + 1)) ∩ segment ℝ (vertex j) (vertex (j + 1)) ⊆
      {vertex i, vertex (i + 1)}

namespace PrePolygon

variable {m : ℕ} (P : PrePolygon m)

/-- The edge leaving vertex `i`. -/
def edge (i : ZMod (m + 3)) : Set Plane := segment ℝ (P.vertex i) (P.vertex (i + 1))

/-- The carrier: the union of the edges. -/
def carrier : Set Plane := ⋃ i, P.edge i

variable {P}

theorem edge_subset_carrier (i : ZMod (m + 3)) : P.edge i ⊆ P.carrier := Set.subset_iUnion _ i

theorem vertex_mem_carrier (i : ZMod (m + 3)) : P.vertex i ∈ P.carrier :=
  edge_subset_carrier i (left_mem_segment ℝ _ _)

theorem vertex_ne_succ (i : ZMod (m + 3)) : P.vertex i ≠ P.vertex (i + 1) := fun h =>
  ClosedPolygon.succ_ne_self i (P.vertex_inj h).symm

end PrePolygon

/-- A `ClosedPolygon` read as a `PrePolygon`: forget the `corner` field. -/
def ClosedPolygon.toPre {m : ℕ} (P : ClosedPolygon m) : PrePolygon m :=
  ⟨P.vertex, P.vertex_inj, P.edges_meet⟩

@[simp] theorem ClosedPolygon.carrier_toPre {m : ℕ} (P : ClosedPolygon m) :
    P.toPre.carrier = P.carrier := rfl

/-! ## Small facts about the cyclic index

`ZMod (m + 3)` has at least three elements; `0`, `1` and `2` are distinct, which is what makes
a vertex, its successor and its predecessor three different vertices. -/

namespace PrePolygon

variable {m : ℕ}

theorem two_ne_zero' : (2 : ZMod (m + 3)) ≠ 0 := by
  intro h
  rw [show (2 : ZMod (m + 3)) = ((2 : ℕ) : ZMod (m + 3)) by norm_num,
    ZMod.natCast_eq_zero_iff] at h
  have := Nat.le_of_dvd (by norm_num) h
  omega

theorem pred_ne_succ (i : ZMod (m + 3)) : i - 1 ≠ i + 1 := fun h =>
  two_ne_zero' (m := m) (by linear_combination -h)

theorem val_one_eq : (1 : ZMod (m + 3)).val = 1 := by
  rw [show (1 : ZMod (m + 3)) = ((1 : ℕ) : ZMod (m + 3)) by norm_num]
  exact ZMod.val_cast_of_lt (by omega)

/-- The successor of a non-final index is the next one. -/
theorem val_succ_of_lt {j : ZMod (m + 3)} (h : j.val + 1 < m + 3) : (j + 1).val = j.val + 1 := by
  rw [ZMod.val_add, val_one_eq, Nat.mod_eq_of_lt h]

/-- The successor of the final index wraps to `0`. -/
theorem val_succ_last {j : ZMod (m + 3)} (h : j.val + 1 = m + 3) : (j + 1).val = 0 := by
  rw [ZMod.val_add, val_one_eq, h, Nat.mod_self]

/-! ## Rotation

Reading the same cyclic list from a different starting vertex. It is used once, to bring the
vertex that is about to be deleted to the end of the list. -/

/-- The same closed polygon, read from vertex `a` onwards. -/
def rotate (P : PrePolygon m) (a : ZMod (m + 3)) : PrePolygon m where
  vertex j := P.vertex (a + j)
  vertex_inj i j h := add_left_cancel (P.vertex_inj h)
  edges_meet i j hij := by
    have hi : a + (i + 1) = a + i + 1 := by ring
    have hj : a + (j + 1) = a + j + 1 := by ring
    simp only [hi, hj]
    exact P.edges_meet _ _ fun h => hij (add_left_cancel h)

@[simp] theorem rotate_vertex (P : PrePolygon m) (a j : ZMod (m + 3)) :
    (P.rotate a).vertex j = P.vertex (a + j) := rfl

/-- Rotating does not move the curve: the edges are the same, listed from elsewhere. -/
theorem carrier_rotate (P : PrePolygon m) (a : ZMod (m + 3)) :
    (P.rotate a).carrier = P.carrier := by
  have hedge : ∀ j : ZMod (m + 3), (P.rotate a).edge j = P.edge (a + j) := by
    intro j
    rw [edge, edge, rotate_vertex, rotate_vertex, show a + (j + 1) = a + j + 1 by ring]
  refine Set.Subset.antisymm (Set.iUnion_subset fun j => ?_) (Set.iUnion_subset fun i => ?_)
  · rw [hedge]; exact edge_subset_carrier _
  · refine le_trans (le_of_eq ?_) (edge_subset_carrier (P := P.rotate a) (i - a))
    rw [hedge, add_sub_cancel]

/-! ## Deleting the last vertex

The blueprint's opening move in the strip lemma. The vertex to be deleted is brought to the end
of the list by `rotate`, so only that one case has to be treated. `emb` is the inclusion of the
shortened index set into the old one: the same numeral, one modulus smaller. -/

section Delete

variable {m : ℕ}

/-- An index of the shortened list, read in the original one: the same numeral. -/
def emb (j : ZMod (m + 3)) : ZMod (m + 1 + 3) := ((j.val : ℕ) : ZMod (m + 1 + 3))

theorem neg_one_eq_cast : (-1 : ZMod (m + 1 + 3)) = ((m + 3 : ℕ) : ZMod (m + 1 + 3)) := by
  have h0 : ((m + 1 + 3 : ℕ) : ZMod (m + 1 + 3)) = 0 := ZMod.natCast_self _
  push_cast at h0 ⊢
  linear_combination -h0

theorem neg_two_eq_cast : (-1 - 1 : ZMod (m + 1 + 3)) = ((m + 2 : ℕ) : ZMod (m + 1 + 3)) := by
  have h0 : ((m + 1 + 3 : ℕ) : ZMod (m + 1 + 3)) = 0 := ZMod.natCast_self _
  push_cast at h0 ⊢
  linear_combination -h0

theorem emb_injective : Function.Injective (emb (m := m)) := fun i j h =>
  ZMod.val_injective _ (ClosedPolygon.natCast_inj (m := m + 1)
    (by have := ZMod.val_lt i; omega) (by have := ZMod.val_lt j; omega) h)

theorem emb_succ_of_lt {j : ZMod (m + 3)} (h : j.val + 1 < m + 3) : emb (j + 1) = emb j + 1 := by
  rw [emb, emb, val_succ_of_lt h, Nat.cast_add, Nat.cast_one]

theorem emb_succ_last {j : ZMod (m + 3)} (h : j.val + 1 = m + 3) : emb (j + 1) = 0 := by
  rw [emb, val_succ_last h, Nat.cast_zero]

theorem emb_eq_last {j : ZMod (m + 3)} (h : j.val + 1 = m + 3) : emb j = -1 - 1 := by
  rw [emb, neg_two_eq_cast, show j.val = m + 2 by omega]

/-- Below the last index, `emb` misses both the deleted vertex and its predecessor. -/
theorem emb_ne_of_lt {j : ZMod (m + 3)} (h : j.val + 1 < m + 3) :
    emb j ≠ -1 ∧ emb j ≠ -1 - 1 := by
  have hj := ZMod.val_lt j
  constructor
  · rw [neg_one_eq_cast]
    exact fun he => (by omega : j.val ≠ m + 3)
      (ClosedPolygon.natCast_inj (m := m + 1) (by omega) (by omega) he)
  · rw [neg_two_eq_cast]
    exact fun he => (by omega : j.val ≠ m + 2)
      (ClosedPolygon.natCast_inj (m := m + 1) (by omega) (by omega) he)

/-- Every index other than the deleted vertex and its predecessor is hit by `emb`. -/
theorem exists_emb_eq {i : ZMod (m + 1 + 3)} (h1 : i ≠ -1) (h2 : i ≠ -1 - 1) :
    ∃ j : ZMod (m + 3), j.val + 1 < m + 3 ∧ emb j = i := by
  have hi := ZMod.val_lt i
  have hne1 : i.val ≠ m + 3 := by
    rintro he
    exact h1 (by rw [neg_one_eq_cast, ← he, ZMod.natCast_rightInverse i])
  have hne2 : i.val ≠ m + 2 := by
    rintro he
    exact h2 (by rw [neg_two_eq_cast, ← he, ZMod.natCast_rightInverse i])
  refine ⟨(i.val : ZMod (m + 3)), ?_, ?_⟩
  · rw [ZMod.val_cast_of_lt (show i.val < m + 3 by omega)]; omega
  · rw [emb, ZMod.val_cast_of_lt (show i.val < m + 3 by omega), ZMod.natCast_rightInverse i]

variable (P : PrePolygon (m + 1))

/-- The vertex list with its last entry dropped. -/
def dropVertex (j : ZMod (m + 3)) : Plane := P.vertex (emb j)

variable {P}

theorem dropVertex_injective : Function.Injective P.dropVertex :=
  fun _ _ h => emb_injective (P.vertex_inj h)

/-- Away from the deleted vertex the edges are unchanged. -/
theorem dropVertex_edge_of_lt {j : ZMod (m + 3)} (h : j.val + 1 < m + 3) :
    segment ℝ (P.dropVertex j) (P.dropVertex (j + 1)) = P.edge (emb j) := by
  rw [dropVertex, dropVertex, emb_succ_of_lt h, edge]

/-- The final edge of the shortened list is the union of the two edges at the deleted vertex —
which is a segment precisely because the deleted vertex is interior to it. -/
theorem dropVertex_edge_last
    (hcol : P.vertex (-1) ∈ openSegment ℝ (P.vertex (-1 - 1)) (P.vertex 0))
    {j : ZMod (m + 3)} (h : j.val + 1 = m + 3) :
    segment ℝ (P.dropVertex j) (P.dropVertex (j + 1)) = P.edge (-1 - 1) ∪ P.edge (-1) := by
  have e1 : (-1 - 1 : ZMod (m + 1 + 3)) + 1 = -1 := by ring
  have e2 : (-1 : ZMod (m + 1 + 3)) + 1 = 0 := by ring
  rw [dropVertex, dropVertex, emb_succ_last h, emb_eq_last h, edge, edge, e1, e2]
  exact segment_split (openSegment_subset_segment ℝ _ _ hcol)

/-- The deleted vertex lies on no edge but its own two: `edges_meet` puts a meeting point at an
end of the other edge, and the deleted vertex is an end only of the two edges at it. -/
theorem vertex_last_notMem_edge {i : ZMod (m + 1 + 3)} (h1 : i ≠ -1) (h2 : i ≠ -1 - 1) :
    P.vertex (-1) ∉ P.edge i := by
  intro hmem
  have hself : P.vertex (-1) ∈ P.edge (-1) := left_mem_segment ℝ _ _
  have hme := P.edges_meet i (-1) h1 (Set.mem_inter hmem hself)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hme
  rcases hme with he | he
  · exact h1 (P.vertex_inj he).symm
  · exact h2 (by linear_combination -P.vertex_inj he)

/-- **Simplicity survives the deletion.** The only new edge is the merged one, and the point
that has to be kept out of it — the deleted vertex — lies on no other edge at all. -/
theorem dropVertex_edges_meet
    (hcol : P.vertex (-1) ∈ openSegment ℝ (P.vertex (-1 - 1)) (P.vertex 0))
    (j k : ZMod (m + 3)) (hjk : j ≠ k) :
    segment ℝ (P.dropVertex j) (P.dropVertex (j + 1)) ∩
      segment ℝ (P.dropVertex k) (P.dropVertex (k + 1)) ⊆
      {P.dropVertex j, P.dropVertex (j + 1)} := by
  have e1 : (-1 - 1 : ZMod (m + 1 + 3)) + 1 = -1 := by ring
  have e2 : (-1 : ZMod (m + 1 + 3)) + 1 = 0 := by ring
  have hjv : j.val + 1 ≤ m + 3 := ZMod.val_lt j
  have hkv : k.val + 1 ≤ m + 3 := ZMod.val_lt k
  rcases eq_or_lt_of_le hjv with hj | hj
  · -- `j` is the last index, so its edge is the merged one.
    have hdj : P.dropVertex j = P.vertex (-1 - 1) := by rw [dropVertex, emb_eq_last hj]
    have hdj1 : P.dropVertex (j + 1) = P.vertex 0 := by rw [dropVertex, emb_succ_last hj]
    rcases eq_or_lt_of_le hkv with hk | hk
    · exact absurd (ZMod.val_injective _ (by omega : j.val = k.val)) hjk
    obtain ⟨hk1, hk2⟩ := emb_ne_of_lt hk
    have hout := vertex_last_notMem_edge (P := P) hk1 hk2
    rw [dropVertex_edge_last hcol hj, dropVertex_edge_of_lt hk, hdj, hdj1]
    rintro x ⟨hx1 | hx1, hx2⟩
    · have hme := P.edges_meet _ _ (fun h => hk2 h.symm) (Set.mem_inter hx1 hx2)
      rw [e1] at hme
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hme ⊢
      exact hme.imp id fun h => absurd (h ▸ hx2) hout
    · have hme := P.edges_meet _ _ (fun h => hk1 h.symm) (Set.mem_inter hx1 hx2)
      rw [e2] at hme
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hme ⊢
      exact Or.inr (hme.resolve_left fun h => absurd (h ▸ hx2) hout)
  · -- `j` is an ordinary index, so its edge is unchanged.
    obtain ⟨hj1, hj2⟩ := emb_ne_of_lt hj
    have hdj : P.dropVertex j = P.vertex (emb j) := rfl
    have hdj1 : P.dropVertex (j + 1) = P.vertex (emb j + 1) := by
      rw [dropVertex, emb_succ_of_lt hj]
    rw [dropVertex_edge_of_lt hj, hdj, hdj1]
    rcases eq_or_lt_of_le hkv with hk | hk
    · rw [dropVertex_edge_last hcol hk]
      rintro x ⟨hx1, hx2 | hx2⟩
      · exact P.edges_meet _ _ hj2 (Set.mem_inter hx1 hx2)
      · exact P.edges_meet _ _ hj1 (Set.mem_inter hx1 hx2)
    · rw [dropVertex_edge_of_lt hk]
      exact fun x hx => P.edges_meet _ _ (fun h => hjk (emb_injective h)) hx

/-- **The polygon with a redundant vertex deleted.** -/
def deleteLast (P : PrePolygon (m + 1))
    (hcol : P.vertex (-1) ∈ openSegment ℝ (P.vertex (-1 - 1)) (P.vertex 0)) : PrePolygon m where
  vertex := P.dropVertex
  vertex_inj := dropVertex_injective
  edges_meet := dropVertex_edges_meet hcol

/-- **Deleting a redundant vertex does not move the curve.** -/
theorem carrier_deleteLast
    (hcol : P.vertex (-1) ∈ openSegment ℝ (P.vertex (-1 - 1)) (P.vertex 0)) :
    (deleteLast P hcol).carrier = P.carrier := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun j => ?_) (Set.iUnion_subset fun i => ?_)
  · have hjv : j.val + 1 ≤ m + 3 := ZMod.val_lt j
    rcases eq_or_lt_of_le hjv with hj | hj
    · rw [show (deleteLast P hcol).edge j = _ from dropVertex_edge_last hcol hj]
      exact Set.union_subset (edge_subset_carrier _) (edge_subset_carrier _)
    · rw [show (deleteLast P hcol).edge j = _ from dropVertex_edge_of_lt hj]
      exact edge_subset_carrier _
  · by_cases hi : i = -1 ∨ i = -1 - 1
    · -- The two edges at the deleted vertex are both inside the merged one.
      set j : ZMod (m + 3) := ((m + 2 : ℕ) : ZMod (m + 3)) with hjdef
      have hj : j.val + 1 = m + 3 := by rw [hjdef, ZMod.val_cast_of_lt (by omega)]
      have hmerge : (deleteLast P hcol).edge j = P.edge (-1 - 1) ∪ P.edge (-1) :=
        dropVertex_edge_last hcol hj
      refine le_trans ?_ (le_trans (le_of_eq hmerge.symm) (edge_subset_carrier j))
      rcases hi with rfl | rfl
      · exact Set.subset_union_right
      · exact Set.subset_union_left
    · push Not at hi
      obtain ⟨j, hj, hemb⟩ := exists_emb_eq hi.1 hi.2
      have : (deleteLast P hcol).edge j = P.edge i := by
        rw [show (deleteLast P hcol).edge j = _ from dropVertex_edge_of_lt hj, hemb]
      exact le_trans (le_of_eq this.symm) (edge_subset_carrier j)

end Delete

/-! ## Recognising a redundant vertex

The `corner` field is `det ≠ 0` at every vertex. Where it fails the vertex is *interior* to the
segment joining its two neighbours, never an endpoint of it. That is the geometric content of
`edges_meet`: two edges leaving a vertex in the *same* direction would overlap in a
nondegenerate segment, and `edges_meet` would then put a whole segment inside a two-point
set. -/

/-- A nondegenerate segment is not contained in the pair of its own endpoints. -/
theorem exists_mem_segment_ne {a b : Plane} (hab : a ≠ b) :
    ∃ p ∈ segment ℝ a b, p ≠ a ∧ p ≠ b := by
  have hmem : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∈ openSegment ℝ a b :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  refine ⟨_, openSegment_subset_segment ℝ a b hmem, ?_, ?_⟩
  · intro h
    rw [h] at hmem
    exact hab (left_mem_openSegment_iff.1 hmem)
  · intro h
    rw [h] at hmem
    exact hab (right_mem_openSegment_iff.1 hmem)

/-- **Three collinear points meeting only at the shared one are in the order that makes the
middle one interior.** The alternative — the two segments running the same way out of `b` —
makes them overlap in a nondegenerate segment, which the meeting hypothesis forbids. -/
theorem mem_openSegment_of_det_eq_zero' {a b c : Plane} (hab : a ≠ b) (hcb : c ≠ b)
    (hmeet : segment ℝ a b ∩ segment ℝ b c ⊆ {a, b})
    (h : det (a - b) (c - b) = 0) : b ∈ openSegment ℝ a c := by
  have hab' : a - b ≠ 0 := sub_ne_zero.2 hab
  obtain ⟨r, hr⟩ := (det_eq_zero_iff_smul _ _ hab').1 h
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_smul, sub_eq_zero] at hr
    exact hcb hr
  have hcexp : c = b + r • (a - b) := by linear_combination (norm := module) hr
  have hrneg : r < 0 := by
    rcases lt_trichotomy r 0 with hlt | heq | hgt
    · exact hlt
    · exact absurd heq hr0
    exfalso
    -- A short step out of `b` towards `a` is then also a step towards `c`.
    have hμpos : 0 < min 1 r / 2 := by positivity
    set μ : ℝ := min 1 r / 2 with hμdef
    have hμ1 : μ < 1 := by
      have h1 : min 1 r ≤ 1 := min_le_left _ _
      rw [hμdef]; linarith
    have hμler : μ / r < 1 := by
      rw [div_lt_one hgt]
      have h1 : min 1 r ≤ r := min_le_right _ _
      rw [hμdef]; linarith
    have hμr : μ / r * r = μ := div_mul_cancel₀ _ (ne_of_gt hgt)
    have hz₁ : μ • a + (1 - μ) • b ∈ segment ℝ a b :=
      ⟨μ, 1 - μ, hμpos.le, by linarith, by ring, rfl⟩
    have hz₂ : μ • a + (1 - μ) • b ∈ segment ℝ b c := by
      refine ⟨1 - μ / r, μ / r, by linarith, by positivity, by ring, ?_⟩
      have expand : (1 - μ / r) • b + (μ / r) • (b + r • (a - b))
          = (μ / r * r) • a + (1 - μ / r * r) • b := by module
      rw [hcexp, expand, hμr]
    have hmem := hmeet ⟨hz₁, hz₂⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with he | he
    · have hkey : (1 - μ) • (a - b) = 0 := by linear_combination (norm := module) -he
      rcases smul_eq_zero.1 hkey with h' | h'
      · exact (by linarith : (0 : ℝ) < 1 - μ).ne' h'
      · exact hab' h'
    · have hkey : μ • (a - b) = 0 := by linear_combination (norm := module) he
      rcases smul_eq_zero.1 hkey with h' | h'
      · exact hμpos.ne' h'
      · exact hab' h'
  -- Opposite directions: the vertex is a strict convex combination of its neighbours.
  have hden : (0 : ℝ) < 1 - r := by linarith
  refine ⟨-r / (1 - r), 1 / (1 - r), div_pos (by linarith) hden, div_pos one_pos hden,
    by field_simp; ring, ?_⟩
  have expand : (-r / (1 - r)) • a + (1 / (1 - r)) • (b + r • (a - b))
      = (-r / (1 - r) + 1 / (1 - r) * r) • a + (1 / (1 - r) - 1 / (1 - r) * r) • b := by module
  rw [hcexp, expand, show -r / (1 - r) + 1 / (1 - r) * r = 0 by field_simp; ring,
    show (1 : ℝ) / (1 - r) - 1 / (1 - r) * r = 1 by field_simp, zero_smul, one_smul, zero_add]

variable {m : ℕ} {P : PrePolygon m}

/-- **A redundant vertex is interior to the segment joining its neighbours.** -/
theorem mem_openSegment_of_det_eq_zero (i : ZMod (m + 3))
    (h : det (P.vertex (i - 1) - P.vertex i) (P.vertex (i + 1) - P.vertex i) = 0) :
    P.vertex i ∈ openSegment ℝ (P.vertex (i - 1)) (P.vertex (i + 1)) := by
  have hpred : i - 1 + 1 = i := sub_add_cancel i 1
  have hne : i - 1 ≠ i := fun he =>
    ClosedPolygon.succ_ne_self (i - 1) (by rw [hpred]; exact he.symm)
  have hmeet := P.edges_meet (i - 1) i hne
  rw [hpred] at hmeet
  exact mem_openSegment_of_det_eq_zero' (fun he => hne (P.vertex_inj he))
    (fun he => ClosedPolygon.succ_ne_self i (P.vertex_inj he)) hmeet h

/-! ## Normalization

Delete redundant vertices until none is left. Each deletion shortens the list by one, and the
list can never shrink below three vertices: a triangle with a redundant vertex would have one
edge inside another, which `edges_meet` forbids. -/

/-- A three-vertex polygon has no redundant vertex: were the last one interior to the segment
joining the other two, the edge before it would lie inside the edge opposite it. -/
theorem not_collinear_triangle (P : PrePolygon 0) :
    P.vertex (-1) ∉ openSegment ℝ (P.vertex (-1 - 1)) (P.vertex 0) := by
  intro hcol
  have e1 : (-1 - 1 : ZMod (0 + 3)) + 1 = -1 := by decide
  have e2 : (-1 : ZMod (0 + 3)) ≠ -1 - 1 := by decide
  have hsplit : segment ℝ (P.vertex (-1 - 1)) (P.vertex 0)
      = segment ℝ (P.vertex (-1 - 1)) (P.vertex (-1)) ∪ segment ℝ (P.vertex (-1)) (P.vertex 0) :=
    segment_split (openSegment_subset_segment ℝ _ _ hcol)
  -- The edge before the redundant vertex sits inside the edge opposite it.
  have hsub : P.edge (-1 - 1) ⊆ P.edge (-1 - 1 - 1) := by
    have e3 : (-1 - 1 - 1 : ZMod (0 + 3)) = 0 := by decide
    have e4 : (0 : ZMod (0 + 3)) + 1 = -1 - 1 := by decide
    rw [edge, edge, e1, e3, e4, segment_symm ℝ (P.vertex 0) (P.vertex (-1 - 1)), hsplit]
    exact Set.subset_union_left
  obtain ⟨p, hp, hp1, hp2⟩ := exists_mem_segment_ne (P.vertex_ne_succ (-1 - 1))
  rcases P.edges_meet (-1 - 1) (-1 - 1 - 1) (by decide) ⟨hp, hsub hp⟩ with h | h
  exacts [hp1 h, hp2 h]

/-- **Every `PrePolygon` normalizes to a `ClosedPolygon` with the same carrier.** This is the
blueprint's "delete redundant vertices at which two consecutive edges are collinear", run to
completion; the induction is on the number of vertices, which each deletion lowers by one. -/
theorem exists_closedPolygon_of_prePolygon :
    ∀ (m : ℕ) (P : PrePolygon m), ∃ (m' : ℕ) (P' : ClosedPolygon m'), P'.carrier = P.carrier := by
  intro m
  induction m with
  | zero =>
    intro P
    by_cases hc : ∀ i : ZMod (0 + 3),
        det (P.vertex (i - 1) - P.vertex i) (P.vertex (i + 1) - P.vertex i) ≠ 0
    · exact ⟨0, ⟨P.vertex, P.vertex_inj, P.edges_meet, hc⟩, rfl⟩
    · push Not at hc
      obtain ⟨i, hi⟩ := hc
      refine absurd ?_ (not_collinear_triangle (P.rotate (i + 1)))
      have e1 : i + 1 + (-1 : ZMod (0 + 3)) = i := by ring
      have e2 : i + 1 + (-1 - 1 : ZMod (0 + 3)) = i - 1 := by ring
      have e3 : i + 1 + (0 : ZMod (0 + 3)) = i + 1 := by ring
      rw [rotate_vertex, rotate_vertex, rotate_vertex, e1, e2, e3]
      exact mem_openSegment_of_det_eq_zero i hi
  | succ m ih =>
    intro P
    by_cases hc : ∀ i : ZMod (m + 1 + 3),
        det (P.vertex (i - 1) - P.vertex i) (P.vertex (i + 1) - P.vertex i) ≠ 0
    · exact ⟨m + 1, ⟨P.vertex, P.vertex_inj, P.edges_meet, hc⟩, rfl⟩
    · push Not at hc
      obtain ⟨i, hi⟩ := hc
      have hcol : (P.rotate (i + 1)).vertex (-1) ∈
          openSegment ℝ ((P.rotate (i + 1)).vertex (-1 - 1)) ((P.rotate (i + 1)).vertex 0) := by
        have e1 : i + 1 + (-1 : ZMod (m + 1 + 3)) = i := by ring
        have e2 : i + 1 + (-1 - 1 : ZMod (m + 1 + 3)) = i - 1 := by ring
        have e3 : i + 1 + (0 : ZMod (m + 1 + 3)) = i + 1 := by ring
        rw [rotate_vertex, rotate_vertex, rotate_vertex, e1, e2, e3]
        exact mem_openSegment_of_det_eq_zero i hi
      obtain ⟨m', P', hP'⟩ := ih (deleteLast (P.rotate (i + 1)) hcol)
      exact ⟨m', P', by rw [hP', carrier_deleteLast, carrier_rotate]⟩

/-- Assembling a cyclic vertex family into a `PrePolygon`. The index type is `ZMod n` for an
`n` known only to be at least three, which is what `PrePolygon` asks for after `n` is written
`m + 3`. -/
theorem exists_prePolygon {n : ℕ} (hn : 3 ≤ n) (w : ZMod n → Plane) (hinj : Function.Injective w)
    (hmeet : ∀ i j : ZMod n, i ≠ j →
      segment ℝ (w i) (w (i + 1)) ∩ segment ℝ (w j) (w (j + 1)) ⊆ {w i, w (i + 1)}) :
    ∃ (m : ℕ) (P : PrePolygon m), P.carrier = ⋃ i, segment ℝ (w i) (w (i + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact ⟨m, ⟨w, hinj, hmeet⟩, rfl⟩

end PrePolygon

/-! ## Clean pieces

The overlay of `Schoenflies/OverlayGraph.lean`, stripped of the graph. All that is wanted from
it is a finite list of segments occupying the curve whose interiors are pairwise disjoint and
none of whose ends is interior to any of them — the geometric content of `lem:polygonal-overlay`
with the combinatorics left out. -/

/-- A finite list of segments presenting a polygonal set as a plane graph would: occupying it,
nondegenerate, with pairwise disjoint interiors, and with no end interior to any piece. -/
structure IsClean (Q : List Piece) (C : Set Plane) : Prop where
  /-- The pieces occupy the set. -/
  cover_eq : cover Q = C
  /-- No piece is a point. -/
  nondeg : ∀ R ∈ Q, R.Nondeg
  /-- No end of any piece is interior to any piece. -/
  ends : ∀ R ∈ Q, ∀ S ∈ Q, ∀ z, (z = R.1 ∨ z = R.2) → z ∉ S.interior
  /-- Distinct pieces have disjoint interiors. -/
  interiors : ∀ R ∈ Q, ∀ S ∈ Q, R ≠ S → ∀ x ∈ R.interior, x ∉ S.interior

/-- **Every polygonal set with two points in it has a clean presentation**, and any finite list
of points of it may be required to be among the ends. Lengthening the cut list is free: both
`EndsAreCut` and `MeetsAreCut` only ask that certain points *occur* in it. -/
theorem exists_isClean {C : Set Plane} (hC : IsPolygonal C) {a b : Plane} (ha : a ∈ C)
    (hb : b ∈ C) (hab : a ≠ b) (extra : List Plane) :
    ∃ Q : List Piece, IsClean Q C ∧ ∀ p ∈ extra, p ∈ C → ∃ R ∈ Q, p = R.1 ∨ p = R.2 := by
  obtain ⟨vs, rfl⟩ := hC
  have hnd : ∀ P ∈ segsOf vs, P.Nondeg := segsOf_nondeg vs
  have hcov : cover (segsOf vs) = poly vs := cover_segsOf_eq ha hb hab
  obtain ⟨pts, hEnds, hMeets⟩ := exists_cut_points (segsOf vs)
  refine ⟨overlayPieces (segsOf vs) (pts ++ extra), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [overlayPieces_cover, hcov]
  · exact overlayPieces_nondeg _ hnd
  · intro R hR S hS z hz
    exact overlayPieces_avoids hnd z
      (overlayPieces_ends_cut (fun P hP y hy => List.mem_append_left _ (hEnds P hP y hy)) R hR z hz)
      S hS
  · intro R hR S hS hRS x hx
    refine overlayPieces_disjoint_interiors hnd
      (fun P hP y hy => List.mem_append_left _ (hEnds P hP y hy)) (fun P hP Q hQ hPQ hne => ?_)
      hR hS hRS hx
    obtain ⟨u, v, huv, hu, hv⟩ := hMeets P hP Q hQ hPQ hne
    exact ⟨u, v, huv, List.mem_append_left _ hu, List.mem_append_left _ hv⟩
  · -- A required point lies on some piece and is interior to none, hence is an end of one.
    intro p hp hpC
    have hpts : p ∈ pts ++ extra := List.mem_append_right _ hp
    have hpcov : p ∈ cover (overlayPieces (segsOf vs) (pts ++ extra)) := by
      rw [overlayPieces_cover, hcov]; exact hpC
    obtain ⟨R, hR, hpR⟩ := ClosedPolygon.exists_of_mem_cover hpcov
    refine ⟨R, hR, ?_⟩
    by_contra hcon
    push Not at hcon
    exact overlayPieces_avoids hnd p hpts R hR
      (mem_openSegment_of_ne_left_right (Ne.symm hcon.1) (Ne.symm hcon.2) hpR)

/-- A point of a piece is interior to it or one of its ends. -/
theorem mem_interior_or_end {R : Piece} {x : Plane} (hx : x ∈ R.seg) :
    x ∈ R.interior ∨ x = R.1 ∨ x = R.2 := by
  by_cases hcon : x = R.1 ∨ x = R.2
  · exact Or.inr hcon
  · push Not at hcon
    exact Or.inl (mem_openSegment_of_ne_left_right (Ne.symm hcon.1) (Ne.symm hcon.2) hx)

/-- The open set that isolates one piece from the others: the union of the balls in which the
curve is that piece alone. -/
def nearPiece (C : Set Plane) (R : Piece) : Set Plane :=
  {y | ∃ x ∈ R.interior, ∃ r > 0, y ∈ ball x r ∧ ball x r ∩ C ⊆ R.seg}

theorem isOpen_nearPiece {C : Set Plane} {R : Piece} : IsOpen (nearPiece C R) := by
  rw [isOpen_iff_forall_mem_open]
  rintro y ⟨x, hx, r, hr, hyb, hsub⟩
  exact ⟨ball x r, fun z hz => ⟨x, hx, r, hr, hz, hsub⟩, isOpen_ball, hyb⟩

namespace IsClean

variable {Q : List Piece} {C : Set Plane} {R S : Piece} {x : Plane} (h : IsClean Q C)
include h

/-- **Two distinct clean pieces meet only at ends of the first.** This is `edges_meet`, before
the pieces have been put in cyclic order. -/
theorem seg_inter_subset (hR : R ∈ Q) (hS : S ∈ Q) (hRS : R ≠ S) :
    R.seg ∩ S.seg ⊆ {R.1, R.2} := by
  rintro z ⟨hzR, hzS⟩
  rcases mem_interior_or_end hzR with hz | hz
  · exfalso
    rcases mem_interior_or_end hzS with hz' | hz'
    · exact h.interiors R hR S hS hRS z hz hz'
    · exact h.ends S hS R hR z hz' hz
  · exact hz

theorem seg_subset (hR : R ∈ Q) : R.seg ⊆ C := by
  rw [← h.cover_eq]
  exact fun z hz => mem_cover hR hz

theorem endSet_subset : endSet Q ⊆ C := by
  rintro z ⟨R, hR, hz⟩
  rcases hz with rfl | rfl
  exacts [h.seg_subset hR (left_mem_segment ℝ _ _), h.seg_subset hR (right_mem_segment ℝ _ _)]

theorem mem_cover_of_mem (hz : x ∈ C) : x ∈ cover Q := by rw [h.cover_eq]; exact hz

/-- **The curve minus the ends is the disjoint union of the piece interiors.** -/
theorem diff_endSet_eq : C \ endSet Q = ⋃ R ∈ Q, R.interior := by
  refine Set.Subset.antisymm (fun z hz => ?_) (fun z hz => ?_)
  · obtain ⟨R, hR, hzR⟩ := ClosedPolygon.exists_of_mem_cover (h.mem_cover_of_mem hz.1)
    refine Set.mem_iUnion₂.2 ⟨R, hR, ?_⟩
    rcases mem_interior_or_end hzR with hz' | hz'
    · exact hz'
    · exact absurd (show z ∈ endSet Q from ⟨R, hR, hz'⟩) hz.2
  · obtain ⟨R, hR, hzR⟩ := Set.mem_iUnion₂.1 hz
    exact ⟨h.seg_subset hR (openSegment_subset_segment ℝ _ _ hzR),
      fun ⟨S, hS, hz'⟩ => h.ends S hS R hR z hz' hzR⟩

/-- **Near an interior point the curve is that piece alone.** The other pieces are finitely many
closed sets missing the point: interior points are not shared, and an end of another piece
cannot be interior to this one. -/
theorem exists_ball_subset_seg (hR : R ∈ Q) (hx : x ∈ R.interior) :
    ∃ r > 0, ball x r ∩ C ⊆ R.seg := by
  have hmiss : ∀ S ∈ Q, S ≠ R → x ∉ S.seg := by
    intro S hS hSR hxS
    rcases mem_interior_or_end hxS with hz | hz
    · exact h.interiors S hS R hR hSR x hz hx
    · exact h.ends S hS R hR x hz hx
  obtain ⟨r, hr, hball⟩ := exists_pos_forall_of_finite
    (S := {S : Piece | S ∈ Q ∧ S ≠ R}) (Q.finite_toSet.subset fun _ hS => hS.1)
    (P := fun S ε => ∀ y ∈ ball x ε, y ∉ S.seg)
    (fun _ _ _ _ hδε hP y hy => hP y (ball_subset_ball hδε hy))
    (fun S hS => by
      obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1
        (isCompact_segment S.1 S.2).isClosed.isOpen_compl x (hmiss S hS.1 hS.2)
      exact ⟨ρ, hρ, fun y hy => hsub hy⟩)
  refine ⟨r, hr, ?_⟩
  rintro z ⟨hzb, hzC⟩
  obtain ⟨S, hS, hzS⟩ := ClosedPolygon.exists_of_mem_cover (h.mem_cover_of_mem hzC)
  by_cases hSR : S = R
  · exact hSR ▸ hzS
  · exact absurd hzS (hball S ⟨hS, hSR⟩ z hzb)

theorem interior_subset_nearPiece (hR : R ∈ Q) : R.interior ⊆ nearPiece C R := by
  intro y hy
  obtain ⟨r, hr, hsub⟩ := h.exists_ball_subset_seg hR hy
  exact ⟨y, hy, r, hr, mem_ball_self hr, hsub⟩

omit h in
theorem nearPiece_inter_diff (hR : R ∈ Q) : nearPiece C R ∩ (C \ endSet Q) ⊆ R.interior := by
  rintro z ⟨⟨y, hy, r, hr, hzb, hsub⟩, hzC, hzV⟩
  rcases mem_interior_or_end (hsub ⟨hzb, hzC⟩) with hz | hz
  · exact hz
  · exact absurd (show z ∈ endSet Q from ⟨R, hR, hz⟩) hzV

/-- **A connected piece of the curve away from the ends lies inside a single piece.** The
`nearPiece` sets are honest open sets of the plane that trace out the pieces on the curve, so
`IsPreconnected` can be applied to them directly. -/
theorem preconnected_subset_interior {A : Set Plane} (hA : IsPreconnected A) (hA0 : A.Nonempty)
    (hAsub : A ⊆ C \ endSet Q) : ∃ R ∈ Q, A ⊆ R.interior := by
  obtain ⟨x₀, hx₀⟩ := hA0
  have hAint : A ⊆ ⋃ R ∈ Q, R.interior := by rw [← h.diff_endSet_eq]; exact hAsub
  obtain ⟨R, hR, hx₀R⟩ := Set.mem_iUnion₂.1 (hAint hx₀)
  refine ⟨R, hR, ?_⟩
  set W : Set Plane := ⋃ S ∈ {S : Piece | S ∈ Q ∧ S ≠ R}, nearPiece C S with hW
  have hWopen : IsOpen W := isOpen_biUnion fun _ _ => isOpen_nearPiece
  have hcover : A ⊆ nearPiece C R ∪ W := by
    intro z hz
    obtain ⟨S, hS, hzS⟩ := Set.mem_iUnion₂.1 (hAint hz)
    by_cases hSR : S = R
    · exact Or.inl (h.interior_subset_nearPiece hR (hSR ▸ hzS))
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨S, ⟨hS, hSR⟩, h.interior_subset_nearPiece hS hzS⟩)
  have hempty : ¬ (A ∩ (nearPiece C R ∩ W)).Nonempty := by
    rintro ⟨z, hzA, hzR, hzW⟩
    obtain ⟨S, hS, hzS⟩ := Set.mem_iUnion₂.1 hzW
    exact h.interiors R hR S hS.1 (Ne.symm hS.2) z (nearPiece_inter_diff hR ⟨hzR, hAsub hzA⟩)
      (nearPiece_inter_diff hS.1 ⟨hzS, hAsub hzA⟩)
  have hnotW : ¬ (A ∩ W).Nonempty := fun hv =>
    hempty (hA _ _ isOpen_nearPiece hWopen hcover ⟨x₀, hx₀, h.interior_subset_nearPiece hR hx₀R⟩ hv)
  intro z hz
  refine nearPiece_inter_diff hR ⟨?_, hAsub hz⟩
  exact (hcover hz).resolve_right fun hzW => hnotW ⟨z, hz, hzW⟩

end IsClean

/-! ## The gaps between the parameters

The loop's parameters at which it visits an end of a piece form a finite subset of `[0, 1)`
containing `0`. Listed in increasing order they cut `[0, 1)` into gaps, one per piece; the last
gap runs to `1`, where the loop closes. This section is pure order theory on `ℝ`. -/

section Gaps

variable {n : ℕ} {T : Finset ℝ} (hcard : T.card = n)

/-- The `i`-th parameter, in increasing order. -/
noncomputable def par (T : Finset ℝ) (hcard : T.card = n) (i : Fin n) : ℝ :=
  T.orderEmbOfFin hcard i

/-- The right end of the `i`-th gap: the next parameter, or `1` for the last gap. -/
noncomputable def parNext (T : Finset ℝ) (hcard : T.card = n) (i : Fin n) : ℝ :=
  if h : (i : ℕ) + 1 < n then T.orderEmbOfFin hcard ⟨(i : ℕ) + 1, h⟩ else 1

theorem par_mem (i : Fin n) : par T hcard i ∈ T := T.orderEmbOfFin_mem hcard i

theorem par_lt_par {i j : Fin n} (h : i < j) : par T hcard i < par T hcard j :=
  (T.orderEmbOfFin hcard).strictMono h

theorem par_lt_iff {i j : Fin n} : par T hcard i < par T hcard j ↔ i < j :=
  (T.orderEmbOfFin hcard).lt_iff_lt

theorem par_le_par {i j : Fin n} (h : i ≤ j) : par T hcard i ≤ par T hcard j :=
  (T.orderEmbOfFin hcard).monotone h

theorem exists_par_eq {s : ℝ} (hs : s ∈ T) : ∃ i : Fin n, par T hcard i = s := by
  have := T.range_orderEmbOfFin hcard
  rw [Set.ext_iff] at this
  exact (this s).2 hs

variable (hT : ∀ s ∈ T, s ∈ Ico (0 : ℝ) 1) (h0 : (0 : ℝ) ∈ T)
include hcard hT h0

omit hT in
theorem par_card_pos : 0 < n := by
  rw [← hcard]
  exact Finset.card_pos.2 ⟨0, h0⟩

/-- The first parameter is `0`: the loop is at a vertex when it starts. -/
theorem par_zero : par T hcard ⟨0, par_card_pos hcard h0⟩ = 0 := by
  rw [par, Finset.orderEmbOfFin_zero hcard (par_card_pos hcard h0)]
  exact le_antisymm (Finset.min'_le _ _ h0)
    (Finset.le_min' _ _ _ fun s hs => (hT s hs).1)

omit h0 in
theorem parNext_le_one (i : Fin n) : parNext T hcard i ≤ 1 := by
  rw [parNext]
  split_ifs with hi
  · exact le_of_lt (hT _ (T.orderEmbOfFin_mem hcard _)).2
  · exact le_refl 1

omit h0 in
theorem par_lt_parNext (i : Fin n) : par T hcard i < parNext T hcard i := by
  rw [parNext]
  split_ifs with hi
  · exact par_lt_par hcard (by exact Fin.mk_lt_mk.2 (Nat.lt_succ_self _) : i < ⟨(i : ℕ) + 1, hi⟩)
  · exact (hT _ (par_mem hcard i)).2

omit hT h0 in
/-- No parameter lies strictly inside a gap. -/
theorem notMem_of_mem_gap {i : Fin n} {s : ℝ} (hs : s ∈ Ioo (par T hcard i) (parNext T hcard i)) :
    s ∉ T := by
  intro hsT
  obtain ⟨j, rfl⟩ := exists_par_eq hcard hsT
  have hij : i < j := (par_lt_iff hcard).1 hs.1
  rw [parNext] at hs
  split_ifs at hs with hi
  · exact absurd hs.2 (not_lt.2 (par_le_par hcard (by exact Fin.mk_le_of_le_val hij)))
  · exact absurd j.isLt (by omega)

omit hT h0 in
/-- Distinct gaps are disjoint. -/
theorem gap_disjoint {i j : Fin n} (hij : i ≠ j) :
    Disjoint (Ioo (par T hcard i) (parNext T hcard i))
      (Ioo (par T hcard j) (parNext T hcard j)) := by
  -- One of the two comes first; its right end is at most the other's left end.
  have key : ∀ a b : Fin n, a < b → parNext T hcard a ≤ par T hcard b := by
    intro a b hab
    rw [parNext]
    split_ifs with ha
    · exact par_le_par hcard (Fin.mk_le_of_le_val hab)
    · exact absurd b.isLt (by omega)
  rw [Set.disjoint_left]
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact fun x hx hx' => absurd (lt_of_lt_of_le hx.2 (key i j hlt)) (not_lt.2 hx'.1.le)
  · exact fun x hx hx' => absurd (lt_of_lt_of_le hx'.2 (key j i hlt)) (not_lt.2 hx.1.le)

omit h0 in
theorem gap_subset_Ico (i : Fin n) :
    Ioo (par T hcard i) (parNext T hcard i) ⊆ Ico (0 : ℝ) 1 := fun _ hs =>
  ⟨le_of_lt (lt_of_le_of_lt (hT _ (par_mem hcard i)).1 hs.1),
    lt_of_lt_of_le hs.2 (parNext_le_one hcard hT i)⟩

omit h0 in
theorem gapClosure_subset_I (i : Fin n) :
    Icc (par T hcard i) (parNext T hcard i) ⊆ I := by
  intro s hs
  exact ⟨le_trans (hT _ (par_mem hcard i)).1 hs.1, le_trans hs.2 (parNext_le_one hcard hT i)⟩

/-- **The gaps cover `[0, 1)` minus the parameters.** The gap containing `s` starts at the
largest parameter below `s`. -/
theorem exists_mem_gap {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (hsT : s ∉ T) :
    ∃ i : Fin n, s ∈ Ioo (par T hcard i) (parNext T hcard i) := by
  classical
  have hn : 0 < n := par_card_pos hcard h0
  -- The gap containing `s` starts at the largest parameter below it.
  obtain ⟨i₀, hi₀le, hi₀max⟩ : ∃ i₀ : Fin n, par T hcard i₀ ≤ s ∧
      ∀ j : Fin n, par T hcard j ≤ s → j ≤ i₀ := by
    have hSne : (Finset.univ.filter fun i : Fin n => par T hcard i ≤ s).Nonempty :=
      ⟨⟨0, hn⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        by rw [par_zero hcard hT h0]; exact hs.1⟩⟩
    exact ⟨_, (Finset.mem_filter.1 (Finset.max'_mem _ hSne)).2,
      fun j hj => Finset.le_max' _ j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)⟩
  refine ⟨i₀, lt_of_le_of_ne hi₀le fun he => hsT (he ▸ par_mem hcard _), ?_⟩
  rw [parNext]
  split_ifs with hi
  · by_contra hcon
    push Not at hcon
    exact absurd (hi₀max ⟨(i₀ : ℕ) + 1, hi⟩ hcon)
      (not_le.2 (Fin.lt_def.2 (Nat.lt_succ_self _)))
  · exact hs.2

end Gaps

/-- A closed interval is its interior together with its two ends. -/
theorem Icc_eq_Ioo_union_ends {a b : ℝ} (hab : a ≤ b) : Icc a b = Ioo a b ∪ {a, b} := by
  ext x
  simp only [mem_Icc, mem_union, mem_Ioo, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    rcases eq_or_lt_of_le h1 with rfl | h1'
    · exact Or.inr (Or.inl rfl)
    · rcases eq_or_lt_of_le h2 with rfl | h2'
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl ⟨h1', h2'⟩
  · rintro (⟨h1, h2⟩ | rfl | rfl)
    · exact ⟨h1.le, h2.le⟩
    · exact ⟨le_refl _, hab⟩
    · exact ⟨hab, le_refl _⟩

/-- Two points of a nondegenerate pair, each known to be one of two given points, exhaust
them. -/
theorem pair_eq_of_mem_pair {a b p q : Plane} (hab : a ≠ b) (ha : a = p ∨ a = q)
    (hb : b = p ∨ b = q) : (a = p ∧ b = q) ∨ (a = q ∧ b = p) := by
  rcases ha with rfl | rfl
  · rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact Or.inl ⟨rfl, rfl⟩
  · rcases hb with rfl | rfl
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hab

/-- The successor in `ZMod n`, read as a numeral below `n`. -/
theorem zmod_val_succ {n : ℕ} (hn : 1 < n) (j : ZMod n) :
    (j + 1).val = if j.val + 1 < n then j.val + 1 else 0 := by
  haveI : NeZero n := ⟨by omega⟩
  have h1 : (1 : ZMod n).val = 1 := by
    rw [show (1 : ZMod n) = ((1 : ℕ) : ZMod n) by norm_num]
    exact ZMod.val_cast_of_lt hn
  rw [ZMod.val_add, h1]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have hj : j.val + 1 = n := by have := ZMod.val_lt j; omega
    rw [hj, Nat.mod_self]

/-! ## From a clean presentation to a cyclic vertex list

The loop reaches an end of a piece at finitely many parameters. Between two consecutive ones it
runs through one whole piece interior — the gap image is connected and misses the ends, so it
lies in one interior; and the interior, being connected and covered by the closed gap images,
lies in that one gap. So the ends, listed in the order the loop reaches them, are the cyclic
vertex list of a `PrePolygon` whose edges are the pieces. -/

/-- **A polygonal Jordan curve is the carrier of a cyclic vertex list.** -/
theorem exists_prePolygon_of_isJordanCurve {C : Set Plane} (hJ : IsJordanCurve C)
    (hP : IsPolygonal C) : ∃ (m : ℕ) (P : PrePolygon m), P.carrier = C := by
  classical
  obtain ⟨f, hf, hfC⟩ := hJ
  -- Two distinct points of `C`, so that the clean presentation does not collapse.
  have hmemC : ∀ s ∈ I, f s ∈ C := fun s hs => hfC ▸ ⟨s, hs, rfl⟩
  have h0C : f 0 ∈ C := hmemC 0 zero_mem_I
  have hhC : f (1 / 2) ∈ C := hmemC _ ⟨by norm_num, by norm_num⟩
  have hne : f 0 ≠ f (1 / 2) := fun he =>
    absurd (hf.injOn ⟨le_refl 0, by norm_num⟩ ⟨by norm_num, by norm_num⟩ he) (by norm_num)
  obtain ⟨Q, hQ, hextra⟩ := exists_isClean hP h0C hhC hne [f 0]
  obtain ⟨R₀, hR₀, hR₀end⟩ := hextra (f 0) (List.mem_singleton_self _) h0C
  have hV₀ : f 0 ∈ endSet Q := ⟨R₀, hR₀, hR₀end⟩
  -- Every point of the curve is reached before the loop closes.
  have hsurj : ∀ z ∈ C, ∃ s ∈ Ico (0 : ℝ) 1, f s = z := by
    intro z hz
    rw [← hfC] at hz
    obtain ⟨s, hs, rfl⟩ := hz
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · exact ⟨0, ⟨le_refl 0, by norm_num⟩, hf.closes⟩
    · exact ⟨s, ⟨hs.1, hlt⟩, rfl⟩
  -- The parameters at which the loop is at an end of a piece.
  have hTfin : {t : ℝ | t ∈ Ico (0 : ℝ) 1 ∧ f t ∈ endSet Q}.Finite := by
    refine Set.Finite.of_finite_image (f := f) ((finite_endSet Q).subset ?_)
      (hf.injOn.mono fun t ht => ht.1)
    rintro x ⟨t, ht, rfl⟩
    exact ht.2
  obtain ⟨n, hcard⟩ : ∃ n, hTfin.toFinset.card = n := ⟨_, rfl⟩
  set TF : Finset ℝ := hTfin.toFinset with hTFdef
  have hmemTF : ∀ t : ℝ, t ∈ TF ↔ (t ∈ Ico (0 : ℝ) 1 ∧ f t ∈ endSet Q) := by
    intro t; rw [hTFdef, Set.Finite.mem_toFinset]; exact Iff.rfl
  have hTle : ∀ s ∈ TF, s ∈ Ico (0 : ℝ) 1 := fun s hs => ((hmemTF s).1 hs).1
  have h0TF : (0 : ℝ) ∈ TF := (hmemTF 0).2 ⟨⟨le_refl 0, by norm_num⟩, hV₀⟩
  set tp : Fin n → ℝ := par TF hcard with htp
  set nx : Fin n → ℝ := parNext TF hcard with hnx
  -- Both ends of every gap are ends of pieces.
  have htpV : ∀ i : Fin n, f (tp i) ∈ endSet Q := fun i =>
    ((hmemTF _).1 (par_mem hcard i)).2
  have hnxV : ∀ i : Fin n, f (nx i) ∈ endSet Q := by
    intro i
    rw [hnx, parNext]
    split_ifs with hi
    · exact ((hmemTF _).1 (Finset.orderEmbOfFin_mem _ _ _)).2
    · rw [← hf.closes]; exact hV₀
  have hlt : ∀ i : Fin n, tp i < nx i := fun i => par_lt_parNext hcard hTle i
  have hIcc : ∀ i : Fin n, Icc (tp i) (nx i) ⊆ I := fun i => gapClosure_subset_I hcard hTle i
  have hIoo : ∀ i : Fin n, Ioo (tp i) (nx i) ⊆ Ico (0 : ℝ) 1 := fun i =>
    gap_subset_Ico hcard hTle i
  set G : Fin n → Set Plane := fun i => f '' Ioo (tp i) (nx i) with hG
  set Z : Fin n → Set Plane := fun i => f '' Icc (tp i) (nx i) with hZ
  have hGne : ∀ i, (G i).Nonempty := fun i =>
    ((Set.nonempty_Ioo.2 (hlt i)).image f)
  have hGconn : ∀ i, IsPreconnected (G i) := fun i =>
    isPreconnected_Ioo.image f (hf.continuousOn.mono (fun s hs => hIcc i (Ioo_subset_Icc_self hs)))
  have hGdiff : ∀ i, G i ⊆ C \ endSet Q := by
    rintro i z ⟨s, hs, rfl⟩
    refine ⟨hmemC s (hIcc i (Ioo_subset_Icc_self hs)), fun hzV => ?_⟩
    exact notMem_of_mem_gap hcard hs ((hmemTF s).2 ⟨hIoo i hs, hzV⟩)
  have hZcompact : ∀ i, IsCompact (Z i) := fun i =>
    isCompact_image_of_subset_I hf.continuousOn (hIcc i) isClosed_Icc
  have hZeq : ∀ i, Z i = G i ∪ {f (tp i), f (nx i)} := by
    intro i
    simp only [hZ, hG]
    rw [Icc_eq_Ioo_union_ends (hlt i).le, Set.image_union, Set.image_pair]
  have hZdiff : ∀ i, Z i ∩ (C \ endSet Q) = G i := by
    intro i
    refine Set.Subset.antisymm ?_ (fun z hz => ⟨(hZeq i) ▸ Or.inl hz, hGdiff i hz⟩)
    rintro z ⟨hzZ, hzC, hzV⟩
    rcases (hZeq i) ▸ hzZ with hz | hz
    · exact hz
    · rcases hz with rfl | rfl
      exacts [absurd (htpV i) hzV, absurd (hnxV i) hzV]
  have hGdisj : ∀ i j : Fin n, i ≠ j → G i ∩ G j = ∅ := by
    intro i j hij
    refine Set.eq_empty_of_forall_notMem ?_
    rintro z ⟨⟨s, hs, rfl⟩, t, ht, hts⟩
    have := hf.injOn (hIoo j ht) (hIoo i hs) hts
    exact Set.disjoint_left.1 (gap_disjoint hcard hij) hs (this ▸ ht)
  -- The gaps cover the curve away from the ends of the pieces.
  have hcov : (⋃ i, G i) = C \ endSet Q := by
    refine Set.Subset.antisymm (Set.iUnion_subset hGdiff) (fun z hz => ?_)
    obtain ⟨s, hs, rfl⟩ := hsurj z hz.1
    obtain ⟨i, hi⟩ := exists_mem_gap hcard hTle h0TF hs
      (fun hsT => hz.2 ((hmemTF s).1 hsT).2)
    exact Set.mem_iUnion.2 ⟨i, ⟨s, hi, rfl⟩⟩
  -- Each gap image lies in one piece interior.
  have hchoose : ∀ i, ∃ R ∈ Q, G i ⊆ R.interior := fun i =>
    hQ.preconnected_subset_interior (hGconn i) (hGne i) (hGdiff i)
  choose pc hpcQ hpcsub using hchoose
  -- And is the whole of it: the interior is connected and covered by the closed gap images.
  have hpceq : ∀ i, (pc i).interior = G i := by
    intro i
    refine Set.Subset.antisymm ?_ (hpcsub i)
    set W : Set Plane := ⋃ j ∈ ({i}ᶜ : Set (Fin n)), Z j with hW
    have hWclosed : IsClosed W :=
      Set.Finite.isClosed_biUnion (Set.toFinite _) fun j _ => (hZcompact j).isClosed
    have hAdiff : (pc i).interior ⊆ C \ endSet Q := by
      rw [hQ.diff_endSet_eq]
      exact fun z hz => Set.mem_iUnion₂.2 ⟨pc i, hpcQ i, hz⟩
    have hAZ : (pc i).interior ⊆ Z i ∪ W := by
      intro z hz
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcov.symm ▸ hAdiff hz)
      by_cases hji : j = i
      · exact Or.inl ((hZeq i) ▸ Or.inl (hji ▸ hj))
      · exact Or.inr (Set.mem_iUnion₂.2 ⟨j, hji, (hZeq j) ▸ Or.inl hj⟩)
    have hGW : ∀ z ∈ G i, z ∉ W := by
      intro z hz hzW
      obtain ⟨j, hji, hzj⟩ := Set.mem_iUnion₂.1 hzW
      have : z ∈ G j := (hZdiff j) ▸ ⟨hzj, hGdiff i hz⟩
      exact Set.eq_empty_iff_forall_notMem.1 (hGdisj i j (Ne.symm hji)) z ⟨hz, this⟩
    have hcover2 : (pc i).interior ⊆ Wᶜ ∪ (Z i)ᶜ := by
      intro z hz
      by_cases hzW : z ∈ W
      · refine Or.inr fun hzZ => ?_
        exact hGW z ((hZdiff i) ▸ ⟨hzZ, hAdiff hz⟩) hzW
      · exact Or.inl hzW
    have hnone : ¬ ((pc i).interior ∩ (Wᶜ ∩ (Z i)ᶜ)).Nonempty := by
      rintro ⟨z, hz, hzW, hzZ⟩
      rcases hAZ hz with h | h
      exacts [hzZ h, hzW h]
    have hconv : IsPreconnected ((pc i).interior) :=
      (convex_openSegment _ _).isPreconnected
    obtain ⟨z₀, hz₀⟩ := hGne i
    have hAu : ((pc i).interior ∩ Wᶜ).Nonempty := ⟨z₀, hpcsub i hz₀, hGW z₀ hz₀⟩
    have hnotv : ¬ ((pc i).interior ∩ (Z i)ᶜ).Nonempty := fun hv =>
      hnone (hconv _ _ hWclosed.isOpen_compl (hZcompact i).isClosed.isOpen_compl hcover2 hAu hv)
    intro z hz
    have hzZ : z ∈ Z i := by
      by_contra hzZ
      exact hnotv ⟨z, hz, hzZ⟩
    exact (hZdiff i) ▸ ⟨hzZ, hAdiff hz⟩
  -- The correspondence between gaps and pieces is a bijection.
  have hpcinj : Function.Injective pc := by
    intro i j hij
    by_contra hne'
    obtain ⟨z, hz⟩ := hGne i
    have hzj : z ∈ G j := by rw [← hpceq j, ← hij, hpceq i]; exact hz
    exact Set.eq_empty_iff_forall_notMem.1 (hGdisj i j hne') z ⟨hz, hzj⟩
  have hpcsurj : ∀ R ∈ Q, ∃ i, pc i = R := by
    intro R hR
    have hx : (1 / 2 : ℝ) • R.1 + (1 / 2 : ℝ) • R.2 ∈ R.interior :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hxd : (1 / 2 : ℝ) • R.1 + (1 / 2 : ℝ) • R.2 ∈ C \ endSet Q := by
      rw [hQ.diff_endSet_eq]; exact Set.mem_iUnion₂.2 ⟨R, hR, hx⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov.symm ▸ hxd)
    refine ⟨i, ?_⟩
    by_contra hne'
    exact hQ.interiors (pc i) (hpcQ i) R hR hne' _ (hpceq i ▸ hi) hx
  -- The ends of the piece are the two ends of the gap.
  have hends : ∀ i, ((pc i).1 = f (tp i) ∧ (pc i).2 = f (nx i)) ∨
      ((pc i).1 = f (nx i) ∧ (pc i).2 = f (tp i)) := by
    intro i
    have hnd : (pc i).1 ≠ (pc i).2 := hQ.nondeg _ (hpcQ i)
    have hclosure : (pc i).seg ⊆ Z i := by
      have hcl : closure ((pc i).interior) ⊆ Z i := by
        rw [hpceq i]
        exact closure_minimal (fun z hz => (hZeq i) ▸ Or.inl hz) (hZcompact i).isClosed
      rwa [Piece.interior, closure_openSegment] at hcl
    have hmem : ∀ z, z = (pc i).1 ∨ z = (pc i).2 → z = f (tp i) ∨ z = f (nx i) := by
      intro z hz
      have hzseg : z ∈ (pc i).seg := by
        rcases hz with rfl | rfl
        exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
      rcases (hZeq i) ▸ hclosure hzseg with hzG | hzE
      · exfalso
        rw [← hpceq i] at hzG
        rcases hz with rfl | rfl
        exacts [hnd (left_mem_openSegment_iff.1 hzG), hnd (right_mem_openSegment_iff.1 hzG)]
      · simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hzE
    exact pair_eq_of_mem_pair hnd (hmem _ (Or.inl rfl)) (hmem _ (Or.inr rfl))
  have hpcseg : ∀ i, (pc i).seg = segment ℝ (f (tp i)) (f (nx i)) := by
    intro i
    rcases hends i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Piece.seg, h1, h2]
    · rw [Piece.seg, h1, h2, segment_symm]
  have hfne : ∀ i, f (tp i) ≠ f (nx i) := by
    intro i he
    refine hQ.nondeg _ (hpcQ i) ?_
    rcases hends i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact he
    · rw [h1, h2]; exact he.symm
  -- There are at least three parameters.
  have hn0 : 0 < n := par_card_pos hcard h0TF
  have htp0 : tp ⟨0, hn0⟩ = 0 := par_zero hcard hTle h0TF
  have hn2 : 2 ≤ n := by
    rcases Nat.lt_or_ge n 2 with hlt2 | hge
    · exfalso
      have hcond : ¬ ((⟨0, hn0⟩ : Fin n) : ℕ) + 1 < n :=
        fun hc => absurd (lt_of_le_of_lt (Nat.le_add_left 1 _) hc) (by omega)
      have hnx0 : nx ⟨0, hn0⟩ = 1 := by rw [hnx, parNext, dif_neg hcond]
      exact hfne ⟨0, hn0⟩ (by rw [htp0, hnx0]; exact hf.closes)
    · exact hge
  haveI : NeZero n := ⟨by omega⟩
  -- The cyclic vertex list: the ends, in the order the loop reaches them.
  set w : ZMod n → Plane := fun j => f (tp ⟨j.val, ZMod.val_lt j⟩) with hw
  have hwsucc : ∀ j : ZMod n, w (j + 1) = f (nx ⟨j.val, ZMod.val_lt j⟩) := by
    intro j
    have hjlt := ZMod.val_lt j
    by_cases hj : j.val + 1 < n
    · have hval : (j + 1).val = j.val + 1 := by rw [zmod_val_succ (by omega) j, if_pos hj]
      have hfin : (⟨(j + 1).val, ZMod.val_lt (j + 1)⟩ : Fin n) = ⟨j.val + 1, hj⟩ :=
        Fin.val_injective hval
      simp only [hw, hfin]
      rw [hnx, parNext, dif_pos (show (⟨j.val, hjlt⟩ : Fin n).val + 1 < n from hj)]
      rfl
    · have hval : (j + 1).val = 0 := by rw [zmod_val_succ (by omega) j, if_neg hj]
      have hfin : (⟨(j + 1).val, ZMod.val_lt (j + 1)⟩ : Fin n) = ⟨0, hn0⟩ :=
        Fin.val_injective hval
      simp only [hw, hfin]
      rw [htp0, hnx, parNext, dif_neg (show ¬ ((⟨j.val, hjlt⟩ : Fin n).val + 1 < n) from hj)]
      exact hf.closes
  have hedgeq : ∀ j : ZMod n,
      segment ℝ (w j) (w (j + 1)) = (pc ⟨j.val, ZMod.val_lt j⟩).seg := by
    intro j
    rw [hwsucc j, hpcseg]
  have hwinj : Function.Injective w := by
    intro j k hjk
    simp only [hw] at hjk
    have h1 := hf.injOn (hTle _ (par_mem hcard ⟨j.val, ZMod.val_lt j⟩))
      (hTle _ (par_mem hcard ⟨k.val, ZMod.val_lt k⟩)) hjk
    exact ZMod.val_injective _ (congrArg Fin.val ((TF.orderEmbOfFin hcard).injective h1))
  have hwmeet : ∀ i j : ZMod n, i ≠ j →
      segment ℝ (w i) (w (i + 1)) ∩ segment ℝ (w j) (w (j + 1)) ⊆ {w i, w (i + 1)} := by
    intro i j hij
    rw [hedgeq i, hedgeq j]
    have hne' : pc ⟨i.val, ZMod.val_lt i⟩ ≠ pc ⟨j.val, ZMod.val_lt j⟩ := fun he =>
      hij (ZMod.val_injective _ (congrArg Fin.val (hpcinj he)))
    refine le_trans (hQ.seg_inter_subset (hpcQ _) (hpcQ _) hne') ?_
    have hwi : w i = f (tp ⟨i.val, ZMod.val_lt i⟩) := rfl
    rcases hends ⟨i.val, ZMod.val_lt i⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, ← hwi, ← hwsucc i]
    · rw [h1, h2, ← hwi, ← hwsucc i, Set.pair_comm]
  have hn3 : 3 ≤ n := by
    rcases Nat.lt_or_ge n 3 with hlt3 | hge
    · exfalso
      have hn2' : n = 2 := by omega
      have hone : (1 : ZMod n).val = 1 := by
        rw [show (1 : ZMod n) = ((1 : ℕ) : ZMod n) by norm_num]
        exact ZMod.val_cast_of_lt (by omega)
      have h01 : (0 : ZMod n) ≠ 1 := by
        intro he
        have hv : (0 : ZMod n).val = (1 : ZMod n).val := by rw [he]
        rw [ZMod.val_zero, hone] at hv
        omega
      have hsucc1 : (1 : ZMod n) + 1 = 0 := by
        refine ZMod.val_injective _ ?_
        rw [zmod_val_succ (by omega) 1, hone, if_neg (by omega), ZMod.val_zero]
      have hw01 : w 0 ≠ w 1 := fun he => h01 (hwinj he)
      obtain ⟨p, hp, hp1, hp2⟩ := PrePolygon.exists_mem_segment_ne hw01
      have hmem := hwmeet 0 1 h01
        ⟨by rw [zero_add]; exact hp, by rw [hsucc1, segment_symm]; exact hp⟩
      rw [zero_add] at hmem
      rcases hmem with h | h
      exacts [hp1 h, hp2 h]
    · exact hge
  -- Assemble.
  refine (PrePolygon.exists_prePolygon hn3 w hwinj hwmeet).imp fun m hm => hm.imp fun P hP => ?_
  rw [hP, ← hQ.cover_eq]
  refine Set.Subset.antisymm (Set.iUnion_subset fun j => ?_) ?_
  · rw [hedgeq j]
    exact fun z hz => mem_cover (hpcQ _) hz
  · rw [cover]
    refine Set.iUnion₂_subset fun R hR => ?_
    obtain ⟨i, rfl⟩ := hpcsurj R hR
    have hfin : (⟨((i.val : ℕ) : ZMod n).val, ZMod.val_lt _⟩ : Fin n) = i :=
      Fin.val_injective (ZMod.val_cast_of_lt i.isLt)
    refine le_trans (le_of_eq ?_)
      (Set.subset_iUnion (fun j : ZMod n => segment ℝ (w j) (w (j + 1))) ((i.val : ℕ) : ZMod n))
    rw [hedgeq, hfin]

/-! ## The realization theorem -/

/-- **Every simple closed polygonal curve is the carrier of a `ClosedPolygon`.** This is the
blueprint's set-level notion — `IsJordanCurve` together with `IsPolygonal`, no condition on
vertices — matched with the presentation the development works with. -/
theorem exists_closedPolygon {C : Set Plane} (hJ : IsJordanCurve C) (hP : IsPolygonal C) :
    ∃ (m : ℕ) (P : ClosedPolygon m), P.carrier = C := by
  obtain ⟨m, P, hcar⟩ := exists_prePolygon_of_isJordanCurve hJ hP
  obtain ⟨m', P', hcar'⟩ := PrePolygon.exists_closedPolygon_of_prePolygon m P
  exact ⟨m', P', by rw [hcar', hcar]⟩

/-! ## Corners

A realization cannot put a vertex wherever it likes: `corner` forbids a vertex at which the
curve runs straight through. The points that *must* be vertices are exactly the ones at which
it does not, and this is what a consumer needing a named point to be a vertex has to check. -/

/-- `C` runs **straight** through `p` when, near `p`, it lies inside a segment having `p` in its
interior. -/
def IsStraightAt (C : Set Plane) (p : Plane) : Prop :=
  ∃ a b : Plane, p ∈ openSegment ℝ a b ∧ ∃ r > 0, ball p r ∩ C ⊆ segment ℝ a b

/-- A **corner** of `C`: a point of it at which it does not run straight. -/
def IsCornerAt (C : Set Plane) (p : Plane) : Prop := p ∈ C ∧ ¬ IsStraightAt C p

/-- **Every corner is a vertex.** A point interior to an edge lies on no other edge, so a small
ball meets the curve only in that edge — and then the curve runs straight through it. -/
theorem ClosedPolygon.exists_vertex_eq_of_isCornerAt {m : ℕ} (P : ClosedPolygon m) {p : Plane}
    (hp : IsCornerAt P.carrier p) : ∃ i : ZMod (m + 3), P.vertex i = p := by
  obtain ⟨i, hpi⟩ := Set.mem_iUnion.1 hp.1
  by_cases hend : p = P.vertex i ∨ p = P.vertex (i + 1)
  · rcases hend with rfl | rfl
    exacts [⟨i, rfl⟩, ⟨i + 1, rfl⟩]
  · exfalso
    push Not at hend
    have hopen : p ∈ openSegment ℝ (P.vertex i) (P.vertex (i + 1)) :=
      mem_openSegment_of_ne_left_right (Ne.symm hend.1) (Ne.symm hend.2) hpi
    -- The other edges are finitely many closed sets missing `p`.
    obtain ⟨r, hr, hball⟩ := exists_pos_forall_of_finite
      (S := {j : ZMod (m + 3) | j ≠ i}) (Set.toFinite _)
      (P := fun j ε => ∀ y ∈ ball p ε, y ∉ P.edge j)
      (fun _ _ _ _ hδε hQ y hy => hQ y (ball_subset_ball hδε hy))
      (fun j hj => by
        obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1
          (isCompact_segment (P.vertex j) (P.vertex (j + 1))).isClosed.isOpen_compl p
          (ClosedPolygon.notMem_edge_of_mem_openSegment hj hopen)
        exact ⟨ρ, hρ, fun y hy => hsub hy⟩)
    refine hp.2 ⟨P.vertex i, P.vertex (i + 1), hopen, r, hr, ?_⟩
    rintro z ⟨hzb, hzC⟩
    obtain ⟨j, hzj⟩ := Set.mem_iUnion.1 hzC
    by_cases hji : j = i
    · exact hji ▸ hzj
    · exact absurd hzj (hball j hji z hzb)

/-- Two points of a segment differ by a multiple of its direction. -/
theorem sub_eq_smul_of_mem_segment {a b x y : Plane} (hx : x ∈ segment ℝ a b)
    (hy : y ∈ segment ℝ a b) : ∃ c : ℝ, x - y = c • (a - b) := by
  obtain ⟨α, β, -, -, hαβ, rfl⟩ := hx
  obtain ⟨γ, δ, -, -, hγδ, rfl⟩ := hy
  have hb : β = 1 - α := by linarith
  have hd : δ = 1 - γ := by linarith
  subst hb; subst hd
  exact ⟨α - γ, by module⟩

/-- Three points of one segment are collinear. -/
theorem det_eq_zero_of_mem_segment {a b x y z : Plane} (hx : x ∈ segment ℝ a b)
    (hy : y ∈ segment ℝ a b) (hz : z ∈ segment ℝ a b) : det (x - z) (y - z) = 0 := by
  obtain ⟨c, hc⟩ := sub_eq_smul_of_mem_segment hx hz
  obtain ⟨d, hd⟩ := sub_eq_smul_of_mem_segment hy hz
  rw [hc, hd, det_smul_left, det_smul_right, det_self, mul_zero, mul_zero]

/-- **Every vertex is a corner.** With `ClosedPolygon.exists_vertex_eq_of_isCornerAt` this says
that the vertex set of a realization is *exactly* the corner set of the curve — so any two
realizations of one curve have the same vertices, and a point can be required to be a vertex
precisely when it is a corner. -/
theorem ClosedPolygon.isCornerAt_vertex {m : ℕ} (P : ClosedPolygon m) (i : ZMod (m + 3)) :
    IsCornerAt P.carrier (P.vertex i) := by
  refine ⟨P.vertex_mem_carrier, ?_⟩
  rintro ⟨a, b, hvab, r, hr, hsub⟩
  refine P.corner i ?_
  set u : Plane := P.vertex (i + 1) - P.vertex i with hu
  set w : Plane := P.vertex (i - 1) - P.vertex i with hw
  set t : ℝ := min 1 (r / (2 * (‖u‖ + ‖w‖ + 1))) with ht
  have hM : (0 : ℝ) < ‖u‖ + ‖w‖ + 1 := by positivity
  have htpos : 0 < t := lt_min one_pos (by positivity)
  have htle : t ≤ 1 := min_le_left _ _
  -- A short step along either edge stays inside the ball.
  have key : ∀ v : Plane, ‖v‖ ≤ ‖u‖ + ‖w‖ + 1 → t * ‖v‖ < r := by
    intro v hv
    calc t * ‖v‖ ≤ (r / (2 * (‖u‖ + ‖w‖ + 1))) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg v)
      _ < r := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg v]
  have hstep : ∀ v : Plane, ‖v‖ ≤ ‖u‖ + ‖w‖ + 1 →
      P.vertex i + t • v ∈ ball (P.vertex i) r := by
    intro v hv
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos htpos]
    exact key v hv
  have hxmem : P.vertex i + t • u ∈ segment ℝ a b := by
    refine hsub ⟨hstep u (by linarith [norm_nonneg w]), ?_⟩
    refine ClosedPolygon.edge_subset_carrier (i := i)
      ⟨1 - t, t, by linarith, htpos.le, by ring, ?_⟩
    rw [hu]; module
  have hymem : P.vertex i + t • w ∈ segment ℝ a b := by
    refine hsub ⟨hstep w (by linarith [norm_nonneg u]), ?_⟩
    refine ClosedPolygon.edge_subset_carrier (i := i - 1)
      ⟨t, 1 - t, htpos.le, by linarith, by ring, ?_⟩
    rw [hw, sub_add_cancel]; module
  have hvmem : P.vertex i ∈ segment ℝ a b := openSegment_subset_segment ℝ _ _ hvab
  have hdet := det_eq_zero_of_mem_segment hymem hxmem hvmem
  rw [add_sub_cancel_left, add_sub_cancel_left, det_smul_left, det_smul_right] at hdet
  have hne : t * (t * det w u) = 0 := hdet
  rcases mul_eq_zero.1 hne with h | h
  · exact absurd h htpos.ne'
  · rcases mul_eq_zero.1 h with h' | h'
    · exact absurd h' htpos.ne'
    · exact h'

/-- **The realization theorem, with named corners.** Any finite list of corners of the curve can
be required to be among the vertices — and by `ClosedPolygon.exists_vertex_eq_of_isCornerAt`,
being a corner is exactly what a point must be for that to be possible. -/
theorem exists_closedPolygon_corners {C : Set Plane} (hJ : IsJordanCurve C) (hP : IsPolygonal C)
    (S : List Plane) (hS : ∀ p ∈ S, IsCornerAt C p) :
    ∃ (m : ℕ) (P : ClosedPolygon m), P.carrier = C ∧
      ∀ p ∈ S, ∃ i : ZMod (m + 3), P.vertex i = p := by
  obtain ⟨m, P, hcar⟩ := exists_closedPolygon hJ hP
  exact ⟨m, P, hcar, fun p hp => P.exists_vertex_eq_of_isCornerAt (by rw [hcar]; exact hS p hp)⟩

/-- **The realization theorem, tracking a splitting.** Two distinct corners of the curve become
two vertices `a` and `a + k` of the realization, which is what names the two arcs
`P.arc a k` and `P.arc (a + k) (m + 3 - k)` that they cut it into.

The corner hypothesis is not an artefact: `ClosedPolygon.corner` forbids a vertex where the
curve runs straight through, so a splitting point that is *not* a corner cannot be a vertex of
any realization. -/
theorem exists_closedPolygon_split {C : Set Plane} (hJ : IsJordanCurve C) (hP : IsPolygonal C)
    {p q : Plane} (hp : IsCornerAt C p) (hq : IsCornerAt C q) (hpq : p ≠ q) :
    ∃ (m : ℕ) (P : ClosedPolygon m) (a : ZMod (m + 3)) (k : ℕ), P.carrier = C ∧
      P.vertex a = p ∧ P.vertex (a + (k : ZMod (m + 3))) = q ∧ 1 ≤ k ∧ k ≤ m + 2 := by
  obtain ⟨m, P, hcar, hvert⟩ := exists_closedPolygon_corners hJ hP [p, q]
    (by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      exacts [hp, hq])
  obtain ⟨a, ha⟩ := hvert p (by simp)
  obtain ⟨b, hb⟩ := hvert q (by simp)
  have hab : b - a ≠ 0 := fun he => hpq (by rw [← ha, ← hb, show b = a by linear_combination he])
  refine ⟨m, P, a, (b - a).val, hcar, ha, ?_, ?_, ?_⟩
  · rw [ZMod.natCast_rightInverse (b - a), add_sub_cancel]; exact hb
  · rcases Nat.eq_zero_or_pos (b - a).val with h0 | h0
    · exact absurd (by rw [← ZMod.natCast_rightInverse (b - a), h0, Nat.cast_zero]) hab
    · exact h0
  · have := ZMod.val_lt (b - a)
    omega

/-! ## The two arcs of a splitting

`ClosedPolygon.arc a k` and `ClosedPolygon.arc (a + k) (m + 3 - k)` are what a consumer tracking
a decomposition of the curve has to be handed. This section says what they are: two arcs between
the two cut vertices, covering the curve and meeting exactly there. -/

namespace ClosedPolygon

variable {m : ℕ}

/-- The same closed polygon, read from vertex `a` onwards. -/
def rotate (P : ClosedPolygon m) (a : ZMod (m + 3)) : ClosedPolygon m where
  vertex j := P.vertex (a + j)
  vertex_inj i j h := add_left_cancel (P.vertex_inj h)
  edges_meet i j hij := by
    have hi : a + (i + 1) = a + i + 1 := by ring
    have hj : a + (j + 1) = a + j + 1 := by ring
    simp only [hi, hj]
    exact P.edges_meet _ _ fun h => hij (add_left_cancel h)
  corner i := by
    have h1 : a + (i - 1) = a + i - 1 := by ring
    have h2 : a + (i + 1) = a + i + 1 := by ring
    simp only [h1, h2]
    exact P.corner (a + i)

@[simp] theorem rotate_vertex (P : ClosedPolygon m) (a j : ZMod (m + 3)) :
    (P.rotate a).vertex j = P.vertex (a + j) := rfl

theorem rotate_edge (P : ClosedPolygon m) (a j : ZMod (m + 3)) :
    (P.rotate a).edge j = P.edge (a + j) := by
  rw [edge, edge, rotate_vertex, rotate_vertex, show a + (j + 1) = a + j + 1 by ring]

variable {P : ClosedPolygon m} {a : ZMod (m + 3)} {k : ℕ} {z : Plane}

/-- An arc is the union of the `k` edges leaving vertices `a, a + 1, …`. -/
theorem mem_arc_iff : z ∈ P.arc a k ↔ ∃ t < k, z ∈ P.edge (a + (t : ZMod (m + 3))) := by
  constructor
  · intro hz
    obtain ⟨R, hR, hzR⟩ := exists_of_mem_cover hz
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hR
    exact ⟨t, List.mem_range.1 ht, hzR⟩
  · rintro ⟨t, ht, hz⟩
    exact mem_cover (List.mem_map.2 ⟨t, List.mem_range.2 ht, rfl⟩) hz

/-- An arc of `P` is a chain of the polygon read from its first vertex. -/
theorem arc_eq_chain (P : ClosedPolygon m) (a : ZMod (m + 3)) (hk : 1 ≤ k) :
    P.arc a k = (P.rotate a).chain (k - 1) := by
  ext z
  rw [mem_arc_iff, mem_chain_iff]
  constructor
  · rintro ⟨t, ht, hz⟩
    exact ⟨t, by omega, by rw [rotate_edge]; exact hz⟩
  · rintro ⟨j, hj, hz⟩
    rw [rotate_edge] at hz
    exact ⟨j, by omega, hz⟩

/-- **An arc of a splitting is an arc between the two cut vertices.** -/
theorem isArcBetween_arc (P : ClosedPolygon m) (a : ZMod (m + 3)) (hk1 : 1 ≤ k)
    (hk2 : k ≤ m + 2) : IsArcBetween (P.arc a k) (P.vertex a) (P.vertex (a + k)) := by
  have h := (P.rotate a).isArcBetween_chain (k - 1) (by omega)
  rw [← arc_eq_chain P a hk1, show ((k - 1 + 1 : ℕ) : ZMod (m + 3)) = (k : ZMod (m + 3)) by
    congr 1; omega] at h
  simpa using h

/-- Distinct index numerals below the modulus name distinct vertices, after any shift. -/
theorem natCast_shift_inj (P : ClosedPolygon m) (a : ZMod (m + 3)) {x y : ℕ} (hx : x < m + 3)
    (hy : y < m + 3) (he : P.vertex (a + (x : ZMod (m + 3))) = P.vertex (a + (y : ZMod (m + 3)))) :
    x = y :=
  natCast_inj hx hy (add_left_cancel (P.vertex_inj he))

/-- **The two arcs of a splitting meet exactly at the two cut vertices.** A point on both lies
on an edge of each; `edges_meet`, read in both directions, puts it at a vertex shared by the two
edges, and the only shared vertices are the two ends of the split. -/
theorem arc_inter (P : ClosedPolygon m) (a : ZMod (m + 3)) (hk1 : 1 ≤ k) (hk2 : k ≤ m + 2) :
    P.arc a k ∩ P.arc (a + k) (m + 3 - k) = {P.vertex a, P.vertex (a + k)} := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter (P.endpoints_subset_arc a hk1)
    (P.endpoints_subset_arc' a hk2))
  rintro z ⟨hz1, hz2⟩
  obtain ⟨s, hs, hzs⟩ := mem_arc_iff.1 hz1
  obtain ⟨t, ht, hzt⟩ := mem_arc_iff.1 hz2
  have hkt : k + t < m + 3 := by omega
  rw [show a + (k : ZMod (m + 3)) + (t : ZMod (m + 3)) = a + ((k + t : ℕ) : ZMod (m + 3)) by
    push_cast; ring] at hzt
  -- The two edges are different, so each traps `z` among its own two ends.
  have hij : a + (s : ZMod (m + 3)) ≠ a + ((k + t : ℕ) : ZMod (m + 3)) := fun he =>
    absurd (natCast_inj (by omega) hkt (add_left_cancel he)) (by omega)
  have hsucc₁ : a + (s : ZMod (m + 3)) + 1 = a + ((s + 1 : ℕ) : ZMod (m + 3)) := by
    push_cast; ring
  have hsucc₂ : a + ((k + t : ℕ) : ZMod (m + 3)) + 1 = a + ((k + t + 1 : ℕ) : ZMod (m + 3)) := by
    push_cast; ring
  have hA := P.edges_meet _ _ hij (Set.mem_inter hzs hzt)
  have hB := P.edges_meet _ _ (Ne.symm hij) (Set.mem_inter hzt hzs)
  rw [hsucc₁] at hA
  rw [hsucc₂] at hB
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA hB ⊢
  -- The wrap-around: `k + t + 1` is either below the modulus or exactly it.
  have hzero : k + t + 1 = m + 3 → ((k + t + 1 : ℕ) : ZMod (m + 3)) = ((0 : ℕ) : ZMod (m + 3)) := by
    intro he
    rw [he, Nat.cast_zero, ZMod.natCast_self]
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · exact absurd (hA.symm.trans hB) fun he => hij (P.vertex_inj he)
  · -- `s ≡ k + t + 1`: possible only by wrapping round, and then `s = 0`.
    rcases Nat.lt_or_ge (k + t + 1) (m + 3) with hlt | hge
    · exact absurd (P.natCast_shift_inj a (by omega) hlt (hA.symm.trans hB)) (by omega)
    · have he : k + t + 1 = m + 3 := by omega
      have hs0 : s = 0 := P.natCast_shift_inj a (by omega) (by omega)
        ((hA.symm.trans hB).trans (by rw [hzero he]))
      exact Or.inl (by rw [hA, hs0, Nat.cast_zero, add_zero])
  · -- `s + 1 ≡ k + t`: forces `s + 1 = k` and `t = 0`.
    have hst : s + 1 = k + t := P.natCast_shift_inj a (by omega) hkt (hA.symm.trans hB)
    exact Or.inr (by rw [hA, show s + 1 = k by omega])
  · exfalso
    rcases Nat.lt_or_ge (k + t + 1) (m + 3) with hlt | hge
    · exact absurd (P.natCast_shift_inj a (by omega) hlt (hA.symm.trans hB)) (by omega)
    · have he : k + t + 1 = m + 3 := by omega
      have := P.natCast_shift_inj a (show s + 1 < m + 3 by omega) (show 0 < m + 3 by omega)
        ((hA.symm.trans hB).trans (by rw [hzero he]))
      omega

end ClosedPolygon

/-! ## The two-arc decomposition is unique

Two points cut a Jordan curve into two arcs, and *only* into those two: the interior of any arc
of the curve between them is connected and misses both, so it lies on one side of any other such
splitting. Without this a realization could name two arcs and still not be known to name the two
arcs a consumer started from. -/

/-- The interior of an arc — the arc less its two endpoints — is connected and nonempty. The
paired form the uniqueness argument below destructures; both halves are in
`Schoenflies/Subarc.lean`, which is where the shared set identity `A ∖ {p, q} = f '' Ioo 0 1`
lives. -/
theorem IsArcBetween.preconnected_diff {A : Set Plane} {p q : Plane} (h : IsArcBetween A p q) :
    IsPreconnected (A \ {p, q}) ∧ (A \ {p, q}).Nonempty :=
  ⟨h.isPreconnected_diff, h.nonempty_diff⟩

/-- **The two arcs a pair of points cuts a curve into are determined.** -/
theorem two_arcs_unique {C A₁ A₂ D₁ D₂ : Set Plane} {p q : Plane}
    (hA : A₁ ∪ A₂ = C) (hAi : A₁ ∩ A₂ = {p, q})
    (hD : D₁ ∪ D₂ = C) (hDi : D₁ ∩ D₂ = {p, q})
    (hA1 : IsArcBetween A₁ p q) (hA2 : IsArcBetween A₂ p q)
    (hD1 : IsArcBetween D₁ p q) (hD2 : IsArcBetween D₂ p q) :
    (A₁ = D₁ ∧ A₂ = D₂) ∨ (A₁ = D₂ ∧ A₂ = D₁) := by
  have hpA : p ∈ A₁ ∩ A₂ := by rw [hAi]; exact Or.inl rfl
  have hqA : q ∈ A₁ ∩ A₂ := by rw [hAi]; exact Or.inr rfl
  have hpD : p ∈ D₁ ∩ D₂ := by rw [hDi]; exact Or.inl rfl
  have hqD : q ∈ D₁ ∩ D₂ := by rw [hDi]; exact Or.inr rfl
  -- An arc between the two points lies on one side of the other splitting.
  have key : ∀ A : Set Plane, IsArcBetween A p q → A ⊆ C → A ⊆ D₁ ∨ A ⊆ D₂ := by
    intro A hAar hAC
    obtain ⟨hconn, hne⟩ := hAar.preconnected_diff
    have hsub : A \ {p, q} ⊆ D₁ᶜ ∪ D₂ᶜ := by
      intro z hz
      by_cases h1 : z ∈ D₁
      · by_cases h2 : z ∈ D₂
        · exact absurd (show z ∈ ({p, q} : Set Plane) by rw [← hDi]; exact ⟨h1, h2⟩) hz.2
        · exact Or.inr h2
      · exact Or.inl h1
    have hnone : ¬ ((A \ {p, q}) ∩ (D₁ᶜ ∩ D₂ᶜ)).Nonempty := by
      rintro ⟨z, hz, h1, h2⟩
      have hzC : z ∈ C := hAC hz.1
      rw [← hD] at hzC
      exact hzC.elim h1 h2
    -- Whichever side the interior meets, it stays there; the two endpoints are on both.
    have hends : ∀ D : Set Plane, p ∈ D → q ∈ D → A \ {p, q} ⊆ D → A ⊆ D := by
      intro D hpD' hqD' hsub' z hz
      by_cases hzpq : z ∈ ({p, q} : Set Plane)
      · rcases hzpq with rfl | rfl
        exacts [hpD', hqD']
      · exact hsub' ⟨hz, hzpq⟩
    by_cases hcase : ((A \ {p, q}) ∩ D₁ᶜ).Nonempty
    · refine Or.inr (hends D₂ hpD.2 hqD.2 fun z hz => ?_)
      by_contra hzD2
      exact hnone (hconn _ _ (hD1.isArc.isClosed).isOpen_compl (hD2.isArc.isClosed).isOpen_compl
        hsub hcase ⟨z, hz, hzD2⟩)
    · refine Or.inl (hends D₁ hpD.1 hqD.1 fun z hz => ?_)
      by_contra hzD1
      exact hcase ⟨z, hz, hzD1⟩
  -- Both arcs cannot land on the same side: the other side would be just the two points.
  have hthird : ∀ D : Set Plane, IsArcBetween D p q → ¬ D ⊆ ({p, q} : Set Plane) := by
    intro D hDar hsub
    obtain ⟨-, z, hz⟩ := hDar.preconnected_diff
    exact hz.2 (hsub hz.1)
  have hnotboth : ∀ D D' : Set Plane, D ∪ D' = C → D ∩ D' = {p, q} → IsArcBetween D' p q →
      A₁ ⊆ D → A₂ ⊆ D → False := by
    intro D D' hDD hDDi hD'ar h1 h2
    refine hthird D' hD'ar ?_
    rw [← hDDi]
    intro z hz
    have hzC : z ∈ C := by rw [← hDD]; exact Or.inr hz
    rw [← hA] at hzC
    exact hzC.elim (fun h => ⟨h1 h, hz⟩) fun h => ⟨h2 h, hz⟩
  -- On opposite sides, the inclusions are equalities.
  have heq : ∀ X Y X' Y' : Set Plane, X ∪ Y = C → X' ∪ Y' = C → X' ∩ Y' = {p, q} →
      p ∈ X → q ∈ X → X ⊆ X' → Y ⊆ Y' → X = X' := by
    intro X Y X' Y' hXY hX'Y' hX'Y'i hpX hqX hXX hYY
    refine Set.Subset.antisymm hXX fun z hz => ?_
    have hzC : z ∈ C := by rw [← hX'Y']; exact Or.inl hz
    rw [← hXY] at hzC
    rcases hzC with h | h
    · exact h
    · have hzpq : z ∈ ({p, q} : Set Plane) := by rw [← hX'Y'i]; exact ⟨hz, hYY h⟩
      rcases hzpq with rfl | rfl
      exacts [hpX, hqX]
  have hAC₁ : A₁ ⊆ C := by rw [← hA]; exact Set.subset_union_left
  have hAC₂ : A₂ ⊆ C := by rw [← hA]; exact Set.subset_union_right
  rcases key A₁ hA1 hAC₁ with h1 | h1 <;> rcases key A₂ hA2 hAC₂ with h2 | h2
  · exact absurd (hnotboth D₁ D₂ hD hDi hD2 h1 h2) (by simp)
  · exact Or.inl ⟨heq A₁ A₂ D₁ D₂ hA hD hDi hpA.1 hqA.1 h1 h2,
      heq A₂ A₁ D₂ D₁ (by rw [Set.union_comm]; exact hA) (by rw [Set.union_comm]; exact hD)
        (by rw [Set.inter_comm]; exact hDi) hpA.2 hqA.2 h2 h1⟩
  · exact Or.inr ⟨heq A₁ A₂ D₂ D₁ hA (by rw [Set.union_comm]; exact hD)
      (by rw [Set.inter_comm]; exact hDi) hpA.1 hqA.1 h1 h2,
      heq A₂ A₁ D₁ D₂ (by rw [Set.union_comm]; exact hA) hD hDi hpA.2 hqA.2 h2 h1⟩
  · exact absurd (hnotboth D₂ D₁ (by rw [Set.union_comm]; exact hD)
      (by rw [Set.inter_comm]; exact hDi) hD1 h1 h2) (by simp)

/-- **The realization theorem, tracking a splitting.** A polygonal Jordan curve decomposed into
two arcs meeting at two of its corners is the carrier of a `ClosedPolygon` whose two arcs at the
corresponding vertices are those two arcs.

This is the form the plane-graph layer wants — compare `Graph.IsHexRealization`. The corner
hypothesis on the two cut points is not an artefact of the proof:
`ClosedPolygon.isCornerAt_vertex` says every vertex of a realization is a corner, so a cut point
that is *not* one cannot be a vertex of any realization at all. -/
theorem exists_closedPolygon_arcs {C A₁ A₂ : Set Plane} (hJ : IsJordanCurve C)
    (hP : IsPolygonal C) {p q : Plane} (hp : IsCornerAt C p) (hq : IsCornerAt C q) (hpq : p ≠ q)
    (hA1 : IsArcBetween A₁ p q) (hA2 : IsArcBetween A₂ p q) (hunion : A₁ ∪ A₂ = C)
    (hinter : A₁ ∩ A₂ = {p, q}) :
    ∃ (m : ℕ) (P : ClosedPolygon m) (a : ZMod (m + 3)) (k : ℕ), P.carrier = C ∧
      1 ≤ k ∧ k ≤ m + 2 ∧ P.vertex a = p ∧ P.vertex (a + (k : ZMod (m + 3))) = q ∧
      ((P.arc a k = A₁ ∧ P.arc (a + (k : ZMod (m + 3))) (m + 3 - k) = A₂) ∨
        (P.arc a k = A₂ ∧ P.arc (a + (k : ZMod (m + 3))) (m + 3 - k) = A₁)) := by
  obtain ⟨m, P, a, k, hcar, hpa, hqa, hk1, hk2⟩ := exists_closedPolygon_split hJ hP hp hq hpq
  refine ⟨m, P, a, k, hcar, hk1, hk2, hpa, hqa, ?_⟩
  have hD1 : IsArcBetween (P.arc a k) p q := by
    rw [← hpa, ← hqa]; exact P.isArcBetween_arc a hk1 hk2
  have hD2 : IsArcBetween (P.arc (a + (k : ZMod (m + 3))) (m + 3 - k)) p q := by
    have h := P.isArcBetween_arc (a + (k : ZMod (m + 3))) (k := m + 3 - k) (by omega) (by omega)
    rw [zmod_add_sub_cancel (by omega) a] at h
    rw [← hpa, ← hqa]
    exact h.reverse
  have hDunion : P.arc a k ∪ P.arc (a + (k : ZMod (m + 3))) (m + 3 - k) = C := by
    rw [P.arc_union a (by omega), hcar]
  have hDinter : P.arc a k ∩ P.arc (a + (k : ZMod (m + 3))) (m + 3 - k) = {p, q} := by
    rw [P.arc_inter a hk1 hk2, hpa, hqa]
  rcases two_arcs_unique hunion hinter hDunion hDinter hA1 hA2 hD1 hD2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact Or.inl ⟨e1.symm, e2.symm⟩
  · exact Or.inr ⟨e2.symm, e1.symm⟩

/-- **The realization theorem, with the two arcs in the order they were given.** The same as
`Schoenflies.exists_closedPolygon_arcs` with the disjunction moved off the arcs and onto the two
cut vertices: reading the polygon from the other cut point exchanges the two arcs, so exactly
one of the two starting vertices makes `P.arc a k` the *first* arc. This is the shape
`Graph.IsHexRealization` asks for. -/
theorem exists_closedPolygon_arcs_ordered {C A₁ A₂ : Set Plane} (hJ : IsJordanCurve C)
    (hP : IsPolygonal C) {p q : Plane} (hp : IsCornerAt C p) (hq : IsCornerAt C q) (hpq : p ≠ q)
    (hA1 : IsArcBetween A₁ p q) (hA2 : IsArcBetween A₂ p q) (hunion : A₁ ∪ A₂ = C)
    (hinter : A₁ ∩ A₂ = {p, q}) :
    ∃ (m : ℕ) (P : ClosedPolygon m) (a : ZMod (m + 3)) (k : ℕ), P.carrier = C ∧
      1 ≤ k ∧ k ≤ m + 2 ∧
      P.arc a k = A₁ ∧ P.arc (a + (k : ZMod (m + 3))) (m + 3 - k) = A₂ ∧
      ((P.vertex a = p ∧ P.vertex (a + (k : ZMod (m + 3))) = q) ∨
        (P.vertex a = q ∧ P.vertex (a + (k : ZMod (m + 3))) = p)) := by
  obtain ⟨m, P, a, k, hcar, hk1, hk2, hpa, hqa, hcase⟩ :=
    exists_closedPolygon_arcs hJ hP hp hq hpq hA1 hA2 hunion hinter
  rcases hcase with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact ⟨m, P, a, k, hcar, hk1, hk2, e1, e2, Or.inl ⟨hpa, hqa⟩⟩
  · refine ⟨m, P, a + (k : ZMod (m + 3)), m + 3 - k, hcar, by omega, by omega, e2, ?_, ?_⟩
    · rw [zmod_add_sub_cancel (by omega) a, show m + 3 - (m + 3 - k) = k by omega]
      exact e1
    · rw [zmod_add_sub_cancel (by omega) a]
      exact Or.inr ⟨hqa, hpa⟩

end Schoenflies

end

-- Schoenflies.AlternatingCrosscuts
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/



/-!
# Corollary 2.9: alternating crosscuts intersect

Two crosscuts of a simple closed polygon whose four endpoints alternate around the curve, and
whose interiors lie on the same side of it, must meet.

## What the proof actually uses, and what it therefore assumes

The blueprint's proof is three sentences, and it uses exactly three things about the *second*
crosscut: its interior is connected, its interior lies in the same region of `ℝ² ∖ C` as the
first crosscut's, and its two endpoints are limits of its interior lying one on each of the two
arcs. **Nothing about the second crosscut is polygonal, and nothing about it is simple.** So the
core statement here, `IsPolygonalCrosscut.inter_cover_nonempty`, takes the second crosscut as a
bare preconnected set `Q` — the blueprint's `P₂ ∖ {endpoints}` — with two named points of
`closure Q`. This is not a weakening: the polygonality of `P₂` is a hypothesis of the blueprint's
corollary that its proof never consumes, and dropping it is what lets a consumer apply the
corollary to a *drawn* edge of a plane graph, which is a topological arc.

`IsPolygonalCrosscut.arc_inter_cover_nonempty` is the same statement with `Q` presented as
`P ∖ {w₁, w₂}` for a simple arc `P` from `w₁` to `w₂`, which is the blueprint's own reading; the
two hypotheses about `closure Q` are then automatic (`IsArcBetween.left_mem_closure_diff`).

## The alternation hypothesis

"The endpoints alternate around `C`" is, concretely, that one endpoint of the second crosscut
lies on the first arc and not the second, and the other the other way round. That is how the
core statement takes it. The packaged form `IsPolygonalCrosscut.alternating_inter_nonempty`
takes instead the shape a plane-graph argument produces — two arcs `A, B` meeting exactly in the
two cut points `{p, q}`, one endpoint in `A ∖ {p, q}` and one in `B ∖ {p, q}` — which is
verbatim the conclusion of `Graph.IsK33Config.chords_alternate`, and derives the
non-memberships from `A ∩ B = {p, q}`.

## The "same side" hypothesis, in three interchangeable forms

Theorem 2.8 is parametrized by a reference point `y` in the region of `ℝ² ∖ C` that the first
crosscut does *not* enter, so "the region the crosscut enters" is `farRegion C.carrier y`. The
second crosscut's interior has to lie there too. A consumer may supply that as

* `Q ⊆ farRegion C.carrier y` — the primitive form;
* `Q ⊆ connectedComponentIn C.carrierᶜ z` for some point `z` of the first crosscut off `C`
  — literally "both interiors lie in the same component", which is what a plane-graph argument
  has in hand (`IsPolygonalCrosscut.connectedComponentIn_cover_eq` converts it);
* `Q ⊆ inside C.carrier` with `y ∈ outside C.carrier`, or `Q ⊆ outside C.carrier` with
  `y ∈ inside C.carrier` — the blueprint's literal "the same one of `Int(C)`, `Ext(C)`".

## How the `K(3,3)` argument closes on this

`alternating_inter_nonempty` was written against `Graph.IsK33Config.chords_alternate`, and the
fit was checked: with `hK33 : Graph.IsK33Config G x y e`, `hd : Graph.IsDrawing G drawing`,
`hcross : IsPolygonalCrosscut C J₁ J₂ K a k yref` the realization of the chord `e s (s+1)` as a
crosscut, and `hside` the "same side" clause supplied by
`Graph.IsK33Config.exists_two_chords_same_side`, the last step is one term:

```
obtain ⟨A, B, hAarc, hBarc, hunion, hinter, hw₁, hw₂⟩ := hK33.chords_alternate hd s
obtain ⟨hA, hB⟩ := hreal A B hAarc hBarc hunion
exact hcross.alternating_inter_nonempty hA hB hinter
  (hd.edge_isArcBetween (hK33.isLink (s + 1) (s + 1 + 1))) hside hw₁ hw₂
```

with `hreal` the still-missing realization step: the hexagon, as a polygonal Jordan curve cut
into the two arcs `A` and `B`, presented as a `ClosedPolygon` with `C.arc a k = A` and
`C.arc (a + k) (m + 3 - k) = B`. Everything on either side of that step is in place. Note that
the two arcs must be obtained from `chords_alternate` *before* the realization, since it is
those particular sets the realization has to reproduce.

## Blueprint

* `IsArcBetween.isPreconnected_diff`, `IsArcBetween.left_mem_closure_diff`,
  `IsArcBetween.right_mem_closure_diff` — the interior of an arc is connected and has both
  endpoints in its closure. General-purpose; they belong in `Subarc.lean`.
* `IsPolygonalCrosscut.connectedComponentIn_cover_eq` — the region the crosscut enters is the
  component of any of its points off `C`.
* `IsPolygonalCrosscut.inter_cover_nonempty` — `cor:alternating-crosscuts`, core form.
* `IsPolygonalCrosscut.arc_inter_cover_nonempty` — the same for a second crosscut presented as
  a simple arc.
* `IsPolygonalCrosscut.alternating_inter_nonempty` — the same in the two-arcs shape that
  `Graph.IsK33Config.chords_alternate` produces.
* `IsPolygonalCrosscut.alternating_inter_nonempty_of_same_side` — the same with "both interiors
  lie in one component of `ℝ² ∖ C`" as the side hypothesis.
* `IsPolygonalCrosscut.alternating_inter_nonempty_inside`,
  `…_outside` — the blueprint's literal cases (a) and (b).
* `alternating_crosscuts` — `cor:alternating-crosscuts`, bundled.
-/

open Set unitInterval

namespace Schoenflies

/-! ## The interior of an arc

`openArc f` is `f '' Ioo 0 1`; for an arc between two named points it is the arc minus those
points (`openArc_eq_diff`). The two facts the corollary needs — that the interior is connected,
and that each endpoint lies in its closure — are `Schoenflies.IsArcBetween.isPreconnected_diff`
and `…left_mem_closure_diff` in `Schoenflies/Subarc.lean`, where three modules can share them.
-/

variable {A : Set Plane} {p q : Plane}

/-! ## The corollary -/

variable {m m₁ m₂ : ℕ} {C : ClosedPolygon m} {J₁ : ClosedPolygon m₁} {J₂ : ClosedPolygon m₂}
  {K : List Piece} {a : ZMod (m + 3)} {k : ℕ} {y : Plane}

namespace IsPolygonalCrosscut

variable (h : IsPolygonalCrosscut C J₁ J₂ K a k y)
include h

/-- **The region the crosscut enters is the component of any of its points off `C`.** This is
what lets "both crosscuts lie on the same side" be supplied as a statement about one connected
component, which is the form a plane-graph argument has it in. -/
theorem connectedComponentIn_cover_eq {z : Plane} (hz : z ∈ cover K) (hzC : z ∉ C.carrier) :
    connectedComponentIn C.carrierᶜ z = farRegion C.carrier y :=
  h.regionPairC.left.connectedComponentIn_eq C.isSeparating_carrier
    (diff_subset_farRegion h.avoids ⟨hz, hzC⟩)

/-- **Corollary 2.9, core form.** Let `K` be a crosscut of `C` cutting it at `a` and `a + k`, and
let `Q` be a connected set lying in the same region of `ℝ² ∖ C` as `K` — the interior of a second
crosscut. If `Q` has in its closure a point of the first arc that is not on the second, and a
point of the second arc that is not on the first — that is, if the endpoints of the two crosscuts
alternate — then `Q` meets `K`.

The proof is the blueprint's. By Theorem 2.8 the region minus the first crosscut is the union of
the two cells; `Q`, being connected and (for contradiction) missing the first crosscut, lies in
one of them; and the closure of that cell meets `C` in one arc only
(`IsPolygonalCrosscut.closure_cell_inter₁`), so one of the two named points cannot be there. -/
theorem inter_cover_nonempty {Q : Set Plane} {w₁ w₂ : Plane}
    (hconn : IsPreconnected Q) (hside : Q ⊆ farRegion C.carrier y)
    (hw₁ : w₁ ∈ closure Q) (hw₂ : w₂ ∈ closure Q)
    (hw₁A : w₁ ∈ C.arc a k) (hw₁B : w₁ ∉ C.arc (a + k) (m + 3 - k))
    (hw₂B : w₂ ∈ C.arc (a + k) (m + 3 - k)) (hw₂A : w₂ ∉ C.arc a k) :
    (Q ∩ cover K).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hempty
  -- The second crosscut's interior lies in the region minus the first crosscut.
  have hsub : Q ⊆ farRegion C.carrier y \ cover K :=
    fun z hz => ⟨hside hz, fun hzK => hempty z ⟨hz, hzK⟩⟩
  -- It is nonempty, because it has a point in its closure.
  obtain ⟨z, hz⟩ : Q.Nonempty := by
    by_contra hQ
    rw [Set.not_nonempty_iff_eq_empty] at hQ
    rw [hQ, closure_empty] at hw₁
    simp at hw₁
  have hzcell : z ∈ farRegion J₁.carrier y ∪ farRegion J₂.carrier y := by
    rw [← h.region_eq]; exact hsub hz
  -- Being connected, it lies in a single cell; the closure of that cell meets `C` in one arc.
  rcases hzcell with hz₁ | hz₂
  · have hQ₁ : Q ⊆ farRegion J₁.carrier y := by
      have hcc := hconn.subset_connectedComponentIn hz hsub
      rwa [h.cell_isComponent₁ z hz₁] at hcc
    have hmem : w₂ ∈ closure (farRegion J₁.carrier y) ∩ C.carrier :=
      ⟨closure_mono hQ₁ hw₂, C.arc_subset_carrier _ _ hw₂B⟩
    rw [h.closure_cell_inter₁] at hmem
    exact hw₂A hmem
  · have hQ₂ : Q ⊆ farRegion J₂.carrier y := by
      have hcc := hconn.subset_connectedComponentIn hz hsub
      rwa [h.cell_isComponent₂ z hz₂] at hcc
    have hmem : w₁ ∈ closure (farRegion J₂.carrier y) ∩ C.carrier :=
      ⟨closure_mono hQ₂ hw₁, C.arc_subset_carrier _ _ hw₁A⟩
    rw [h.closure_cell_inter₂] at hmem
    exact hw₁B hmem

/-- **Corollary 2.9 for a second crosscut presented as a simple arc.** `P` is an arc from `w₁` to
`w₂` whose interior `P ∖ {w₁, w₂}` lies in the same region of `ℝ² ∖ C` as the first crosscut, and
whose endpoints alternate with the first crosscut's around `C`. Then `P` meets the first
crosscut — and in fact it does so in the *interior* of `P`, which is what the conclusion of
`inter_cover_nonempty` says. -/
theorem arc_inter_cover_nonempty {P : Set Plane} {w₁ w₂ : Plane}
    (hP : IsArcBetween P w₁ w₂) (hside : P \ {w₁, w₂} ⊆ farRegion C.carrier y)
    (hw₁A : w₁ ∈ C.arc a k) (hw₁B : w₁ ∉ C.arc (a + k) (m + 3 - k))
    (hw₂B : w₂ ∈ C.arc (a + k) (m + 3 - k)) (hw₂A : w₂ ∉ C.arc a k) :
    (P ∩ cover K).Nonempty := by
  obtain ⟨z, hzQ, hzK⟩ := h.inter_cover_nonempty hP.isPreconnected_diff hside
    hP.left_mem_closure_diff hP.right_mem_closure_diff hw₁A hw₁B hw₂B hw₂A
  exact ⟨z, hzQ.1, hzK⟩

/-- **Corollary 2.9 in the shape a plane-graph argument produces it.** The two arcs of `C` cut off
by the first crosscut are handed over as sets `A, B` meeting exactly in the two cut points
`{p, q}`; the second crosscut is an arc from `w₁` to `w₂` with `w₁` interior to `A` and `w₂`
interior to `B`. This is verbatim the data `Graph.IsK33Config.chords_alternate` returns. -/
theorem alternating_inter_nonempty {A B P : Set Plane} {p q w₁ w₂ : Plane}
    (hA : C.arc a k = A) (hB : C.arc (a + k) (m + 3 - k) = B)
    (hAB : A ∩ B = ({p, q} : Set Plane))
    (hP : IsArcBetween P w₁ w₂) (hside : P \ {w₁, w₂} ⊆ farRegion C.carrier y)
    (hw₁ : w₁ ∈ A \ ({p, q} : Set Plane)) (hw₂ : w₂ ∈ B \ ({p, q} : Set Plane)) :
    (P ∩ cover K).Nonempty := by
  -- A point interior to one arc is off the other, since the two arcs meet only in `{p, q}`.
  refine h.arc_inter_cover_nonempty hP hside (hA ▸ hw₁.1) ?_ (hB ▸ hw₂.1) ?_
  · rw [hB]; exact fun hmem => hw₁.2 (hAB ▸ Set.mem_inter hw₁.1 hmem)
  · rw [hA]; exact fun hmem => hw₂.2 (hAB ▸ Set.mem_inter hmem hw₂.1)

/-- **Corollary 2.9 with "the same side" read as "the same connected component".** The point `z`
is any point of the first crosscut off `C`; the hypothesis is that the interior of the second
crosscut lies in the component of `ℝ² ∖ C` containing `z`. -/
theorem alternating_inter_nonempty_of_same_side {A B P : Set Plane} {p q w₁ w₂ z : Plane}
    (hz : z ∈ cover K) (hzC : z ∉ C.carrier)
    (hA : C.arc a k = A) (hB : C.arc (a + k) (m + 3 - k) = B)
    (hAB : A ∩ B = ({p, q} : Set Plane))
    (hP : IsArcBetween P w₁ w₂)
    (hside : P \ {w₁, w₂} ⊆ connectedComponentIn C.carrierᶜ z)
    (hw₁ : w₁ ∈ A \ ({p, q} : Set Plane)) (hw₂ : w₂ ∈ B \ ({p, q} : Set Plane)) :
    (P ∩ cover K).Nonempty :=
  h.alternating_inter_nonempty hA hB hAB hP
    (hside.trans (h.connectedComponentIn_cover_eq hz hzC).subset) hw₁ hw₂

/-- **Corollary 2.9, case (a):** both crosscuts run inside `C`. The reference point of the first
crosscut lying in `Ext(C)` is exactly the statement that the first crosscut runs inside. -/
theorem alternating_inter_nonempty_inside {A B P : Set Plane} {p q w₁ w₂ : Plane}
    (hy : y ∈ outside C.carrier)
    (hA : C.arc a k = A) (hB : C.arc (a + k) (m + 3 - k) = B)
    (hAB : A ∩ B = ({p, q} : Set Plane))
    (hP : IsArcBetween P w₁ w₂) (hside : P \ {w₁, w₂} ⊆ inside C.carrier)
    (hw₁ : w₁ ∈ A \ ({p, q} : Set Plane)) (hw₂ : w₂ ∈ B \ ({p, q} : Set Plane)) :
    (P ∩ cover K).Nonempty :=
  h.alternating_inter_nonempty hA hB hAB hP
    (hside.trans (C.isSeparating_carrier.farRegion_eq_inside hy).symm.subset) hw₁ hw₂

/-- **Corollary 2.9, case (b):** both crosscuts run outside `C`. -/
theorem alternating_inter_nonempty_outside {A B P : Set Plane} {p q w₁ w₂ : Plane}
    (hy : y ∈ inside C.carrier)
    (hA : C.arc a k = A) (hB : C.arc (a + k) (m + 3 - k) = B)
    (hAB : A ∩ B = ({p, q} : Set Plane))
    (hP : IsArcBetween P w₁ w₂) (hside : P \ {w₁, w₂} ⊆ outside C.carrier)
    (hw₁ : w₁ ∈ A \ ({p, q} : Set Plane)) (hw₂ : w₂ ∈ B \ ({p, q} : Set Plane)) :
    (P ∩ cover K).Nonempty :=
  h.alternating_inter_nonempty hA hB hAB hP
    (hside.trans (C.isSeparating_carrier.farRegion_eq_outside hy).symm.subset) hw₁ hw₂

end IsPolygonalCrosscut

/-- **Corollary 2.9 (alternating crosscuts intersect).** Let `C` be a simple closed polygon and
`K` a polygonal crosscut of it cutting it at the vertices `a` and `a + k`, with `J₁` and `J₂` the
two closed polygons it forms with the two arcs `A` and `B`, and `y` a point of the region of
`ℝ² ∖ C` the crosscut does not enter. Let `P` be a second crosscut: a simple arc from `w₁` to
`w₂`, with interior in the same region of `ℝ² ∖ C` as `K`, and with its two endpoints alternating
with `K`'s around `C` — one interior to `A`, the other interior to `B`. Then the two crosscuts
meet.

The blueprint also assumes `P` polygonal and its four endpoints distinct. Neither is used: the
distinctness of the endpoints is subsumed by `w₁` and `w₂` being interior to different arcs, and
polygonality of `P` plays no part in the argument at all. -/
theorem alternating_crosscuts {A B P : Set Plane} {p q w₁ w₂ : Plane}
    (h : IsPolygonalCrosscut C J₁ J₂ K a k y)
    (hA : C.arc a k = A) (hB : C.arc (a + k) (m + 3 - k) = B)
    (hAB : A ∩ B = ({p, q} : Set Plane))
    (hP : IsArcBetween P w₁ w₂) (hside : P \ {w₁, w₂} ⊆ farRegion C.carrier y)
    (hw₁ : w₁ ∈ A \ ({p, q} : Set Plane)) (hw₂ : w₂ ∈ B \ ({p, q} : Set Plane)) :
    (P ∩ cover K).Nonempty :=
  h.alternating_inter_nonempty hA hB hAB hP hside hw₁ hw₂

end Schoenflies

end

-- Schoenflies.FreshAccess
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/




/-!
# Access from a fresh anchor, for `thm:finite-transfer`(b)

Direction (b) of `thm:finite-transfer` transfers a target refinement back to the source. Every
step of its induction is the same as direction (a)'s except one: when the target ear starts at
a point of `S`, that point is by hypothesis a fresh image `u(a)` of an anchor `a ∈ 𝒜`, and the
*source* endpoint `a` lies on the wild curve `C`, where no polygonal skeleton reaches it and
`lem:polygonal-side-accessibility` says nothing. The blueprint's paragraph is:

> The union `K` of all old closed nonboundary edges and the finitely many source ears already
> inserted is compact and does not contain `a`. By `lem:tangent-cone`, a tangent disk at `a`
> contains an open cone of access segments. By `lem:compact-separation`(c), shrink that cone
> until it misses `K`. Its punctured part is connected, lies in the complement of the current
> skeleton, and accumulates at `a`; therefore it lies in the unique current source 2-cell just
> identified. It supplies the required access arc.

That paragraph is proved here, end to end, as `Schoenflies.polyAccessible_of_stronglyAccessible`.

## The three facts about the cone that the paragraph needs

`Schoenflies.accessCone` is on `main` (`Schoenflies/Accessible.lean`) with its openness, its
truncation, and `StronglyAccessible.exists_cone` — a cone of *any* radius below the radius of
the tangent disk lies in the domain, which is exactly the shrinking the paragraph performs.
What was missing is the three properties that make it usable as the connected set of
`lem:cellulation-invariants`(i):

* it is **convex**, hence preconnected (`convex_accessCone`, `isPreconnected_accessCone`) —
  the condition `‖x - p‖/2 < ⟪v, x - p⟫` is the superlevel set of a concave function and the
  truncation is a ball;
* the apex is in its **closure** (`mem_closure_accessCone`) — this is "accumulates at `a`",
  and it is what identifies the cell;
* it contains a straight **access segment** from the apex (`polyAccessible_accessCone`), which
  is `Schoenflies.PolyAccessible` in the shape `lem:accessible-endpoints` consumes.

Note that no *puncturing* is needed: `Schoenflies.notMem_accessCone` says the apex is not in the
cone to begin with, so the blueprint's "its punctured part" is the cone itself.

## Which 2-cell, and why that is a hypothesis

"Therefore it lies in the unique current source 2-cell just identified" has two halves. That the
cone lies in *some* 2-cell is proved here, from `Schoenflies.CellsAbsorb` — the same single
hypothesis `Schoenflies/SkeletonAccess.lean` carries, discharged by
`Schoenflies.cellsAbsorb_of_isComponent` or `.cellsAbsorb_of_isComponent_in` — together with a
covering clause. That the cell is the *prescribed* one is the separate combinatorial paragraph
of the blueprint ("each of the resulting outer subedges is incident with exactly one source
2-cell … hence exactly one descendant 2-cell remains incident with `a`"), an induction over the
ear sequence, and it enters here as the hypothesis `hunique`: *the only cell whose closure
contains `a` is `F`*. That is a statement about the ear induction, not about the geometry of the
cone, and the induction is what will discharge it.

## Blueprint

* `Schoenflies.convex_accessCone`, `Schoenflies.isPreconnected_accessCone`,
  `Schoenflies.mem_closure_accessCone`, `Schoenflies.polyAccessible_accessCone` — the three
  properties of the cone of `lem:tangent-cone` that `thm:finite-transfer`(b) uses.
* `Schoenflies.exists_accessCone_disjoint` — "by `lem:compact-separation`(c), shrink that cone
  until it misses `K`", combining `lem:tangent-cone` with `lem:compact-separation`(c).
* `Schoenflies.accessCone_subset_cell` — "its punctured part is connected, lies in the
  complement of the current skeleton, and accumulates at `a`; therefore it lies in the unique
  current source 2-cell", from `lem:cellulation-invariants`(i) in the `CellsAbsorb` reading.
* `Schoenflies.CellsAbsorbIn`, `Schoenflies.accessCone_subset_cell_in` — the domain-restricted
  form actually used in direction (b): the access cone already lies in the Jordan domain, so
  absorption is needed only for connected subsets of that domain.
* `Schoenflies.polyAccessible_of_stronglyAccessible` — the whole paragraph: a strongly
  accessible point of the wild curve is polygonally accessible from the current source 2-cell
  incident with it. This is the one input direction (b) needs beyond direction (a).
* `Schoenflies.polyAccessible_of_stronglyAccessible_in` — the same conclusion from the
  domain-restricted absorption interface.
-/

open Metric Set

namespace Schoenflies

variable {D K F N : Set Plane} {cells : Set (Set Plane)} {p v a z : Plane} {r s t ε : ℝ}

/-! ### The cone is convex

`accessCone p v s` is cut out of the ball `B(p, s)` by `‖x - p‖/2 < ⟪v, x - p⟫`. Both halves
are convex — the second because `y ↦ ⟪v, y⟫ - ‖y‖/2` is concave — so the cone is, and in
particular it is connected, which is what `lem:cellulation-invariants`(i) asks of it. -/

/-- The truncated access cone is convex. -/
theorem convex_accessCone (p v : Plane) (s : ℝ) : Convex ℝ (accessCone p v s) := by
  rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ α β hα hβ hαβ
  have hβ' : β = 1 - α := by linarith
  subst hβ'
  -- Abbreviations for the two distances and the two inner products.
  set A := ‖x - p‖ with hA
  set B := ‖y - p‖ with hB
  set Ix := inner ℝ v (x - p) with hIx
  set Iy := inner ℝ v (y - p) with hIy
  -- Everything happens in the translated coordinates.
  have hshift : α • x + (1 - α) • y - p = α • (x - p) + (1 - α) • (y - p) := by module
  have hnorm : ‖α • x + (1 - α) • y - p‖ ≤ α * A + (1 - α) * B := by
    rw [hshift]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hα,
      abs_of_nonneg hβ]
  have hinner : inner ℝ v (α • x + (1 - α) • y - p) = α * Ix + (1 - α) * Iy := by
    rw [hshift, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  -- A convex combination lies between the minimum and the maximum of its two arguments.
  have hcomb : ∀ c d : ℝ, min c d ≤ α * c + (1 - α) * d ∧ α * c + (1 - α) * d ≤ max c d := by
    intro c d
    have h1 : α * min c d ≤ α * c := mul_le_mul_of_nonneg_left (min_le_left _ _) hα
    have h2 : (1 - α) * min c d ≤ (1 - α) * d := mul_le_mul_of_nonneg_left (min_le_right _ _) hβ
    have h3 : α * c ≤ α * max c d := mul_le_mul_of_nonneg_left (le_max_left _ _) hα
    have h4 : (1 - α) * d ≤ (1 - α) * max c d := mul_le_mul_of_nonneg_left (le_max_right _ _) hβ
    constructor <;> nlinarith
  refine ⟨hnorm.trans_lt (lt_of_le_of_lt (hcomb A B).2 (max_lt hx1 hy1)), ?_⟩
  -- The cone defect `⟪v, z⟫ - ‖z‖/2` is at least the minimum of the two defects, so positive.
  rw [hinner]
  have hdef : min (Ix - A / 2) (Iy - B / 2) ≤ α * (Ix - A / 2) + (1 - α) * (Iy - B / 2) :=
    (hcomb (Ix - A / 2) (Iy - B / 2)).1
  have hminpos : 0 < min (Ix - A / 2) (Iy - B / 2) :=
    lt_min (by linarith) (by linarith)
  nlinarith

/-- The truncated access cone is preconnected: it is convex. -/
theorem isPreconnected_accessCone (p v : Plane) (s : ℝ) :
    IsPreconnected (accessCone p v s) := (convex_accessCone p v s).isPreconnected

/-! ### The cone accumulates at its apex

`Schoenflies.notMem_accessCone` says the apex is *not* a point of the cone; this says it is a
limit of points of it. That is the blueprint's "accumulates at `a`", and it is what turns
"the cone lies in some 2-cell" into "the cone lies in a 2-cell incident with `a`". -/

/-- The inner product of a unit vector with itself clears the cone condition. Used three times
below, always to point the access segment along the axis of the cone. -/
private theorem half_lt_inner_self (hv : ‖v‖ = 1) : 1 / 2 < inner ℝ v v := by
  rw [real_inner_self_eq_norm_sq, hv]
  norm_num

/-- The distance from the apex to a point of the axis. -/
private theorem dist_apex_axis (hv : ‖v‖ = 1) (ht : 0 < t) : dist p (p + t • v) = t := by
  have hshift : p + t • v - p = t • v := by module
  rw [dist_comm, dist_eq_norm, hshift, norm_smul, Real.norm_eq_abs, abs_of_pos ht, hv, mul_one]

/-- The apex lies in the closure of its own access cone. -/
theorem mem_closure_accessCone (hv : ‖v‖ = 1) (hs : 0 < s) : p ∈ closure (accessCone p v s) := by
  refine Metric.mem_closure_iff.2 fun ε hε => ⟨p + (min ε s / 2) • v, ?_, ?_⟩
  · have hpos : 0 < min ε s / 2 := by positivity
    have hlt : min ε s / 2 < s := by
      have := min_le_right ε s
      linarith
    exact mem_accessCone hv (half_lt_inner_self hv) hpos hlt
  · have hpos : 0 < min ε s / 2 := by positivity
    rw [dist_apex_axis hv hpos]
    have := min_le_left ε s
    linarith

/-- **The straight access segment.** The cone contains an open segment leaving the apex, so the
apex is polygonally accessible from anything containing the cone. This is `PolyAccessible` in
the shape `lem:accessible-endpoints` consumes. -/
theorem polyAccessible_accessCone (hv : ‖v‖ = 1) (hs : 0 < s) (hsub : accessCone p v s ⊆ N) :
    PolyAccessible N p := by
  have hhalf : (0:ℝ) < s / 2 := by linarith
  have hmono : accessCone p v (s / 2) ⊆ accessCone p v s := accessCone_mono (by linarith)
  have hz : p + (s / 2) • v ∈ accessCone p v s :=
    mem_accessCone hv (half_lt_inner_self hv) hhalf (by linarith)
  refine PolyAccessible.of_openSegment (hsub hz) ?_
  exact ((openSegment_subset_accessCone hv (half_lt_inner_self hv) hhalf).trans hmono).trans hsub

/-! ### Shrinking the cone off the compact part already built -/

/-- **"Shrink that cone until it misses `K`."** A strongly accessible point off a compact set
has an access cone into the domain that is disjoint from that set. `lem:tangent-cone` supplies
the cone and `lem:compact-separation`(c) the radius. -/
theorem exists_accessCone_disjoint (h : StronglyAccessible D a) (hK : IsCompact K) (ha : a ∉ K) :
    ∃ (v : Plane) (s : ℝ), ‖v‖ = 1 ∧ 0 < s ∧ accessCone a v s ⊆ D ∧
      Disjoint (accessCone a v s) K := by
  obtain ⟨v, hv, r, hr, hcone⟩ := h.exists_cone
  obtain ⟨ρ, hρ, hball⟩ := Plane.exists_ball_subset_diff isOpen_univ hK ⟨mem_univ a, ha⟩
  refine ⟨v, min r ρ, hv, lt_min hr hρ, hcone _ (min_le_left _ _), ?_⟩
  refine Set.disjoint_left.2 fun x hx hxK => ?_
  exact (hball (accessCone_subset_ball_self (accessCone_mono (min_le_right r ρ) hx))).2 hxK

/-! ### Which cell the cone lies in -/

/-- Absorption by cells for connected sets already known to lie in an ambient domain.  This is
the precise form needed for a tangent cone inside a Jordan domain when `K` contains only the
closed nonboundary edges and not the wild boundary itself. -/
def CellsAbsorbIn (D K : Set Plane) (cells : Set (Set Plane)) : Prop :=
  ∀ N : Set Plane, N ⊆ D → IsPreconnected N → Disjoint N K →
    ∀ R ∈ cells, (N ∩ R).Nonempty → N ⊆ R

/-- Global absorption implies its domain-restricted form. -/
theorem CellsAbsorb.cellsAbsorbIn (h : CellsAbsorb K cells) : CellsAbsorbIn D K cells :=
  fun N _ hN hdisj R hR hmeet => h N hN hdisj R hR hmeet

/-- **"Therefore it lies in the unique current source 2-cell just identified."** A connected set
disjoint from the current skeleton, contained in a region the cells cover, lies in a single
cell; the closure clause then names it.

`hcover` is the covering half of `lem:cellulation-invariants`(i) — every point of the region off
the skeleton is in an open cell — and `habs` is the absorption half, `Schoenflies.CellsAbsorb`.
`hunique` is the combinatorial paragraph of `thm:finite-transfer`(b), not a geometric fact: it
says that exactly one current 2-cell is incident with `a`. -/
theorem accessCone_subset_cell (habs : CellsAbsorb K cells)
    (hcover : ∀ x ∈ D, x ∉ K → ∃ R ∈ cells, x ∈ R)
    (hunique : ∀ R ∈ cells, a ∈ closure R → R = F)
    (hv : ‖v‖ = 1) (hs : 0 < s) (hD : accessCone a v s ⊆ D)
    (hdisj : Disjoint (accessCone a v s) K) :
    accessCone a v s ⊆ F := by
  -- Some point of the cone lies in some cell, and absorption carries the whole cone into it.
  obtain ⟨x, hx⟩ := accessCone_nonempty hv hs
  obtain ⟨R, hR, hxR⟩ := hcover x (hD hx) (Set.disjoint_left.1 hdisj hx)
  have hsub : accessCone a v s ⊆ R :=
    habs _ (isPreconnected_accessCone a v s) hdisj R hR ⟨x, hx, hxR⟩
  -- The cone accumulates at `a`, so `R` is incident with `a`, so `R` is the prescribed cell.
  rw [← hunique R hR (closure_mono hsub (mem_closure_accessCone hv hs))]
  exact hsub

/-- The unique-cell argument with absorption required only inside the ambient domain. -/
theorem accessCone_subset_cell_in (habs : CellsAbsorbIn D K cells)
    (hcover : ∀ x ∈ D, x ∉ K → ∃ R ∈ cells, x ∈ R)
    (hunique : ∀ R ∈ cells, a ∈ closure R → R = F)
    (hv : ‖v‖ = 1) (hs : 0 < s) (hD : accessCone a v s ⊆ D)
    (hdisj : Disjoint (accessCone a v s) K) :
    accessCone a v s ⊆ F := by
  obtain ⟨x, hx⟩ := accessCone_nonempty hv hs
  obtain ⟨R, hR, hxR⟩ := hcover x (hD hx) (Set.disjoint_left.1 hdisj hx)
  have hsub : accessCone a v s ⊆ R :=
    habs _ hD (isPreconnected_accessCone a v s) hdisj R hR ⟨x, hx, hxR⟩
  rw [← hunique R hR (closure_mono hsub (mem_closure_accessCone hv hs))]
  exact hsub

/-! ### The paragraph -/

/-- **The source access arc at a fresh anchor** — the one input `thm:finite-transfer`(b) needs
beyond direction (a).

A strongly accessible point `a` of the wild curve, off the compact set `K` of everything already
drawn, is polygonally accessible from the current source 2-cell `F` incident with it. Compare
`lem:polygonal-side-accessibility`, which does the same job at every point *off* `C` and is
useless here precisely because `a ∈ C`.

`lem:accessible-endpoints` (`Schoenflies.exists_crosscut_of_polyAccessible`) turns this, together
with the accessibility of the other endpoint, into the polygonal crosscut the ear needs. -/
theorem polyAccessible_of_stronglyAccessible (h : StronglyAccessible D a) (hK : IsCompact K)
    (ha : a ∉ K) (habs : CellsAbsorb K cells)
    (hcover : ∀ x ∈ D, x ∉ K → ∃ R ∈ cells, x ∈ R)
    (hunique : ∀ R ∈ cells, a ∈ closure R → R = F) :
    PolyAccessible F a := by
  obtain ⟨v, s, hv, hs, hD, hdisj⟩ := exists_accessCone_disjoint h hK ha
  exact polyAccessible_accessCone hv hs
    (accessCone_subset_cell habs hcover hunique hv hs hD hdisj)

/-- The fresh-anchor paragraph with the absorption invariant stated only inside the Jordan
domain, where the tangent cone is already known to lie. -/
theorem polyAccessible_of_stronglyAccessible_in (h : StronglyAccessible D a)
    (hK : IsCompact K) (ha : a ∉ K) (habs : CellsAbsorbIn D K cells)
    (hcover : ∀ x ∈ D, x ∉ K → ∃ R ∈ cells, x ∈ R)
    (hunique : ∀ R ∈ cells, a ∈ closure R → R = F) :
    PolyAccessible F a := by
  obtain ⟨v, s, hv, hs, hD, hdisj⟩ := exists_accessCone_disjoint h hK ha
  exact polyAccessible_accessCone hv hs
    (accessCone_subset_cell_in habs hcover hunique hv hs hD hdisj)

end Schoenflies

end

