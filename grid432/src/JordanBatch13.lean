import JordanBatch04
import JordanBatch05
import JordanBatch09
import JordanBatch11
import JordanBatch12

-- Schoenflies.SquareCycle
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/



/-!
# The subdivided boundary of a square is a cycle

`Schoenflies.SquaresTwoConnected`, the last hypothesis between this library and
`thm:jordan`, discharged.

## What has to be built

`Schoenflies.squareGraph pieces points c r` is the part of a polygonal overlay lying on the
boundary of the axis-parallel square of `ℓ^∞`-radius `r` about `c`, when the four sides of that
square are among the overlay's source segments.  It is the subdivided boundary of the square,
so it is a cycle, and `Graph.IsLongCycle.isTwoConnected` finishes.  What is missing on `main`
is the **cyclic order** of the cut points: the graph is presented as a set of edges, with
nothing saying which edge follows which.

## The route

One real-valued coordinate does the whole of it.  `Schoenflies.sqCoord c r` is the *perimeter
coordinate*: the distance travelled from the north-east corner going counterclockwise round the
boundary, a number in `[0, 8r)`.  It is affine on each side, and it is the ordering tool of
`Schoenflies/SegmentOrder.lean` — distance from the side's first corner — with an offset.

* `Graph.IsIncWalk` is a walk along which a chosen real function strictly increases.  Such a
  walk is automatically a **path** (`Graph.IsIncWalk.isPath`): the freshness clause of
  `Graph.IsPath` says the vertex a step departs from is not visited later, and a vertex visited
  later has a strictly larger value.  This is the only place where "the cut points are in
  order" is turned into a combinatorial statement, and it replaces every argument about
  distinctness of vertices.
* `Schoenflies.exists_incWalk_of_chain` is the one-dimensional heart: a finite family of
  nondegenerate segments inside one ambient segment `[a, b]`, with pairwise disjoint interiors,
  with every end of every one of them interior to none of them, and covering `[a, b]`, is a
  **chain** from `a` to `b` — an `IsIncWalk` for the coordinate `dist a ·` whose edge list is
  exactly the family.  The induction is on the number of segments, and the step is
  `Schoenflies.exists_next_piece`: the piece leaving the current point is the one covering a
  point just beyond it, "just" being measured by the least end-coordinate strictly ahead.
* The four sides are chained separately and concatenated.  The concatenation is a closed walk
  at the north-east corner, so its last edge is split off (`Graph.IsIncWalk.split_last`) and
  becomes the distinguished edge of `Graph.IsCycleThrough`.

## Blueprint

* `Schoenflies.squaresTwoConnected` — the hypothesis `Schoenflies.SquaresTwoConnected` of
  `thm:arc-complement`, discharged.  In the blueprint this is the unstated step of
  "it follows inductively from `lem:union-two-connected` that `Γ_i` is 2-connected": the
  induction starts from one subdivided square boundary, and that it is a cycle is taken for
  granted there.
* `Schoenflies.exists_isLongCycle_squareGraph` — the cycle itself, with the clause that makes
  it usable: the cycle graph **is** `squareGraph`, not merely a subgraph of it.  A consumer
  wanting the boundary cycle of a square as an object, rather than 2-connectedness, takes it
  from here.
* `Schoenflies.exists_incWalk_insideEdges` — the subdivision of one source segment of a
  polygonal overlay, as a **path**.  `Schoenflies/SquareMeshConnected.lean` names exactly this
  as the theorem missing from `main` that blocks `prop:anchored-square-mesh` from being carried
  over to `Schoenflies.squareMesh`.  Its own ground is `Schoenflies.exists_incWalk_of_chain`,
  which knows nothing about overlays either.
* `Graph.IsIncWalk` — no blueprint statement; it is the device that makes
  `lem:polygonal-overlay`'s cut points into an ordered cycle.
-/

open Metric Set
open scoped Graph

/-! ## Part 1: a walk along which a real function increases -/

namespace Graph

variable {α β : Type*} {G H : Graph α β} {f g : α → ℝ} {u v w x : α} {e : β}
  {W W₁ W₂ : List β}

/-- **A walk along which `f` strictly increases.**  The point of the definition is
`Graph.IsIncWalk.isPath`: a walk that cannot come back is a path, and no argument about the
distinctness of the vertices has to be made anywhere else. -/
inductive IsIncWalk (G : Graph α β) (f : α → ℝ) : α → List β → α → Prop
  /-- The empty walk, at a vertex of the graph. -/
  | nil {x : α} (hx : x ∈ V(G)) : G.IsIncWalk f x [] x
  /-- A step to a vertex of strictly larger value, followed by an increasing walk. -/
  | cons {u w v : α} {e : β} {W : List β} (hl : G.IsLink e u w) (hf : f u < f w)
      (hW : G.IsIncWalk f w W v) : G.IsIncWalk f u (e :: W) v

namespace IsIncWalk

theorem isWalk (h : G.IsIncWalk f u W v) : G.IsWalk u W v := by
  induction h with
  | nil hx => exact .nil hx
  | cons hl _ _ ih => exact .cons hl ih

/-- Every vertex the walk visits has value at least the source's. -/
theorem source_le (h : G.IsIncWalk f u W v) : ∀ x ∈ G.walkVertices u W, f u ≤ f x := by
  induction h with
  | nil hy =>
    intro x hx
    rw [walkVertices_nil, mem_singleton_iff] at hx
    exact le_of_eq (by rw [hx])
  | @cons u w v e W hl hf _ ih =>
    intro x hx
    rcases mem_walkVertices_cons hl hx with rfl | hx'
    · exact le_rfl
    · exact hf.le.trans (ih x hx')

/-- And at most the target's. -/
theorem le_target (h : G.IsIncWalk f u W v) : ∀ x ∈ G.walkVertices u W, f x ≤ f v := by
  induction h with
  | nil hy =>
    intro x hx
    rw [walkVertices_nil, mem_singleton_iff] at hx
    exact le_of_eq (by rw [hx])
  | @cons u w v e W hl hf hW ih =>
    intro x hx
    rcases mem_walkVertices_cons hl hx with rfl | hx'
    · exact hf.le.trans (ih w mem_walkVertices_self)
    · exact ih x hx'

/-- **An increasing walk is a path.**  The vertex a step departs from has a strictly smaller
value than everything the rest of the walk visits, so it is not among them. -/
theorem isPath (h : G.IsIncWalk f u W v) : G.IsPath u W v := by
  induction h with
  | nil hx => exact .nil hx
  | @cons u w v e W hl hf hW ih =>
    refine .cons hl ih fun hmem => ?_
    exact absurd (hW.source_le u hmem) (not_le.2 hf)

theorem mono (hHG : H ≤ G) (h : H.IsIncWalk f u W v) : G.IsIncWalk f u W v := by
  induction h with
  | nil hx => exact .nil (hHG.vertexSet_mono hx)
  | cons hl hf _ ih => exact .cons (hl.mono hHG) hf ih

theorem append (h₁ : G.IsIncWalk f u W₁ w) (h₂ : G.IsIncWalk f w W₂ v) :
    G.IsIncWalk f u (W₁ ++ W₂) v := by
  induction h₁ with
  | nil => simpa using h₂
  | cons hl hf _ ih => exact .cons hl hf (ih h₂)

/-- The function may be replaced by any function agreeing with it on the visited vertices. -/
theorem congr_walkVertices (h : G.IsIncWalk f u W v)
    (hfg : ∀ x ∈ G.walkVertices u W, f x = g x) : G.IsIncWalk g u W v := by
  induction h with
  | nil hx => exact .nil hx
  | @cons u w v e W hl hf hW ih =>
    refine .cons hl ?_ (ih fun x hx => hfg x (mem_walkVertices_cons_of_mem hl hx))
    rw [← hfg u mem_walkVertices_self,
      ← hfg w (mem_walkVertices_cons_of_mem hl mem_walkVertices_self)]
    exact hf

/-- Shifting the function by a constant changes nothing.  Each side of the square carries the
distance from its own first corner; the shifts are what glue the four into one coordinate. -/
theorem const_add (h : G.IsIncWalk f u W v) (t : ℝ) :
    G.IsIncWalk (fun x => t + f x) u W v := by
  induction h with
  | nil hx => exact .nil hx
  | cons hl hf _ ih => exact .cons hl (by linarith) ih

/-- An increasing walk from a vertex to itself is empty. -/
theorem eq_nil_of_eq (h : G.IsIncWalk f u W u) : W = [] := h.isPath.eq_nil_of_eq

/-- **Splitting off the last step.**  An increasing walk between distinct vertices has a last
edge, and what precedes it is again an increasing walk.  This is what turns the closed walk
round the square into the edge plus detour that `Graph.IsCycleThrough` asks for. -/
theorem split_last (h : G.IsIncWalk f u W v) (huv : u ≠ v) :
    ∃ (W' : List β) (e : β) (z : α), W = W' ++ [e] ∧ G.IsIncWalk f u W' z ∧
      G.IsLink e z v ∧ f z < f v := by
  induction h with
  | nil hx => exact absurd rfl huv
  | @cons u w v e W hl hf hW ih =>
    by_cases hwv : w = v
    · subst hwv
      obtain rfl : W = [] := hW.eq_nil_of_eq
      exact ⟨[], e, u, by simp, .nil hl.left_mem, hl, hf⟩
    · obtain ⟨W', e', z, rfl, h₁, h₂, h₃⟩ := ih hwv
      exact ⟨e :: W', e', z, by simp, .cons hl hf h₁, h₂, h₃⟩

end IsIncWalk

end Graph

/-! ## Part 2: a tiling of one segment is a chain

Everything here happens along a single ambient segment `[a, b]`, and the coordinate is the one
`Schoenflies/SegmentOrder.lean` supplies: the distance from `a`.  A finite family of
nondegenerate pieces inside `[a, b]`, with disjoint interiors, no end interior to any of them,
and covering the part of `[a, b]` ahead of the current point, is walked through from the current
point to `b`, one piece at a time, in increasing distance from `a`. -/

namespace Schoenflies

open Plane

variable {a b p : Plane} {E : Set Piece}

/-- Every point of `[a, b]` at a prescribed distance from `a` — the surjectivity of the
coordinate, which is what lets an argument name a point "just ahead" of another. -/
theorem exists_mem_segment_dist (hab : a ≠ b) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ dist a b) :
    ∃ x ∈ segment ℝ a b, dist a x = t := by
  have hd : 0 < dist a b := dist_pos.2 hab
  refine ⟨AffineMap.lineMap a b (t / dist a b), ?_, ?_⟩
  · rw [segment_eq_image_lineMap]
    exact ⟨t / dist a b, ⟨by positivity, by rw [div_le_one hd]; exact ht1⟩, rfl⟩
  · rw [dist_left_lineMap_of_nonneg a b (by positivity)]
    field_simp

/-- The coordinate of a point of `[a, b]` lies between `0` and the segment's length. -/
theorem dist_le_dist_of_mem_segment {x : Plane} (hab : a ≠ b) (hx : x ∈ segment ℝ a b) :
    dist a x ≤ dist a b :=
  (dist_le_of_mem_segment hab (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
    (by rw [dist_self]; exact dist_nonneg) hx).2

/-- **The two ends of a piece, near end first.**  Every one-dimensional citation wants them in
that order, and which of the two names is the near one is none of the caller's business. -/
theorem exists_ordered_ends (a : Plane) (Q : Piece) :
    ∃ u v : Plane, ((u = Q.1 ∧ v = Q.2) ∨ (u = Q.2 ∧ v = Q.1)) ∧ dist a u ≤ dist a v ∧
      segment ℝ u v = Q.seg ∧ openSegment ℝ u v = Q.interior := by
  rcases le_total (dist a Q.1) (dist a Q.2) with h | h
  · exact ⟨Q.1, Q.2, Or.inl ⟨rfl, rfl⟩, h, rfl, rfl⟩
  · exact ⟨Q.2, Q.1, Or.inr ⟨rfl, rfl⟩, h, segment_symm ℝ _ _, openSegment_symm ℝ _ _⟩

/-- Ordered ends of a nondegenerate piece are distinct. -/
theorem ne_of_ordered_ends {Q : Piece} {u v : Plane} (hQ : Q.Nondeg)
    (h : (u = Q.1 ∧ v = Q.2) ∨ (u = Q.2 ∧ v = Q.1)) : u ≠ v := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hQ, fun e => hQ e.symm]

/-- **The data of the induction**: a finite family of pieces filling the part of `[a, b]` from
`p` onwards.

`cover` asks nothing at `b` itself, and cannot: at `p = b` the family is empty, and an empty
family covers nothing. -/
structure IsPieceChain (a b p : Plane) (E : Set Piece) : Prop where
  /-- Finitely many pieces. -/
  finite : E.Finite
  /-- None of them a point. -/
  nondeg : ∀ Q ∈ E, Q.Nondeg
  /-- All of them ahead of `p`. -/
  sub : ∀ Q ∈ E, Q.seg ⊆ segment ℝ p b
  /-- The current point is on the ambient segment. -/
  memP : p ∈ segment ℝ a b
  /-- Every end of every piece is interior to none of them — the cut-point condition. -/
  ends : ∀ Q ∈ E, ∀ z, (z = Q.1 ∨ z = Q.2) → ∀ Q' ∈ E, z ∉ Q'.interior
  /-- Distinct pieces have disjoint interiors. -/
  disj : ∀ Q ∈ E, ∀ Q' ∈ E, Q ≠ Q' → ∀ x, x ∈ Q.interior → x ∉ Q'.interior
  /-- Every point ahead of `p`, short of `b`, is on a piece. -/
  cover : ∀ x ∈ segment ℝ p b, x ≠ b → ∃ Q ∈ E, x ∈ Q.seg

namespace IsPieceChain

variable (hC : IsPieceChain a b p E)
include hC

theorem segment_subset : segment ℝ p b ⊆ segment ℝ a b :=
  (convex_segment a b).segment_subset hC.memP (right_mem_segment ℝ a b)

theorem sub_ab : ∀ Q ∈ E, Q.seg ⊆ segment ℝ a b :=
  fun Q hQ => (hC.sub Q hQ).trans hC.segment_subset

/-- The current point is not interior to any piece: every piece lies ahead of it, so its near
end is already at or beyond `p`. -/
theorem notMem_interior (hab : a ≠ b) : ∀ Q ∈ E, p ∉ Q.interior := by
  intro Q hQ hmem
  obtain ⟨u, v, hends, huv, -, hint⟩ := exists_ordered_ends a Q
  have hu : u ∈ segment ℝ a b := by
    refine hC.sub_ab Q hQ ?_
    rcases hends with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  have hv : v ∈ segment ℝ a b := by
    refine hC.sub_ab Q hQ ?_
    rcases hends with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [right_mem_segment ℝ _ _, left_mem_segment ℝ _ _]
  -- the near end is ahead of `p`, so `p` cannot be strictly beyond it
  have hup : dist a p ≤ dist a u := by
    refine (dist_le_of_mem_segment hab hC.memP (right_mem_segment ℝ a b)
      (dist_le_dist_of_mem_segment hab hC.memP) ?_).1
    refine hC.sub Q hQ ?_
    rcases hends with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  have := dist_lt_of_mem_openSegment hab hu hv (ne_of_ordered_ends (hC.nondeg Q hQ) hends) huv
    (hint ▸ hmem)
  linarith [this.1]

end IsPieceChain

/-- **The piece leaving the current point.**

Let `m` be the least coordinate of an end of a piece strictly ahead of `p` (the far end `b`
being counted, so that there is one).  A point `x` strictly between `p` and `m` is covered by
some piece; that piece's near end is at or before `p`, because it is at most `x`'s coordinate,
which is short of `m`; and it is at or after `p`, because `p` is interior to no piece and the
far end is beyond `p`.  So the near end **is** `p`.

Stated with explicit hypotheses rather than with `Schoenflies.IsPieceChain`, because it is
applied once at the current point and once at the point one step ahead, and at the latter
the family is no longer confined to what lies beyond. -/
theorem exists_next_piece (hab : a ≠ b) (hfin : E.Finite)
    (hsub : ∀ Q ∈ E, Q.seg ⊆ segment ℝ a b) (hp : p ∈ segment ℝ a b)
    (hpnot : ∀ Q ∈ E, p ∉ Q.interior)
    (hcover : ∀ x ∈ segment ℝ p b, x ≠ b → ∃ Q ∈ E, x ∈ Q.seg) (hpb : p ≠ b) :
    ∃ Q ∈ E, ∃ w, ((p = Q.1 ∧ w = Q.2) ∨ (p = Q.2 ∧ w = Q.1)) ∧ dist a p < dist a w := by
  have hbseg : b ∈ segment ℝ a b := right_mem_segment ℝ a b
  have hpb' : dist a p < dist a b :=
    lt_of_le_of_ne (dist_le_dist_of_mem_segment hab hp)
      fun h => hpb (eq_of_dist_left_eq hab hp hbseg h)
  -- the ends of the pieces, as a finite set of coordinates, together with the far end `b`
  have hendsfin : {z : Plane | ∃ Q ∈ E, z = Q.1 ∨ z = Q.2}.Finite := by
    refine Set.Finite.subset ((hfin.image (fun Q : Piece => Q.1)).union
      (hfin.image (fun Q : Piece => Q.2))) ?_
    rintro z ⟨Q, hQ, rfl | rfl⟩
    exacts [Or.inl ⟨Q, hQ, rfl⟩, Or.inr ⟨Q, hQ, rfl⟩]
  set D : Set ℝ := (fun z => dist a z) '' {z : Plane | ∃ Q ∈ E, z = Q.1 ∨ z = Q.2} ∪
    {dist a b} with hD
  have hDfin : D.Finite := (hendsfin.image _).union (Set.finite_singleton _)
  set D' : Set ℝ := {t ∈ D | dist a p < t} with hD'
  obtain ⟨m, hmD', hmmin⟩ := Set.exists_min_image D' id (hDfin.subset fun _ ht => ht.1)
    ⟨dist a b, Or.inr rfl, hpb'⟩
  have hmlt : dist a p < m := hmD'.2
  have hmle : m ≤ dist a b := hmmin _ ⟨Or.inr rfl, hpb'⟩
  -- a point strictly between `p` and the first end ahead of it
  obtain ⟨x, hxseg, hxd⟩ := exists_mem_segment_dist hab
    (t := (dist a p + m) / 2) (by linarith [dist_nonneg (x := a) (y := p)]) (by linarith)
  have hxlt : dist a x < m := by rw [hxd]; linarith
  have hxgt : dist a p < dist a x := by rw [hxd]; linarith
  have hxpb : x ∈ segment ℝ p b :=
    mem_segment_of_dist_le hab hp hbseg hxseg hxgt.le (by linarith)
  have hxb : x ≠ b := fun h => by rw [h] at hxlt; linarith
  obtain ⟨Q, hQE, hxQ⟩ := hcover x hxpb hxb
  obtain ⟨u, v, hends, huv, hseg, hint⟩ := exists_ordered_ends a Q
  have humem : u = Q.1 ∨ u = Q.2 := by
    rcases hends with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [.inl rfl, .inr rfl]
  have hvmem : v = Q.1 ∨ v = Q.2 := by
    rcases hends with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [.inr rfl, .inl rfl]
  have hu : u ∈ segment ℝ a b := by
    refine hsub Q hQE ?_
    rcases humem with rfl | rfl
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  have hv : v ∈ segment ℝ a b := by
    refine hsub Q hQE ?_
    rcases hvmem with rfl | rfl
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  obtain ⟨hux, hxv⟩ := dist_le_of_mem_segment hab hu hv huv (hseg ▸ hxQ)
  -- the near end is at or before `p`: it is short of `m`, and `m` is the least end ahead
  have hulep : dist a u ≤ dist a p := by
    by_contra hcon
    have : dist a u ∈ D' := ⟨Or.inl ⟨u, ⟨Q, hQE, humem⟩, rfl⟩, lt_of_not_ge hcon⟩
    have := hmmin _ this
    simp only [id] at this
    linarith
  -- and at or after it: otherwise `p` would be interior to the piece
  have hpleu : dist a p ≤ dist a u := by
    by_contra hcon
    exact hpnot Q hQE (hint ▸ mem_openSegment_of_dist_lt hab hu hv hp (lt_of_not_ge hcon)
      (by linarith))
  have hpu : u = p := eq_of_dist_left_eq hab hu hp (le_antisymm hulep hpleu)
  subst hpu
  refine ⟨Q, hQE, v, ?_, by linarith⟩
  rcases hends with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  exacts [Or.inl ⟨h₁, h₂⟩, Or.inr ⟨h₁, h₂⟩]

/-- An end of a piece lies on it. -/
theorem mem_seg_of_end {Q : Piece} {z : Plane} (h : z = Q.1 ∨ z = Q.2) : z ∈ Q.seg := by
  rcases h with rfl | rfl
  exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]

/-- **A tiling of a segment is a chain.**  The pieces are walked through from `p` to `b`, one
at a time, in increasing distance from `a`; the walk's edge list is exactly the family.

The induction is on the number of pieces, and the step removes the piece leaving `p`.  Three
of the seven clauses of `Schoenflies.IsPieceChain` are inherited verbatim by the smaller
family; the work is in re-establishing the other two — that everything left lies beyond the
new point, and that it still covers. -/
theorem exists_incWalk_of_chain {G : Graph Plane Piece} (hab : a ≠ b) (hbG : b ∈ V(G)) :
    ∀ (n : ℕ) (p : Plane) (E : Set Piece), E.ncard = n → IsPieceChain a b p E →
      (∀ Q ∈ E, G.IsLink Q Q.1 Q.2) →
      ∃ W : List Piece, (∀ Q, Q ∈ W ↔ Q ∈ E) ∧ G.IsIncWalk (fun z => dist a z) p W b := by
  have hbseg : b ∈ segment ℝ a b := right_mem_segment ℝ a b
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p E hcard hC hlink
  by_cases hpb : p = b
  · -- Nothing is left: a piece would have to lie in the single point `b`.
    subst hpb
    have hE : E = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro Q hQ
      have h1 := hC.sub Q hQ
      rw [segment_same] at h1
      exact hC.nondeg Q hQ
        ((h1 (left_mem_segment ℝ Q.1 Q.2)).trans (h1 (right_mem_segment ℝ Q.1 Q.2)).symm)
    exact ⟨[], by simp [hE], .nil hbG⟩
  · obtain ⟨Q, hQE, w, hQw, hlt⟩ := exists_next_piece hab hC.finite hC.sub_ab hC.memP
      (hC.notMem_interior hab) hC.cover hpb
    have hwQ : w = Q.1 ∨ w = Q.2 := by
      rcases hQw with ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [.inr rfl, .inl rfl]
    have hpQ : p = Q.1 ∨ p = Q.2 := by
      rcases hQw with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [.inl rfl, .inr rfl]
    have hQseg : Q.seg = segment ℝ p w := by
      rcases hQw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [rfl, segment_symm ℝ _ _]
    have hQint : Q.interior = openSegment ℝ p w := by
      rcases hQw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [rfl, openSegment_symm ℝ _ _]
    have hlinkQ : G.IsLink Q p w := by
      have := hlink Q hQE
      rcases hQw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [this, this.symm]
    have hwpb : w ∈ segment ℝ p b := hC.sub Q hQE (mem_seg_of_end hwQ)
    have hwab : w ∈ segment ℝ a b := hC.segment_subset hwpb
    have hwsub : segment ℝ w b ⊆ segment ℝ p b :=
      (convex_segment p b).segment_subset hwpb (right_mem_segment ℝ p b)
    -- The pieces other than `Q`, with the current point moved to `w`.
    have hcov' : ∀ x ∈ segment ℝ w b, x ≠ b → ∃ R ∈ E \ {Q}, x ∈ R.seg := by
      intro x hx hxb
      obtain ⟨R, hRE, hxR⟩ := hC.cover x (hwsub hx) hxb
      by_cases hRQ : R = Q
      · -- `x` is on `Q` and beyond `w`, so it *is* `w`; the piece leaving `w` is a second one
        subst hRQ
        have hxw : x = w := by
          have h1 : dist a x ≤ dist a w :=
            (dist_le_of_mem_segment hab hC.memP hwab hlt.le (hQseg ▸ hxR)).2
          have h2 : dist a w ≤ dist a x :=
            (dist_le_of_mem_segment hab hwab hbseg
              (dist_le_dist_of_mem_segment hab hwab) hx).1
          exact eq_of_dist_left_eq hab (hC.segment_subset (hwsub hx)) hwab (le_antisymm h1 h2)
        subst hxw
        obtain ⟨R', hR'E, w', hR'w, hlt'⟩ := exists_next_piece hab hC.finite hC.sub_ab hwab
          (fun S hS => hC.ends R hRE x hwQ S hS)
          (fun y hy hyb => hC.cover y (hwsub hy) hyb) hxb
        refine ⟨R', ⟨hR'E, ?_⟩, mem_seg_of_end (by
          rcases hR'w with ⟨h, -⟩ | ⟨h, -⟩
          exacts [.inl h, .inr h])⟩
        -- the new piece is not `R`: otherwise it would run backwards
        intro hmem
        rw [Set.mem_singleton_iff] at hmem
        subst hmem
        have : x = p ∨ w' = p := by
          rcases hR'w with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rcases hQw with ⟨f₁, f₂⟩ | ⟨f₁, f₂⟩
          exacts [Or.inl (e₁.trans f₁.symm), Or.inr (e₂.trans f₁.symm),
            Or.inr (e₂.trans f₁.symm), Or.inl (e₁.trans f₁.symm)]
        rcases this with h | h
        · rw [h] at hlt; exact absurd hlt (lt_irrefl _)
        · rw [h] at hlt'; linarith
      · exact ⟨R, ⟨hRE, by simpa using hRQ⟩, hxR⟩
    have hsub' : ∀ R ∈ E \ {Q}, R.seg ⊆ segment ℝ w b := by
      rintro R ⟨hRE, hRQ⟩ y hy
      rw [Set.mem_singleton_iff] at hRQ
      obtain ⟨u, v, hends, huv, hseg, hint⟩ := exists_ordered_ends a R
      have hu : u ∈ segment ℝ a b :=
        hC.sub_ab R hRE (mem_seg_of_end (by
          rcases hends with ⟨rfl, -⟩ | ⟨rfl, -⟩
          exacts [.inl rfl, .inr rfl]))
      have hv : v ∈ segment ℝ a b :=
        hC.sub_ab R hRE (mem_seg_of_end (by
          rcases hends with ⟨-, rfl⟩ | ⟨-, rfl⟩
          exacts [.inr rfl, .inl rfl]))
      have hpu : dist a p ≤ dist a u :=
        (dist_le_of_mem_segment hab hC.memP hbseg (dist_le_dist_of_mem_segment hab hC.memP)
          (hC.sub R hRE (mem_seg_of_end (by
            rcases hends with ⟨rfl, -⟩ | ⟨rfl, -⟩
            exacts [.inl rfl, .inr rfl])))).1
      have huv' : dist a u < dist a v :=
        lt_of_le_of_ne huv fun h =>
          ne_of_ordered_ends (hC.nondeg R hRE) hends (eq_of_dist_left_eq hab hu hv h)
      have hwnot : w ∉ openSegment ℝ u v := hint ▸ hC.ends Q hQE w hwQ R hRE
      have hdi : dist a w ≤ dist a u ∨ dist a v ≤ dist a w := by
        by_contra hcon
        push Not at hcon
        exact hwnot (mem_openSegment_of_dist_lt hab hu hv hwab hcon.1 hcon.2)
      rcases hdi with hdi | hdi
      · obtain ⟨h1, h2⟩ := dist_le_of_mem_segment hab hu hv huv (hseg ▸ hy)
        exact mem_segment_of_dist_le hab hwab hbseg (hC.sub_ab R hRE hy) (hdi.trans h1)
          (h2.trans (dist_le_dist_of_mem_segment hab hv))
      · -- `R` would sit inside `Q`, and their interiors would then meet
        exfalso
        obtain ⟨y', hy'seg, hy'd⟩ := exists_mem_segment_dist hab
          (t := (dist a u + dist a v) / 2) (by linarith [dist_nonneg (x := a) (y := u)])
          (by linarith [dist_le_dist_of_mem_segment hab hv])
        refine hC.disj R hRE Q hQE hRQ y' ?_ ?_
        · exact hint ▸ mem_openSegment_of_dist_lt hab hu hv hy'seg
            (by rw [hy'd]; linarith) (by rw [hy'd]; linarith)
        · exact hQint ▸ mem_openSegment_of_dist_lt hab hC.memP hwab hy'seg
            (by rw [hy'd]; linarith) (by rw [hy'd]; linarith)
    have hC' : IsPieceChain a b w (E \ {Q}) :=
      { finite := hC.finite.subset Set.sdiff_subset
        nondeg := fun R hR => hC.nondeg R hR.1
        sub := hsub'
        memP := hwab
        ends := fun R hR z hz R' hR' => hC.ends R hR.1 z hz R' hR'.1
        disj := fun R hR R' hR' hne => hC.disj R hR.1 R' hR'.1 hne
        cover := hcov' }
    have hcard' : (E \ {Q}).ncard < n := by
      rw [← hcard]; exact Set.ncard_sdiff_singleton_lt_of_mem hQE hC.finite
    obtain ⟨W, hWmem, hWwalk⟩ :=
      ih _ hcard' w (E \ {Q}) rfl hC' (fun R hR => hlink R hR.1)
    refine ⟨Q :: W, fun R => ?_, .cons hlinkQ hlt hWwalk⟩
    simp only [List.mem_cons, hWmem, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨h, -⟩)
      exacts [hQE, h]
    · intro hR
      by_cases h : R = Q
      · exact Or.inl h
      · exact Or.inr ⟨hR, h⟩

/-! ## Part 3: the perimeter coordinate of a square boundary

The four sides of the square are axis-parallel, so on each of them the Euclidean distance from
the side's first corner is the difference of one coordinate.  `Schoenflies.sqCoord` glues the
four into one function on the plane: the distance travelled from the north-east corner going
counterclockwise.  It is `dist` from the side's first corner plus a multiple of `2r`, and that
is the *only* property of it that is ever used. -/

variable {c z : Plane} {r : ℝ}

open Plane

/-- The distance between two points at the same height. -/
theorem dist_eq_abs_fst {z w : Plane} (h : z 1 = w 1) : dist z w = |z 0 - w 0| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, h, sub_self,
    abs_zero]
  rw [show |z 0 - w 0| ^ 2 + (0 : ℝ) ^ 2 = |z 0 - w 0| ^ 2 by ring, Real.sqrt_sq_eq_abs,
    abs_abs]

/-- The distance between two points on the same vertical. -/
theorem dist_eq_abs_snd {z w : Plane} (h : z 0 = w 0) : dist z w = |z 1 - w 1| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, h, sub_self,
    abs_zero]
  rw [show (0 : ℝ) ^ 2 + |z 1 - w 1| ^ 2 = |z 1 - w 1| ^ 2 by ring, Real.sqrt_sq_eq_abs,
    abs_abs]

theorem dist_sqNE_sqNW (c : Plane) (hr : 0 ≤ r) : dist (sqNE c r) (sqNW c r) = 2 * r := by
  rw [dist_eq_abs_fst (by simp)]
  simp only [sqNE_zero, sqNW_zero]
  rw [show c 0 + r - (c 0 - r) = 2 * r by ring, abs_of_nonneg (by linarith)]

theorem dist_sqNW_sqSW (c : Plane) (hr : 0 ≤ r) : dist (sqNW c r) (sqSW c r) = 2 * r := by
  rw [dist_eq_abs_snd (by simp)]
  simp only [sqNW_one, sqSW_one]
  rw [show c 1 + r - (c 1 - r) = 2 * r by ring, abs_of_nonneg (by linarith)]

theorem dist_sqSW_sqSE (c : Plane) (hr : 0 ≤ r) : dist (sqSW c r) (sqSE c r) = 2 * r := by
  rw [dist_eq_abs_fst (by simp)]
  simp only [sqSW_zero, sqSE_zero]
  rw [show c 0 - r - (c 0 + r) = -(2 * r) by ring, abs_neg, abs_of_nonneg (by linarith)]

theorem dist_sqSE_sqNE (c : Plane) (hr : 0 ≤ r) : dist (sqSE c r) (sqNE c r) = 2 * r := by
  rw [dist_eq_abs_snd (by simp)]
  simp only [sqSE_one, sqNE_one]
  rw [show c 1 - r - (c 1 + r) = -(2 * r) by ring, abs_neg, abs_of_nonneg (by linarith)]

/-! ### The distance from a side's first corner, in coordinates -/

theorem dist_sqNE_of_mem_top (hr : 0 ≤ r) (hz : z ∈ segment ℝ (sqNE c r) (sqNW c r)) :
    dist (sqNE c r) z = c 0 + r - z 0 := by
  rw [mem_seg_top hr] at hz
  rw [dist_eq_abs_fst (by simp [hz.1]), sqNE_zero,
    abs_of_nonneg (by have := (abs_le.1 hz.2).2; linarith)]

theorem dist_sqNW_of_mem_left (hr : 0 ≤ r) (hz : z ∈ segment ℝ (sqNW c r) (sqSW c r)) :
    dist (sqNW c r) z = c 1 + r - z 1 := by
  rw [mem_seg_left hr] at hz
  rw [dist_eq_abs_snd (by simp [hz.1]), sqNW_one,
    abs_of_nonneg (by have := (abs_le.1 hz.2).2; linarith)]

theorem dist_sqSW_of_mem_bottom (hr : 0 ≤ r) (hz : z ∈ segment ℝ (sqSW c r) (sqSE c r)) :
    dist (sqSW c r) z = z 0 - (c 0 - r) := by
  rw [mem_seg_bottom hr] at hz
  rw [dist_eq_abs_fst (by simp [hz.1]), sqSW_zero, abs_sub_comm,
    abs_of_nonneg (by have := (abs_le.1 hz.2).1; linarith)]

theorem dist_sqSE_of_mem_right (hr : 0 ≤ r) (hz : z ∈ segment ℝ (sqSE c r) (sqNE c r)) :
    dist (sqSE c r) z = z 1 - (c 1 - r) := by
  rw [mem_seg_right hr] at hz
  rw [dist_eq_abs_snd (by simp [hz.1]), sqSE_one, abs_sub_comm,
    abs_of_nonneg (by have := (abs_le.1 hz.2).1; linarith)]

/-! ### Where two sides meet -/

theorem eq_sqNW_of_mem_top_left (hr : 0 ≤ r) (h₁ : z ∈ segment ℝ (sqNE c r) (sqNW c r))
    (h₂ : z ∈ segment ℝ (sqNW c r) (sqSW c r)) : z = sqNW c r := by
  rw [mem_seg_top hr] at h₁
  rw [mem_seg_left hr] at h₂
  ext i
  fin_cases i
  exacts [h₂.1, h₁.1]

theorem notMem_top_of_mem_bottom (hr : 0 < r) (h₁ : z ∈ segment ℝ (sqSW c r) (sqSE c r)) :
    z ∉ segment ℝ (sqNE c r) (sqNW c r) := by
  rw [mem_seg_bottom hr.le] at h₁
  rw [mem_seg_top hr.le]
  rintro ⟨h, -⟩
  rw [h₁.1] at h
  linarith

theorem eq_sqNE_of_mem_top_right (hr : 0 ≤ r) (h₁ : z ∈ segment ℝ (sqNE c r) (sqNW c r))
    (h₂ : z ∈ segment ℝ (sqSE c r) (sqNE c r)) : z = sqNE c r := by
  rw [mem_seg_top hr] at h₁
  rw [mem_seg_right hr] at h₂
  ext i
  fin_cases i
  exacts [h₂.1, h₁.1]

theorem eq_sqSW_of_mem_left_bottom (hr : 0 ≤ r) (h₁ : z ∈ segment ℝ (sqNW c r) (sqSW c r))
    (h₂ : z ∈ segment ℝ (sqSW c r) (sqSE c r)) : z = sqSW c r := by
  rw [mem_seg_left hr] at h₁
  rw [mem_seg_bottom hr] at h₂
  ext i
  fin_cases i
  exacts [h₁.1, h₂.1]

theorem notMem_left_of_mem_right (hr : 0 < r) (h₁ : z ∈ segment ℝ (sqSE c r) (sqNE c r)) :
    z ∉ segment ℝ (sqNW c r) (sqSW c r) := by
  rw [mem_seg_right hr.le] at h₁
  rw [mem_seg_left hr.le]
  rintro ⟨h, -⟩
  rw [h₁.1] at h
  linarith

theorem eq_sqSE_of_mem_bottom_right (hr : 0 ≤ r) (h₁ : z ∈ segment ℝ (sqSW c r) (sqSE c r))
    (h₂ : z ∈ segment ℝ (sqSE c r) (sqNE c r)) : z = sqSE c r := by
  rw [mem_seg_bottom hr] at h₁
  rw [mem_seg_right hr] at h₂
  ext i
  fin_cases i
  exacts [h₂.1, h₁.1]

/-! ### The perimeter coordinate -/

open scoped Classical in
/-- **The perimeter coordinate**: the distance travelled from the north-east corner going
counterclockwise round the boundary of the square.  Junk away from the boundary.

The four branches agree at the three corners where consecutive sides meet, so the value is the
geometric one on all four sides at once — with the single exception of the north-east corner
itself, where the walk both starts and would end.  That exception is the whole reason the
closing edge of the cycle has to be split off. -/
noncomputable def sqCoord (c : Plane) (r : ℝ) (z : Plane) : ℝ :=
  if z ∈ segment ℝ (sqNE c r) (sqNW c r) then dist (sqNE c r) z
  else if z ∈ segment ℝ (sqNW c r) (sqSW c r) then 2 * r + dist (sqNW c r) z
  else if z ∈ segment ℝ (sqSW c r) (sqSE c r) then 4 * r + dist (sqSW c r) z
  else 6 * r + dist (sqSE c r) z

theorem sqCoord_top (hz : z ∈ segment ℝ (sqNE c r) (sqNW c r)) :
    sqCoord c r z = dist (sqNE c r) z := by
  classical
  rw [sqCoord, if_pos hz]

theorem sqCoord_left (hr : 0 ≤ r) (hz : z ∈ segment ℝ (sqNW c r) (sqSW c r)) :
    sqCoord c r z = 2 * r + dist (sqNW c r) z := by
  classical
  by_cases htop : z ∈ segment ℝ (sqNE c r) (sqNW c r)
  · -- the shared corner, where the two formulas agree
    obtain rfl := eq_sqNW_of_mem_top_left hr htop hz
    rw [sqCoord, if_pos htop, dist_sqNE_sqNW c hr, dist_self, add_zero]
  · rw [sqCoord, if_neg htop, if_pos hz]

theorem sqCoord_bottom (hr : 0 < r) (hz : z ∈ segment ℝ (sqSW c r) (sqSE c r)) :
    sqCoord c r z = 4 * r + dist (sqSW c r) z := by
  classical
  have htop : z ∉ segment ℝ (sqNE c r) (sqNW c r) := notMem_top_of_mem_bottom hr hz
  by_cases hleft : z ∈ segment ℝ (sqNW c r) (sqSW c r)
  · obtain rfl := eq_sqSW_of_mem_left_bottom hr.le hleft hz
    rw [sqCoord, if_neg htop, if_pos hleft, dist_sqNW_sqSW c hr.le, dist_self, add_zero]
    ring
  · rw [sqCoord, if_neg htop, if_neg hleft, if_pos hz]

theorem sqCoord_right (hr : 0 < r) (hz : z ∈ segment ℝ (sqSE c r) (sqNE c r))
    (hne : z ≠ sqNE c r) : sqCoord c r z = 6 * r + dist (sqSE c r) z := by
  classical
  have htop : z ∉ segment ℝ (sqNE c r) (sqNW c r) :=
    fun h => hne (eq_sqNE_of_mem_top_right hr.le h hz)
  have hleft : z ∉ segment ℝ (sqNW c r) (sqSW c r) := notMem_left_of_mem_right hr hz
  by_cases hbot : z ∈ segment ℝ (sqSW c r) (sqSE c r)
  · obtain rfl := eq_sqSE_of_mem_bottom_right hr.le hbot hz
    rw [sqCoord, if_neg htop, if_neg hleft, if_pos hbot, dist_sqSW_sqSE c hr.le, dist_self,
      add_zero]
    ring
  · rw [sqCoord, if_neg htop, if_neg hleft, if_neg hbot]

/-! ## Part 4: the overlay edges on one side

A nondegenerate straight segment inside the boundary of a square lies inside **one** side: its
midpoint is on the boundary, so one of the two coordinates is extreme there, and an average of
two numbers at most `c i + r` can only equal `c i + r` when both are.  That is
`Schoenflies.exists_side_of_mem_squareEdges`, and it is the only genuinely two-dimensional step
in the file. -/

variable {pieces : List Piece} {points : List Plane}

/-- The edges of the overlay lying on one prescribed side of the square. -/
def sideEdges (pieces : List Piece) (points : List Plane) (c : Plane) (r : ℝ) (S : Piece) :
    Set Piece := {Q | Q ∈ squareEdges pieces points c r ∧ Q.seg ⊆ S.seg}

/-- A coordinate of a point of a segment lies on the segment of the coordinates: the coordinate
map is linear. -/
theorem coord_mem_segment {y u v : Plane} (i : Fin 2) (h : y ∈ segment ℝ u v) :
    y i ∈ segment ℝ (u i) (v i) := by
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := h
  exact ⟨p, q, hp, hq, hpq, by rw [Plane.smul_add_apply]; simp [smul_eq_mul]⟩

/-- A point of the boundary of a square has both coordinates within `r` of the centre's. -/
theorem abs_le_of_mem_frontier {y : Plane} (hy : y ∈ frontier (closedSquare c r)) :
    |y 0 - c 0| ≤ r ∧ |y 1 - c 1| ≤ r := by
  rw [mem_frontier_closedSquare] at hy
  exact ⟨hy ▸ le_max_left _ _, hy ▸ le_max_right _ _⟩

/-- **Every edge of the overlay on a square lies on one of the four sides.** -/
theorem exists_side_of_mem_squareEdges (hr : 0 < r)
    {Q : Piece} (hQ : Q ∈ squareEdges pieces points c r) :
    ∃ S ∈ squarePieces c r, Q ∈ sideEdges pieces points c r S := by
  obtain ⟨hQov, hQfr⟩ := hQ
  -- both ends, and the midpoint, are on the boundary
  have h1 := abs_le_of_mem_frontier (hQfr (left_mem_segment ℝ Q.1 Q.2))
  have h2 := abs_le_of_mem_frontier (hQfr (right_mem_segment ℝ Q.1 Q.2))
  have hmseg : (2⁻¹ : ℝ) • Q.1 + (2⁻¹ : ℝ) • Q.2 ∈ Q.seg :=
    ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
  have hm0 : ((2⁻¹ : ℝ) • Q.1 + (2⁻¹ : ℝ) • Q.2) 0 = (Q.1 0 + Q.2 0) / 2 := by
    rw [Plane.smul_add_apply]; ring
  have hm1 : ((2⁻¹ : ℝ) • Q.1 + (2⁻¹ : ℝ) • Q.2) 1 = (Q.1 1 + Q.2 1) / 2 := by
    rw [Plane.smul_add_apply]; ring
  have hmax : max |(Q.1 0 + Q.2 0) / 2 - c 0| |(Q.1 1 + Q.2 1) / 2 - c 1| = r := by
    have := mem_frontier_closedSquare.1 (hQfr hmseg)
    rwa [hm0, hm1] at this
  -- a coordinate that both ends share is shared by every point of the piece
  have key : ∀ (i : Fin 2) (t : ℝ), Q.1 i = t → Q.2 i = t → ∀ y ∈ Q.seg, y i = t := by
    intro i t hu' hv' y hy
    have hc := coord_mem_segment i (show y ∈ segment ℝ Q.1 Q.2 from hy)
    rw [hu', hv', segment_same, mem_singleton_iff] at hc
    exact hc
  simp only [abs_le] at h1 h2
  rcases max_choice |(Q.1 0 + Q.2 0) / 2 - c 0| |(Q.1 1 + Q.2 1) / 2 - c 1| with hch | hch <;>
      rw [hch] at hmax <;> rcases (abs_eq hr.le).1 hmax with heq | heq
  · -- the east side
    have e₁ : Q.1 0 = c 0 + r := by linarith [h1.1.2, h2.1.2]
    have e₂ : Q.2 0 = c 0 + r := by linarith [h1.1.2, h2.1.2]
    exact ⟨(sqSE c r, sqNE c r), by simp [squarePieces], ⟨hQov, hQfr⟩, fun y hy =>
      (mem_seg_right hr.le).2 ⟨key 0 (c 0 + r) e₁ e₂ y hy,
        (abs_le_of_mem_frontier (hQfr hy)).2⟩⟩
  · -- the west side
    have e₁ : Q.1 0 = c 0 - r := by linarith [h1.1.1, h2.1.1]
    have e₂ : Q.2 0 = c 0 - r := by linarith [h1.1.1, h2.1.1]
    exact ⟨(sqNW c r, sqSW c r), by simp [squarePieces], ⟨hQov, hQfr⟩, fun y hy =>
      (mem_seg_left hr.le).2 ⟨key 0 (c 0 - r) e₁ e₂ y hy,
        (abs_le_of_mem_frontier (hQfr hy)).2⟩⟩
  · -- the north side
    have e₁ : Q.1 1 = c 1 + r := by linarith [h1.2.2, h2.2.2]
    have e₂ : Q.2 1 = c 1 + r := by linarith [h1.2.2, h2.2.2]
    exact ⟨(sqNE c r, sqNW c r), by simp [squarePieces], ⟨hQov, hQfr⟩, fun y hy =>
      (mem_seg_top hr.le).2 ⟨key 1 (c 1 + r) e₁ e₂ y hy,
        (abs_le_of_mem_frontier (hQfr hy)).1⟩⟩
  · -- the south side
    have e₁ : Q.1 1 = c 1 - r := by linarith [h1.2.1, h2.2.1]
    have e₂ : Q.2 1 = c 1 - r := by linarith [h1.2.1, h2.2.1]
    exact ⟨(sqSW c r, sqSE c r), by simp [squarePieces], ⟨hQov, hQfr⟩, fun y hy =>
      (mem_seg_bottom hr.le).2 ⟨key 1 (c 1 - r) e₁ e₂ y hy,
        (abs_le_of_mem_frontier (hQfr hy)).1⟩⟩

/-! ## Part 5: the four sides, chained

Each side of the square is a source segment of the overlay, so the edges lying on it tile it,
and Part 2 walks through them.  The four walks are then glued at the corners. -/

theorem mem_vertexSet_squareGraph_iff {y : Plane} :
    y ∈ V(squareGraph pieces points c r) ↔
      ∃ Q ∈ squareEdges pieces points c r, y = Q.1 ∨ y = Q.2 := Iff.rfl

theorem mem_edgeSet_squareGraph_iff {Q : Piece} :
    Q ∈ E(squareGraph pieces points c r) ↔ Q ∈ squareEdges pieces points c r := Iff.rfl

/-- An end of an edge is incident with it. -/
theorem inc_of_mem_squareEdges {Q : Piece} {y : Plane}
    (hQ : Q ∈ squareEdges pieces points c r) (hy : y = Q.1 ∨ y = Q.2) :
    (squareGraph pieces points c r).Inc Q y := by
  rcases hy with rfl | rfl
  exacts [⟨Q.2, hQ, Or.inl ⟨rfl, rfl⟩⟩, ⟨Q.1, hQ, Or.inr ⟨rfl, rfl⟩⟩]

/-- Every edge of the graph is drawn where its own name says. -/
theorem isLink_of_mem_squareEdges {Q : Piece} (hQ : Q ∈ squareEdges pieces points c r) :
    (squareGraph pieces points c r).IsLink Q Q.1 Q.2 := ⟨hQ, Or.inl ⟨rfl, rfl⟩⟩

/-- A side of the square lies on its boundary. -/
theorem side_subset_frontier (hr : 0 ≤ r) {S : Piece} (hS : S ∈ squarePieces c r) :
    S.seg ⊆ frontier (closedSquare c r) := by
  rw [← cover_squarePieces c hr]
  exact fun y hy => Set.mem_iUnion₂.2 ⟨S, hS, hy⟩

/-! ### The subdivision of one source segment

Nothing about squares enters here.  `Schoenflies/SquareMeshConnected.lean` records this as the
theorem missing from `main` — "the subdivision of a segment at a finite point set is a path" —
that blocks `prop:anchored-square-mesh` from being carried over to `Schoenflies.squareMesh`. -/

/-- The edges of an overlay lying inside one of its source segments. -/
def insideEdges (pieces : List Piece) (points : List Plane) (P₀ : Piece) : Set Piece :=
  {Q | Q ∈ overlayPieces pieces points ∧ Q.seg ⊆ P₀.seg}

/-- **The edges inside one source segment tile it.**  Every clause is a property of the
polygonal overlay already on `main`; the covering clause is the one that needs `P₀` to be a
source segment. -/
theorem isPieceChain_insideEdges (hnd : ∀ P ∈ pieces, P.Nondeg)
    (hEnds : EndsAreCut pieces points) (hMeets : MeetsAreCut pieces points) {P₀ : Piece}
    (hP₀ : P₀ ∈ pieces) : IsPieceChain P₀.1 P₀.2 P₀.1 (insideEdges pieces points P₀) where
  finite := (overlayPieces pieces points).finite_toSet.subset fun _ h => h.1
  nondeg := fun Q hQ => overlayPieces_nondeg points hnd Q hQ.1
  sub := fun Q hQ => hQ.2
  memP := left_mem_segment ℝ P₀.1 P₀.2
  ends := fun Q hQ z hz Q' hQ' =>
    overlayPieces_avoids hnd z (overlayPieces_ends_cut hEnds Q hQ.1 z hz) Q' hQ'.1
  disj := fun Q hQ Q' hQ' hne x hx =>
    overlayPieces_disjoint_interiors hnd hEnds hMeets hQ.1 hQ'.1 hne hx
  cover := by
    intro x hx _
    obtain ⟨Q, hQ, hxQ, hQsub⟩ := exists_overlayPiece_mem_subset (points := points) hP₀ hx
    exact ⟨Q, ⟨hQ, hQsub⟩, hxQ⟩

/-- **The subdivision of one source segment of an overlay is a path**, from one end of the
segment to the other, taking every overlay edge inside it exactly once, in increasing distance
from the first end. -/
theorem exists_incWalk_insideEdges (hnd : ∀ P ∈ pieces, P.Nondeg)
    (hEnds : EndsAreCut pieces points) (hMeets : MeetsAreCut pieces points) {P₀ : Piece}
    (hP₀ : P₀ ∈ pieces) (hP₀nd : P₀.Nondeg) :
    ∃ W : List Piece, (∀ Q, Q ∈ W ↔ Q ∈ insideEdges pieces points P₀) ∧
      (overlayGraph pieces points).IsIncWalk (fun z => dist P₀.1 z) P₀.1 W P₀.2 := by
  -- the far end of the source segment is a cut point, hence a vertex
  obtain ⟨Q, hQ, hend, -⟩ := exists_overlayPiece_end_subset (points := points) hnd
    (hEnds P₀ hP₀ P₀.2 (Or.inr rfl)) hP₀ (right_mem_segment ℝ P₀.1 P₀.2)
  exact exists_incWalk_of_chain (G := overlayGraph pieces points) hP₀nd ⟨Q, hQ, hend⟩
    _ P₀.1 _ rfl
    (isPieceChain_insideEdges hnd hEnds hMeets hP₀) fun R hR => ⟨hR.1, Or.inl ⟨rfl, rfl⟩⟩

/-- On a side of the square, "inside the boundary" is automatic. -/
theorem sideEdges_eq_insideEdges (hr : 0 ≤ r) {S : Piece} (hS : S ∈ squarePieces c r) :
    sideEdges pieces points c r S = insideEdges pieces points S := by
  ext Q
  exact ⟨fun h => ⟨h.1.1, h.2⟩,
    fun h => ⟨⟨h.1, h.2.trans (side_subset_frontier hr hS)⟩, h.2⟩⟩

/-- **The edges on one side tile it.** -/
theorem isPieceChain_sideEdges (hnd : ∀ P ∈ pieces, P.Nondeg) (hEnds : EndsAreCut pieces points)
    (hMeets : MeetsAreCut pieces points) (hr : 0 < r)
    (hsub : ∀ P ∈ squarePieces c r, P ∈ pieces) {S : Piece} (hS : S ∈ squarePieces c r) :
    IsPieceChain S.1 S.2 S.1 (sideEdges pieces points c r S) :=
  sideEdges_eq_insideEdges (pieces := pieces) (points := points) hr.le hS ▸
    isPieceChain_insideEdges hnd hEnds hMeets (hsub S hS)

/-- The far corner of a side is a vertex: it is an end of a source segment, hence a cut
point, and it lies on the boundary. -/
theorem corner_mem_vertexSet (hnd : ∀ P ∈ pieces, P.Nondeg) (hEnds : EndsAreCut pieces points)
    (hr : 0 < r) (hsub : ∀ P ∈ squarePieces c r, P ∈ pieces) {S : Piece}
    (hS : S ∈ squarePieces c r) : S.2 ∈ V(squareGraph pieces points c r) :=
  mem_vertexSet_squareGraph hnd hr.le hsub (hEnds S (hsub S hS) S.2 (Or.inr rfl))
    (side_subset_frontier hr.le hS (right_mem_segment ℝ S.1 S.2))

/-- **The walk along one side**, from its first corner to its second, taking every edge of the
overlay that lies on it exactly once, in increasing distance from the first corner. -/
theorem exists_side_walk (hnd : ∀ P ∈ pieces, P.Nondeg) (hEnds : EndsAreCut pieces points)
    (hMeets : MeetsAreCut pieces points) (hr : 0 < r)
    (hsub : ∀ P ∈ squarePieces c r, P ∈ pieces) {u v : Plane}
    (hS : (u, v) ∈ squarePieces c r) :
    ∃ W : List Piece, (∀ Q, Q ∈ W ↔ Q ∈ sideEdges pieces points c r (u, v)) ∧
      (squareGraph pieces points c r).IsIncWalk (fun z => dist u z) u W v :=
  exists_incWalk_of_chain (squarePieces_nondeg c hr _ hS)
    (corner_mem_vertexSet hnd hEnds hr hsub hS) _ u _ rfl
    (isPieceChain_sideEdges hnd hEnds hMeets hr hsub hS)
    fun _ hQ => isLink_of_mem_squareEdges hQ.1

/-- What a walk of the square graph visits stays inside anything its edges stay inside. -/
theorem walkVertices_squareGraph_subset {u : Plane} {W : List Piece} {T : Set Plane}
    (hu : u ∈ T) (hW : ∀ Q ∈ W, Q.seg ⊆ T) :
    (squareGraph pieces points c r).walkVertices u W ⊆ T := by
  rintro x hx
  rcases Graph.mem_walkVertices_iff.1 hx with rfl | ⟨Q, hQ, y, hy⟩
  · exact hu
  · refine hW Q hQ (mem_seg_of_end ?_)
    rcases hy.2 with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [Or.inl rfl, Or.inr rfl]

/-- A piece all of whose points are one point is degenerate. -/
theorem not_nondeg_of_seg_subset_singleton {Q : Piece} {t : Plane} (h : ∀ y ∈ Q.seg, y = t) :
    ¬ Q.Nondeg := fun hne =>
  hne ((h Q.1 (left_mem_segment ℝ _ _)).trans (h Q.2 (right_mem_segment ℝ _ _)).symm)

/-! ## Part 6: the cycle, and `SquaresTwoConnected`

The four walks are concatenated into a closed walk at the north-east corner.  The perimeter
coordinate increases along the first three sides and along all of the fourth but its last step,
which returns to the corner where the coordinate is `0`; so that step is split off and becomes
the distinguished edge of `Graph.IsCycleThrough`. -/

theorem sqNW_ne_sqNE (c : Plane) (hr : 0 < r) : sqNW c r ≠ sqNE c r := by
  intro h
  have h0 := congrArg (fun p : Plane => p 0) h
  simp only [sqNW_zero, sqNE_zero] at h0
  linarith

theorem sqSE_ne_sqNE (c : Plane) (hr : 0 < r) : sqSE c r ≠ sqNE c r := by
  intro h
  have h1 := congrArg (fun p : Plane => p 1) h
  simp only [sqSE_one, sqNE_one] at h1
  linarith

/-- **The boundary cycle of a subdivided square.**  The whole of `squareGraph` is a cycle: an
edge `e`, a detour `D` running the other way round, and a third vertex.  The second clause is
what makes the first usable — `Graph.IsLongCycle.isTwoConnected` proves the *cycle graph*
2-connected, and here the cycle graph is the graph itself. -/
theorem exists_isLongCycle_squareGraph (hnd : ∀ P ∈ pieces, P.Nondeg)
    (hEnds : EndsAreCut pieces points) (hMeets : MeetsAreCut pieces points) (hr : 0 < r)
    (hsub : ∀ P ∈ squarePieces c r, P ∈ pieces) :
    ∃ (e : Piece) (u v : Plane) (D : List Piece) (w : Plane),
      (squareGraph pieces points c r).IsLongCycle e u v D w ∧
        (squareGraph pieces points c r).cycleGraph u e D = squareGraph pieces points c r := by
  set K := squareGraph pieces points c r with hKdef
  have hS₁ : (sqNE c r, sqNW c r) ∈ squarePieces c r := by simp [squarePieces]
  have hS₂ : (sqNW c r, sqSW c r) ∈ squarePieces c r := by simp [squarePieces]
  have hS₃ : (sqSW c r, sqSE c r) ∈ squarePieces c r := by simp [squarePieces]
  have hS₄ : (sqSE c r, sqNE c r) ∈ squarePieces c r := by simp [squarePieces]
  obtain ⟨W₁, hm₁, hw₁⟩ := exists_side_walk hnd hEnds hMeets hr hsub hS₁
  obtain ⟨W₂, hm₂, hw₂⟩ := exists_side_walk hnd hEnds hMeets hr hsub hS₂
  obtain ⟨W₃, hm₃, hw₃⟩ := exists_side_walk hnd hEnds hMeets hr hsub hS₃
  obtain ⟨W₄, hm₄, hw₄⟩ := exists_side_walk hnd hEnds hMeets hr hsub hS₄
  -- each walk stays on its own side …
  have hv₁ : K.walkVertices (sqNE c r) W₁ ⊆ segment ℝ (sqNE c r) (sqNW c r) :=
    walkVertices_squareGraph_subset (left_mem_segment ℝ _ _) fun Q hQ => ((hm₁ Q).1 hQ).2
  have hv₂ : K.walkVertices (sqNW c r) W₂ ⊆ segment ℝ (sqNW c r) (sqSW c r) :=
    walkVertices_squareGraph_subset (left_mem_segment ℝ _ _) fun Q hQ => ((hm₂ Q).1 hQ).2
  have hv₃ : K.walkVertices (sqSW c r) W₃ ⊆ segment ℝ (sqSW c r) (sqSE c r) :=
    walkVertices_squareGraph_subset (left_mem_segment ℝ _ _) fun Q hQ => ((hm₃ Q).1 hQ).2
  -- … so the distance from its own corner is the perimeter coordinate, up to the offset
  have hc₁ : K.IsIncWalk (sqCoord c r) (sqNE c r) W₁ (sqNW c r) :=
    hw₁.congr_walkVertices fun x hx => (sqCoord_top (hv₁ hx)).symm
  have hc₂ : K.IsIncWalk (sqCoord c r) (sqNW c r) W₂ (sqSW c r) :=
    (hw₂.const_add (2 * r)).congr_walkVertices fun x hx => (sqCoord_left hr.le (hv₂ hx)).symm
  have hc₃ : K.IsIncWalk (sqCoord c r) (sqSW c r) W₃ (sqSE c r) :=
    (hw₃.const_add (4 * r)).congr_walkVertices fun x hx => (sqCoord_bottom hr (hv₃ hx)).symm
  -- the fourth side, with its last step split off: it returns to coordinate `0`
  obtain ⟨W₄', e, z, hW₄eq, hw₄', hlinke, hlte⟩ :=
    (hw₄.const_add (6 * r)).split_last (sqSE_ne_sqNE c hr)
  have hv₄ : K.walkVertices (sqSE c r) W₄' ⊆ segment ℝ (sqSE c r) (sqNE c r) :=
    walkVertices_squareGraph_subset (left_mem_segment ℝ _ _) fun Q hQ =>
      ((hm₄ Q).1 (by rw [hW₄eq]; exact List.mem_append_left _ hQ)).2
  have hzright : z ∈ segment ℝ (sqSE c r) (sqNE c r) :=
    hv₄ hw₄'.isWalk.target_mem_walkVertices
  have hne₄ : ∀ x ∈ K.walkVertices (sqSE c r) W₄', x ≠ sqNE c r := by
    intro x hx hxeq
    have h1 := hw₄'.le_target x hx
    rw [hxeq] at h1
    exact absurd hlte (not_lt.2 h1)
  have hzne : z ≠ sqNE c r := hne₄ z hw₄'.isWalk.target_mem_walkVertices
  have hc₄ : K.IsIncWalk (sqCoord c r) (sqSE c r) W₄' z :=
    hw₄'.congr_walkVertices fun x hx => (sqCoord_right hr (hv₄ hx) (hne₄ x hx)).symm
  set D : List Piece := W₁ ++ W₂ ++ W₃ ++ W₄' with hDdef
  have hD : K.IsIncWalk (sqCoord c r) (sqNE c r) D z := ((hc₁.append hc₂).append hc₃).append hc₄
  have hin₁ : ∀ Q ∈ W₁, Q ∈ D := fun Q h => by
    rw [hDdef]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))
  have hin₂ : ∀ Q ∈ W₂, Q ∈ D := fun Q h => by
    rw [hDdef]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
  have hin₃ : ∀ Q ∈ W₃, Q ∈ D := fun Q h => by
    rw [hDdef]; exact List.mem_append_left _ (List.mem_append_right _ h)
  have hin₄ : ∀ Q ∈ W₄', Q ∈ D := fun Q h => by
    rw [hDdef]; exact List.mem_append_right _ h
  -- the closing edge is on the east side, and on no other
  have heE₄ : e ∈ sideEdges pieces points c r (sqSE c r, sqNE c r) :=
    (hm₄ e).1 (by rw [hW₄eq]; simp)
  have hendeg : e.Nondeg := overlayPieces_nondeg points hnd e heE₄.1.1
  have henotD : e ∉ D := by
    rw [hDdef]
    simp only [List.mem_append, not_or]
    refine ⟨⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩, fun h => ?_⟩
    · exact not_nondeg_of_seg_subset_singleton (t := sqNE c r) (fun y hy =>
        eq_sqNE_of_mem_top_right hr.le (((hm₁ e).1 h).2 hy) (heE₄.2 hy)) hendeg
    · exact notMem_left_of_mem_right hr (heE₄.2 (left_mem_segment ℝ e.1 e.2))
        (((hm₂ e).1 h).2 (left_mem_segment ℝ e.1 e.2))
    · exact not_nondeg_of_seg_subset_singleton (t := sqSE c r) (fun y hy =>
        eq_sqSE_of_mem_bottom_right hr.le (((hm₃ e).1 h).2 hy) (heE₄.2 hy)) hendeg
    · have hnodup : W₄.Nodup := hw₄.isPath.nodup
      rw [hW₄eq] at hnodup
      exact (List.nodup_append.1 hnodup).2.2 e h e (by simp) rfl
  have hcyc : K.IsCycleThrough e (sqNE c r) z D := ⟨hlinke.symm, hD.isPath, henotD⟩
  -- the third vertex: the north-west corner
  have hNWmem : sqNW c r ∈ K.walkVertices (sqNE c r) D :=
    Graph.walkVertices_mono hin₁ hc₁.isWalk.target_mem_walkVertices
  have hNWnez : sqNW c r ≠ z := by
    intro h
    have h1 : sqCoord c r (sqNW c r) = 2 * r := by
      rw [sqCoord_top (right_mem_segment ℝ _ _), dist_sqNE_sqNW c hr.le]
    have h2 : sqCoord c r z = 6 * r + dist (sqSE c r) z := sqCoord_right hr hzright hzne
    rw [h, h2] at h1
    have := dist_nonneg (x := sqSE c r) (y := z)
    linarith
  refine ⟨e, sqNE c r, z, D, sqNW c r, ⟨hcyc, hNWmem, sqNW_ne_sqNE c hr, hNWnez⟩, ?_⟩
  -- every edge of the graph is on the cycle
  have hEsub : ∀ Q ∈ squareEdges pieces points c r, Q ∈ D ++ [e] := by
    intro Q hQ
    obtain ⟨S, hS, hQS⟩ := exists_side_of_mem_squareEdges hr hQ
    simp only [squarePieces, List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · exact List.mem_append_left _ (hin₁ Q ((hm₁ Q).2 hQS))
    · exact List.mem_append_left _ (hin₂ Q ((hm₂ Q).2 hQS))
    · exact List.mem_append_left _ (hin₃ Q ((hm₃ Q).2 hQS))
    · have hQ₄ : Q ∈ W₄ := (hm₄ Q).2 hQS
      rw [hW₄eq] at hQ₄
      rcases List.mem_append.1 hQ₄ with h | h
      · exact List.mem_append_left _ (hin₄ Q h)
      · exact List.mem_append_right _ h
  -- and every vertex is visited
  have hVsub : V(K) ⊆ K.walkVertices (sqNE c r) D := by
    rintro y ⟨Q, hQ, hy⟩
    rcases List.mem_append.1 (hEsub Q hQ) with h | h
    · exact Graph.mem_walkVertices_of_mem_covered ⟨Q, h, inc_of_mem_squareEdges hQ hy⟩
    · rw [List.mem_singleton] at h
      subst h
      have hyz : y = z ∨ y = sqNE c r := by
        rcases hlinke.2 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases hy with rfl | rfl
        exacts [Or.inl h₁.symm, Or.inr h₂.symm, Or.inr h₂.symm, Or.inl h₁.symm]
      rcases hyz with rfl | rfl
      exacts [hD.isWalk.target_mem_walkVertices, Graph.mem_walkVertices_self]
  refine le_antisymm hcyc.cycleGraph_le ⟨?_, ?_⟩
  · rw [hcyc.cycleGraph_vertexSet]
    exact hVsub
  · intro Q x y hlink
    simp only [Graph.cycleGraph, Graph.pathGraphOf_isLink]
    refine ⟨hEsub Q hlink.1, hlink, ?_, ?_⟩ <;> rw [hcyc.walkVertices_round]
    exacts [hVsub hlink.left_mem, hVsub hlink.right_mem]

/-- **The part of a polygonal overlay on the boundary of one of its squares is 2-connected.**
It is a cycle through at least four vertices — the corners — so
`Graph.IsLongCycle.isTwoConnected` finishes. -/
theorem squareGraph_isTwoConnected (hnd : ∀ P ∈ pieces, P.Nondeg)
    (hEnds : EndsAreCut pieces points) (hMeets : MeetsAreCut pieces points) (hr : 0 < r)
    (hsub : ∀ P ∈ squarePieces c r, P ∈ pieces) :
    (squareGraph pieces points c r).IsTwoConnected := by
  obtain ⟨e, u, v, D, w, hlong, heq⟩ :=
    exists_isLongCycle_squareGraph hnd hEnds hMeets hr hsub
  exact heq ▸ hlong.isTwoConnected

/-- **`Schoenflies.SquaresTwoConnected`, discharged.**  Substituting this into
`Schoenflies.exists_face_of_notMem_arc` makes `thm:arc-complement`, `lem:accessible-dense` and
`thm:jordan` without an auxiliary separation hypothesis. -/
theorem squaresTwoConnected : SquaresTwoConnected :=
  fun _ _ hnd hEnds hMeets _ _ hr hsub =>
    squareGraph_isTwoConnected hnd hEnds hMeets hr hsub

end Schoenflies

end

-- Schoenflies.JordanClosed
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/




/-!
# Part I, with nothing assumed

The end of Part I. Everything below is already proved elsewhere; this module supplies the last
arguments and states the four headline theorems with no hypotheses at all, so that a consumer —
and the axiom audit — sees them in the form the blueprint states them.

Two hypotheses were carried, deliberately, across three waves of parallel work, under the
standing rule that a missing result is named rather than `sorry`-ed:

* `Schoenflies.SquaresTwoConnected`, in `Schoenflies/ArcComplement.lean` — a subdivided
  axis-parallel square boundary is 2-connected. Discharged by
  `Schoenflies.squaresTwoConnected` in `Schoenflies/SquareCycle.lean`.
* `Schoenflies.IsPolyArcCarrier`, in `Schoenflies/ArcCollars.lean` — every simple polygonal arc
  is the carrier of a `PolyArc`. Discharged by
  `Schoenflies.isPolyArcCarrier_of_isPolygonal` in `Schoenflies/PolyArcRealize.lean`, the arc
  analogue of the realization theorem that `Schoenflies/Realization.lean` proves for closed
  curves.

Discharging the first makes `thm:arc-complement`, and with it `lem:accessible-dense` and
`thm:jordan`. Supplying the second removes the collar hypothesis from
`lem:crosscut-at-most-two`, and with `thm:jordan` that finishes `thm:general-crosscut`.

## Blueprint

* `Schoenflies.arc_complement` — **`thm:arc-complement`**: the complement of a simple arc in
  the plane is connected.
* `Schoenflies.jordan_curve_theorem` — **`thm:jordan`**: a Jordan curve separates the plane
  into exactly two regions, one bounded and one unbounded, each with the curve as its boundary.
  Stated as `IsSeparating C`, the same predicate `thm:polygonal-jordan` uses, so that every
  consumer written against the polygonal case applies verbatim.
* `Schoenflies.crosscut_theorem`, `Schoenflies.crosscut_theorem_three_regions` —
  **`thm:general-crosscut`**.
-/

open Set

namespace Schoenflies

/-- **`thm:arc-complement`.** If `A` is a simple arc in the plane, then `ℝ² ∖ A` is connected. -/
theorem arc_complement {A : Set Plane} (hA : IsArc A) : IsConnected Aᶜ :=
  isConnected_compl_arc hA squaresTwoConnected

/-- **`thm:arc-complement`, the polygonal form.** Two distinct points off a simple arc are
joined, off the arc, by a simple polygonal arc. -/
theorem arc_complement_poly {A : Set Plane} (hA : IsArc A) {u w : Plane}
    (huw : u ≠ w) (hu : u ∉ A) (hw : w ∉ A) :
    ∃ P : Set Plane, IsPolygonal P ∧ IsArcBetween P u w ∧ P ⊆ Aᶜ :=
  exists_simple_poly_compl_arc hA squaresTwoConnected huw hu hw

/-- **`thm:jordan`, the Jordan curve theorem.** The complement of a Jordan curve has exactly two
regions, one bounded and one unbounded, and both have the curve as their boundary.

`IsSeparating` packages all of that, and is the same predicate the polygonal case
(`Schoenflies.ClosedPolygon.polygonal_jordan`) is stated through — so `Schoenflies.inside`,
`Schoenflies.outside` and the whole region API of `Schoenflies/CrosscutCells.lean` apply to a
general Jordan curve with nothing to transport. -/
theorem jordan_curve_theorem {C : Set Plane} (hC : IsJordanCurve C) : IsSeparating C :=
  hC.isSeparating fun _ hA => arc_complement hA

/-- **`thm:general-crosscut`, first sentence.** A polygonal crosscut of a Jordan domain cuts it
into exactly two components, the interiors of the two curves the crosscut makes with the two
arcs of `C`. The two sides are labelled by which arc of `C` their closure meets. -/
theorem crosscut_theorem {C P A₁ A₂ : Set Plane} {p q : Plane}
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A₁ A₂) :
    inside C \ P = inside (A₁ ∪ P) ∪ inside (A₂ ∪ P) ∧
      Disjoint (inside (A₁ ∪ P)) (inside (A₂ ∪ P)) ∧
      (inside (A₁ ∪ P)).Nonempty ∧ (inside (A₂ ∪ P)).Nonempty ∧
      inside (A₁ ∪ P) ≠ inside (A₂ ∪ P) ∧
      (∀ z ∈ inside (A₁ ∪ P), connectedComponentIn (inside C \ P) z = inside (A₁ ∪ P)) ∧
      (∀ z ∈ inside (A₂ ∪ P), connectedComponentIn (inside C \ P) z = inside (A₂ ∪ P)) ∧
      (∀ z ∈ inside C \ P, connectedComponentIn (inside C \ P) z = inside (A₁ ∪ P) ∨
        connectedComponentIn (inside C \ P) z = inside (A₂ ∪ P)) ∧
      closure (inside (A₁ ∪ P)) ∩ C = A₁ ∧ closure (inside (A₂ ∪ P)) ∩ C = A₂ :=
  general_crosscut' (fun _ hS => jordan_curve_theorem hS) h hcut

end Schoenflies

end

-- Schoenflies.SquareMeshClosed
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/



/-!
# The anchored square mesh, closed

`Schoenflies/SquareMesh.lean` builds `Schoenflies.squareMesh δ fresh anchors` and proves the
geometric clauses of `prop:anchored-square-mesh`; `Schoenflies/SquareMeshConnected.lean`,
`Schoenflies/SquareMeshFixed.lean` and `Schoenflies/LocalGrid.lean` add the grid combinatorics,
the outer cycle from an explicit path-subdivision hypothesis, and the degenerate cases. This
module proves that path-subdivision hypothesis for the mesh.

## The hypothesis that is discharged here

`Schoenflies.SubdividesToPath pieces points` says: *the overlay edges lying inside a source
segment are exactly the edges of a path of the overlay from one end of that segment to the
other.* `SquareMeshFixed.lean` states it as an explicit hypothesis, and its docstring says the
theorem does not exist on `main`.

It does exist. `Schoenflies.exists_incWalk_insideEdges` in `Schoenflies/SquareCycle.lean` is
exactly that statement in the vocabulary of `Graph.IsIncWalk` — a walk along which
`dist P.1 ·` strictly increases — and `Graph.IsIncWalk.isPath` turns it into a path. The two
modules were simply never in one import chain: `SquareCycle.lean` was imported only by
`Schoenflies/JordanClosed.lean`. `Schoenflies.subdividesToPath_of_overlay` is the four-line
bridge, allowing the results of `SquareMeshFixed.lean` to be applied directly to the mesh.

## The outer cycle, as data

`Schoenflies.meshGraph_outer_cycle` is existential — its own docstring says *"once that
hypothesis is discharged by a theorem exporting the chain as a `def`, this should be restated
with the cycle as data"*. That is done here: `outerCycleEdge`, `outerCycleStart`,
`outerCycleEnd`, `outerCycleThird` and `outerCycleDetour` are `def`s, and the three clauses
are separate lemmas about them. A consumer needing the outer cycle of the mesh takes these
five names, not an `∃` it has to destructure at every use.

## Clause 5, and the hypothesis that is actually true

Clause 5 — *the skeleton of `T` is 2-connected* — was absent from every earlier module, and for
a good reason: it is **false** for `Schoenflies.squareMesh δ fresh anchors` when `fresh` has
fewer than two distinct points (`Schoenflies.not_isTwoConnected_meshGraph_of_fresh_subsingleton`),
and `Schoenflies.FreshDense fresh δ` alone does not repair it
(`Schoenflies.freshDense_not_isTwoConnected`). What repairs it is `FreshDense fresh δ` together
with `δ < 4`, which forces two distinct fresh points
(`Schoenflies.exists_two_distinct_fresh_of_freshDense`). The blueprint's caller uses
`δ = ε_n = 2⁻ⁿ`, far below `4`, so the hypothesis is free at the only call site.

The assembly is the blueprint's, with one correction. The blueprint says *"adding these finitely
many cycles one at a time"*, but the **first** addition cannot be a cycle: distinct rings of the
mesh are disjoint, so no two of them share the two vertices `lem:union-two-connected` needs. The
first addition is an **ear** — down the spoke at `z`, round the inner ring, back up the spoke at
`w` — and that is precisely where the two distinct fresh points are spent. After it, every
further ring shares the crossing points `r • z ≠ r • w` with the spokes and goes in by
`lem:union-two-connected`, and every further spoke is an ear between the outer and inner rings.
`Graph.IsTwoConnected.of_le_of_vertexSet_subset` then transfers 2-connectivity from the assembly
to the mesh, since every mesh vertex lies on a ring or on a spoke.

## The proposition, clause by clause

`prop:anchored-square-mesh` is exported as **data with its clauses as separate lemmas**: the
object is the `def` `Schoenflies.squareMesh δ fresh anchors`, and nothing is `∃`-packaged.

1. every 2-cell has diameter `< δ` — `Schoenflies.squareMesh_face_small`;
2. every anchor on `S` is a boundary vertex — `Schoenflies.squareMesh_anchor_mem_vertexSet`;
3. every new internal edge meeting `S` ends at a fresh point —
   `Schoenflies.squareMesh_inner_edge_at_fresh`;
4. exactly one such edge at each fresh point — `Schoenflies.squareMesh_unique_inner_edge`;
5. the skeleton is 2-connected — **`Schoenflies.squareMesh_isTwoConnected`** (this module);
6. `|T| ∖ S` is connected — `Schoenflies.squareMesh_isConnected_diff`.

and the outer cycle, which `def:admissible-graph` and every downstream consumer need as a
genuine cycle rather than a point set — `Schoenflies.squareMesh_isLongCycle_outerCycle`,
`Schoenflies.squareMesh_outerCycle_edgesCover` (this module).

## Blueprint

* `subdividesToPath_of_overlay`, `meshSubdividesToPath` — `lem:polygonal-overlay`: the
  subdivision of one source segment is a path of the overlay. This discharges
  `Schoenflies.SubdividesToPath`.
* `meshGraph_outer_cycle_of_mem_modelCurve`, `squareMesh_outer_cycle` —
  `prop:anchored-square-mesh` clause 3 as a **cycle**, with no hypothesis beyond `fresh ⊆ S`.
* `outerCycleEdge`, `outerCycleStart`, `outerCycleEnd`, `outerCycleThird`, `outerCycleDetour`,
  `squareMesh_isLongCycle_outerCycle`, `squareMesh_outerCycle_subset_modelCurve`,
  `squareMesh_outerCycle_edgesCover` — the same cycle as data with its clauses as lemmas.
* `rsideT`/`rsideL`/`rsideB`/`rsideR` and `meshGraph_ring_cycle` — the outer-cycle argument at
  every radius: each ring of the mesh is a long cycle occupying exactly that ring.
* `ringGraph`, `ringGraph_isTwoConnected`, `mem_vertexSet_ringGraph` — each ring as a named
  2-connected subgraph, via `Schoenflies.squareGraph` at centre `0`.
* `spokePiece_inter_ringSet`, `smul_mem_meshPoints`, `smul_mem_vertexSet_ringGraph` —
  the crossing points `r • z` as vertices, from the `MeetsAreCut` clause of `meshPoints`.
* `spokeWalk`, `spokeGraph` — each spoke as a path of the mesh.
* `meshEar`, `meshEar_isPath`, `meshCore_isTwoConnected` — `lem:subdivision-ear-preserve` (b):
  the ear that joins the outer ring to the inner one.
* `attachRings`, `attachSpokes` and their 2-connectivity — `lem:union-two-connected` and
  `lem:subdivision-ear-preserve` iterated, the blueprint's *"adding these finitely many cycles
  one at a time"*.
* `meshGraph_isTwoConnected`, `squareMesh_isTwoConnected` — `prop:anchored-square-mesh`
  clause 5.
-/

open Metric Set
open scoped Graph

namespace Schoenflies

/-! ### `SubdividesToPath` is a theorem

The membership clause of `Schoenflies.SubdividesToPath` and the membership clause of
`Schoenflies.insideEdges` are the same statement: `Q ∈ E(overlayGraph pieces points)` unfolds
to `Q ∈ overlayPieces pieces points` by `Iff.rfl`. So the only work is to turn the increasing
walk into a path, which `Graph.IsIncWalk.isPath` does. -/

/-- **The subdivision of a source segment is a path of the overlay.** This is
`Schoenflies.SubdividesToPath`, the hypothesis `Schoenflies/SquareMeshFixed.lean` carries
through all of its results, proved from `Schoenflies.exists_incWalk_insideEdges`. -/
theorem subdividesToPath_of_overlay {pieces : List Piece} {points : List Plane}
    (hnd : ∀ P ∈ pieces, P.Nondeg) (hEnds : EndsAreCut pieces points)
    (hMeets : MeetsAreCut pieces points) : SubdividesToPath pieces points := by
  intro P hP hPnd
  obtain ⟨W, hW, hinc⟩ := exists_incWalk_insideEdges hnd hEnds hMeets hP hPnd
  exact ⟨W, hinc.isPath, hW⟩

/-- The mesh's own instance of `Schoenflies.SubdividesToPath`. -/
theorem meshSubdividesToPath {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) (anchors : List Plane) :
    SubdividesToPath (meshSegments N fresh) (meshPoints N fresh anchors) :=
  subdividesToPath_of_overlay (meshSegments_nondeg hN hfresh)
    (meshPoints_endsAreCut N fresh anchors) (meshPoints_meetsAreCut N fresh anchors)

/-! ### The outer cycle, with no hypothesis -/

/-- **Clause 3 as a cycle**, for `meshGraph`. -/
theorem meshGraph_outer_cycle_of_mem_modelCurve {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) (anchors : List Plane) :
    ∃ (e : Piece) (u v x : Plane) (D : List Piece),
      (meshGraph N fresh anchors).IsLongCycle e u v D x ∧
        (∀ Q ∈ e :: D, Q.seg ⊆ modelCurve) ∧
        Graph.edgesCover segmentDrawing (e :: D) = modelCurve :=
  meshGraph_outer_cycle hN hfresh anchors (meshSubdividesToPath hN hfresh anchors)

/-- **Clause 3 as a cycle**, for `squareMesh`. -/
theorem squareMesh_outer_cycle {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) (δ : ℝ) (anchors : List Plane) :
    ∃ (e : Piece) (u v x : Plane) (D : List Piece),
      (squareMesh δ fresh anchors).IsLongCycle e u v D x ∧
        (∀ Q ∈ e :: D, Q.seg ⊆ modelCurve) ∧
        Graph.edgesCover segmentDrawing (e :: D) = modelCurve :=
  squareMesh_outer_cycle_of_subdividesToPath hfresh δ anchors
    (meshSubdividesToPath (two_le_meshCount δ) hfresh anchors)

/-- The mesh has a 2-connected outer-cycle subgraph. -/
theorem exists_squareMesh_outerCycleGraph_isTwoConnected {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) (δ : ℝ) (anchors : List Plane) :
    ∃ (e : Piece) (u : Plane) (D : List Piece),
      ((squareMesh δ fresh anchors).cycleGraph u e D).IsTwoConnected ∧
        Graph.edgesCover segmentDrawing (e :: D) = modelCurve :=
  squareMesh_outer_cycleGraph_isTwoConnected_of_subdividesToPath hfresh δ anchors
    (meshSubdividesToPath (two_le_meshCount δ) hfresh anchors)

/-! ### The outer cycle as data

Five `def`s and three lemmas, replacing the five-fold existential above. The `dite` is what
makes the definition total: the hypothesis `fresh ⊆ S` is not available inside a `def`, so the
data is junk when it fails and the lemmas carry the hypothesis. -/

open scoped Classical in
/-- The outer cycle of the mesh, as a tuple `(e, u, v, w, D)`: the distinguished edge, its two
ends, the third vertex, and the detour. Junk when `fresh ⊄ S`. -/
noncomputable def outerCycleData (δ : ℝ) (fresh anchors : List Plane) :
    Piece × Plane × Plane × Plane × List Piece :=
  if h : ∃ t : Piece × Plane × Plane × Plane × List Piece,
      (squareMesh δ fresh anchors).IsLongCycle t.1 t.2.1 t.2.2.1 t.2.2.2.2 t.2.2.2.1 ∧
        (∀ Q ∈ t.1 :: t.2.2.2.2, Q.seg ⊆ modelCurve) ∧
        Graph.edgesCover segmentDrawing (t.1 :: t.2.2.2.2) = modelCurve
    then h.choose else ((0, 0), 0, 0, 0, [])

/-- The distinguished edge of the outer cycle. -/
noncomputable def outerCycleEdge (δ : ℝ) (fresh anchors : List Plane) : Piece :=
  (outerCycleData δ fresh anchors).1

/-- The vertex the outer cycle starts at: one end of `outerCycleEdge`. -/
noncomputable def outerCycleStart (δ : ℝ) (fresh anchors : List Plane) : Plane :=
  (outerCycleData δ fresh anchors).2.1

/-- The other end of `outerCycleEdge`, where the detour ends. -/
noncomputable def outerCycleEnd (δ : ℝ) (fresh anchors : List Plane) : Plane :=
  (outerCycleData δ fresh anchors).2.2.1

/-- A third vertex of the outer cycle, distinct from its two named ones: this is what makes the
cycle *long*, hence 2-connected. -/
noncomputable def outerCycleThird (δ : ℝ) (fresh anchors : List Plane) : Plane :=
  (outerCycleData δ fresh anchors).2.2.2.1

/-- The detour of the outer cycle: the path from `outerCycleStart` to `outerCycleEnd` avoiding
`outerCycleEdge`. -/
noncomputable def outerCycleDetour (δ : ℝ) (fresh anchors : List Plane) : List Piece :=
  (outerCycleData δ fresh anchors).2.2.2.2

theorem outerCycleData_spec {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (δ : ℝ) (anchors : List Plane) :
    (squareMesh δ fresh anchors).IsLongCycle (outerCycleEdge δ fresh anchors)
        (outerCycleStart δ fresh anchors) (outerCycleEnd δ fresh anchors)
        (outerCycleDetour δ fresh anchors) (outerCycleThird δ fresh anchors) ∧
      (∀ Q ∈ outerCycleEdge δ fresh anchors :: outerCycleDetour δ fresh anchors,
        Q.seg ⊆ modelCurve) ∧
      Graph.edgesCover segmentDrawing
        (outerCycleEdge δ fresh anchors :: outerCycleDetour δ fresh anchors) = modelCurve := by
  classical
  have h : ∃ t : Piece × Plane × Plane × Plane × List Piece,
      (squareMesh δ fresh anchors).IsLongCycle t.1 t.2.1 t.2.2.1 t.2.2.2.2 t.2.2.2.1 ∧
        (∀ Q ∈ t.1 :: t.2.2.2.2, Q.seg ⊆ modelCurve) ∧
        Graph.edgesCover segmentDrawing (t.1 :: t.2.2.2.2) = modelCurve := by
    obtain ⟨e, u, v, x, D, h₁, h₂, h₃⟩ := squareMesh_outer_cycle hfresh δ anchors
    exact ⟨(e, u, v, x, D), h₁, h₂, h₃⟩
  have hd : outerCycleData δ fresh anchors = h.choose := dif_pos h
  simpa [outerCycleEdge, outerCycleStart, outerCycleEnd, outerCycleThird, outerCycleDetour, hd]
    using h.choose_spec

/-- **Clause 3, as data.** The edge, the two ends, the third vertex and the detour form a long
cycle of the mesh. -/
theorem squareMesh_isLongCycle_outerCycle {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) (δ : ℝ) (anchors : List Plane) :
    (squareMesh δ fresh anchors).IsLongCycle (outerCycleEdge δ fresh anchors)
      (outerCycleStart δ fresh anchors) (outerCycleEnd δ fresh anchors)
      (outerCycleDetour δ fresh anchors) (outerCycleThird δ fresh anchors) :=
  (outerCycleData_spec hfresh δ anchors).1

/-- Every edge of the outer cycle lies on `S`. -/
theorem squareMesh_outerCycle_subset_modelCurve {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) (δ : ℝ) (anchors : List Plane) :
    ∀ Q ∈ outerCycleEdge δ fresh anchors :: outerCycleDetour δ fresh anchors,
      Q.seg ⊆ modelCurve :=
  (outerCycleData_spec hfresh δ anchors).2.1

/-- The outer cycle occupies exactly `S`. -/
theorem squareMesh_outerCycle_edgesCover {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) (δ : ℝ) (anchors : List Plane) :
    Graph.edgesCover segmentDrawing
      (outerCycleEdge δ fresh anchors :: outerCycleDetour δ fresh anchors) = modelCurve :=
  (outerCycleData_spec hfresh δ anchors).2.2

/-- The outer cycle, as a subgraph, is 2-connected. -/
theorem squareMesh_outerCycleGraph_isTwoConnected {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) (δ : ℝ) (anchors : List Plane) :
    ((squareMesh δ fresh anchors).cycleGraph (outerCycleStart δ fresh anchors)
      (outerCycleEdge δ fresh anchors) (outerCycleDetour δ fresh anchors)).IsTwoConnected :=
  (squareMesh_isLongCycle_outerCycle hfresh δ anchors).isTwoConnected

/-! ### The four sides of a ring of arbitrary radius

`Schoenflies/SquareMeshFixed.lean` names the four sides of the *outer* ring — `sideT`, `sideL`,
`sideB`, `sideR` — and proves the handful of coordinate facts that the outer-cycle argument
runs on. Every inner ring needs the same facts, so they are restated here with the radius as a
parameter; `rsideT 1 = sideT` and so on, definitionally. -/

/-- The top side of the ring of radius `r`, from the north-east corner to the north-west one. -/
def rsideT (r : ℝ) : Piece := (Plane.mk r r, Plane.mk (-r) r)

/-- The left side of the ring of radius `r`, from north-west to south-west. -/
def rsideL (r : ℝ) : Piece := (Plane.mk (-r) r, Plane.mk (-r) (-r))

/-- The bottom side of the ring of radius `r`, from south-west to south-east. -/
def rsideB (r : ℝ) : Piece := (Plane.mk (-r) (-r), Plane.mk r (-r))

/-- The right side of the ring of radius `r`, from south-east back to north-east. -/
def rsideR (r : ℝ) : Piece := (Plane.mk r (-r), Plane.mk r r)

theorem rsideT_one : rsideT 1 = sideT := rfl
theorem rsideL_one : rsideL 1 = sideL := rfl
theorem rsideB_one : rsideB 1 = sideB := rfl
theorem rsideR_one : rsideR 1 = sideR := rfl

theorem rsideT_mem_ringPieces (r : ℝ) : rsideT r ∈ ringPieces r := by
  simp [ringPieces, rsideT]

theorem rsideL_mem_ringPieces (r : ℝ) : rsideL r ∈ ringPieces r := by
  simp [ringPieces, rsideL]

theorem rsideB_mem_ringPieces (r : ℝ) : rsideB r ∈ ringPieces r := by
  simp [ringPieces, rsideB]

theorem rsideR_mem_ringPieces (r : ℝ) : rsideR r ∈ ringPieces r := by
  simp [ringPieces, rsideR]

theorem mem_rsideT {r : ℝ} {x : Plane} (h : x ∈ (rsideT r).seg) : x 1 = r :=
  (mem_segment_horiz.1 h).1

theorem mem_rsideB {r : ℝ} {x : Plane} (h : x ∈ (rsideB r).seg) : x 1 = -r :=
  (mem_segment_horiz.1 h).1

theorem mem_rsideL {r : ℝ} {x : Plane} (h : x ∈ (rsideL r).seg) : x 0 = -r :=
  (mem_segment_vert.1 h).1

theorem mem_rsideR {r : ℝ} {x : Plane} (h : x ∈ (rsideR r).seg) : x 0 = r :=
  (mem_segment_vert.1 h).1

theorem rsideT_inter_rsideL {r : ℝ} {x : Plane} (h : x ∈ (rsideT r).seg)
    (h' : x ∈ (rsideL r).seg) : x = Plane.mk (-r) r :=
  plane_eq_of_coords (by rw [mem_rsideL h', Plane.mk_zero]) (by rw [mem_rsideT h, Plane.mk_one])

theorem rsideL_inter_rsideB {r : ℝ} {x : Plane} (h : x ∈ (rsideL r).seg)
    (h' : x ∈ (rsideB r).seg) : x = Plane.mk (-r) (-r) :=
  plane_eq_of_coords (by rw [mem_rsideL h, Plane.mk_zero]) (by rw [mem_rsideB h', Plane.mk_one])

theorem rsideB_inter_rsideR {r : ℝ} {x : Plane} (h : x ∈ (rsideB r).seg)
    (h' : x ∈ (rsideR r).seg) : x = Plane.mk r (-r) :=
  plane_eq_of_coords (by rw [mem_rsideR h', Plane.mk_zero]) (by rw [mem_rsideB h, Plane.mk_one])

theorem rsideT_inter_rsideR {r : ℝ} {x : Plane} (h : x ∈ (rsideT r).seg)
    (h' : x ∈ (rsideR r).seg) : x = Plane.mk r r :=
  plane_eq_of_coords (by rw [mem_rsideR h', Plane.mk_zero]) (by rw [mem_rsideT h, Plane.mk_one])

theorem rsideT_disjoint_rsideB {r : ℝ} (hr : 0 < r) {x : Plane} (h : x ∈ (rsideT r).seg)
    (h' : x ∈ (rsideB r).seg) : False := by
  have := (mem_rsideT h).symm.trans (mem_rsideB h'); linarith

theorem rsideL_disjoint_rsideR {r : ℝ} (hr : 0 < r) {x : Plane} (h : x ∈ (rsideL r).seg)
    (h' : x ∈ (rsideR r).seg) : False := by
  have := (mem_rsideL h).symm.trans (mem_rsideR h'); linarith

/-- The four sides of the ring of radius `r` occupy that ring. -/
theorem rsides_cover {r : ℝ} (hr : 0 ≤ r) :
    (rsideT r).seg ∪ (rsideL r).seg ∪ (rsideB r).seg ∪ (rsideR r).seg = ringSet r := by
  rw [← cover_ringPieces hr]
  simp only [ringPieces, cover_cons, cover_nil, Set.union_empty, rsideT, rsideL, rsideB, rsideR]
  ext z
  simp only [Set.mem_union]
  tauto

theorem rside_seg_subset_ringSet {r : ℝ} (hr : 0 ≤ r) {P : Piece}
    (h : P = rsideT r ∨ P = rsideL r ∨ P = rsideB r ∨ P = rsideR r) : P.seg ⊆ ringSet r := by
  rw [← rsides_cover hr]
  rcases h with rfl | rfl | rfl | rfl
  exacts [fun x hx => Or.inl (Or.inl (Or.inl hx)), fun x hx => Or.inl (Or.inl (Or.inr hx)),
    fun x hx => Or.inl (Or.inr hx), fun x hx => Or.inr hx]

/-- Every side of every ring of the mesh is a mesh segment. -/
theorem ring_ringPieces_mem {N : ℕ} {fresh : List Plane} {r : ℝ} (hr : r ∈ meshRadii N)
    {R : Piece} (hR : R ∈ ringPieces r) : R ∈ meshSegments N fresh :=
  mem_meshSegments.2 (Or.inl ⟨r, hr, hR⟩)

/-! ### Every ring of the mesh is a cycle

`Schoenflies.meshGraph_outer_cycle` proves this for the outer ring, `r = 1`, and every step of
its proof is about the four sides of that ring and nothing else. With the sides of a ring of
arbitrary radius now available, the same argument runs verbatim at every radius: the four sides
are four overlay paths, three concatenations glue them into one path once round the ring, and
the last edge of the fourth is peeled off to close the cycle.

This is the theorem the blueprint's *"adding these finitely many cycles one at a time"* needs
for the inner rings, and which `Schoenflies/SquareMeshFixed.lean` names as missing. -/

/-- **Every ring of the mesh is a long cycle of the mesh graph**, and its edges occupy exactly
that ring.

For `r = 1` this is `Schoenflies.meshGraph_outer_cycle`; the content added here is that the
statement holds at every radius of `Schoenflies.meshRadii`, which is what the assembly of
clause 5 of `prop:anchored-square-mesh` consumes. -/
theorem meshGraph_ring_cycle {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) (anchors : List Plane) {r : ℝ}
    (hr : r ∈ meshRadii N) :
    ∃ (e : Piece) (u v x : Plane) (D : List Piece),
      (meshGraph N fresh anchors).IsLongCycle e u v D x ∧
        (∀ Q ∈ e :: D, Q.seg ⊆ ringSet r) ∧
        Graph.edgesCover segmentDrawing (e :: D) = ringSet r := by
  have hrpos : 0 < r := meshRadii_pos hN hr
  have hsub : SubdividesToPath (meshSegments N fresh) (meshPoints N fresh anchors) :=
    meshSubdividesToPath hN hfresh anchors
  have hmemT := ring_ringPieces_mem (fresh := fresh) hr (rsideT_mem_ringPieces r)
  have hmemL := ring_ringPieces_mem (fresh := fresh) hr (rsideL_mem_ringPieces r)
  have hmemB := ring_ringPieces_mem (fresh := fresh) hr (rsideB_mem_ringPieces r)
  have hmemR := ring_ringPieces_mem (fresh := fresh) hr (rsideR_mem_ringPieces r)
  obtain ⟨WT, hpT, hcT⟩ := hsub _ hmemT (ringPieces_nondeg hrpos _ (rsideT_mem_ringPieces r))
  obtain ⟨WL, hpL, hcL⟩ := hsub _ hmemL (ringPieces_nondeg hrpos _ (rsideL_mem_ringPieces r))
  obtain ⟨WB, hpB, hcB⟩ := hsub _ hmemB (ringPieces_nondeg hrpos _ (rsideB_mem_ringPieces r))
  obtain ⟨WR, hpR, hcR⟩ := hsub _ hmemR (ringPieces_nondeg hrpos _ (rsideR_mem_ringPieces r))
  have hsegT : ∀ Q ∈ WT, Q.seg ⊆ (rsideT r).seg := fun Q hQ => ((hcT Q).1 hQ).2
  have hsegL : ∀ Q ∈ WL, Q.seg ⊆ (rsideL r).seg := fun Q hQ => ((hcL Q).1 hQ).2
  have hsegB : ∀ Q ∈ WB, Q.seg ⊆ (rsideB r).seg := fun Q hQ => ((hcB Q).1 hQ).2
  have hsegR : ∀ Q ∈ WR, Q.seg ⊆ (rsideR r).seg := fun Q hQ => ((hcR Q).1 hQ).2
  -- the vertices each side path visits stay on that side
  have hVT : ∀ x ∈ (overlayGraph (meshSegments N fresh)
      (meshPoints N fresh anchors)).walkVertices (rsideT r).1 WT,
      x ∈ (rsideT r).seg := fun x hx =>
    walkVertices_subset_of_edges (left_mem_segment ℝ _ _) hsegT hx
  have hVL : ∀ x ∈ (overlayGraph (meshSegments N fresh)
      (meshPoints N fresh anchors)).walkVertices (rsideL r).1 WL,
      x ∈ (rsideL r).seg := fun x hx =>
    walkVertices_subset_of_edges (left_mem_segment ℝ _ _) hsegL hx
  have hVB : ∀ x ∈ (overlayGraph (meshSegments N fresh)
      (meshPoints N fresh anchors)).walkVertices (rsideB r).1 WB,
      x ∈ (rsideB r).seg := fun x hx =>
    walkVertices_subset_of_edges (left_mem_segment ℝ _ _) hsegB hx
  -- top, then left
  have hp1 : (overlayGraph (meshSegments N fresh) (meshPoints N fresh anchors)).IsPath
      (rsideT r).1 (WT ++ WL) (rsideL r).2 :=
    hpT.append_of_disjoint hpL fun x hx hx2 => rsideT_inter_rsideL (hVT x hx) (hVL x hx2)
  have hV1 : ∀ x ∈ (overlayGraph (meshSegments N fresh) (meshPoints N fresh anchors)).walkVertices
      (rsideT r).1 (WT ++ WL), x ∈ (rsideT r).seg ∪ (rsideL r).seg := by
    refine fun x hx => walkVertices_subset_of_edges (Or.inl (left_mem_segment ℝ _ _))
      (fun Q hQ => ?_) hx
    rcases List.mem_append.1 hQ with h | h
    exacts [(hsegT Q h).trans Set.subset_union_left, (hsegL Q h).trans Set.subset_union_right]
  -- … then the bottom
  have hp2 : (overlayGraph (meshSegments N fresh) (meshPoints N fresh anchors)).IsPath
      (rsideT r).1 ((WT ++ WL) ++ WB) (rsideB r).2 := by
    refine hp1.append_of_disjoint hpB fun x hx hx2 => ?_
    rcases hV1 x hx with h | h
    · exact absurd (rsideT_disjoint_rsideB hrpos h (hVB x hx2)) not_false
    · exact rsideL_inter_rsideB h (hVB x hx2)
  have hV2 : ∀ x ∈ (overlayGraph (meshSegments N fresh) (meshPoints N fresh anchors)).walkVertices
      (rsideT r).1 ((WT ++ WL) ++ WB),
      x ∈ (rsideT r).seg ∪ (rsideL r).seg ∪ (rsideB r).seg := by
    refine fun x hx => walkVertices_subset_of_edges
      (Or.inl (Or.inl (left_mem_segment ℝ _ _))) (fun Q hQ => ?_) hx
    rcases List.mem_append.1 hQ with h | h
    · rcases List.mem_append.1 h with h' | h'
      exacts [(hsegT Q h').trans (Set.subset_union_left.trans Set.subset_union_left),
        (hsegL Q h').trans (Set.subset_union_right.trans Set.subset_union_left)]
    · exact (hsegB Q h).trans Set.subset_union_right
  -- the right side, read backwards, so that its last edge is its first step
  have hRne : (rsideR r).1 ≠ (rsideR r).2 := ringPieces_nondeg hrpos _ (rsideR_mem_ringPieces r)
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
  have hwR : w ∈ (rsideR r).seg := by
    rcases hlink.2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [hsegR eR heRmem (right_mem_segment ℝ _ _),
      hsegR eR heRmem (left_mem_segment ℝ _ _)]
  have hVRtail : ∀ x ∈ (overlayGraph (meshSegments N fresh)
      (meshPoints N fresh anchors)).walkVertices w L, x ∈ (rsideR r).seg := fun x hx =>
    walkVertices_subset_of_edges hwR (fun Q hQ => hsegR Q (hLmem Q hQ)) hx
  have hrevV : (overlayGraph (meshSegments N fresh)
        (meshPoints N fresh anchors)).walkVertices (rsideB r).2 L.reverse
      = (overlayGraph (meshSegments N fresh) (meshPoints N fresh anchors)).walkVertices w L :=
    htail.isWalk.reverse_walkVertices
  -- the fourth append: what is left of the right side, from the south-east corner
  have hp3 : (overlayGraph (meshSegments N fresh) (meshPoints N fresh anchors)).IsPath
      (rsideT r).1 (((WT ++ WL) ++ WB) ++ L.reverse) w := by
    refine hp2.append_of_disjoint htail.reverse fun x hx hx2 => ?_
    rw [hrevV] at hx2
    have hxR : x ∈ (rsideR r).seg := hVRtail x hx2
    rcases hV2 x hx with (h | h) | h
    · refine absurd (show (rsideR r).2 ∈ (overlayGraph (meshSegments N fresh)
        (meshPoints N fresh anchors)).walkVertices w L from ?_) hfr
      rwa [show (rsideR r).2 = x from (rsideT_inter_rsideR h hxR).symm]
    · exact absurd (rsideL_disjoint_rsideR hrpos h hxR) not_false
    · exact rsideB_inter_rsideR h hxR
  -- the closing edge is not one of the others
  have hnondegR : eR.Nondeg :=
    meshGraph_edge_nondeg (anchors := anchors) hN hfresh ((hcR eR).1 heRmem).1
  have hnotT : eR ∉ WT := fun hmem => hnondegR (by
    have h1 := rsideT_inter_rsideR (hsegT eR hmem (left_mem_segment ℝ _ _))
      (hsegR eR heRmem (left_mem_segment ℝ _ _))
    have h2 := rsideT_inter_rsideR (hsegT eR hmem (right_mem_segment ℝ _ _))
      (hsegR eR heRmem (right_mem_segment ℝ _ _))
    exact h1.trans h2.symm)
  have hnotL : eR ∉ WL := fun hmem =>
    rsideL_disjoint_rsideR hrpos (hsegL eR hmem (left_mem_segment ℝ _ _))
      (hsegR eR heRmem (left_mem_segment ℝ _ _))
  have hnotB : eR ∉ WB := fun hmem => hnondegR (by
    have h1 := rsideB_inter_rsideR (hsegB eR hmem (left_mem_segment ℝ _ _))
      (hsegR eR heRmem (left_mem_segment ℝ _ _))
    have h2 := rsideB_inter_rsideR (hsegB eR hmem (right_mem_segment ℝ _ _))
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
  -- every edge of the cycle lies on the ring
  have hmT : (rsideT r).seg ⊆ ringSet r := rside_seg_subset_ringSet hrpos.le (Or.inl rfl)
  have hmL : (rsideL r).seg ⊆ ringSet r :=
    rside_seg_subset_ringSet hrpos.le (Or.inr (Or.inl rfl))
  have hmB : (rsideB r).seg ⊆ ringSet r :=
    rside_seg_subset_ringSet hrpos.le (Or.inr (Or.inr (Or.inl rfl)))
  have hmR : (rsideR r).seg ⊆ ringSet r :=
    rside_seg_subset_ringSet hrpos.le (Or.inr (Or.inr (Or.inr rfl)))
  have hsegsAll : ∀ Q ∈ eR :: (((WT ++ WL) ++ WB) ++ L.reverse), Q.seg ⊆ ringSet r := by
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
  have hthird : (rsideT r).2 ∈ (overlayGraph (meshSegments N fresh)
      (meshPoints N fresh anchors)).walkVertices (rsideT r).1
        (((WT ++ WL) ++ WB) ++ L.reverse) :=
    Graph.walkVertices_mono
      (List.Subset.trans (List.subset_append_left _ _)
        (List.Subset.trans (List.subset_append_left _ _) (List.subset_append_left _ _)))
      hpT.isWalk.target_mem_walkVertices
  have hne₁ : (rsideT r).2 ≠ (rsideT r).1 :=
    mk_ne_mk_of_fst (by intro h; linarith)
  have hne₂ : (rsideT r).2 ≠ w := by
    intro h
    have hw := mem_rsideR (h ▸ hwR)
    rw [rsideT, Plane.mk_zero] at hw
    linarith
  refine ⟨eR, (rsideT r).1, w, (rsideT r).2, ((WT ++ WL) ++ WB) ++ L.reverse,
    ⟨⟨hlink, hp3, hnotD⟩, hthird, hne₁, hne₂⟩, hsegsAll, ?_⟩
  have hcovT : Graph.edgesCover segmentDrawing WT = (rsideT r).seg := edgesCover_eq_seg hmemT hcT
  have hcovL : Graph.edgesCover segmentDrawing WL = (rsideL r).seg := edgesCover_eq_seg hmemL hcL
  have hcovB : Graph.edgesCover segmentDrawing WB = (rsideB r).seg := edgesCover_eq_seg hmemB hcB
  have hcovR : Graph.edgesCover segmentDrawing WR = (rsideR r).seg := edgesCover_eq_seg hmemR hcR
  refine subset_antisymm (fun z hz => ?_) (fun z hz => ?_)
  · obtain ⟨Q, hQ, hzQ⟩ := Graph.mem_edgesCover_iff.1 hz
    rw [edgeArc_segmentDrawing] at hzQ
    exact hsegsAll Q hQ hzQ
  · rw [← rsides_cover hrpos.le] at hz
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


/-! ### Each ring of the mesh, as a named 2-connected subgraph

`Schoenflies/SquareCycle.lean` proves that the part of *any* polygonal overlay lying on the
boundary of a square whose four sides are among the overlay's source segments is a long cycle,
and is 2-connected — at any centre and any positive radius. The rings of the mesh are exactly
that, at centre `0`: `squarePieces 0 r` and `ringPieces r` are the same list. So each ring comes
with a name, `ringGraph`, a 2-connectivity proof, and the two membership lemmas the assembly of
clause 5 needs, at no cost. -/

/-- The four sides of the square of radius `r` about the origin are the four sides of the ring
of radius `r`: the two lists are equal, entry for entry. -/
theorem squarePieces_zero (r : ℝ) : squarePieces 0 r = ringPieces r := by
  simp [squarePieces, ringPieces, Plane.sqNE, Plane.sqNW, Plane.sqSW, Plane.sqSE]

/-- The frontier of the closed square of radius `r` about the origin is the ring of radius
`r`. -/
theorem frontier_closedSquare_zero {r : ℝ} (hr : 0 ≤ r) :
    frontier (Plane.closedSquare 0 r) = ringSet r := by
  rw [← cover_squarePieces 0 hr, squarePieces_zero, cover_ringPieces hr]

/-- **The ring of radius `r` of the mesh, as a subgraph**: the mesh edges lying on that ring. -/
noncomputable def ringGraph (N : ℕ) (fresh anchors : List Plane) (r : ℝ) : Graph Plane Piece :=
  squareGraph (meshSegments N fresh) (meshPoints N fresh anchors) 0 r

theorem ringGraph_le (N : ℕ) (fresh anchors : List Plane) (r : ℝ) :
    ringGraph N fresh anchors r ≤ meshGraph N fresh anchors :=
  squareGraph_le

/-- The sides of the ring of radius `r` are mesh segments, for every radius the mesh uses. -/
theorem squarePieces_zero_subset_meshSegments {N : ℕ} {fresh : List Plane} {r : ℝ}
    (hr : r ∈ meshRadii N) : ∀ P ∈ squarePieces 0 r, P ∈ meshSegments N fresh := by
  rw [squarePieces_zero]
  exact fun P hP => ring_ringPieces_mem hr hP

/-- **Every ring of the mesh is a 2-connected subgraph.** -/
theorem ringGraph_isTwoConnected {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) (anchors : List Plane) {r : ℝ}
    (hr : r ∈ meshRadii N) : (ringGraph N fresh anchors r).IsTwoConnected :=
  squareGraph_isTwoConnected (meshSegments_nondeg hN hfresh)
    (meshPoints_endsAreCut N fresh anchors) (meshPoints_meetsAreCut N fresh anchors)
    (meshRadii_pos hN hr) (squarePieces_zero_subset_meshSegments hr)

/-- **A cut point of the mesh lying on a ring is a vertex of that ring.** This is what makes the
crossing points of the spokes with the rings usable as the shared vertices of
`lem:union-two-connected`. -/
theorem mem_vertexSet_ringGraph {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) {anchors : List Plane} {r : ℝ}
    (hr : r ∈ meshRadii N) {y : Plane} (hy : y ∈ meshPoints N fresh anchors)
    (hyr : y ∈ ringSet r) : y ∈ V(ringGraph N fresh anchors r) :=
  mem_vertexSet_squareGraph (meshSegments_nondeg hN hfresh) (meshRadii_pos hN hr).le
    (squarePieces_zero_subset_meshSegments hr) hy
    (by rw [frontier_closedSquare_zero (meshRadii_pos hN hr).le]; exact hyr)


/-! ### Where a spoke crosses a ring

`Schoenflies/SquareMeshFixed.lean` records the crossing points `r • z` as the thing its
assembly of clause 5 lacked: *"the crossing points `r • z` as vertices (which needs the
`MeetsAreCut` clause of `meshPoints`)"*. That is what this section supplies. The sup norm is a
faithful coordinate along a spoke (`Schoenflies.supNorm_smul_of_mem_modelCurve`), so a spoke
meets the ring of radius `r` in the single point `r • z`; a singleton meet forces both ends of
the `MeetsAreCut` segment to be that point; and `mem_vertexSet_ringGraph` then makes it a
vertex of the ring. -/

theorem inv_le_of_mem_meshRadii {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr : r ∈ meshRadii N) :
    ((N : ℝ)⁻¹) ≤ r := by
  obtain ⟨j, -, rfl⟩ := mem_meshRadii.1 hr
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le two_pos hN
  rw [inv_eq_one_div, div_le_div_iff_of_pos_right hN0]
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  linarith

/-- **A spoke meets a ring in exactly one point.** -/
theorem spokePiece_inter_ringSet {N : ℕ} (hN : 2 ≤ N) {z : Plane} (hz : z ∈ modelCurve)
    {r : ℝ} (hr : r ∈ meshRadii N) : (spokePiece N z).seg ∩ ringSet r = {r • z} := by
  have hrpos : 0 < r := meshRadii_pos hN hr
  ext x
  rw [spokePiece_seg hN]
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hx⟩
    have : t = r := by
      rw [← supNorm_smul_of_mem_modelCurve (le_trans (inv_cast_pos hN).le ht.1) hz]
      exact hx
    simp [this]
  · rintro rfl
    exact ⟨⟨r, ⟨inv_le_of_mem_meshRadii hN hr, meshRadii_le_one hN hr⟩, rfl⟩,
      supNorm_smul_of_mem_modelCurve hrpos.le hz⟩

theorem smul_mem_ringSet {r : ℝ} (hr : 0 ≤ r) {z : Plane} (hz : z ∈ modelCurve) :
    r • z ∈ ringSet r := supNorm_smul_of_mem_modelCurve hr hz

/-- **Every crossing point of a spoke with a ring is a cut point of the mesh.** The meet of the
spoke with the side of the ring through the crossing point is the single point `r • z`, and
`MeetsAreCut` returns a segment with both ends among the cut points; a segment equal to a
singleton has both ends there. -/
theorem smul_mem_meshPoints {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ u ∈ fresh, u ∈ modelCurve) (anchors : List Plane) {z : Plane} (hz : z ∈ fresh)
    {r : ℝ} (hr : r ∈ meshRadii N) : r • z ∈ meshPoints N fresh anchors := by
  have hzm : z ∈ modelCurve := hfresh z hz
  have hrpos : 0 < r := meshRadii_pos hN hr
  -- the side of the ring through the crossing point
  have hmemring : r • z ∈ cover (ringPieces r) := by
    rw [cover_ringPieces hrpos.le]; exact smul_mem_ringSet hrpos.le hzm
  obtain ⟨Q, hQ, hxQ⟩ := mem_cover_iff.1 hmemring
  set P : Piece := spokePiece N z with hP
  have hPmem : P ∈ meshSegments N fresh := spokePiece_mem_meshSegments hz
  have hQmem : Q ∈ meshSegments N fresh := ring_ringPieces_mem hr hQ
  have hQring : Q.seg ⊆ ringSet r := ringPieces_seg_subset hrpos.le hQ
  -- the spoke is not a ring side: its two ends have different sup norms
  have hPQ : P ≠ Q := by
    intro h
    have h1 : Plane.supNorm z = r := hQring (h ▸ left_mem_segment ℝ P.1 P.2)
    have h2 : Plane.supNorm (((N : ℝ)⁻¹) • z) = r := hQring (h ▸ right_mem_segment ℝ P.1 P.2)
    rw [supNorm_smul_of_mem_modelCurve (inv_cast_pos hN).le hzm] at h2
    rw [show Plane.supNorm z = 1 from hzm] at h1
    exact absurd (h2.trans h1.symm) (ne_of_lt (inv_cast_lt_one hN))
  -- the meet is the crossing point, and nothing else
  have hmeetsub : meetOf P Q ⊆ {r • z} := by
    rw [← spokePiece_inter_ringSet hN hzm hr]
    exact fun x hx => ⟨hx.1, hQring hx.2⟩
  have hmeetmem : r • z ∈ meetOf P Q :=
    ⟨((spokePiece_inter_ringSet hN hzm hr).symm ▸ rfl : r • z ∈ (spokePiece N z).seg ∩ ringSet r).1,
      hxQ⟩
  obtain ⟨u, v, huv, hu, -⟩ :=
    meshPoints_meetsAreCut N fresh anchors P hPmem Q hQmem hPQ ⟨_, hmeetmem⟩
  have : u = r • z := hmeetsub (huv ▸ left_mem_segment ℝ u v)
  exact this ▸ hu

/-- **The crossing point is a vertex of the ring it lies on.** -/
theorem smul_mem_vertexSet_ringGraph {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ u ∈ fresh, u ∈ modelCurve) (anchors : List Plane) {z : Plane} (hz : z ∈ fresh)
    {r : ℝ} (hr : r ∈ meshRadii N) : r • z ∈ V(ringGraph N fresh anchors r) :=
  mem_vertexSet_ringGraph hN hfresh hr (smul_mem_meshPoints hN hfresh anchors hz hr)
    (smul_mem_ringSet (meshRadii_pos hN hr).le (hfresh z hz))

/-- Two distinct fresh points have distinct crossing points on every ring. -/
theorem smul_ne_smul {r : ℝ} (hr : r ≠ 0) {z w : Plane} (hzw : z ≠ w) : r • z ≠ r • w := by
  intro h
  exact hzw (smul_right_injective Plane hr h)


/-! ### The spokes, as paths of the mesh

`Schoenflies.SubdividesToPath` — now a theorem — turns each spoke into a path of the mesh from
its outer end `z` to its inner end `N⁻¹ • z`. The path is exported as data, `spokeWalk`, so
that the assembly can name it; and the crossing points are shown to be among the vertices it
visits, which is what makes each ring attachable at two of them. -/

/-- **A cut point lying on a source segment is a vertex of the path that subdivides it.** The
edges of the path cover the segment, and a cut point is interior to no edge of an overlay, so
it is an *end* of one of them. -/
theorem mem_walkVertices_of_mem_points {pieces : List Piece} {points : List Plane}
    (hnd : ∀ P ∈ pieces, P.Nondeg) {P : Piece} (hP : P ∈ pieces) {W : List Piece}
    (hW : ∀ Q, Q ∈ W ↔ (Q ∈ E(overlayGraph pieces points) ∧ Q.seg ⊆ P.seg))
    {q : Plane} (hq : q ∈ points) (hqP : q ∈ P.seg) :
    q ∈ (overlayGraph pieces points).walkVertices P.1 W := by
  have hcov : Graph.edgesCover segmentDrawing W = P.seg := edgesCover_eq_seg hP hW
  rw [← hcov] at hqP
  obtain ⟨Q, hQ, hqQ⟩ := Graph.mem_edgesCover_iff.1 hqP
  rw [edgeArc_segmentDrawing] at hqQ
  have hQmem : Q ∈ overlayPieces pieces points := ((hW Q).1 hQ).1
  have hint : q ∉ Q.interior := overlayPieces_avoids hnd q hq Q hQmem
  have hend : q = Q.1 ∨ q = Q.2 := by
    by_contra hcon
    push Not at hcon
    exact hint (mem_openSegment_of_ne_left_right (Ne.symm hcon.1) (Ne.symm hcon.2) hqQ)
  exact Graph.mem_walkVertices_of_mem_covered
    (Graph.mem_coveredVertices hQ (overlayGraph_inc hQmem hend))

open scoped Classical in
/-- **The subdivision of the spoke at a fresh point, as data**: the list of mesh edges lying
inside `spokePiece N z`, in order from `z` inwards. Junk when `z` is not a fresh point of the
model curve. -/
noncomputable def spokeWalk (N : ℕ) (fresh anchors : List Plane) (z : Plane) : List Piece :=
  if h : ∃ W : List Piece,
      (meshGraph N fresh anchors).IsPath z W (((N : ℝ)⁻¹) • z) ∧
        ∀ Q, Q ∈ W ↔ (Q ∈ E(meshGraph N fresh anchors) ∧ Q.seg ⊆ (spokePiece N z).seg)
    then h.choose else []

theorem spokeWalk_spec {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ u ∈ fresh, u ∈ modelCurve) (anchors : List Plane) {z : Plane} (hz : z ∈ fresh) :
    (meshGraph N fresh anchors).IsPath z (spokeWalk N fresh anchors z) (((N : ℝ)⁻¹) • z) ∧
      ∀ Q, Q ∈ spokeWalk N fresh anchors z ↔
        (Q ∈ E(meshGraph N fresh anchors) ∧ Q.seg ⊆ (spokePiece N z).seg) := by
  classical
  have h : ∃ W : List Piece,
      (meshGraph N fresh anchors).IsPath z W (((N : ℝ)⁻¹) • z) ∧
        ∀ Q, Q ∈ W ↔ (Q ∈ E(meshGraph N fresh anchors) ∧ Q.seg ⊆ (spokePiece N z).seg) :=
    meshSubdividesToPath hN hfresh anchors _ (spokePiece_mem_meshSegments hz)
      (spokePiece_nondeg hN (hfresh z hz))
  rw [spokeWalk, dif_pos h]
  exact h.choose_spec

theorem spokeWalk_isPath {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ u ∈ fresh, u ∈ modelCurve) (anchors : List Plane) {z : Plane} (hz : z ∈ fresh) :
    (meshGraph N fresh anchors).IsPath z (spokeWalk N fresh anchors z) (((N : ℝ)⁻¹) • z) :=
  (spokeWalk_spec hN hfresh anchors hz).1

theorem spokeWalk_seg_subset {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ u ∈ fresh, u ∈ modelCurve) (anchors : List Plane) {z : Plane} (hz : z ∈ fresh)
    {Q : Piece} (hQ : Q ∈ spokeWalk N fresh anchors z) : Q.seg ⊆ (spokePiece N z).seg :=
  (((spokeWalk_spec hN hfresh anchors hz).2 Q).1 hQ).2

/-- **Every crossing point on a spoke is a vertex the spoke's path visits.** -/
theorem smul_mem_walkVertices_spokeWalk {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ u ∈ fresh, u ∈ modelCurve) (anchors : List Plane) {z : Plane} (hz : z ∈ fresh)
    {r : ℝ} (hr : r ∈ meshRadii N) :
    r • z ∈ (meshGraph N fresh anchors).walkVertices z (spokeWalk N fresh anchors z) := by
  have hmem : r • z ∈ (spokePiece N z).seg :=
    ((spokePiece_inter_ringSet hN (hfresh z hz) hr).symm.subset rfl).1
  exact mem_walkVertices_of_mem_points (meshSegments_nondeg hN hfresh)
    (spokePiece_mem_meshSegments hz) (spokeWalk_spec hN hfresh anchors hz).2
    (smul_mem_meshPoints hN hfresh anchors hz hr) hmem

/-- Every vertex the spoke's path visits lies on the spoke. -/
theorem walkVertices_spokeWalk_subset {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ u ∈ fresh, u ∈ modelCurve) (anchors : List Plane) {z : Plane} (hz : z ∈ fresh)
    {x : Plane}
    (hx : x ∈ (meshGraph N fresh anchors).walkVertices z (spokeWalk N fresh anchors z)) :
    x ∈ (spokePiece N z).seg :=
  walkVertices_subset_of_edges (left_mem_segment ℝ _ _)
    (fun _ hQ => spokeWalk_seg_subset hN hfresh anchors hz hQ) hx


/-! ### The core: outer ring, two spokes, inner ring

The blueprint assembles clause 5 by *"adding these finitely many cycles one at a time"*, but
the first addition cannot be a cycle: distinct rings of the mesh are disjoint, so no two of
them share the two vertices `lem:union-two-connected` asks for. What joins them is an **ear** —
a path with both ends on the outer ring — and the only such path runs down one spoke, round
part of the inner ring, and back up another spoke. That is why clause 5 needs **two distinct
fresh points**, and why it is false with fewer
(`Schoenflies.not_isTwoConnected_meshGraph_of_fresh_subsingleton`).

Once that ear is in place the inner ring shares the two crossing points `N⁻¹ • z` and
`N⁻¹ • w` with it, and `Graph.IsTwoConnected.union` applies; from then on every further ring
shares `r • z` and `r • w`, and every further spoke is an ear between the outer and inner
rings. -/

/-- **Distinct spokes are disjoint** — the blueprint's *"two radial segments in the annulus can
meet only if they lie on the same ray, and then their endpoints on `S` are equal"*. -/
theorem spokePiece_disjoint {N : ℕ} (hN : 2 ≤ N) {z w : Plane} (hz : z ∈ modelCurve)
    (hw : w ∈ modelCurve) (hzw : z ≠ w) {x : Plane} (hxz : x ∈ (spokePiece N z).seg)
    (hxw : x ∈ (spokePiece N w).seg) : False := by
  rw [spokePiece_seg hN] at hxz hxw
  obtain ⟨t, ht, hxt⟩ := hxz
  obtain ⟨s, hs, hxs⟩ := hxw
  have hxt' : t • z = x := hxt
  have hxs' : s • w = x := hxs
  have htpos : (0 : ℝ) < t := lt_of_lt_of_le (inv_cast_pos hN) ht.1
  have hspos : (0 : ℝ) ≤ s := le_trans (inv_cast_pos hN).le hs.1
  have h1 : Plane.supNorm x = t := by
    rw [← hxt']; exact supNorm_smul_of_mem_modelCurve htpos.le hz
  have h2 : Plane.supNorm x = s := by
    rw [← hxs']; exact supNorm_smul_of_mem_modelCurve hspos hw
  rw [show s = t from by rw [← h2, h1]] at hxs'
  exact hzw (smul_right_injective Plane (ne_of_gt htpos) (hxt'.trans hxs'.symm))

theorem ringGraph_edge_seg_subset {N : ℕ} {fresh anchors : List Plane} {r : ℝ} (hr : 0 ≤ r)
    {Q : Piece} (hQ : Q ∈ E(ringGraph N fresh anchors r)) : Q.seg ⊆ ringSet r := by
  rw [← frontier_closedSquare_zero hr]
  exact (mem_edgeSet_squareGraph_iff.1 hQ).2

open scoped Classical in
/-- An arc of the ring of radius `r` between two of its vertices, as data. The ring is
2-connected, hence connected, so such a path exists; *which* of the two arcs is chosen does not
matter — only that it is a path inside the ring. -/
noncomputable def ringArc (N : ℕ) (fresh anchors : List Plane) (r : ℝ) (a b : Plane) :
    List Piece :=
  if h : ∃ P : List Piece, (ringGraph N fresh anchors r).IsPath a P b then h.choose else []

theorem ringArc_isPath {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ u ∈ fresh, u ∈ modelCurve) (anchors : List Plane) {r : ℝ}
    (hr : r ∈ meshRadii N) {a b : Plane} (ha : a ∈ V(ringGraph N fresh anchors r))
    (hb : b ∈ V(ringGraph N fresh anchors r)) :
    (ringGraph N fresh anchors r).IsPath a (ringArc N fresh anchors r a b) b := by
  classical
  have h : ∃ P : List Piece, (ringGraph N fresh anchors r).IsPath a P b :=
    (ringGraph_isTwoConnected hN hfresh anchors hr).connected.exists_isPath ha hb
  rw [ringArc, dif_pos h]
  exact h.choose_spec

/-- **The ear**: down the spoke at `z`, round the inner ring, and back up the spoke at `w`. -/
noncomputable def meshEar (N : ℕ) (fresh anchors : List Plane) (z w : Plane) : List Piece :=
  spokeWalk N fresh anchors z ++
    ringArc N fresh anchors ((N : ℝ)⁻¹) (((N : ℝ)⁻¹) • z) (((N : ℝ)⁻¹) • w) ++
    (spokeWalk N fresh anchors w).reverse

theorem meshEar_isPath {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ u ∈ fresh, u ∈ modelCurve) (anchors : List Plane) {z w : Plane}
    (hz : z ∈ fresh) (hw : w ∈ fresh) (hzw : z ≠ w) :
    (meshGraph N fresh anchors).IsPath z (meshEar N fresh anchors z w) w := by
  set G := meshGraph N fresh anchors with hG
  set rmin : ℝ := ((N : ℝ)⁻¹) with hrmin
  have hrm : rmin ∈ meshRadii N := inv_mem_meshRadii hN
  have hrmpos : 0 < rmin := inv_cast_pos hN
  have hzm : z ∈ modelCurve := hfresh z hz
  have hwm : w ∈ modelCurve := hfresh w hw
  -- the three pieces
  have hP1 : G.IsPath z (spokeWalk N fresh anchors z) (rmin • z) :=
    spokeWalk_isPath hN hfresh anchors hz
  have hP3 : G.IsPath (rmin • w) (spokeWalk N fresh anchors w).reverse w :=
    (spokeWalk_isPath hN hfresh anchors hw).reverse
  have harc := ringArc_isPath hN hfresh anchors hrm
    (smul_mem_vertexSet_ringGraph hN hfresh anchors hz hrm)
    (smul_mem_vertexSet_ringGraph hN hfresh anchors hw hrm)
  have hP2 : G.IsPath (rmin • z) (ringArc N fresh anchors rmin (rmin • z) (rmin • w))
      (rmin • w) := harc.mono (ringGraph_le N fresh anchors rmin)
  -- where each piece's vertices live
  have harcseg : ∀ Q ∈ ringArc N fresh anchors rmin (rmin • z) (rmin • w), Q.seg ⊆ ringSet rmin :=
    fun Q hQ => ringGraph_edge_seg_subset hrmpos.le (harc.isWalk.edgeSet_subset Q hQ)
  have hV2 : ∀ x ∈ G.walkVertices (rmin • z)
      (ringArc N fresh anchors rmin (rmin • z) (rmin • w)), x ∈ ringSet rmin :=
    fun x hx => walkVertices_subset_of_edges (smul_mem_ringSet hrmpos.le hzm) harcseg hx
  have hV3 : ∀ x ∈ G.walkVertices (rmin • w) (spokeWalk N fresh anchors w).reverse,
      x ∈ (spokePiece N w).seg := by
    refine fun x hx => walkVertices_subset_of_edges ?_ (fun Q hQ =>
      spokeWalk_seg_subset hN hfresh anchors hw (List.mem_reverse.1 hQ)) hx
    exact ((spokePiece_inter_ringSet hN hwm hrm).symm.subset rfl).1
  -- first append: the spoke at `z`, then the inner arc, meeting only at `rmin • z`
  have hp1 : G.IsPath z (spokeWalk N fresh anchors z ++
      ringArc N fresh anchors rmin (rmin • z) (rmin • w)) (rmin • w) := by
    refine hP1.append_of_disjoint hP2 fun x hx hx2 => ?_
    have hxs : x ∈ (spokePiece N z).seg :=
      walkVertices_spokeWalk_subset hN hfresh anchors hz hx
    have := (spokePiece_inter_ringSet hN hzm hrm).subset ⟨hxs, hV2 x hx2⟩
    exact this
  have hV1 : ∀ x ∈ G.walkVertices z (spokeWalk N fresh anchors z ++
      ringArc N fresh anchors rmin (rmin • z) (rmin • w)),
      x ∈ (spokePiece N z).seg ∪ ringSet rmin := by
    refine fun x hx => walkVertices_subset_of_edges (Or.inl (left_mem_segment ℝ _ _))
      (fun Q hQ => ?_) hx
    rcases List.mem_append.1 hQ with h | h
    · exact (spokeWalk_seg_subset hN hfresh anchors hz h).trans Set.subset_union_left
    · exact (harcseg Q h).trans Set.subset_union_right
  -- second append: back up the spoke at `w`, meeting only at `rmin • w`
  refine hp1.append_of_disjoint hP3 fun x hx hx2 => ?_
  have hxw : x ∈ (spokePiece N w).seg := hV3 x hx2
  rcases hV1 x hx with h | h
  · exact absurd (spokePiece_disjoint hN hzm hwm hzw h hxw) not_false
  · exact (spokePiece_inter_ringSet hN hwm hrm).subset ⟨hxw, h⟩


/-! ### The assembly

`meshCore` is the outer ring, the ear, and the inner ring. `attachRings` then adds every ring
by `lem:union-two-connected` at the two crossing points `r • z ≠ r • w`, and `attachSpokes`
adds every remaining spoke by `lem:subdivision-ear-preserve` (b) — its two ends are `u` on the
outer ring and `N⁻¹ • u` on the inner one, both already present. Finally every vertex of the
mesh lies on a ring or on a spoke, so the assembled graph spans the mesh and
`Graph.IsTwoConnected.of_le_of_vertexSet_subset` transfers 2-connectivity to the mesh itself. -/

/-- The spoke at `u`, as a subgraph of the mesh. -/
noncomputable def spokeGraph (N : ℕ) (fresh anchors : List Plane) (u : Plane) :
    Graph Plane Piece :=
  (meshGraph N fresh anchors).pathGraphOf u (spokeWalk N fresh anchors u)

theorem spokeGraph_le {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ u ∈ fresh, u ∈ modelCurve) (anchors : List Plane) {u : Plane} (hu : u ∈ fresh) :
    spokeGraph N fresh anchors u ≤ meshGraph N fresh anchors :=
  Graph.pathGraphOf_le (spokeWalk_isPath hN hfresh anchors hu).isWalk

/-- A crossing point on a ring other than the outer one is not the fresh point itself. -/
theorem smul_ne_self {N : ℕ} (hN : 2 ≤ N) {u : Plane} (hu : u ∈ modelCurve) {r : ℝ}
    (hr : r ∈ meshRadii N) (hr1 : r ≠ 1) : r • u ≠ u := by
  intro h
  have h1 : Plane.supNorm (r • u) = r :=
    supNorm_smul_of_mem_modelCurve (meshRadii_pos hN hr).le hu
  rw [h, show Plane.supNorm u = 1 from hu] at h1
  exact hr1 h1.symm

/-- An inner crossing point is *covered* by the spoke's path — it is an end of one of its
edges, not merely its source. -/
theorem smul_mem_coveredVertices_spokeWalk {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ x ∈ fresh, x ∈ modelCurve) (anchors : List Plane) {u : Plane} (hu : u ∈ fresh)
    {r : ℝ} (hr : r ∈ meshRadii N) (hr1 : r ≠ 1) :
    r • u ∈ (meshGraph N fresh anchors).coveredVertices (spokeWalk N fresh anchors u) := by
  rcases Graph.mem_walkVertices_iff.1
    (smul_mem_walkVertices_spokeWalk hN hfresh anchors hu hr) with h | h
  · exact absurd h (smul_ne_self hN (hfresh u hu) hr hr1)
  · exact h

/-- **The core**: outer ring, ear, inner ring. -/
noncomputable def meshCore (N : ℕ) (fresh anchors : List Plane) (z w : Plane) :
    Graph Plane Piece :=
  ((ringGraph N fresh anchors 1).union
      ((meshGraph N fresh anchors).pathGraphOf z (meshEar N fresh anchors z w))).union
    (ringGraph N fresh anchors ((N : ℝ)⁻¹))

theorem meshCore_le {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ u ∈ fresh, u ∈ modelCurve) (anchors : List Plane) {z w : Plane}
    (hz : z ∈ fresh) (hw : w ∈ fresh) (hzw : z ≠ w) :
    meshCore N fresh anchors z w ≤ meshGraph N fresh anchors :=
  Graph.union_le
    (Graph.union_le (ringGraph_le N fresh anchors 1)
      (Graph.pathGraphOf_le (meshEar_isPath hN hfresh anchors hz hw hzw).isWalk))
    (ringGraph_le N fresh anchors _)

/-- A fresh point is a vertex of the outer ring. -/
theorem mem_vertexSet_ringGraph_one {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ u ∈ fresh, u ∈ modelCurve) (anchors : List Plane) {u : Plane} (hu : u ∈ fresh) :
    u ∈ V(ringGraph N fresh anchors 1) := by
  have := smul_mem_vertexSet_ringGraph hN hfresh anchors hu (one_mem_meshRadii hN)
  rwa [one_smul] at this

/-- **The core is 2-connected.** -/
theorem meshCore_isTwoConnected {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ u ∈ fresh, u ∈ modelCurve) (anchors : List Plane) {z w : Plane}
    (hz : z ∈ fresh) (hw : w ∈ fresh) (hzw : z ≠ w) :
    (meshCore N fresh anchors z w).IsTwoConnected := by
  set G := meshGraph N fresh anchors with hG
  set rmin : ℝ := ((N : ℝ)⁻¹) with hrmin
  have hrm : rmin ∈ meshRadii N := inv_mem_meshRadii hN
  have hear := meshEar_isPath hN hfresh anchors hz hw hzw
  have hearle : G.pathGraphOf z (meshEar N fresh anchors z w) ≤ G :=
    Graph.pathGraphOf_le hear.isWalk
  -- the ear, attached to the outer ring
  have h1 : ((ringGraph N fresh anchors 1).union
      (G.pathGraphOf z (meshEar N fresh anchors z w))).IsTwoConnected :=
    (ringGraph_isTwoConnected hN hfresh anchors (one_mem_meshRadii hN)).ear
      (Graph.Compatible.of_le_le (ringGraph_le N fresh anchors 1) hearle)
      hear.isPathGraph_pathGraphOf hzw
      (mem_vertexSet_ringGraph_one hN hfresh anchors hz)
      (mem_vertexSet_ringGraph_one hN hfresh anchors hw)
  -- the crossing points, which the ear visits
  have hrne : rmin ≠ 1 := (inv_cast_lt_one hN).ne
  have hmemz : rmin • z ∈ V(G.pathGraphOf z (meshEar N fresh anchors z w)) :=
    Graph.mem_walkVertices_of_mem_covered (Graph.coveredVertices_mono
      (fun _ hQ => List.mem_append_left _ (List.mem_append_left _ hQ))
      (smul_mem_coveredVertices_spokeWalk hN hfresh anchors hz hrm hrne))
  have hmemw : rmin • w ∈ V(G.pathGraphOf z (meshEar N fresh anchors z w)) :=
    Graph.mem_walkVertices_of_mem_covered (Graph.coveredVertices_mono
      (fun _ hQ => List.mem_append_right _ (List.mem_reverse.2 hQ))
      (smul_mem_coveredVertices_spokeWalk hN hfresh anchors hw hrm hrne))
  exact h1.union (Graph.Compatible.of_le_le
      (Graph.union_le (ringGraph_le N fresh anchors 1) hearle) (ringGraph_le N fresh anchors rmin))
    (ringGraph_isTwoConnected hN hfresh anchors hrm)
    (smul_ne_smul (ne_of_gt (inv_cast_pos hN)) hzw)
    (Or.inr hmemz) (smul_mem_vertexSet_ringGraph hN hfresh anchors hz hrm)
    (Or.inr hmemw) (smul_mem_vertexSet_ringGraph hN hfresh anchors hw hrm)


/-! ### Adding every ring and every spoke -/

/-- Both crossing points of a spoke lie on the ear, whichever ring they belong to. -/
theorem smul_mem_walkVertices_meshEar {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ x ∈ fresh, x ∈ modelCurve) (anchors : List Plane) {z w : Plane}
    (hz : z ∈ fresh) (hw : w ∈ fresh) (hzw : z ≠ w) {r : ℝ} (hr : r ∈ meshRadii N) :
    r • z ∈ (meshGraph N fresh anchors).walkVertices z (meshEar N fresh anchors z w) ∧
      r • w ∈ (meshGraph N fresh anchors).walkVertices z (meshEar N fresh anchors z w) := by
  have hear := meshEar_isPath hN hfresh anchors hz hw hzw
  constructor
  · exact Graph.walkVertices_mono
      (fun _ hQ => List.mem_append_left _ (List.mem_append_left _ hQ))
      (smul_mem_walkVertices_spokeWalk hN hfresh anchors hz hr)
  · by_cases h1 : r = 1
    · rw [h1, one_smul]; exact hear.isWalk.target_mem_walkVertices
    · exact Graph.mem_walkVertices_of_mem_covered (Graph.coveredVertices_mono
        (fun _ hQ => List.mem_append_right _ (List.mem_reverse.2 hQ))
        (smul_mem_coveredVertices_spokeWalk hN hfresh anchors hw hr h1))

/-- The rings of the mesh, attached one at a time — `lem:union-two-connected` iterated. -/
noncomputable def attachRings (N : ℕ) (fresh anchors : List Plane) (K : Graph Plane Piece) :
    List ℝ → Graph Plane Piece
  | [] => K
  | r :: rs => (attachRings N fresh anchors K rs).union (ringGraph N fresh anchors r)

/-- The spokes of the mesh, attached one at a time — `lem:subdivision-ear-preserve` (b)
iterated. -/
noncomputable def attachSpokes (N : ℕ) (fresh anchors : List Plane) (K : Graph Plane Piece) :
    List Plane → Graph Plane Piece
  | [] => K
  | u :: us => (attachSpokes N fresh anchors K us).union (spokeGraph N fresh anchors u)

theorem le_attachRings (N : ℕ) (fresh anchors : List Plane) (K : Graph Plane Piece)
    (l : List ℝ) : K ≤ attachRings N fresh anchors K l := by
  induction l with
  | nil => exact le_refl K
  | cons r rs ih => exact ih.trans (Graph.left_le_union _ _)

theorem le_attachSpokes (N : ℕ) (fresh anchors : List Plane) (K : Graph Plane Piece)
    (l : List Plane) : K ≤ attachSpokes N fresh anchors K l := by
  induction l with
  | nil => exact le_refl K
  | cons u us ih => exact ih.trans (Graph.left_le_union _ _)

theorem attachRings_le {N : ℕ} {fresh anchors : List Plane} {K : Graph Plane Piece}
    (hK : K ≤ meshGraph N fresh anchors) (l : List ℝ) :
    attachRings N fresh anchors K l ≤ meshGraph N fresh anchors := by
  induction l with
  | nil => exact hK
  | cons r rs ih => exact Graph.union_le ih (ringGraph_le _ _ _ _)

theorem attachSpokes_le {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ x ∈ fresh, x ∈ modelCurve) {anchors : List Plane} {K : Graph Plane Piece}
    (hK : K ≤ meshGraph N fresh anchors) {l : List Plane} (hl : ∀ u ∈ l, u ∈ fresh) :
    attachSpokes N fresh anchors K l ≤ meshGraph N fresh anchors := by
  induction l with
  | nil => exact hK
  | cons u us ih =>
    exact Graph.union_le (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
      (spokeGraph_le hN hfresh anchors (hl u List.mem_cons_self))

theorem ringGraph_le_attachRings {N : ℕ} {fresh anchors : List Plane} {K : Graph Plane Piece}
    (hK : K ≤ meshGraph N fresh anchors) {l : List ℝ} {r : ℝ} (hr : r ∈ l) :
    ringGraph N fresh anchors r ≤ attachRings N fresh anchors K l := by
  induction l with
  | nil => exact absurd hr (List.not_mem_nil)
  | cons r' rs ih =>
    rcases List.mem_cons.1 hr with rfl | h
    · exact (Graph.Compatible.of_le_le (attachRings_le hK rs)
        (ringGraph_le N fresh anchors r)).right_le_union
    · exact (ih h).trans (Graph.left_le_union _ _)

theorem spokeGraph_le_attachSpokes {N : ℕ} {fresh anchors : List Plane}
    {K : Graph Plane Piece} (hK : K ≤ meshGraph N fresh anchors) {l : List Plane} {u : Plane}
    (hN : 2 ≤ N) (hfresh : ∀ x ∈ fresh, x ∈ modelCurve) (hl : ∀ x ∈ l, x ∈ fresh)
    (hu : u ∈ l) : spokeGraph N fresh anchors u ≤ attachSpokes N fresh anchors K l := by
  induction l with
  | nil => exact absurd hu (List.not_mem_nil)
  | cons u' us ih =>
    rcases List.mem_cons.1 hu with rfl | h
    · exact (Graph.Compatible.of_le_le
        (attachSpokes_le hN hfresh hK fun x hx => hl x (List.mem_cons_of_mem _ hx))
        (spokeGraph_le hN hfresh anchors (hl u List.mem_cons_self))).right_le_union
    · exact (ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) h).trans (Graph.left_le_union _ _)

theorem attachRings_isTwoConnected {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ x ∈ fresh, x ∈ modelCurve) {anchors : List Plane} {z w : Plane}
    (hz : z ∈ fresh) (hw : w ∈ fresh) (hzw : z ≠ w) {K : Graph Plane Piece}
    (hK : K.IsTwoConnected) (hKle : K ≤ meshGraph N fresh anchors)
    (hzK : ∀ r ∈ meshRadii N, r • z ∈ V(K)) (hwK : ∀ r ∈ meshRadii N, r • w ∈ V(K))
    {l : List ℝ} (hl : ∀ r ∈ l, r ∈ meshRadii N) :
    (attachRings N fresh anchors K l).IsTwoConnected := by
  induction l with
  | nil => exact hK
  | cons r rs ih =>
    have hrm : r ∈ meshRadii N := hl r List.mem_cons_self
    have hacc := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hmono := (le_attachRings N fresh anchors K rs).vertexSet_mono
    exact hacc.union (Graph.Compatible.of_le_le
        (attachRings_le hKle rs) (ringGraph_le N fresh anchors r))
      (ringGraph_isTwoConnected hN hfresh anchors hrm)
      (smul_ne_smul (ne_of_gt (meshRadii_pos hN hrm)) hzw)
      (hmono (hzK r hrm)) (smul_mem_vertexSet_ringGraph hN hfresh anchors hz hrm)
      (hmono (hwK r hrm)) (smul_mem_vertexSet_ringGraph hN hfresh anchors hw hrm)

theorem attachSpokes_isTwoConnected {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ x ∈ fresh, x ∈ modelCurve) {anchors : List Plane} {K : Graph Plane Piece}
    (hK : K.IsTwoConnected) (hKle : K ≤ meshGraph N fresh anchors)
    (houter : ∀ u ∈ fresh, u ∈ V(K)) (hinner : ∀ u ∈ fresh, ((N : ℝ)⁻¹) • u ∈ V(K))
    {l : List Plane} (hl : ∀ u ∈ l, u ∈ fresh) :
    (attachSpokes N fresh anchors K l).IsTwoConnected := by
  induction l with
  | nil => exact hK
  | cons u us ih =>
    have hu : u ∈ fresh := hl u List.mem_cons_self
    have hacc := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hmono := (le_attachSpokes N fresh anchors K us).vertexSet_mono
    refine hacc.ear (Graph.Compatible.of_le_le
        (attachSpokes_le hN hfresh hKle fun x hx => hl x (List.mem_cons_of_mem _ hx))
        (spokeGraph_le hN hfresh anchors hu))
      (spokeWalk_isPath hN hfresh anchors hu).isPathGraph_pathGraphOf ?_
      (hmono (houter u hu)) (hmono (hinner u hu))
    exact fun h => smul_ne_self hN (hfresh u hu) (inv_mem_meshRadii hN)
      (inv_cast_lt_one hN).ne h.symm


/-! ### Clause 5: the skeleton of the mesh is 2-connected -/

/-- **The whole mesh, assembled**: the core, then every ring, then every spoke. -/
noncomputable def meshAssembly (N : ℕ) (fresh anchors : List Plane) (z w : Plane) :
    Graph Plane Piece :=
  attachSpokes N fresh anchors
    (attachRings N fresh anchors (meshCore N fresh anchors z w) (meshRadii N)) fresh

theorem meshAssembly_le {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ x ∈ fresh, x ∈ modelCurve) (anchors : List Plane) {z w : Plane}
    (hz : z ∈ fresh) (hw : w ∈ fresh) (hzw : z ≠ w) :
    meshAssembly N fresh anchors z w ≤ meshGraph N fresh anchors :=
  attachSpokes_le hN hfresh
    (attachRings_le (meshCore_le hN hfresh anchors hz hw hzw) (meshRadii N)) fun _ hx => hx

theorem meshAssembly_isTwoConnected {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ x ∈ fresh, x ∈ modelCurve) (anchors : List Plane) {z w : Plane}
    (hz : z ∈ fresh) (hw : w ∈ fresh) (hzw : z ≠ w) :
    (meshAssembly N fresh anchors z w).IsTwoConnected := by
  have hcore := meshCore_isTwoConnected hN hfresh anchors hz hw hzw
  have hcorele := meshCore_le hN hfresh anchors hz hw hzw
  -- both crossing points of every ring lie on the ear, hence in the core
  have hzK : ∀ r ∈ meshRadii N, r • z ∈ V(meshCore N fresh anchors z w) := fun r hr =>
    Or.inl (Or.inr (smul_mem_walkVertices_meshEar hN hfresh anchors hz hw hzw hr).1)
  have hwK : ∀ r ∈ meshRadii N, r • w ∈ V(meshCore N fresh anchors z w) := fun r hr =>
    Or.inl (Or.inr (smul_mem_walkVertices_meshEar hN hfresh anchors hz hw hzw hr).2)
  have hrings := attachRings_isTwoConnected hN hfresh hz hw hzw hcore hcorele hzK hwK
    (l := meshRadii N) fun _ hx => hx
  refine attachSpokes_isTwoConnected hN hfresh hrings
    (attachRings_le hcorele (meshRadii N)) ?_ ?_ fun _ hx => hx
  · exact fun u hu => (le_attachRings N fresh anchors _ (meshRadii N)).vertexSet_mono
      (Or.inl (Or.inl (mem_vertexSet_ringGraph_one hN hfresh anchors hu)))
  · exact fun u hu => (le_attachRings N fresh anchors _ (meshRadii N)).vertexSet_mono
      (Or.inr (smul_mem_vertexSet_ringGraph hN hfresh anchors hu (inv_mem_meshRadii hN)))

/-- **The assembly spans the mesh.** Every vertex of the mesh is an end of an edge, every edge
lies inside a mesh segment, and a mesh segment is either a ring side — putting the vertex on
that ring — or a spoke, putting it on that spoke's path. -/
theorem vertexSet_meshGraph_subset_meshAssembly {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ x ∈ fresh, x ∈ modelCurve) (anchors : List Plane) {z w : Plane}
    (hz : z ∈ fresh) (hw : w ∈ fresh) (hzw : z ≠ w) :
    V(meshGraph N fresh anchors) ⊆ V(meshAssembly N fresh anchors z w) := by
  have hcorele := meshCore_le hN hfresh anchors hz hw hzw
  intro v hv
  obtain ⟨Q, hQ, hvQ⟩ := meshGraph_mem_vertexSet.1 hv
  obtain ⟨R, hR, hsub⟩ := meshGraph_edge_source hQ
  have hvseg : v ∈ Q.seg := by
    rcases hvQ with rfl | rfl
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  have hvR : v ∈ R.seg := hsub hvseg
  have hvp : v ∈ meshPoints N fresh anchors :=
    overlayPieces_ends_cut (meshPoints_endsAreCut N fresh anchors) Q hQ v hvQ
  rcases mem_meshSegments.1 hR with ⟨r, hr, hRr⟩ | ⟨u, hu, rfl⟩
  · -- `v` lies on the ring of radius `r`
    have hvring : v ∈ V(ringGraph N fresh anchors r) :=
      mem_vertexSet_ringGraph hN hfresh hr hvp
        (ringPieces_seg_subset (meshRadii_pos hN hr).le hRr hvR)
    exact (le_attachSpokes N fresh anchors _ fresh).vertexSet_mono
      ((ringGraph_le_attachRings hcorele hr).vertexSet_mono hvring)
  · -- `v` lies on the spoke at `u`
    have hvwalk : v ∈ (meshGraph N fresh anchors).walkVertices u (spokeWalk N fresh anchors u) :=
      mem_walkVertices_of_mem_points (meshSegments_nondeg hN hfresh)
        (spokePiece_mem_meshSegments hu) (spokeWalk_spec hN hfresh anchors hu).2 hvp hvR
    exact (spokeGraph_le_attachSpokes (l := fresh)
      (attachRings_le hcorele (meshRadii N)) hN hfresh (fun _ hx => hx) hu).vertexSet_mono hvwalk

/-- **`prop:anchored-square-mesh`, clause 5, for `meshGraph`: the skeleton is 2-connected.**

The hypothesis is *two distinct fresh points*, and it is exactly right:
`Schoenflies.not_isTwoConnected_meshGraph_of_fresh_subsingleton` shows the conclusion is
**false** with fewer. -/
theorem meshGraph_isTwoConnected {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ x ∈ fresh, x ∈ modelCurve) (anchors : List Plane) {z w : Plane}
    (hz : z ∈ fresh) (hw : w ∈ fresh) (hzw : z ≠ w) :
    (meshGraph N fresh anchors).IsTwoConnected :=
  (meshAssembly_isTwoConnected hN hfresh anchors hz hw hzw).of_le_of_vertexSet_subset
    (meshAssembly_le hN hfresh anchors hz hw hzw)
    (vertexSet_meshGraph_subset_meshAssembly hN hfresh anchors hz hw hzw)

/-- **`prop:anchored-square-mesh`, clause 5, for `squareMesh`.**

`Schoenflies.FreshDense fresh δ` alone does **not** suffice — `freshDense_not_isTwoConnected`
is the counterexample — but `FreshDense` together with `δ < 4` does, because it forces two
distinct fresh points (`Schoenflies.exists_two_distinct_fresh_of_freshDense`). The blueprint's
caller uses `δ = ε_n = 2⁻ⁿ`, far below `4`. -/
theorem squareMesh_isTwoConnected {fresh : List Plane} (hfresh : ∀ x ∈ fresh, x ∈ modelCurve)
    {δ : ℝ} (hdense : FreshDense fresh δ) (hδ : δ < 4) (anchors : List Plane) :
    (squareMesh δ fresh anchors).IsTwoConnected := by
  obtain ⟨z, hz, w, hw, hzw⟩ := exists_two_distinct_fresh_of_freshDense hdense hδ
  exact meshGraph_isTwoConnected (two_le_meshCount δ) hfresh anchors hz hw hzw

end Schoenflies

end

-- Schoenflies.CellulationInvariants
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/



/-!
# The two cellulation invariants that need the crosscut theorem

`Schoenflies/GeneratedStructure.lean` proves seven of the nine assertions of
`lem:cellulation-invariants` — (ii), (iii), (iv), (v), (vi), (viii) and (ix), and (i) for the
edge-subdivision constructor. The two it leaves open are exactly the two whose induction step is
`thm:general-crosscut`:

* **(vii)** in each realization every 2-cell boundary is a Jordan curve and the open 2-cell is
  its bounded complementary region;
* **(i)** at the *split* constructor.

Both are proved here. `Schoenflies.crosscut_theorem` does not depend on `main`, and neither does
anything in this module.

## Realizations stay outside the inductive

`Schoenflies.GeneratedStructure` is purely abstract — it carries no realizations at all — while
(i), (vii), (viii) and (ix) are statements about realizations. `RefinementStars.lean` bridges
that by stating its lemmas for an arbitrary `Realization` satisfying `IsCellDecomposition`, and
this module follows the same pattern: the induction over the constructors is replaced by two
*step* theorems, one per constructor, each relating a realization of the refined structure to a
realization of the old one. A consumer building a sequence of stages carries the realizations
itself and applies the step theorem at each stage.

The alternative — realizations as fields of the inductive — was rejected for the reason
`RefinementStars.lean` gives: the limit argument "forgets how the decompositions were
constructed", so the abstract closure and the geometric invariants must be separable. It would
also force every consumer to commit to *two* realizations at the moment it builds an abstract
stage, which `thm:finite-transfer` does not do.

## What assertion (vii) is stated against, and why not the boundary walk

The blueprint phrases (vii) as "every 2-cell boundary **walk** is realized by a Jordan curve".
`CellStructure.boundary : γ → List γ` is a raw datum on which `CellStructure` imposes *no*
axiom whatever: nothing says `S.boundary F` is a closed walk, nothing ties it to `S.sub`, and
nothing ties it to `F`. A version of (vii) phrased against it therefore needs the separate
boundary-cycle invariant that the finite-transfer construction maintains.

So (vii) is stated against the cells: `Realization.faceBoundary F` is the union of the open
cells strictly below `F`, and `IsCellDecomposition.faceBoundary_eq_frontier` identifies it with
`frontier (R.cell F)` as soon as the open 2-cell is open. Assertion (vii) then reads: that
frontier is a Jordan curve, and `R.cell F` is its `inside`. This is the content every consumer
uses — (viii) needs only openness of the 2-cell, `lem:star-face-mesh` needs only the closed
2-cells, and the limit map needs `R.cell F = inside (…)`. Nothing downstream reads the cyclic
order of the walk.

## The orientation-aware update of `subdivideEdge`

`CellStructure.subdivideEdge` cannot compute a corrected boundary from an edge list alone: a
walk traverses `d.edge` in a definite direction, while the same interior edge occurs in the two
incident face boundaries with opposite orientations. `SubdivData` therefore carries the new
boundary lists as data, together with `SubstWalk` proofs that each list replaces the old closed
walk in the correct direction. `SubstWalk.isWalk` proves that every new boundary is again a
closed walk.

## Blueprint

* `Schoenflies.CellStructure.Realization.cellUnion`, `Schoenflies.CellStructure.subcells`,
  `Schoenflies.CellStructure.Realization.faceBoundary` — the realized point set of a set of
  abstract cells, and the boundary of a 2-cell read off the abstract data.
* `Schoenflies.CellStructure.Realization.IsFaceJordan` — **assertion (vii)** of
  `lem:cellulation-invariants`, for one realization.
* `Schoenflies.CellStructure.Realization.IsCellDecomposition.face_eq_of_isFaceJordan`,
  `…sub_face_eq` — **assertion (viii)** with its openness hypothesis discharged by (vii).
* `Schoenflies.CellStructure.SubdivData.IsRefinement.isFaceJordan` — (vii) is preserved by an
  edge subdivision.
* `Schoenflies.CellStructure.SplitData.IsRefinement` — the split analogue of
  `SubdivData.IsRefinement`, and `…IsRefinement.isCellDecomposition` — **assertion (i) at the
  split constructor**.
* `Schoenflies.CellStructure.SplitData.IsRefinement.refines` — the one-liner
  `RefinementStars.lean` asked for, next to `SubdivData.IsRefinement.refines`.
* `Schoenflies.CellStructure.SplitData.IsCrosscutSplit`,
  `Schoenflies.CellStructure.SplitData.IsCrosscutSplit.isRefinement`,
  `Schoenflies.CellStructure.SplitData.IsCrosscutSplit.isFaceJordan` — the geometric input of one
  split (the ear drawn as a crosscut of the old Jordan face), and the two invariants
  *constructed* from it by `Schoenflies.crosscut_theorem`. This is the blueprint's
  "Theorem `thm:general-crosscut` decomposes the old open 2-cell into the disjoint union of the
  two new open 2-cells and the open cells of the ear, and gives
  `closure Rᵢ = Rᵢ ∪ P ∪ Bᵢ`".
* `Schoenflies.CellStructure.SubdivData.SubstWalk`,
  `Schoenflies.CellStructure.SubdivData.SubstWalk.isWalk`,
  `Schoenflies.CellStructure.SubdivData.boundary_isWalk` — the orientation-aware boundary-walk
  update. Not a blueprint statement: the blueprint's operation 1 does not spell the update
  out, and this is what it has to be.
-/

open Set Bornology
open scoped Graph

namespace Schoenflies

namespace CellStructure

variable {γ : Type*} {S : CellStructure γ}

/-- The subcells of a cell: the index set of its closed cell in assertion (i). -/
def subcells (S : CellStructure γ) (τ : γ) : Set γ := {σ | σ ∈ S.cells ∧ S.sub σ τ}

theorem mem_subcells_iff {σ τ : γ} : σ ∈ S.subcells τ ↔ σ ∈ S.cells ∧ S.sub σ τ := Iff.rfl

theorem subcells_subset_cells {τ : γ} : S.subcells τ ⊆ S.cells := fun _ h => h.1

namespace Realization

variable {R : S.Realization} {D : Set Plane} {F T σ τ : γ}

/-! ### The realized point set of a set of cells

Every geometric statement of `lem:cellulation-invariants` is about a *union of open cells*: the
closure of a cell, the boundary of a 2-cell, the realized ear, the realized boundary path. One
notation serves them all. -/

/-- The realized point set of a set of abstract cells: the union of their open cells. -/
def cellUnion (R : S.Realization) (Cs : Set γ) : Set Plane := ⋃ σ ∈ Cs, R.cell σ

theorem mem_cellUnion_iff {Cs : Set γ} {z : Plane} :
    z ∈ R.cellUnion Cs ↔ ∃ σ ∈ Cs, z ∈ R.cell σ := by
  simp only [cellUnion, Set.mem_iUnion, exists_prop]

theorem cellUnion_mono {Cs Ds : Set γ} (h : Cs ⊆ Ds) : R.cellUnion Cs ⊆ R.cellUnion Ds :=
  Set.biUnion_subset_biUnion_left h

theorem cell_subset_cellUnion {Cs : Set γ} (h : σ ∈ Cs) : R.cell σ ⊆ R.cellUnion Cs :=
  Set.subset_biUnion_of_mem (u := fun ρ => R.cell ρ) h

theorem cellUnion_union (R : S.Realization) (Cs Ds : Set γ) :
    R.cellUnion (Cs ∪ Ds) = R.cellUnion Cs ∪ R.cellUnion Ds := Set.biUnion_union _ _ _

theorem cellUnion_insert (R : S.Realization) (σ : γ) (Cs : Set γ) :
    R.cellUnion (insert σ Cs) = R.cell σ ∪ R.cellUnion Cs := Set.biUnion_insert _ _ _

@[simp] theorem cellUnion_empty (R : S.Realization) : R.cellUnion ∅ = ∅ := Set.biUnion_empty _

@[simp] theorem cellUnion_singleton (R : S.Realization) (σ : γ) :
    R.cellUnion {σ} = R.cell σ := Set.biUnion_singleton _ _

theorem cellUnion_pair (R : S.Realization) (σ τ : γ) :
    R.cellUnion {σ, τ} = R.cell σ ∪ R.cell τ := Set.biUnion_pair _ _ _

theorem cellUnion_subset {Cs : Set γ} {A : Set Plane} (h : ∀ σ ∈ Cs, R.cell σ ⊆ A) :
    R.cellUnion Cs ⊆ A := Set.iUnion₂_subset h

/-- Two realizations — of the same structure or of two different ones over the same names — that
agree cell by cell on a set of cells realize that set by the same point set. -/
theorem cellUnion_congr {S₁ S₂ : CellStructure γ} {R₁ : S₁.Realization} {R₂ : S₂.Realization}
    {Cs : Set γ} (h : ∀ σ ∈ Cs, R₁.cell σ = R₂.cell σ) : R₁.cellUnion Cs = R₂.cellUnion Cs :=
  Set.iUnion₂_congr h

/-- The **realized boundary of a 2-cell**, read off the abstract data: the union of the open
cells strictly below it. Under assertion (i) this is the topological frontier of the open
2-cell (`IsCellDecomposition.faceBoundary_eq_frontier`), which is what makes it the right thing
for the blueprint's "boundary walk of `F`" without a walk being available. -/
def faceBoundary (R : S.Realization) (F : γ) : Set Plane := R.cellUnion (S.subcells F \ {F})

namespace IsCellDecomposition

/-- Assertion (i)'s closure clause, in `cellUnion` notation. -/
theorem closure_cell_eq (h : R.IsCellDecomposition D) (hτ : τ ∈ S.cells) :
    closure (R.cell τ) = R.cellUnion (S.subcells τ) := h.closure_eq hτ

theorem mem_subcells_self (h : R.IsCellDecomposition D) (hτ : τ ∈ S.cells) : τ ∈ S.subcells τ :=
  ⟨hτ, h.sub_refl hτ⟩

/-- A closed cell is its open cell together with the open cells strictly below it. -/
theorem closure_cell_eq_union (h : R.IsCellDecomposition D) (hτ : τ ∈ S.cells) :
    closure (R.cell τ) = R.cell τ ∪ R.faceBoundary τ := by
  rw [h.closure_cell_eq hτ, faceBoundary, ← R.cellUnion_insert,
    Set.insert_sdiff_singleton, Set.insert_eq_self.2 (h.mem_subcells_self hτ)]

/-- The open cells strictly below `τ` miss the open cell `τ`. -/
theorem disjoint_faceBoundary (h : R.IsCellDecomposition D) (hτ : τ ∈ S.cells) :
    Disjoint (R.cell τ) (R.faceBoundary τ) := by
  refine Set.disjoint_left.2 fun z hz hz' => ?_
  obtain ⟨σ, ⟨⟨hσ, -⟩, hσne⟩, hzσ⟩ := mem_cellUnion_iff.1 hz'
  exact Set.disjoint_left.1 (h.disjoint hτ hσ (Ne.symm hσne)) hz hzσ

/-- **The realized boundary of an open cell is its frontier.** The blueprint reads the boundary
of a 2-cell off the cells below it; this says that reading agrees with the topology, which is
what lets assertion (vii) be stated without the boundary-walk datum. -/
theorem faceBoundary_eq_frontier (h : R.IsCellDecomposition D) (hτ : τ ∈ S.cells)
    (hopen : IsOpen (R.cell τ)) : R.faceBoundary τ = frontier (R.cell τ) := by
  rw [hopen.frontier_eq, h.closure_cell_eq_union hτ, Set.union_sdiff_left,
    sdiff_eq_left.2 (h.disjoint_faceBoundary hτ).symm]

end IsCellDecomposition

/-! ### Assertion (vii)

"In each of the two realizations, every 2-cell boundary walk is realized by a Jordan curve, and
the open 2-cell is the bounded complementary region of that curve."

`Schoenflies.inside` is the union of the *bounded* complementary components of a set, so
"the bounded complementary region of the Jordan curve `J`" is literally `inside J`; and by
`Schoenflies.jordan_curve_theorem` it is a single region. -/

/-- **Assertion (vii)** of `lem:cellulation-invariants**, for one realization: every open 2-cell
is the bounded complementary region of a Jordan curve, namely its own frontier.

Stated against `frontier (R.cell F)` rather than against the boundary walk; see the module
docstring. Under assertion (i) the frontier *is* the union of the open cells strictly below `F`
(`IsCellDecomposition.faceBoundary_eq_frontier`), which is the blueprint's boundary walk read
as a set. -/
structure IsFaceJordan (R : S.Realization) : Prop where
  /-- The boundary of every 2-cell is a Jordan curve. -/
  isJordanCurve : ∀ ⦃F⦄, F ∈ S.faces → IsJordanCurve (frontier (R.cell F))
  /-- The open 2-cell is the bounded complementary region of that curve. -/
  cell_eq_inside : ∀ ⦃F⦄, F ∈ S.faces → R.cell F = inside (frontier (R.cell F))

namespace IsFaceJordan

/-- Each 2-cell boundary separates the plane. This is where `thm:jordan` enters; it is
independent of `main`. -/
theorem isSeparating (hJ : R.IsFaceJordan) (hF : F ∈ S.faces) :
    IsSeparating (frontier (R.cell F)) :=
  jordan_curve_theorem (hJ.isJordanCurve hF)

/-- **An open 2-cell is open.** This is the clause `lem:cellulation-invariants`(viii) needs, and
the only thing the blueprint's proof of (viii) really uses. -/
theorem isOpen (hJ : R.IsFaceJordan) (hF : F ∈ S.faces) : IsOpen (R.cell F) := by
  rw [hJ.cell_eq_inside hF]
  exact (hJ.isSeparating hF).isOpen_inside

theorem isConnected (hJ : R.IsFaceJordan) (hF : F ∈ S.faces) : IsConnected (R.cell F) := by
  rw [hJ.cell_eq_inside hF]
  exact (hJ.isSeparating hF).isConnected_inside

theorem isBounded (hJ : R.IsFaceJordan) (hF : F ∈ S.faces) : IsBounded (R.cell F) := by
  rw [hJ.cell_eq_inside hF]
  exact (hJ.isSeparating hF).isBounded_inside

theorem nonempty (hJ : R.IsFaceJordan) (hF : F ∈ S.faces) : (R.cell F).Nonempty :=
  (hJ.isConnected hF).nonempty

/-- A closed 2-cell is compact. `lem:star-face-mesh` measures diameters of closed 2-cells, and
this is what makes those diameters finite without a hypothesis on the domain. -/
theorem isCompact_closure (hJ : R.IsFaceJordan) (hF : F ∈ S.faces) :
    IsCompact (closure (R.cell F)) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_closure (hJ.isBounded hF).closure

/-- **Assertion (vii) in the blueprint's own words**: the union of the open cells strictly below
a 2-cell is a Jordan curve, and the open 2-cell is its bounded complementary region. -/
theorem faceBoundary_eq (hJ : R.IsFaceJordan) (h : R.IsCellDecomposition D) (hF : F ∈ S.faces) :
    R.faceBoundary F = frontier (R.cell F) :=
  h.faceBoundary_eq_frontier (S.mem_cells_of_mem_faces hF) (hJ.isOpen hF)

theorem isJordanCurve_faceBoundary (hJ : R.IsFaceJordan) (h : R.IsCellDecomposition D)
    (hF : F ∈ S.faces) : IsJordanCurve (R.faceBoundary F) := by
  rw [hJ.faceBoundary_eq h hF]; exact hJ.isJordanCurve hF

theorem cell_eq_inside_faceBoundary (hJ : R.IsFaceJordan) (h : R.IsCellDecomposition D)
    (hF : F ∈ S.faces) : R.cell F = inside (R.faceBoundary F) := by
  rw [hJ.faceBoundary_eq h hF]; exact hJ.cell_eq_inside hF

end IsFaceJordan

namespace IsCellDecomposition

/-- **Assertion (viii)**, with the openness hypothesis of
`IsCellDecomposition.face_eq` discharged by assertion (vii): distinct open 2-cells are never
comparable. -/
theorem face_eq_of_isFaceJordan (h : R.IsCellDecomposition D) (hJ : R.IsFaceJordan)
    (hF : F ∈ S.faces) (hT : T ∈ S.faces) (hsub : R.cell F ⊆ closure (R.cell T)) : F = T :=
  h.face_eq hF hT (hJ.isOpen hF) hsub

/-- **Assertion (viii)** against the abstract relation. -/
theorem sub_face_eq (h : R.IsCellDecomposition D) (hJ : R.IsFaceJordan)
    (hF : F ∈ S.faces) (hT : T ∈ S.faces) (hsub : S.sub F T) : F = T :=
  h.face_eq_of_isFaceJordan hJ hF hT
    (h.subset_closure (S.mem_cells_of_mem_faces hF) (S.mem_cells_of_mem_faces hT) hsub)

end IsCellDecomposition

end Realization

/-! ### Assertion (vii) is preserved by an edge subdivision

"An edge subdivision changes no 2-cell." Literally: the 2-cells of `S.subdivideEdge d` are those
of `S`, and each is an old cell distinct from the subdivided edge, so `SubdivData.IsRefinement`
leaves its open cell exactly where it was. -/

namespace SubdivData

variable {d : S.SubdivData} {R : S.Realization} {R' : (S.subdivideEdge d).Realization} {F : γ}

theorem IsRefinement.cell_face_eq (href : d.IsRefinement R R') (hF : F ∈ S.faces) :
    R'.cell F = R.cell F :=
  href.cell_eq (S.mem_cells_of_mem_faces hF) (S.faces_ne_edgeSet hF d.edge_mem_edgeSet)

/-- **Assertion (vii) is preserved by an edge subdivision.** -/
theorem IsRefinement.isFaceJordan (href : d.IsRefinement R R') (hJ : R.IsFaceJordan) :
    R'.IsFaceJordan where
  isJordanCurve := by
    intro F hF
    rw [subdivideEdge_faces] at hF
    rw [href.cell_face_eq hF]
    exact hJ.isJordanCurve hF
  cell_eq_inside := by
    intro F hF
    rw [subdivideEdge_faces] at hF
    rw [href.cell_face_eq hF]
    exact hJ.cell_eq_inside hF

/-- **The induction step over the first constructor**, in the shape a consumer building a
sequence of stages wants: one edge subdivision carries (i), (vii) and `Realization.Refines`
forward together. The mirror of `SplitData.IsCrosscutSplit.isCellDecomposition_and_isFaceJordan`.
-/
theorem IsRefinement.isCellDecomposition_and_isFaceJordan (hS : S.CombInvariants)
    (href : d.IsRefinement R R') {D : Set Plane} (h : R.IsCellDecomposition D)
    (hJ : R.IsFaceJordan) :
    R'.IsCellDecomposition D ∧ R'.IsFaceJordan ∧ R'.Refines R d.parent :=
  ⟨href.isCellDecomposition hS h, href.isFaceJordan hJ, href.refines hS⟩

/-! ### The orientation of the boundary-walk update

`CellStructure.subdivideEdge` now takes the replacement boundary lists from `SubdivData`.
`SubstWalk` is a relation rather than a function because the direction of a crossing is
determined by the walk and not by the edge list.  The data carries one corrected list for each
face together with the fact that it replaces a closed old boundary walk. -/

/-- Every walk of the old skeleton has an orientation-aware replacement. -/
theorem exists_substWalk (d : S.SubdivData) {u v : γ} {W : List γ} (h : S.skel.IsWalk u W v) :
    ∃ W', d.SubstWalk u W W' := by
  induction h with
  | nil hx => exact ⟨[], .nil _⟩
  | @cons a w b f W hl _ ih =>
    obtain ⟨W', hW'⟩ := ih
    by_cases hf : f = d.edge
    · subst hf
      rcases d.isLink.eq_and_eq_or_eq_and_eq hl with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · subst h₁; subst h₂; exact ⟨_, .forward hW'⟩
      · subst h₁; subst h₂; exact ⟨_, .backward hW'⟩
    · exact ⟨_, .other hl hf hW'⟩

theorem newVertex_mem_skeleton_vertexSet (d : S.SubdivData) :
    d.newVertex ∈ V(d.skeleton) := by
  rw [d.skeleton_vertexSet]; exact Set.mem_insert _ _

/-- **The corrected replacement really is a walk of the subdivided skeleton.** -/
theorem SubstWalk.isWalk {d : S.SubdivData} {u v : γ} {W W' : List γ}
    (hsub : d.SubstWalk u W W') (h : S.skel.IsWalk u W v) : d.skeleton.IsWalk u W' v := by
  induction hsub generalizing v with
  | nil u =>
    cases h with
    | nil hx =>
      exact .nil (by rw [d.skeleton_vertexSet]; exact Set.mem_insert_of_mem _ hx)
  | forward hs ih =>
    cases h with
    | cons hl hW =>
      have hlink₁ : d.skeleton.IsLink d.newEdge₁ d.left d.newVertex :=
        d.skeleton_isLink.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have hlink₂ : d.skeleton.IsLink d.newEdge₂ d.newVertex d.right :=
        d.skeleton_isLink.2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
      exact .cons hlink₁ (.cons hlink₂ (ih (d.isLink.right_unique hl ▸ hW)))
  | backward hs ih =>
    cases h with
    | cons hl hW =>
      have hlink₂ : d.skeleton.IsLink d.newEdge₂ d.right d.newVertex :=
        d.skeleton_isLink.2 (Or.inr (Or.inr ⟨rfl, Sym2.eq_swap⟩))
      have hlink₁ : d.skeleton.IsLink d.newEdge₁ d.newVertex d.left :=
        d.skeleton_isLink.2 (Or.inr (Or.inl ⟨rfl, Sym2.eq_swap⟩))
      exact .cons hlink₂ (.cons hlink₁ (ih (d.isLink.symm.right_unique hl ▸ hW)))
  | other hl hf hs ih =>
    cases h with
    | cons hl' hW =>
      have hlink : d.skeleton.IsLink _ _ _ :=
        d.skeleton_isLink.2 (Or.inl ⟨hl, hf,
          fun hh => d.newEdge₁_notMem_edgeSet (hh ▸ hl.edge_mem),
          fun hh => d.newEdge₂_notMem_edgeSet (hh ▸ hl.edge_mem)⟩)
      exact .cons hlink (ih (hl.right_unique hl' ▸ hW))

/-- On a stretch that never crosses the subdivided edge, the corrected replacement leaves the
edge list alone. -/
theorem SubstWalk.eq_of_notMem {d : S.SubdivData} {u : γ} {W W' : List γ}
    (hsub : d.SubstWalk u W W') (h : d.edge ∉ W) : W' = W := by
  induction hsub with
  | nil u => rfl
  | forward hs ih => exact absurd (List.mem_cons_self ..) h
  | backward hs ih => exact absurd (List.mem_cons_self ..) h
  | other hl hf hs ih => rw [ih fun hh => h (List.mem_cons_of_mem _ hh)]

/-- Every updated face boundary is a closed walk of the subdivided skeleton. -/
theorem boundary_isWalk (d : S.SubdivData) {F : γ} (hF : F ∈ S.faces) :
    ∃ u, d.skeleton.IsWalk u ((S.subdivideEdge d).boundary F) u := by
  obtain ⟨u, hW, hsub⟩ := d.boundary_subst hF
  exact ⟨u, SubdivData.SubstWalk.isWalk hsub hW⟩

end SubdivData

/-! ### Assertion (i) at the split constructor

The split analogue of `SubdivData.IsRefinement`, and the propagation of assertion (i) across it.
The blueprint's proof of this step is exactly

> `thm:general-crosscut` decomposes the old open 2-cell into the disjoint union of the two new
> open 2-cells and the open cells of the ear, and gives `closure Rᵢ = Rᵢ ∪ P ∪ Bᵢ`.

so those two identities, together with the incidences along the ear, are the fields of
`SplitData.IsRefinement`; `SplitData.IsCrosscutSplit` below constructs them from
`Schoenflies.crosscut_theorem`. -/

namespace SplitData

variable {d : S.SplitData} {R : S.Realization} {R' : (S.splitFace d).Realization}

/-- The cells the ear **creates**: its interior vertices and its edges. The two ends of the ear
are old vertices, and the blueprint is explicit that the split does not create them. -/
def earNewCells (d : S.SplitData) : Set γ := (V(d.ear) \ {d.source, d.target}) ∪ E(d.ear)

theorem newCells_eq (d : S.SplitData) : d.newCells = d.earNewCells ∪ {d.face₁, d.face₂} := rfl

theorem earNewCells_subset_newCells (d : S.SplitData) : d.earNewCells ⊆ d.newCells :=
  Set.subset_union_left

theorem earNewCells_subset_earCells (d : S.SplitData) : d.earNewCells ⊆ d.earCells := by
  rintro z (⟨hz, -⟩ | hz)
  exacts [Or.inl hz, Or.inr hz]

theorem mem_earNewCells_of_mem_ear_vertexSet {z : γ} (hz : z ∈ V(d.ear)) (hs : z ≠ d.source)
    (ht : z ≠ d.target) : z ∈ d.earNewCells :=
  Or.inl ⟨hz, by rintro (h | h); exacts [hs h, ht h]⟩

theorem mem_earNewCells_of_mem_ear_edgeSet {f : γ} (hf : f ∈ E(d.ear)) : f ∈ d.earNewCells :=
  Or.inr hf

theorem mem_splitFace_cells_of_earNew {z : γ} (hz : z ∈ d.earNewCells) :
    z ∈ (S.splitFace d).cells :=
  d.mem_splitFace_cells_of_new (d.earNewCells_subset_newCells hz)

/-! #### The subcells of each kind of cell after a split -/

/-- On old cells other than the split 2-cell the relation is unchanged, and **only** old cells
lie below such a cell. This is `SplitData.old_subRel_iff` with the membership of `σ` derived
rather than assumed, which is what the closure clause of assertion (i) needs. -/
theorem subRel_iff_of_mem_cells (hS : S.CombInvariants) (d : S.SplitData) {σ τ : γ}
    (hτc : τ ∈ S.cells) (hτf : τ ≠ d.face) :
    d.subRel σ τ ↔ (σ ∈ S.cells ∧ σ ≠ d.face ∧ S.sub σ τ) := by
  refine ⟨fun h => ?_, fun h => d.subRel_of_old h.1 hτc h.2.1 hτf h.2.2⟩
  rcases h with ⟨-, -, hσf, -, hsub⟩ | ⟨heq, hσn⟩ | hinc | ⟨heq, -⟩ | ⟨heq, -⟩
  · exact ⟨hS.sub_mem_left hsub, hσf, hsub⟩
  · exact absurd (heq ▸ hσn) (notMem_newCells_of_mem_cells hτc)
  · exact absurd hτc (d.edge_fresh hinc.edge_mem)
  · exact absurd (heq ▸ hτc) d.face₁_notMem
  · exact absurd (heq ▸ hτc) d.face₂_notMem

/-- The subcells of a surviving cell are its old subcells. -/
theorem subcells_of_mem_cells (hS : S.CombInvariants) (d : S.SplitData) {τ : γ}
    (hτc : τ ∈ S.cells) (hτf : τ ≠ d.face) : (S.splitFace d).subcells τ = S.subcells τ := by
  ext σ
  constructor
  · rintro ⟨-, hsub⟩
    obtain ⟨hσc, -, hσ⟩ := (subRel_iff_of_mem_cells hS d hτc hτf).1 hsub
    exact ⟨hσc, hσ⟩
  · rintro ⟨hσc, hσ⟩
    have hσf : σ ≠ d.face := by
      rintro rfl
      exact hτf (hS.face_maximal d.face_mem hσ)
    exact ⟨d.mem_splitFace_cells_of_old hσc hσf,
      (subRel_iff_of_mem_cells hS d hτc hτf).2 ⟨hσc, hσf, hσ⟩⟩

/-- Nothing lies below an interior vertex of the ear but the vertex itself. -/
theorem subRel_earVertex_iff (d : S.SplitData) {z σ : γ} (hz : z ∈ V(d.ear)) (hs : z ≠ d.source)
    (ht : z ≠ d.target) : d.subRel σ z ↔ σ = z := by
  have hzn : z ∈ d.newCells :=
    d.earNewCells_subset_newCells (mem_earNewCells_of_mem_ear_vertexSet hz hs ht)
  refine ⟨fun h => ?_, fun h => Or.inr (Or.inl ⟨h, h ▸ hzn⟩)⟩
  rcases h with ⟨-, hzn', -, -, -⟩ | ⟨heq, -⟩ | hinc | ⟨heq, -⟩ | ⟨heq, -⟩
  · exact absurd hzn hzn'
  · exact heq
  · exact absurd hinc.edge_mem (Set.disjoint_left.1 d.ear_disjoint hz)
  · exact absurd (heq ▸ hz) fun hh => d.face₁_notMem_ear (Or.inl hh)
  · exact absurd (heq ▸ hz) fun hh => d.face₂_notMem_ear (Or.inl hh)

/-- The cells below an ear edge are it and its two endpoints. -/
theorem subRel_earEdge_iff (d : S.SplitData) {f a b σ : γ} (hl : d.ear.IsLink f a b) :
    d.subRel σ f ↔ (σ = f ∨ σ = a ∨ σ = b) := by
  have hfn : f ∈ d.newCells :=
    d.earNewCells_subset_newCells (mem_earNewCells_of_mem_ear_edgeSet hl.edge_mem)
  constructor
  · intro h
    rcases h with ⟨-, hfn', -, -, -⟩ | ⟨heq, -⟩ | hinc | ⟨heq, -⟩ | ⟨heq, -⟩
    · exact absurd hfn hfn'
    · exact Or.inl heq
    · exact Or.inr (hinc.eq_or_eq_of_isLink hl)
    · exact absurd (heq ▸ hl.edge_mem) fun hh => d.face₁_notMem_ear (Or.inr hh)
    · exact absurd (heq ▸ hl.edge_mem) fun hh => d.face₂_notMem_ear (Or.inr hh)
  · rintro (rfl | rfl | rfl)
    · exact Or.inr (Or.inl ⟨rfl, hfn⟩)
    · exact Or.inr (Or.inr (Or.inl hl.inc_left))
    · exact Or.inr (Or.inr (Or.inl hl.inc_right))

theorem subcells_earVertex (d : S.SplitData) {z : γ} (hz : z ∈ V(d.ear)) (hs : z ≠ d.source)
    (ht : z ≠ d.target) : (S.splitFace d).subcells z = {z} := by
  ext σ
  refine ⟨fun hσ => (d.subRel_earVertex_iff hz hs ht).1 hσ.2, ?_⟩
  rintro rfl
  exact ⟨d.mem_splitFace_cells_of_earNew (mem_earNewCells_of_mem_ear_vertexSet hz hs ht),
    (d.subRel_earVertex_iff hz hs ht).2 rfl⟩

theorem subcells_earEdge (d : S.SplitData) {f a b : γ} (hl : d.ear.IsLink f a b) :
    (S.splitFace d).subcells f = {f, a, b} := by
  ext σ
  refine ⟨fun hσ => (d.subRel_earEdge_iff hl).1 hσ.2,
    fun hσ => ⟨?_, (d.subRel_earEdge_iff hl).2 hσ⟩⟩
  rcases hσ with rfl | rfl | rfl
  · exact d.mem_splitFace_cells_of_earNew (mem_earNewCells_of_mem_ear_edgeSet hl.edge_mem)
  · exact d.mem_splitFace_cells_of_ear (Or.inl hl.left_mem)
  · exact d.mem_splitFace_cells_of_ear (Or.inl hl.right_mem)

theorem subcells_face₁ (d : S.SplitData) :
    (S.splitFace d).subcells d.face₁ = {d.face₁} ∪ d.earCells ∪ d.cells₁ := by
  ext σ
  constructor
  · intro hσ
    rcases d.subRel_face₁_iff.1 hσ.2 with h | h | h
    exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr h]
  · intro hσ
    have hcell : σ ∈ (S.splitFace d).cells := by
      rcases hσ with (rfl | h) | h
      · exact d.mem_splitFace_cells_of_new d.face₁_mem_newCells
      · exact d.mem_splitFace_cells_of_ear h
      · exact d.mem_splitFace_cells_of_old (d.cells₁_subset h) (d.cells₁_ne_face h)
    refine ⟨hcell, d.subRel_face₁_iff.2 ?_⟩
    rcases hσ with (h | h) | h
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]

theorem subcells_face₂ (d : S.SplitData) :
    (S.splitFace d).subcells d.face₂ = {d.face₂} ∪ d.earCells ∪ d.cells₂ := by
  ext σ
  constructor
  · intro hσ
    rcases d.subRel_face₂_iff.1 hσ.2 with h | h | h
    exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr h]
  · intro hσ
    have hcell : σ ∈ (S.splitFace d).cells := by
      rcases hσ with (rfl | h) | h
      · exact d.mem_splitFace_cells_of_new d.face₂_mem_newCells
      · exact d.mem_splitFace_cells_of_ear h
      · exact d.mem_splitFace_cells_of_old (d.cells₂_subset h) (d.cells₂_ne_face h)
    refine ⟨hcell, d.subRel_face₂_iff.2 ?_⟩
    rcases hσ with (h | h) | h
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]

/-! #### The refinement relation of one split -/

/-- **`R'` refines `R` along the split `d`.** The fields are the blueprint's own sentences: the
old open 2-cell is the disjoint union of the two new open 2-cells and the *open* cells of the
ear; the closure of each new 2-cell is itself together with the ear and its own boundary path;
and the ear's own cells are incident as a path.

Exactly as with `SubdivData.IsRefinement`, this is local data — it speaks only of the cells the
split creates and of the split 2-cell — and `IsRefinement.isCellDecomposition` upgrades it to
assertion (i) for the whole refined structure. `IsCrosscutSplit.isRefinement` constructs it from
`thm:general-crosscut`. -/
structure IsRefinement (d : S.SplitData) (R : S.Realization)
    (R' : (S.splitFace d).Realization) : Prop where
  /-- Surviving cells are unmoved. -/
  cell_eq : ∀ ⦃σ⦄, σ ∈ S.cells → σ ≠ d.face → R'.cell σ = R.cell σ
  /-- The old open 2-cell is the two new open 2-cells together with the open cells of the ear. -/
  cell_face : R.cell d.face =
    R'.cell d.face₁ ∪ R'.cell d.face₂ ∪ R'.cellUnion d.earNewCells
  /-- The new open cells are nonempty. -/
  nonempty : ∀ ⦃σ⦄, σ ∈ d.newCells → (R'.cell σ).Nonempty
  /-- …and pairwise disjoint. -/
  disjoint : ∀ ⦃σ τ⦄, σ ∈ d.newCells → τ ∈ d.newCells → σ ≠ τ → Disjoint (R'.cell σ) (R'.cell τ)
  /-- An interior vertex of the ear is a closed cell. -/
  closure_earVertex : ∀ ⦃z⦄, z ∈ V(d.ear) → z ≠ d.source → z ≠ d.target →
    closure (R'.cell z) = R'.cell z
  /-- The closure of an ear edge is it together with its two endpoints. -/
  closure_earEdge : ∀ ⦃f a b⦄, d.ear.IsLink f a b →
    closure (R'.cell f) = R'.cell f ∪ (R'.cell a ∪ R'.cell b)
  /-- `closure R₁ = R₁ ∪ P ∪ B₁`. -/
  closure_face₁ : closure (R'.cell d.face₁) =
    R'.cell d.face₁ ∪ R'.cellUnion d.earCells ∪ R'.cellUnion d.cells₁
  /-- `closure R₂ = R₂ ∪ P ∪ B₂`. -/
  closure_face₂ : closure (R'.cell d.face₂) =
    R'.cell d.face₂ ∪ R'.cellUnion d.earCells ∪ R'.cellUnion d.cells₂

namespace IsRefinement

variable {D : Set Plane}

/-- Every cell the split creates lies inside the old open 2-cell. -/
theorem cell_subset_face (href : d.IsRefinement R R') {σ : γ} (hσ : σ ∈ d.newCells) :
    R'.cell σ ⊆ R.cell d.face := by
  rw [href.cell_face]
  rcases hσ with hσ | hσ
  · exact fun _ hz => Or.inr (R'.cell_subset_cellUnion hσ hz)
  · rcases hσ with rfl | rfl
    exacts [fun _ hz => Or.inl (Or.inl hz), fun _ hz => Or.inl (Or.inr hz)]

/-- **Assertion (i) is preserved by a 2-cell split.** -/
theorem isCellDecomposition (hS : S.CombInvariants) (href : d.IsRefinement R R')
    (h : R.IsCellDecomposition D) : R'.IsCellDecomposition D where
  nonempty := by
    intro σ hσ
    rw [splitFace_cells] at hσ
    rcases hσ with ⟨hσc, hσf⟩ | hσn
    · rw [href.cell_eq hσc hσf]; exact h.nonempty hσc
    · exact href.nonempty hσn
  disjoint := by
    intro σ τ hσ hτ hne
    rw [splitFace_cells] at hσ hτ
    rcases hσ with ⟨hσc, hσf⟩ | hσn <;> rcases hτ with ⟨hτc, hτf⟩ | hτn
    · rw [href.cell_eq hσc hσf, href.cell_eq hτc hτf]; exact h.disjoint hσc hτc hne
    · rw [href.cell_eq hσc hσf]
      exact (h.disjoint hσc d.face_mem_cells hσf).mono_right (href.cell_subset_face hτn)
    · rw [href.cell_eq hτc hτf]
      exact (h.disjoint d.face_mem_cells hτc (Ne.symm hτf)).mono_left
        (href.cell_subset_face hσn)
    · exact href.disjoint hσn hτn hne
  iUnion_eq := by
    rw [← h.iUnion_eq]
    ext z
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨σ, hσ, hz⟩
      rw [splitFace_cells] at hσ
      rcases hσ with ⟨hσc, hσf⟩ | hσn
      · exact ⟨σ, hσc, by rwa [href.cell_eq hσc hσf] at hz⟩
      · exact ⟨d.face, d.face_mem_cells, href.cell_subset_face hσn hz⟩
    · rintro ⟨σ, hσ, hz⟩
      by_cases hσf : σ = d.face
      · subst hσf
        rw [href.cell_face] at hz
        rcases hz with hz | hz
        · rcases hz with hz | hz
          · exact ⟨d.face₁, d.mem_splitFace_cells_of_new d.face₁_mem_newCells, hz⟩
          · exact ⟨d.face₂, d.mem_splitFace_cells_of_new d.face₂_mem_newCells, hz⟩
        · obtain ⟨ρ, hρ, hzρ⟩ := Realization.mem_cellUnion_iff.1 hz
          exact ⟨ρ, d.mem_splitFace_cells_of_earNew hρ, hzρ⟩
      · exact ⟨σ, d.mem_splitFace_cells_of_old hσ hσf, by rwa [href.cell_eq hσ hσf]⟩
  closure_eq := by
    intro τ hτ
    change closure (R'.cell τ) = R'.cellUnion ((S.splitFace d).subcells τ)
    rw [splitFace_cells] at hτ
    rcases hτ with ⟨hτc, hτf⟩ | hτn
    · -- a surviving cell: neither it nor anything below it has moved
      rw [href.cell_eq hτc hτf, h.closure_cell_eq hτc, d.subcells_of_mem_cells hS hτc hτf]
      refine Set.iUnion₂_congr fun σ hσ => ?_
      refine (href.cell_eq hσ.1 ?_).symm
      rintro rfl
      exact hτf (hS.face_maximal d.face_mem hσ.2)
    · rcases hτn with hτn | hτn
      · rcases hτn with ⟨hzV, hznot⟩ | hfE
        · -- an interior vertex of the ear
          have hs : τ ≠ d.source := fun hh => hznot (Or.inl hh)
          have ht : τ ≠ d.target := fun hh => hznot (Or.inr hh)
          rw [d.subcells_earVertex hzV hs ht, Realization.cellUnion_singleton,
            href.closure_earVertex hzV hs ht]
        · -- an edge of the ear
          obtain ⟨a, b, hl⟩ := Graph.exists_isLink_of_mem_edgeSet hfE
          rw [d.subcells_earEdge hl, href.closure_earEdge hl, Realization.cellUnion_insert,
            Realization.cellUnion_pair]
      · rcases hτn with rfl | rfl
        · rw [href.closure_face₁, d.subcells_face₁, Realization.cellUnion_union,
            Realization.cellUnion_union, Realization.cellUnion_singleton]
        · rw [href.closure_face₂, d.subcells_face₂, Realization.cellUnion_union,
            Realization.cellUnion_union, Realization.cellUnion_singleton]

/-- **A 2-cell split is a refinement**, in the sense of `Realization.Refines`. The one-liner
`RefinementStars.lean` left for this module, beside `SubdivData.IsRefinement.refines`; it feeds
`SplitData.refines` the argument `h'` that module could not construct. -/
theorem refines (hS : S.CombInvariants) (href : d.IsRefinement R R')
    (h : R.IsCellDecomposition D) : R'.Refines R d.parent :=
  SplitData.refines hS h (href.isCellDecomposition hS h) href.cell_eq

end IsRefinement

/-! #### The geometric input of one split, and the two invariants constructed from it

`thm:general-crosscut` is applied here, and only here. Its two standing hypotheses on `main` —
`thm:jordan` and `HasArcCollars` — are both discharged: the first by
`Schoenflies.jordan_curve_theorem`, the second by `Schoenflies.IsCrosscut.hasArcCollars`, which
is why `IsCrosscutSplit` need not mention either. -/

/-- **The geometric input of one 2-cell split**: the realized ear is a polygonal crosscut of the
Jordan region realizing the split 2-cell, the two abstract boundary paths realize the two arcs
that crosscut cuts the boundary curve into, and the two new open 2-cells are the two sides.

Everything the split needs downstream — assertion (i) at the new stage
(`IsCrosscutSplit.isRefinement`) and assertion (vii) at the new stage
(`IsCrosscutSplit.isFaceJordan`) — is *constructed* from this by
`Schoenflies.crosscut_theorem`, not assumed.

The four clauses about the ear's own cells are the only thing left assumed: the crosscut theorem
treats the ear as a single arc `P` and says nothing about how the ear's vertices and edges
subdivide it. They are statements about the drawing of a path graph and belong with whichever
module draws the ear. -/
structure IsCrosscutSplit (d : S.SplitData) (R : S.Realization)
    (R' : (S.splitFace d).Realization) : Prop where
  /-- Surviving cells are unmoved. -/
  cell_eq : ∀ ⦃σ⦄, σ ∈ S.cells → σ ≠ d.face → R'.cell σ = R.cell σ
  /-- The realized ear is a polygonal crosscut of the old Jordan face. -/
  isCrosscut : IsCrosscut (frontier (R.cell d.face)) (R'.cellUnion d.earCells)
    (R.pos d.source) (R.pos d.target)
  /-- The two boundary paths realize the two arcs of the old 2-cell boundary. -/
  isCutPair : IsCutPair (frontier (R.cell d.face)) (R.pos d.source) (R.pos d.target)
    (R.cellUnion d.cells₁) (R.cellUnion d.cells₂)
  /-- The first new open 2-cell is the side of the crosscut bounded by the first path. -/
  cell_face₁ : R'.cell d.face₁ = inside (R.cellUnion d.cells₁ ∪ R'.cellUnion d.earCells)
  /-- The second new open 2-cell is the other side. -/
  cell_face₂ : R'.cell d.face₂ = inside (R.cellUnion d.cells₂ ∪ R'.cellUnion d.earCells)
  /-- The *open* cells of the ear are the crosscut with its two endpoints removed. -/
  cellUnion_earNewCells : R'.cellUnion d.earNewCells =
    R'.cellUnion d.earCells \ {R.pos d.source, R.pos d.target}
  /-- The open cells the ear creates are nonempty. -/
  earNonempty : ∀ ⦃σ⦄, σ ∈ d.earNewCells → (R'.cell σ).Nonempty
  /-- …and pairwise disjoint. -/
  earDisjoint : ∀ ⦃σ τ⦄, σ ∈ d.earNewCells → τ ∈ d.earNewCells → σ ≠ τ →
    Disjoint (R'.cell σ) (R'.cell τ)
  /-- An interior vertex of the ear is a closed cell. -/
  closure_earVertex : ∀ ⦃z⦄, z ∈ V(d.ear) → z ≠ d.source → z ≠ d.target →
    closure (R'.cell z) = R'.cell z
  /-- The closure of an ear edge is it together with its two endpoints. -/
  closure_earEdge : ∀ ⦃f a b⦄, d.ear.IsLink f a b →
    closure (R'.cell f) = R'.cell f ∪ (R'.cell a ∪ R'.cell b)

namespace IsCrosscutSplit

/-- The boundary paths are realized identically before and after the split: their cells are old
cells, and none of them is the split 2-cell. -/
theorem cellUnion_cells₁ (hc : d.IsCrosscutSplit R R') :
    R'.cellUnion d.cells₁ = R.cellUnion d.cells₁ :=
  Realization.cellUnion_congr fun _ hσ => hc.cell_eq (d.cells₁_subset hσ) (d.cells₁_ne_face hσ)

theorem cellUnion_cells₂ (hc : d.IsCrosscutSplit R R') :
    R'.cellUnion d.cells₂ = R.cellUnion d.cells₂ :=
  Realization.cellUnion_congr fun _ hσ => hc.cell_eq (d.cells₂_subset hσ) (d.cells₂_ne_face hσ)

/-- Every open cell the ear creates lies in the open crosscut. -/
theorem cell_earNew_subset (hc : d.IsCrosscutSplit R R') {σ : γ} (hσ : σ ∈ d.earNewCells) :
    R'.cell σ ⊆ R'.cellUnion d.earCells \ {R.pos d.source, R.pos d.target} := by
  rw [← hc.cellUnion_earNewCells]
  exact R'.cell_subset_cellUnion hσ

/-- **The Jordan curve of the first new 2-cell** is `B₁ ∪ P`. -/
theorem frontier_face₁ (hc : d.IsCrosscutSplit R R') :
    frontier (R'.cell d.face₁) = R.cellUnion d.cells₁ ∪ R'.cellUnion d.earCells := by
  rw [hc.cell_face₁]
  exact hc.isCrosscut.frontier_side (fun _ hs => jordan_curve_theorem hs) hc.isCutPair

theorem frontier_face₂ (hc : d.IsCrosscutSplit R R') :
    frontier (R'.cell d.face₂) = R.cellUnion d.cells₂ ∪ R'.cellUnion d.earCells := by
  rw [hc.cell_face₂]
  exact hc.isCrosscut.frontier_side (fun _ hs => jordan_curve_theorem hs) hc.isCutPair.symm

theorem disjoint_faces (hc : d.IsCrosscutSplit R R') :
    Disjoint (R'.cell d.face₁) (R'.cell d.face₂) := by
  rw [hc.cell_face₁, hc.cell_face₂]
  exact hc.isCrosscut.disjoint_sides (fun _ hs => jordan_curve_theorem hs) hc.isCutPair

theorem disjoint_face₁_earNew (hc : d.IsCrosscutSplit R R') {σ : γ} (hσ : σ ∈ d.earNewCells) :
    Disjoint (R'.cell d.face₁) (R'.cell σ) := by
  rw [hc.cell_face₁]
  exact (hc.isCrosscut.disjoint_side_crosscut (fun _ hs => jordan_curve_theorem hs)
    hc.isCutPair).mono_right (hc.cell_earNew_subset hσ)

theorem disjoint_face₂_earNew (hc : d.IsCrosscutSplit R R') {σ : γ} (hσ : σ ∈ d.earNewCells) :
    Disjoint (R'.cell d.face₂) (R'.cell σ) := by
  rw [hc.cell_face₂]
  exact (hc.isCrosscut.disjoint_side_crosscut (fun _ hs => jordan_curve_theorem hs)
    hc.isCutPair.symm).mono_right (hc.cell_earNew_subset hσ)

/-- **Assertion (i) at the split, constructed from `thm:general-crosscut`.** The crosscut theorem
decomposes the old open 2-cell into the two new open 2-cells and the open cells of the ear, and
gives `closure Rᵢ = Rᵢ ∪ P ∪ Bᵢ`; those are exactly the fields of `SplitData.IsRefinement` that
are not about the ear's own drawing.

The old instance of assertion (vii) is what identifies the old open 2-cell with the Jordan
domain the crosscut cuts. -/
theorem isRefinement (hc : d.IsCrosscutSplit R R') (hJ : R.IsFaceJordan) :
    d.IsRefinement R R' where
  cell_eq := hc.cell_eq
  cell_face := by
    calc R.cell d.face = inside (frontier (R.cell d.face)) := hJ.cell_eq_inside d.face_mem
      _ = inside (R.cellUnion d.cells₁ ∪ R'.cellUnion d.earCells) ∪
            inside (R.cellUnion d.cells₂ ∪ R'.cellUnion d.earCells) ∪
            (R'.cellUnion d.earCells \ {R.pos d.source, R.pos d.target}) :=
          hc.isCrosscut.inside_eq_split (fun _ hs => jordan_curve_theorem hs) hc.isCutPair
            hc.isCrosscut.hasArcCollars
      _ = R'.cell d.face₁ ∪ R'.cell d.face₂ ∪ R'.cellUnion d.earNewCells := by
          rw [hc.cell_face₁, hc.cell_face₂, hc.cellUnion_earNewCells]
  nonempty := by
    rintro σ (hσ | (rfl | rfl))
    · exact hc.earNonempty hσ
    · rw [hc.cell_face₁]
      exact hc.isCrosscut.side_nonempty (fun _ hs => jordan_curve_theorem hs) hc.isCutPair
    · rw [hc.cell_face₂]
      exact hc.isCrosscut.side_nonempty (fun _ hs => jordan_curve_theorem hs) hc.isCutPair.symm
  disjoint := by
    rintro σ τ (hσ | (rfl | rfl)) (hτ | (rfl | rfl)) hne
    · exact hc.earDisjoint hσ hτ hne
    · exact (hc.disjoint_face₁_earNew hσ).symm
    · exact (hc.disjoint_face₂_earNew hσ).symm
    · exact hc.disjoint_face₁_earNew hτ
    · exact absurd rfl hne
    · exact hc.disjoint_faces
    · exact hc.disjoint_face₂_earNew hτ
    · exact hc.disjoint_faces.symm
    · exact absurd rfl hne
  closure_earVertex := hc.closure_earVertex
  closure_earEdge := hc.closure_earEdge
  closure_face₁ := by
    rw [hc.cell_face₁, hc.cellUnion_cells₁,
      hc.isCrosscut.closure_side (fun _ hs => jordan_curve_theorem hs) hc.isCutPair]
    simp only [Set.union_assoc, Set.union_comm]
  closure_face₂ := by
    rw [hc.cell_face₂, hc.cellUnion_cells₂,
      hc.isCrosscut.closure_side (fun _ hs => jordan_curve_theorem hs) hc.isCutPair.symm]
    simp only [Set.union_assoc, Set.union_comm]

/-- **Assertion (vii) is preserved by a 2-cell split.** The two new open 2-cells are the two
sides of the crosscut, and `thm:general-crosscut` says each is the bounded complementary region
of the Jordan curve `Bᵢ ∪ P`; every other 2-cell is unmoved. -/
theorem isFaceJordan (hc : d.IsCrosscutSplit R R') (hJ : R.IsFaceJordan) : R'.IsFaceJordan where
  isJordanCurve := by
    intro F hF
    rw [splitFace_faces] at hF
    rcases hF with rfl | rfl | ⟨hFc, hFf⟩
    · rw [hc.frontier_face₁]; exact hc.isCrosscut.isJordanCurve_union hc.isCutPair
    · rw [hc.frontier_face₂]; exact hc.isCrosscut.isJordanCurve_union hc.isCutPair.symm
    · rw [hc.cell_eq (S.mem_cells_of_mem_faces hFc) hFf]; exact hJ.isJordanCurve hFc
  cell_eq_inside := by
    intro F hF
    rw [splitFace_faces] at hF
    rcases hF with rfl | rfl | ⟨hFc, hFf⟩
    · rw [hc.frontier_face₁]; exact hc.cell_face₁
    · rw [hc.frontier_face₂]; exact hc.cell_face₂
    · rw [hc.cell_eq (S.mem_cells_of_mem_faces hFc) hFf]; exact hJ.cell_eq_inside hFc

/-- **Both invariants at once**: one 2-cell split of a realization satisfying (i) and (vii)
produces a realization satisfying (i) and (vii), and the pair is a `Realization.Refines`. This
is the whole induction step of `lem:cellulation-invariants` over the second constructor. -/
theorem isCellDecomposition_and_isFaceJordan (hc : d.IsCrosscutSplit R R')
    (hS : S.CombInvariants) {D : Set Plane} (h : R.IsCellDecomposition D)
    (hJ : R.IsFaceJordan) :
    R'.IsCellDecomposition D ∧ R'.IsFaceJordan ∧ R'.Refines R d.parent :=
  ⟨(hc.isRefinement hJ).isCellDecomposition hS h, hc.isFaceJordan hJ,
    (hc.isRefinement hJ).refines hS h⟩

end IsCrosscutSplit

end SplitData

end CellStructure

end Schoenflies

end

-- Schoenflies.InitialPairFixed
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/




/-!
# The complete construction of `prop:initial-pair`

`Schoenflies/InitialPair.lean` builds the initial matched pair but leaves three things that
`def:matched-pair` and `prop:initial-pair` actually assert:

1. **the anchor clause.** The blueprint chooses `a, b ∈ 𝒜`, the fixed countable dense set of
   *strongly accessible* points of `prop:countable-strong-access` (tex 1403–1418). `InitialData`
   records neither the anchor set nor the strong accessibility of `a` and `b`, so nothing
   downstream can build a further crosscut ending at them, and `lem:anchor-density` — which
   needs the anchors of every stage to be points of `𝒜` — has nothing to attach to.
   `Schoenflies.AnchorSet` is `𝒜` as data, `Schoenflies.AnchoredInitialData` is the initial pair
   with the clause recorded, and `Schoenflies.AnchoredInitialData.stronglyAccessible_a` /
   `.exists_access_segment_a` turn it back into the straight access segment `lem:tangent-cone`
   supplies.
2. **the matched labelling.** `InitialData.source_closure_cell_inter` labels the two source
   2-cells by the two boundary arcs `A₁, A₂` of `C`, and `.target_closure_cell_inter` labels the
   two target 2-cells by the two boundary arcs of `S` — independently. Nothing said the two
   labellings correspond, which is the whole content of a *matched* pair.
   `Schoenflies.InitialData.tgt_arcOf_eq_image` (`tgt.arcOf k = u '' src.arcOf k`),
   `.skeletonHomeo_image_arcOf` and `.closure_cell_face_link` supply the link.
3. **`def:admissible-graph` for the target**: "all its edges are polygonal".
   `Schoenflies.InitialData.isPolygonal_tgt_edgeArc` and
   `.isPolygonal_targetRealization_skeletonSet`.

It also carried two hypotheses, `harc` (`thm:arc-complement`) and `hcollars`
(`lem:crosscut-collars`), both of which are now theorems on `main`
(`Schoenflies.arc_complement`, `Schoenflies.IsCrosscut.hasArcCollars`). Every headline result is
restated here after supplying them; the primed names distinguish these strengthened statements.

Finally, `initBoundary` is a raw datum in `CellStructure`, and nothing checked that the two
lists it holds are closed walks of `initSkel` whose cells are exactly `faceCells`. They are:
`Schoenflies.isWalk_initBoundary_false`, `.._true`, and `Schoenflies.mem_faceCells_iff`.

## Blueprint

* `Schoenflies.AnchorSet`, `Schoenflies.nonempty_anchorSet`, `Schoenflies.anchorSet` —
  `prop:countable-strong-access` as the *fixed* set `𝒜` of tex 1418.
* `Schoenflies.AnchoredInitialData`, `Schoenflies.exists_anchoredInitialData`,
  `Schoenflies.anchoredInitialData`, `Schoenflies.initialData` — `prop:initial-pair` including
  the dropped clause "two further points `a, b ∈ 𝒜`", the last one with the canonical anchor
  set supplied.
* `Schoenflies.stronglyAccessible_initialData_a`, `.._b` — the strong accessibility of the two
  chosen points of the canonical pair, which is what the dropped clause was *for*.
* `Schoenflies.AnchoredInitialData.stronglyAccessible_a`, `.stronglyAccessible_b`,
  `.exists_access_segment_a`, `.exists_access_segment_b` — `lem:tangent-cone` at the two
  anchors, the form `lem:accessible-endpoints` consumes at every later stage.
* `Schoenflies.isWalk_initBoundary_false`, `Schoenflies.isWalk_initBoundary_true`,
  `Schoenflies.mem_faceCells_iff`, `Schoenflies.boundaryCycles_initialStructure` — the boundary
  datum of `def:matched-cellulation` really is the simple boundary cycle of each 2-cell and
  carries exactly its strict subcells.
* `Schoenflies.HexData.isPolygonal_arcOf`, `.isPolygonal_outerArcs`,
  `Schoenflies.isPolygonal_modelCurve`, `Schoenflies.InitialData.isPolygonal_tgt_edgeArc`,
  `.isPolygonal_targetRealization_skeletonSet` — the clause "all its edges are polygonal" of
  `def:admissible-graph` for the target realization.
* `Schoenflies.InitialData.src_arcOf_eq_image`, `.tgt_arcOf_eq_image`,
  `.skeletonHomeo_image_arcOf`, `.closure_cell_face_link`, `.closure_cell_face_link_homeo` —
  clause 1 of `def:matched-pair` ("the two distinguished outer cycles correspond") at the level
  of the two boundary arcs, and the correspondence of the two 2-cell labellings.
* `Schoenflies.InitialData.u_src_pos`, `.tgt_pos_corners`, `.u_a_mem_openTop`,
  `.u_b_mem_openBottom` — the geometric content of the `prop:initial-pair` sentence: `C` is
  subdivided at the `u`-preimages of the four corners, and `a, b` lie in two nonadjacent
  corner arcs.
* `Schoenflies.InitialData.source_cells_cover'`, `.source_cell_isComponent'`,
  `.source_closure_cell_inter'`, `.source_cells_ne'`, `.target_cells_cover'`,
  `.target_closure_cell_inter'`, `.target_cell_isComponent`, `.target_cells_ne` —
  `thm:general-crosscut` on both sides, with its hypotheses supplied.
* `Schoenflies.exists_initialData'`, `Schoenflies.initial_pair'` — `prop:initial-pair`, with the
  anchor clause and the matched labelling in the statement.
-/

open Metric Set Topology unitInterval
open scoped Graph

namespace Schoenflies

/-- **`thm:jordan` in the shape `thm:general-crosscut` consumes.** Every consumer below feeds
this to a lemma whose separating hypothesis is universally quantified over curves.
(`Schoenflies.isSeparating_of_isJordanCurve` is the *polygonal* statement of `Jordan.lean`, and
is a different hypothesis; this is the general one, now a theorem.) -/
theorem forall_isSeparating_of_isJordanCurve : ∀ S : Set Plane, IsJordanCurve S → IsSeparating S :=
  fun _ h => jordan_curve_theorem h

/-! ### Two missing `HexData` facts

The two boundary arcs are part of the outer cycle, and both are polygonal as soon as the six
outer edges are. The second is the clause of `def:admissible-graph` that the target realization
has to satisfy and the source one does not. -/

namespace HexData

variable (H : HexData)

-- Deliberately *not* `@[simp]`: `HexData.arcOf_union`, `.arcOf_inter` and the two labelling
-- theorems are all stated about `arcOf`, and a global unfolding lemma would take `simp` apart
-- underneath them.
theorem arcOf_false :
    H.arcOf false = H.outer 1 '' I ∪ (H.outer 2 '' I ∪ H.outer 3 '' I) := rfl

theorem arcOf_true :
    H.arcOf true = H.outer 4 '' I ∪ (H.outer 5 '' I ∪ H.outer 0 '' I) := rfl

theorem arcOf_subset_outerArcs (k : Bool) : H.arcOf k ⊆ H.outerArcs := by
  rw [← H.arcOf_union]
  cases k
  exacts [Set.subset_union_left, Set.subset_union_right]

/-- The vertex an outer edge ends at, named. -/
theorem pos_mem_outer_of_succ {i j : Fin 6} (h : i + 1 = j) : H.pos j ∈ H.outer i '' I := by
  subst h; exact H.pos_succ_mem_outer i

/-- **Each boundary arc is polygonal when the outer edges are.** Three consecutive segments,
glued at the two vertices between them. -/
theorem isPolygonal_arcOf (hp : ∀ i, IsPolygonal (H.outer i '' I)) (k : Bool) :
    IsPolygonal (H.arcOf k) := by
  cases k
  · rw [H.arcOf_false]
    refine (hp 1).union ((hp 2).union (hp 3)
      ⟨H.pos 3, H.pos_mem_outer_of_succ (by decide), H.pos_mem_outer 3⟩) ?_
    exact ⟨H.pos 2, H.pos_mem_outer_of_succ (by decide), Or.inl (H.pos_mem_outer 2)⟩
  · rw [H.arcOf_true]
    refine (hp 4).union ((hp 5).union (hp 0)
      ⟨H.pos 0, H.pos_mem_outer_of_succ (by decide), H.pos_mem_outer 0⟩) ?_
    exact ⟨H.pos 5, H.pos_mem_outer_of_succ (by decide), Or.inl (H.pos_mem_outer 5)⟩

/-- **The whole outer cycle is polygonal when the six outer edges are.** -/
theorem isPolygonal_outerArcs (hp : ∀ i, IsPolygonal (H.outer i '' I)) :
    IsPolygonal H.outerArcs := by
  rw [H.outerArcs_eq]
  have h45 : IsPolygonal (H.outer 4 '' I ∪ H.outer 5 '' I) :=
    (hp 4).union (hp 5) ⟨H.pos 5, H.pos_mem_outer_of_succ (by decide), H.pos_mem_outer 5⟩
  have h345 := (hp 3).union h45
    ⟨H.pos 4, H.pos_mem_outer_of_succ (by decide), Or.inl (H.pos_mem_outer 4)⟩
  have h2345 := (hp 2).union h345
    ⟨H.pos 3, H.pos_mem_outer_of_succ (by decide), Or.inl (H.pos_mem_outer 3)⟩
  have h12345 := (hp 1).union h2345
    ⟨H.pos 2, H.pos_mem_outer_of_succ (by decide), Or.inl (H.pos_mem_outer 2)⟩
  exact (hp 0).union h12345
    ⟨H.pos 1, H.pos_mem_outer_of_succ (by decide), Or.inl (H.pos_mem_outer 1)⟩

end HexData

/-- **The model curve is polygonal.** Instantiate the target realization at `α = β = 0`: its
outer cycle is `S` and each of its six edges is a straight segment. -/
theorem isPolygonal_modelCurve : IsPolygonal modelCurve := by
  have h : |(0 : ℝ)| < 1 := by norm_num
  have hp : ∀ i, IsPolygonal ((targetHex h h).outer i '' I) := by
    intro i
    change IsPolygonal (tgtOuter 0 0 i '' I)
    rw [tgtOuter_image]
    exact isPolygonal_segment _ _
  have hpoly := (targetHex h h).isPolygonal_outerArcs hp
  rwa [targetHex_outerArcs h h] at hpoly

/-! ### `initBoundary` really is the boundary walk

`CellStructure.boundary` is documented as a raw datum: nothing in the record forces it to walk
anywhere. For `initialStructure` it does. Both lists are *closed* walks of `initSkel`, and the
cells they run through are exactly the `faceCells` that `initSub` declares to be subcells of the
corresponding 2-cell — so the base value of `≼_abs` is not an independent choice. -/

/-- An outer edge links its two consecutive vertices, with the second one named. -/
theorem initSkel_isLink_edge {i j : Fin 6} (h : i + 1 = j) :
    initSkel.IsLink (.edge i) (.vert i) (.vert j) := by
  subst h; exact initSkel_isLink_ends (InitialCell.edge_mem_edges i)

/-- The chord links `a` and `b`. -/
theorem initSkel_isLink_chord : initSkel.IsLink .chord (.vert 1) (.vert 4) :=
  initSkel_isLink_ends InitialCell.chord_mem_edges

/-- **`B₁ ∪ P` is a closed walk at `a`.** -/
theorem isWalk_initBoundary_false :
    initSkel.IsWalk (.vert 1) (initBoundary (.face false)) (.vert 1) := by
  change initSkel.IsWalk (.vert 1) [.edge 1, .edge 2, .edge 3, .chord] (.vert 1)
  exact .cons (initSkel_isLink_edge (by decide : (1 : Fin 6) + 1 = 2))
    (.cons (initSkel_isLink_edge (by decide : (2 : Fin 6) + 1 = 3))
      (.cons (initSkel_isLink_edge (by decide : (3 : Fin 6) + 1 = 4))
        (.cons initSkel_isLink_chord.symm (.nil (InitialCell.vert_mem_vertices 1)))))

/-- **`B₂ ∪ P` is a closed walk at `b`.** -/
theorem isWalk_initBoundary_true :
    initSkel.IsWalk (.vert 4) (initBoundary (.face true)) (.vert 4) := by
  change initSkel.IsWalk (.vert 4) [.edge 4, .edge 5, .edge 0, .chord] (.vert 4)
  exact .cons (initSkel_isLink_edge (by decide : (4 : Fin 6) + 1 = 5))
    (.cons (initSkel_isLink_edge (by decide : (5 : Fin 6) + 1 = 0))
      (.cons (initSkel_isLink_edge (by decide : (0 : Fin 6) + 1 = 1))
        (.cons initSkel_isLink_chord (.nil (InitialCell.vert_mem_vertices 4)))))

/-- Each 2-cell of the initial structure has a closed boundary walk. -/
theorem exists_isWalk_initBoundary (k : Bool) :
    ∃ v, initSkel.IsWalk v (initialStructure.boundary (.face k)) v := by
  cases k
  exacts [⟨_, isWalk_initBoundary_false⟩, ⟨_, isWalk_initBoundary_true⟩]

/-- Incidence in `initSkel` is membership among the two ends. -/
theorem initSkel_inc_iff {e x : InitialCell} :
    initSkel.Inc e x ↔ e ∈ InitialCell.edges ∧ (x = e.ends.1 ∨ x = e.ends.2) := by
  constructor
  · rintro ⟨y, hy⟩
    rw [initSkel_isLink] at hy
    rcases hy.2 with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [⟨hy.1, Or.inl rfl⟩, ⟨hy.1, Or.inr rfl⟩]
  · rintro ⟨he, rfl | rfl⟩
    exacts [⟨_, initSkel_isLink_ends he⟩, ⟨_, (initSkel_isLink_ends he).symm⟩]

/-- **The cells of a 2-cell are the cells of its boundary walk.** The base value of `≼_abs`
declares `faceCells k` to be the subcells of `face k`; this says `faceCells k` is exactly the
set of edges the boundary walk takes together with the vertices it visits. -/
theorem mem_faceCells_iff {k : Bool} {c : InitialCell} :
    c ∈ faceCells k ↔
      c ∈ initBoundary (.face k) ∨ ∃ e ∈ initBoundary (.face k), initSkel.Inc e c := by
  have hedge : ∀ i j : Fin 6, i + 1 = j → ∀ x : InitialCell,
      initSkel.Inc (.edge i) x ↔ (x = .vert i ∨ x = .vert j) := by
    rintro i j rfl x
    rw [initSkel_inc_iff]
    exact ⟨fun h => h.2, fun h => ⟨InitialCell.edge_mem_edges i, h⟩⟩
  have hchord : ∀ x : InitialCell,
      initSkel.Inc .chord x ↔ (x = .vert 1 ∨ x = .vert 4) := by
    intro x
    rw [initSkel_inc_iff]
    exact ⟨fun h => h.2, fun h => ⟨InitialCell.chord_mem_edges, h⟩⟩
  cases k <;>
    simp only [faceCells, initBoundary, List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
      hedge 1 2 (by decide), hedge 2 3 (by decide), hedge 3 4 (by decide),
      hedge 4 5 (by decide), hedge 5 0 (by decide), hedge 0 1 (by decide), hchord] <;>
    tauto

/-! ### The initial face-boundary cycles

The closed-walk facts above are strengthened here to the maintained data needed by
`thm:finite-transfer`: each boundary is a simple cycle of length at least three, and its cells
are exactly the strict subcells of the corresponding face. -/

/-- The complementary part of the first face boundary is a simple path. -/
theorem isPath_initBoundary_false_tail :
    initSkel.IsPath (.vert 2) [.edge 2, .edge 3, .chord] (.vert 1) := by
  refine .cons (initSkel_isLink_edge (by decide : (2 : Fin 6) + 1 = 3))
    (.cons (initSkel_isLink_edge (by decide : (3 : Fin 6) + 1 = 4))
      (Graph.IsPath.single initSkel_isLink_chord.symm (by simp)) ?_) ?_
  · simp [Graph.walkVertices, Graph.coveredVertices, initSkel_inc_iff, InitialCell.ends,
      InitialCell.edges]
  · simp [Graph.walkVertices, Graph.coveredVertices, initSkel_inc_iff, InitialCell.ends,
      InitialCell.edges]

/-- The complementary part of the second face boundary is a simple path. -/
theorem isPath_initBoundary_true_tail :
    initSkel.IsPath (.vert 5) [.edge 5, .edge 0, .chord] (.vert 4) := by
  refine .cons (initSkel_isLink_edge (by decide : (5 : Fin 6) + 1 = 0))
    (.cons (initSkel_isLink_edge (by decide : (0 : Fin 6) + 1 = 1))
      (Graph.IsPath.single initSkel_isLink_chord (by simp)) ?_) ?_
  · simp [Graph.walkVertices, Graph.coveredVertices, initSkel_inc_iff, InitialCell.ends,
      InitialCell.edges]
  · simp [Graph.walkVertices, Graph.coveredVertices, initSkel_inc_iff, InitialCell.ends,
      InitialCell.edges]

/-- The first declared boundary list presents a long simple cycle. -/
theorem isLongCycle_initBoundary_false :
    initSkel.IsLongCycle (.edge 1) (.vert 2) (.vert 1)
      [.edge 2, .edge 3, .chord] (.vert 3) where
  isCycle := ⟨(initSkel_isLink_edge (by decide : (1 : Fin 6) + 1 = 2)).symm,
    isPath_initBoundary_false_tail, by simp⟩
  mem := Graph.mem_walkVertices_cons_of_mem
    (initSkel_isLink_edge (by decide : (2 : Fin 6) + 1 = 3))
    Graph.mem_walkVertices_self
  ne_left := by simp
  ne_right := by simp

/-- The second declared boundary list presents a long simple cycle. -/
theorem isLongCycle_initBoundary_true :
    initSkel.IsLongCycle (.edge 4) (.vert 5) (.vert 4)
      [.edge 5, .edge 0, .chord] (.vert 0) where
  isCycle := ⟨(initSkel_isLink_edge (by decide : (4 : Fin 6) + 1 = 5)).symm,
    isPath_initBoundary_true_tail, by simp⟩
  mem := Graph.mem_walkVertices_cons_of_mem
    (initSkel_isLink_edge (by decide : (5 : Fin 6) + 1 = 0))
    Graph.mem_walkVertices_self
  ne_left := by simp
  ne_right := by simp

/-- Incidence below an initial face consists of the face itself and its declared boundary
cells. -/
theorem initSub_face_iff {k : Bool} {c : InitialCell} :
    initSub c (.face k) ↔ c = .face k ∨ c ∈ faceCells k := by
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨l, h, hc⟩)
    · exact Or.inl h
    · exact absurd h (by simp [InitialCell.edges])
    · cases h; exact Or.inr hc
  · rintro (rfl | hc)
    · exact initSub_refl (Or.inr ⟨k, rfl⟩)
    · exact initSub_face hc

/-- A declared initial boundary has exactly the cells recorded by `faceCells`, once its
starting vertex is known to occur on the boundary. -/
theorem mem_faceCells_iff_mem_pathCells {k : Bool} {u c : InitialCell}
    (hu : ∃ e ∈ initBoundary (.face k), initSkel.Inc e u) :
    c ∈ faceCells k ↔
      c ∈ initialStructure.pathCells u (initBoundary (.face k)) := by
  rw [mem_faceCells_iff]
  simp only [CellStructure.pathCells, Set.mem_union, Set.mem_setOf_eq,
    Graph.mem_walkVertices_iff, Graph.mem_coveredVertices_iff]
  constructor
  · rintro (hc | hc)
    · exact Or.inl hc
    · exact Or.inr (Or.inr hc)
  · rintro (hc | rfl | hc)
    · exact Or.inl hc
    · exact Or.inr hu
    · exact Or.inr hc

/-- The two faces of the initial matched cellulation carry chosen simple boundary cycles. -/
theorem boundaryCycles_initialStructure : initialStructure.BoundaryCycles where
  cycle F hF := by
    obtain ⟨k, rfl⟩ := hF
    cases k
    · refine ⟨
        { face_mem := ⟨false, rfl⟩
          edge := .edge 1
          source := .vert 2
          target := .vert 1
          walk := [.edge 2, .edge 3, .chord]
          boundary_eq := rfl
          isCycle := isLongCycle_initBoundary_false.isCycle
          sub_face := fun {c} => ?_ }⟩
      rw [initialStructure_sub, initSub_face_iff]
      refine or_congr Iff.rfl (mem_faceCells_iff_mem_pathCells ?_)
      exact ⟨.edge 1, by simp [initBoundary],
        (initSkel_isLink_edge (by decide : (1 : Fin 6) + 1 = 2)).inc_left⟩
    · refine ⟨
        { face_mem := ⟨true, rfl⟩
          edge := .edge 4
          source := .vert 5
          target := .vert 4
          walk := [.edge 5, .edge 0, .chord]
          boundary_eq := rfl
          isCycle := isLongCycle_initBoundary_true.isCycle
          sub_face := fun {c} => ?_ }⟩
      rw [initialStructure_sub, initSub_face_iff]
      refine or_congr Iff.rfl (mem_faceCells_iff_mem_pathCells ?_)
      exact ⟨.edge 4, by simp [initBoundary],
        (initSkel_isLink_edge (by decide : (4 : Fin 6) + 1 = 5)).inc_left⟩

/-! ### The anchor set `𝒜`

`prop:countable-strong-access` produces a countable dense set of strongly accessible points of
`C`; the blueprint then *fixes* it for the whole construction (tex 1418) and every later stage
draws its new boundary vertices from it. Fixing it means it is data, so it is a structure, and
`prop:initial-pair` takes it as an argument rather than producing its own. -/

variable {C : Set Plane}

/-- **The anchor set `𝒜`** of tex 1403–1418: a countable dense subset of the Jordan curve `C`
every point of which is strongly accessible from the Jordan domain `D`. -/
structure AnchorSet (C : Set Plane) where
  /-- The points of `𝒜`. -/
  carrier : Set Plane
  /-- They lie on the curve. -/
  subset_curve : carrier ⊆ C
  /-- There are countably many. -/
  countable : carrier.Countable
  /-- Each is strongly accessible from the inside — `def:strong-accessibility`. -/
  stronglyAccessible : ∀ p ∈ carrier, StronglyAccessible (inside C) p
  /-- They are dense in the curve. -/
  dense : C ⊆ closure carrier

namespace AnchorSet

variable (A : AnchorSet C)

/-- An anchor is the endpoint of a straight access segment into `D` — `lem:tangent-cone`. -/
theorem exists_access_segment {p : Plane} (hp : p ∈ A.carrier) :
    ∃ z ∈ inside C, p ≠ z ∧ openSegment ℝ p z ⊆ inside C :=
  (A.stronglyAccessible p hp).openSegment_subset

/-- An anchor has a whole open cone of straight access segments, truncatable at any radius —
`lem:tangent-cone` in the form the later stages need, where the segment must also avoid a
compact set already drawn. -/
theorem exists_cone {p : Plane} (hp : p ∈ A.carrier) :
    ∃ v : Plane, ‖v‖ = 1 ∧ ∃ r > 0, ∀ s ≤ r, accessCone p v s ⊆ inside C :=
  (A.stronglyAccessible p hp).exists_cone

/-- An anchor is polygonally accessible, the hypothesis `lem:accessible-endpoints` consumes. -/
theorem polyAccessible {p : Plane} (hp : p ∈ A.carrier) : PolyAccessible (inside C) p :=
  (A.stronglyAccessible p hp).polyAccessible

end AnchorSet

/-- **`prop:countable-strong-access`, as the fixed set `𝒜`.** This uses the proved Jordan
curve theorem. -/
theorem nonempty_anchorSet (hC : IsJordanCurve C) : Nonempty (AnchorSet C) := by
  have hsep : IsSeparating C := jordan_curve_theorem hC
  -- `inside C` swallows the component in `Cᶜ` of each of its points, being a union of them
  have hDmax : ∀ q ∈ inside C, connectedComponentIn Cᶜ q ⊆ inside C := by
    intro q hq z hz
    refine ⟨connectedComponentIn_subset _ _ hz, ?_⟩
    rw [← connectedComponentIn_eq hz]
    exact hq.2
  have hCD : C ⊆ closure (inside C) := by
    intro x hx
    have hxf : x ∈ frontier (inside C) := by rw [hsep.frontier_inside]; exact hx
    exact hxf.1
  obtain ⟨A, hAC, hAcount, hAacc, hCA⟩ := exists_countable_dense_stronglyAccessible hC.isCompact
    hC.nonempty hsep.isOpen_inside inside_subset_compl hDmax hCD
  exact ⟨⟨A, hAC, hAcount, hAacc, hCA⟩⟩

open Classical in
/-- The fixed anchor set of a Jordan curve, as data. -/
noncomputable def anchorSet (hC : IsJordanCurve C) : AnchorSet C := (nonempty_anchorSet hC).some

/-! ### The initial matched pair, anchored

The clause of `prop:initial-pair` that `InitialData` drops. It is recorded as an extension
rather than as a side theorem so that a consumer holding an initial pair holds the anchoring
too; the integrator merging this file into `InitialPair.lean` should move the two fields into
`InitialData` itself. -/

/-- **The initial matched pair with the anchor clause of `prop:initial-pair`**: the two chosen
boundary points are points of the fixed set `𝒜`. -/
structure AnchoredInitialData (C : Set Plane) (A : AnchorSet C) extends InitialData C where
  /-- `a ∈ 𝒜`. -/
  a_mem_anchors : toInitialData.a ∈ A.carrier
  /-- `b ∈ 𝒜`. -/
  b_mem_anchors : toInitialData.b ∈ A.carrier

namespace AnchoredInitialData

variable {A : AnchorSet C} (D : AnchoredInitialData C A)

/-- **`a` is strongly accessible** — the clause `def:generated-structure` and
`thm:finite-transfer` need and `InitialData` does not record. -/
theorem stronglyAccessible_a : StronglyAccessible (inside C) D.toInitialData.a :=
  A.stronglyAccessible _ D.a_mem_anchors

/-- **`b` is strongly accessible.** -/
theorem stronglyAccessible_b : StronglyAccessible (inside C) D.toInitialData.b :=
  A.stronglyAccessible _ D.b_mem_anchors

/-- A straight access segment at `a` — `lem:tangent-cone`. -/
theorem exists_access_segment_a :
    ∃ z ∈ inside C, D.toInitialData.a ≠ z ∧ openSegment ℝ D.toInitialData.a z ⊆ inside C :=
  A.exists_access_segment D.a_mem_anchors

/-- A straight access segment at `b`. -/
theorem exists_access_segment_b :
    ∃ z ∈ inside C, D.toInitialData.b ≠ z ∧ openSegment ℝ D.toInitialData.b z ⊆ inside C :=
  A.exists_access_segment D.b_mem_anchors

/-- The access cone at `a`, truncatable — what a later crosscut ending at `a` is built from. -/
theorem exists_cone_a :
    ∃ v : Plane, ‖v‖ = 1 ∧ ∃ r > 0, ∀ s ≤ r, accessCone D.toInitialData.a v s ⊆ inside C :=
  A.exists_cone D.a_mem_anchors

/-- The access cone at `b`. -/
theorem exists_cone_b :
    ∃ v : Plane, ‖v‖ = 1 ∧ ∃ r > 0, ∀ s ≤ r, accessCone D.toInitialData.b v s ⊆ inside C :=
  A.exists_cone D.b_mem_anchors

end AnchoredInitialData

/-- **`prop:initial-pair` including the anchor clause.** The two chosen points
are points of the *given* anchor set `𝒜`; the blueprint fixes `𝒜` once and reuses it at every
later stage, so it must be an input, not an output.

The proof is that of `Schoenflies.exists_initialData` with the anchor set supplied rather than
manufactured: the two open corner arcs are relatively open and nonempty in `C`, `𝒜` is dense in
`C`, so `𝒜` meets both; `lem:tangent-cone` (through `StronglyAccessible.polyAccessible`) and
`lem:accessible-endpoints` then supply the polygonal crosscut. -/
theorem exists_anchoredInitialData_of_homeo (hC : IsJordanCurve C) (A : AnchorSet C)
    (u w : Plane → Plane) (hhom : IsSetHomeoOn u w C modelCurve) :
    ∃ D : AnchoredInitialData C A,
      D.toInitialData.u = u ∧ D.toInitialData.w = w := by
  have hsep : IsSeparating C := jordan_curve_theorem hC
  -- the two open corner arcs, relatively open in `C` and nonempty
  obtain ⟨W₁, hW₁, hW₁eq⟩ := hhom.symm.image_isRelOpen isOpen_topBand (U := openTop) rfl
  obtain ⟨W₂, hW₂, hW₂eq⟩ := hhom.symm.image_isRelOpen isOpen_bottomBand (U := openBottom) rfl
  obtain ⟨a₀, ha₀A, ha₀⟩ := exists_mem_inter_of_dense A.subset_curve A.dense hW₁ hW₁eq
    (openTop_nonempty.image w)
  obtain ⟨b₀, hb₀A, hb₀⟩ := exists_mem_inter_of_dense A.subset_curve A.dense hW₂ hW₂eq
    (openBottom_nonempty.image w)
  obtain ⟨q₁, hq₁, rfl⟩ := ha₀
  obtain ⟨q₂, hq₂, rfl⟩ := hb₀
  have hq₁m : q₁ ∈ modelCurve := hq₁.2
  have hq₂m : q₂ ∈ modelCurve := hq₂.2
  obtain ⟨hq₁1, hq₁0⟩ := mem_openTop.1 hq₁
  obtain ⟨hq₂1, hq₂0⟩ := mem_openBottom.1 hq₂
  set xa : ℝ := q₁ 0 with hxa
  set xb : ℝ := q₂ 0 with hxb
  have hq₁eq : q₁ = tgtPos xa xb 1 := Plane.eq_mk rfl hq₁1
  have hq₂eq : q₂ = tgtPos xa xb 4 := Plane.eq_mk rfl hq₂1
  have haC : w q₁ ∈ C := hhom.mapsTo_inv hq₁m
  have hbC : w q₂ ∈ C := hhom.mapsTo_inv hq₂m
  have hab : w q₁ ≠ w q₂ := by
    intro h
    have hr := hhom.rightInvOn hq₁m
    rw [h, hhom.rightInvOn hq₂m] at hr
    rw [← hr] at hq₁1
    rw [hq₂1] at hq₁1
    norm_num at hq₁1
  -- the polygonal crosscut, from the two access cones
  obtain ⟨ws, -, -, -, hwsin, hwsarc, -⟩ := exists_crosscut_of_polyAccessible
    hsep.isOpen_inside hsep.isConnected_inside.isPreconnected
    (Set.disjoint_left.2 fun x hx => inside_subset_compl hx) hab haC hbC
    (A.polyAccessible ha₀A) (A.polyAccessible hb₀A)
  obtain ⟨f, hfc, hfi, hfim, hf0, hf1⟩ := hwsarc
  refine ⟨{ toInitialData :=
              { u := u, w := w, homeo := hhom, curve := hC, xa := xa, xb := xb
                abs_xa := hq₁0, abs_xb := hq₂0
                cross := f
                continuousOn_cross := hfc, injOn_cross := hfi
                cross_zero := by rw [hf0, hq₁eq]
                cross_one := by rw [hf1, hq₂eq]
                cross_inside := ?_
                polygonal_cross := ?_ }
            a_mem_anchors := ?_
            b_mem_anchors := ?_ }, rfl, rfl⟩
  · rw [hfim, ← hq₁eq, ← hq₂eq]
    intro z hz
    exact hwsin ⟨hz.1, by simpa [hf0, hf1] using hz.2⟩
  · rw [hfim]
    exact ⟨ws, rfl⟩
  · change w (tgtPos xa xb 1) ∈ A.carrier
    rw [← hq₁eq]
    exact ha₀A
  · change w (tgtPos xa xb 4) ∈ A.carrier
    rw [← hq₂eq]
    exact hb₀A

/-- The anchored initial pair with a boundary parametrization chosen internally. -/
theorem exists_anchoredInitialData (hC : IsJordanCurve C) (A : AnchorSet C) :
    Nonempty (AnchoredInitialData C A) := by
  obtain ⟨u, w, hhom⟩ := exists_isSetHomeoOn_modelCurve hC
  obtain ⟨D, -, -⟩ := exists_anchoredInitialData_of_homeo hC A u w hhom
  exact ⟨D⟩

open Classical in
/-- The initial matched pair over `C` anchored in `𝒜`, as data. `def:generated-structure`
builds every later stage from it, so it must be a `def`. -/
noncomputable def anchoredInitialData (hC : IsJordanCurve C) (A : AnchorSet C) :
    AnchoredInitialData C A := (exists_anchoredInitialData hC A).some

/-- **`prop:initial-pair`**, in the shape `Schoenflies.exists_initialData` should have had:
`harc` is supplied by `arc_complement` and the two chosen points are anchors. -/
theorem exists_initialData' (hC : IsJordanCurve C) (A : AnchorSet C) :
    ∃ d : InitialData C, d.a ∈ A.carrier ∧ d.b ∈ A.carrier := by
  obtain ⟨D⟩ := exists_anchoredInitialData hC A
  exact ⟨D.toInitialData, D.a_mem_anchors, D.b_mem_anchors⟩

/-! #### The canonical initial pair

`AnchorSet` is an input because the blueprint fixes `𝒜` once and every later stage draws from
the *same* set. A consumer that has no other constraint on `𝒜` can take `anchorSet hC`: it is a
function of `C` alone (`Nonempty (AnchorSet C)` is a `Prop`, so proof irrelevance makes the
choice independent of the proof supplied), so all its uses agree. -/

/-- The canonical initial matched pair over `C`, anchored in `Schoenflies.anchorSet hC`. -/
noncomputable def initialData (hC : IsJordanCurve C) : InitialData C :=
  (anchoredInitialData hC (anchorSet hC)).toInitialData

theorem initialData_a_mem_anchorSet (hC : IsJordanCurve C) :
    (initialData hC).a ∈ (anchorSet hC).carrier :=
  (anchoredInitialData hC (anchorSet hC)).a_mem_anchors

theorem initialData_b_mem_anchorSet (hC : IsJordanCurve C) :
    (initialData hC).b ∈ (anchorSet hC).carrier :=
  (anchoredInitialData hC (anchorSet hC)).b_mem_anchors

/-- **The first chosen point of the canonical initial pair is strongly accessible.** This is
the clause `prop:initial-pair` asserts, `InitialData` drops, and `def:generated-structure` and
`thm:finite-transfer` need in order to run a further crosscut into `a`. -/
theorem stronglyAccessible_initialData_a (hC : IsJordanCurve C) :
    StronglyAccessible (inside C) (initialData hC).a :=
  (anchoredInitialData hC (anchorSet hC)).stronglyAccessible_a

/-- **The second chosen point of the canonical initial pair is strongly accessible.** -/
theorem stronglyAccessible_initialData_b (hC : IsJordanCurve C) :
    StronglyAccessible (inside C) (initialData hC).b :=
  (anchoredInitialData hC (anchorSet hC)).stronglyAccessible_b

/-! ### The two crosscut theorems on the initial pair

`InitialPair.lean` carries `harc` (`thm:arc-complement`) and, on the source side, `hcollars`
(`lem:crosscut-collars`). Both are theorems on `main`: `Schoenflies.arc_complement` and
`Schoenflies.IsCrosscut.hasArcCollars`. Every consumer in Part II should use the primed forms
below and thread nothing. -/

namespace InitialData

variable (d : InitialData C)

/-- The collar hypothesis on the source side, discharged: the crosscut is polygonal. -/
theorem hasArcCollarsSource : HasArcCollars (inside C) d.crossSet :=
  d.isCrosscut.hasArcCollars

/-- **The two source 2-cells exhaust `D ∖ P`.** -/
theorem source_cells_cover' :
    inside C \ d.crossSet =
      d.sourceRealization.cell (.face false) ∪ d.sourceRealization.cell (.face true) :=
  d.source_cells_cover (fun _ hA => arc_complement hA) d.hasArcCollarsSource

/-- **Each source 2-cell is a component of `D ∖ P`.** -/
theorem source_cell_isComponent' (k : Bool) :
    ∀ z ∈ d.sourceRealization.cell (.face k),
      connectedComponentIn (inside C \ d.crossSet) z = d.sourceRealization.cell (.face k) :=
  d.source_cell_isComponent (fun _ hA => arc_complement hA) k

/-- **The labelling of the two source 2-cells.** -/
theorem source_closure_cell_inter' (k : Bool) :
    closure (d.sourceRealization.cell (.face k)) ∩ C = d.src.arcOf k :=
  d.source_closure_cell_inter (fun _ hA => arc_complement hA) k

/-- **The two source 2-cells are distinct.** -/
theorem source_cells_ne' :
    d.sourceRealization.cell (.face false) ≠ d.sourceRealization.cell (.face true) :=
  d.source_cells_ne (fun _ hA => arc_complement hA)

/-- **The two target 2-cells exhaust `Q° ∖ [u(a), u(b)]`.** -/
theorem target_cells_cover' :
    inside modelCurve \ d.tgt.chordSet =
      d.targetRealization.cell (.face false) ∪ d.targetRealization.cell (.face true) :=
  d.target_cells_cover (fun _ hA => arc_complement hA)

/-- **The labelling of the two target 2-cells.** -/
theorem target_closure_cell_inter' (k : Bool) :
    closure (d.targetRealization.cell (.face k)) ∩ modelCurve = d.tgt.arcOf k :=
  d.target_closure_cell_inter (fun _ hA => arc_complement hA) k

/-- **Each target 2-cell is a component of `Q° ∖ [u(a), u(b)]`.** The source side had this
already; the target side did not. -/
theorem target_cell_isComponent (k : Bool) :
    ∀ z ∈ d.targetRealization.cell (.face k),
      connectedComponentIn (inside modelCurve \ d.tgt.chordSet) z =
        d.targetRealization.cell (.face k) := by
  cases k
  · exact d.isCrosscutTarget.side_isComponent forall_isSeparating_of_isJordanCurve
      d.isCutPairTarget
  · exact d.isCrosscutTarget.side_isComponent forall_isSeparating_of_isJordanCurve
      d.isCutPairTarget.symm

/-- **The two target 2-cells are distinct.** -/
theorem target_cells_ne :
    d.targetRealization.cell (.face false) ≠ d.targetRealization.cell (.face true) :=
  d.isCrosscutTarget.side_ne forall_isSeparating_of_isJordanCurve d.isCutPairTarget

/-! ### The matched labelling

`def:matched-pair` clause 1 asks that "the two distinguished outer cycles correspond". On the
initial pair this is not automatic from the abstract structure alone: `arcOf` is read off the
*geometry* of each realization, so the two 2-cell labellings — `source_closure_cell_inter'` and
`target_closure_cell_inter'` — are made independently. They correspond because the source
outer edges are, by construction, the `w`-images of the target ones. -/

theorem src_outer (i : Fin 6) : d.src.outer i = fun t => d.w (tgtOuter d.xa d.xb i t) := rfl

theorem tgt_outer (i : Fin 6) : d.tgt.outer i = tgtOuter d.xa d.xb i := rfl

theorem src_pos (i : Fin 6) : d.src.pos i = d.w (d.tgt.pos i) := rfl

/-- **Corresponding 0-cells correspond**, in the geometric form `prop:initial-pair` states it:
the six source subdivision points are the `u`-preimages of the four corners of `Q` and of
`u(a), u(b)`. (`SkeletonHomeo.pos_apply` says the same thing about the *abstract* 0-cells.) -/
theorem u_src_pos (i : Fin 6) : d.u (d.src.pos i) = d.tgt.pos i :=
  d.homeo.rightInvOn (tgtPos_mem_modelCurve d.abs_xa d.abs_xb i)

/-- The four target corners, named. -/
theorem tgt_pos_corners :
    d.tgt.pos 0 = Plane.mk 1 1 ∧ d.tgt.pos 2 = Plane.mk (-1) 1 ∧
      d.tgt.pos 3 = Plane.mk (-1) (-1) ∧ d.tgt.pos 5 = Plane.mk 1 (-1) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **The nonadjacency clause of `prop:initial-pair`, geometrically**: `u(a)` lies in the
relative interior of the top side of `S`. -/
theorem u_a_mem_openTop : d.u d.a ∈ openTop := by
  rw [d.u_apply_a]
  exact mem_openTop.2 ⟨by simp, by simpa using d.abs_xa⟩

/-- `u(b)` lies in the relative interior of the *opposite*, bottom side. -/
theorem u_b_mem_openBottom : d.u d.b ∈ openBottom := by
  rw [d.u_apply_b]
  exact mem_openBottom.2 ⟨by simp, by simpa using d.abs_xb⟩

/-- Each source outer edge is the `w`-image of the corresponding target one. -/
theorem src_outer_image (i : Fin 6) : d.src.outer i '' I = d.w '' (d.tgt.outer i '' I) := by
  rw [← Set.image_comp]; rfl

theorem tgt_outer_subset_modelCurve (i : Fin 6) : d.tgt.outer i '' I ⊆ modelCurve :=
  tgtOuter_subset_modelCurve d.abs_xa d.abs_xb i

/-- `u` undoes `w` on any subset of the model curve. -/
theorem u_image_w_image {X : Set Plane} (hX : X ⊆ modelCurve) : d.u '' (d.w '' X) = X := by
  ext y
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rwa [d.homeo.rightInvOn (hX hx)]
  · exact fun hy => ⟨d.w y, ⟨y, hy, rfl⟩, d.homeo.rightInvOn (hX hy)⟩

theorem tgt_arcOf_subset_modelCurve (k : Bool) : d.tgt.arcOf k ⊆ modelCurve := by
  intro z hz
  rw [← d.tgt_outerArcs]
  exact d.tgt.arcOf_subset_outerArcs k hz

theorem src_arcOf_subset_curve (k : Bool) : d.src.arcOf k ⊆ C := by
  intro z hz
  rw [← d.src_outerArcs]
  exact d.src.arcOf_subset_outerArcs k hz

/-- **The source boundary arc is the `w`-image of the target one.** -/
theorem src_arcOf_eq_image (k : Bool) : d.src.arcOf k = d.w '' d.tgt.arcOf k := by
  cases k <;>
    simp only [HexData.arcOf_false, HexData.arcOf_true, Set.image_union, d.src_outer_image]

/-- **The target half of the 2-cell labelling is the `u`-image of the source half.** This is
what makes the pair *matched*: `A₁, A₂` on the source and `u(A₁), u(A₂)` on the target are not
two independent choices of labelling, they are the same one. -/
theorem tgt_arcOf_eq_image (k : Bool) : d.tgt.arcOf k = d.u '' d.src.arcOf k := by
  rw [d.src_arcOf_eq_image k, d.u_image_w_image (d.tgt_arcOf_subset_modelCurve k)]

/-- The same statement through the skeleton homeomorphism `g` of `def:matched-pair`, which is
`u` on the outer cycle. -/
theorem skeletonHomeo_image_arcOf (k : Bool) :
    d.skeletonHomeo.toFun '' d.src.arcOf k = d.tgt.arcOf k := by
  rw [d.tgt_arcOf_eq_image k]
  exact Set.image_congr fun x hx => d.skeletonHomeo_eq_u (d.src_arcOf_subset_curve k hx)

/-- **The two 2-cell labellings correspond.** `lem:crosscut-side-correspondence` reads the
labelling of a crosscut side off the closure of the side; on a matched pair the source and the
target answers are `u`-images of one another, for the *same* abstract 2-cell `face k`. -/
theorem closure_cell_face_link (k : Bool) :
    closure (d.targetRealization.cell (.face k)) ∩ modelCurve =
      d.u '' (closure (d.sourceRealization.cell (.face k)) ∩ C) := by
  rw [d.target_closure_cell_inter' k, d.source_closure_cell_inter' k, d.tgt_arcOf_eq_image k]

/-- The same through `g`. -/
theorem closure_cell_face_link_homeo (k : Bool) :
    d.skeletonHomeo.toFun '' (closure (d.sourceRealization.cell (.face k)) ∩ C) =
      closure (d.targetRealization.cell (.face k)) ∩ modelCurve := by
  rw [d.target_closure_cell_inter' k, d.source_closure_cell_inter' k]
  exact d.skeletonHomeo_image_arcOf k

/-! ### `def:admissible-graph` for the target: every edge is polygonal -/

/-- Each target outer edge is a straight segment, hence polygonal. -/
theorem isPolygonal_tgt_outer (i : Fin 6) : IsPolygonal (d.tgt.outer i '' I) := by
  rw [d.tgt_outer i, tgtOuter_image]
  exact isPolygonal_segment _ _

/-- **Every edge of the target realization is polygonal** — the clause of
`def:admissible-graph` for an admissible graph in `Q` that `InitialPair.lean` leaves unstated. -/
theorem isPolygonal_tgt_edgeArc {e : InitialCell} (he : e ∈ E(initSkel)) :
    IsPolygonal (Graph.edgeArc d.tgt.draw e) := by
  rcases (he : e ∈ InitialCell.edges) with ⟨i, rfl⟩ | rfl
  · rw [HexData.edgeArc_edge]
    exact d.isPolygonal_tgt_outer i
  · rw [HexData.edgeArc_chord]
    change IsPolygonal d.tgt.chordSet
    rw [d.tgt_chordSet]
    exact isPolygonal_segment _ _

/-- Both target boundary arcs are polygonal. -/
theorem isPolygonal_tgt_arcOf (k : Bool) : IsPolygonal (d.tgt.arcOf k) :=
  d.tgt.isPolygonal_arcOf d.isPolygonal_tgt_outer k

/-- **The whole target skeleton is polygonal.** -/
theorem isPolygonal_targetRealization_skeletonSet :
    IsPolygonal d.targetRealization.skeletonSet := by
  rw [d.targetRealization_skeletonSet]
  refine isPolygonal_modelCurve.union ?_ ?_
  · rw [d.tgt_chordSet]; exact isPolygonal_segment _ _
  · refine ⟨Plane.mk d.xa 1, tgtPos_mem_modelCurve d.abs_xa d.abs_xb 1, ?_⟩
    rw [d.tgt_chordSet]
    exact left_mem_segment ℝ _ _

/-- The source realization satisfies the source form of `def:admissible-graph`: its edges *not*
contained in `C` — here only the crosscut — are polygonal, with interior in `D`. -/
theorem isPolygonal_src_nonboundary_edgeArc :
    IsPolygonal (Graph.edgeArc d.src.draw .chord) ∧
      Graph.edgeArc d.src.draw .chord \ C ⊆ inside C := by
  refine ⟨d.polygonal_cross, ?_⟩
  rintro z ⟨hz, hzC⟩
  refine d.cross_inside ⟨hz, ?_⟩
  rintro (rfl | rfl)
  exacts [hzC d.a_mem, hzC d.b_mem]

end InitialData

/-- **`prop:initial-pair`, assembled and complete.**

Over any Jordan curve `C` and any fixed anchor set `𝒜` there is a matched pair whose source
realization is `C` subdivided at the `u`-preimages of the four corners of `Q` and at two further
points `a, b ∈ 𝒜` lying in two nonadjacent corner arcs, together with one polygonal crosscut of
`D` from `a` to `b`, and whose target realization is `S` correspondingly subdivided together
with the straight chord `[u(a), u(b)]`.

Beyond `Schoenflies.initial_pair` this adds: no hypotheses at all; the anchor clause with its
consequence that `a` and `b` are strongly accessible; the polygonality of every target edge; and
the fact that the two 2-cell labellings correspond. -/
theorem initial_pair' (hC : IsJordanCurve C) (A : AnchorSet C) :
    ∃ d : InitialData C,
      -- the anchor clause of `prop:initial-pair`, and what it is for
      d.a ∈ A.carrier ∧ d.b ∈ A.carrier ∧
      StronglyAccessible (inside C) d.a ∧ StronglyAccessible (inside C) d.b ∧
      -- the two chosen points lie in two nonadjacent corner arcs
      d.u d.a ∈ openTop ∧ d.u d.b ∈ openBottom ∧
      -- `C` is subdivided at the `u`-preimages of the four corners and of `u(a), u(b)`
      (∀ i : Fin 6, d.u (d.src.pos i) = d.tgt.pos i) ∧
      -- `def:admissible-graph` on both sides
      (d.sourceRealization.graph).IsTwoConnected ∧
      (d.targetRealization.graph).IsTwoConnected ∧
      d.sourceRealization.outerSet = C ∧
      d.targetRealization.outerSet = modelCurve ∧
      IsConnected d.sourceRealization.nonboundary ∧
      IsConnected d.targetRealization.nonboundary ∧
      IsPolygonal d.crossSet ∧
      (∀ e ∈ E(initSkel), IsPolygonal (Graph.edgeArc d.tgt.draw e)) ∧
      -- `def:matched-pair` clauses 2 and 3
      d.tgt.chordSet = segment ℝ (d.u d.a) (d.u d.b) ∧
      (∀ x ∈ C, d.skeletonHomeo.toFun x = d.u x) ∧
      -- the matched labelling of the two 2-cells
      (∀ k : Bool, d.tgt.arcOf k = d.u '' d.src.arcOf k) ∧
      (∀ k : Bool, closure (d.sourceRealization.cell (.face k)) ∩ C = d.src.arcOf k) ∧
      (∀ k : Bool, closure (d.targetRealization.cell (.face k)) ∩ modelCurve = d.tgt.arcOf k) := by
  obtain ⟨D⟩ := exists_anchoredInitialData hC A
  refine ⟨D.toInitialData, D.a_mem_anchors, D.b_mem_anchors, D.stronglyAccessible_a,
    D.stronglyAccessible_b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact D.toInitialData.u_a_mem_openTop
  · exact D.toInitialData.u_b_mem_openBottom
  · exact D.toInitialData.u_src_pos
  · exact D.toInitialData.isTwoConnected_sourceRealization
  · exact D.toInitialData.isTwoConnected_targetRealization
  · exact D.toInitialData.sourceRealization_outerSet
  · exact D.toInitialData.targetRealization_outerSet
  · exact D.toInitialData.isConnected_sourceRealization_nonboundary
  · exact D.toInitialData.isConnected_targetRealization_nonboundary
  · exact D.toInitialData.polygonal_cross
  · exact fun e he => D.toInitialData.isPolygonal_tgt_edgeArc he
  · rw [D.toInitialData.tgt_chordSet, D.toInitialData.u_apply_a, D.toInitialData.u_apply_b]
  · exact fun x hx => D.toInitialData.skeletonHomeo_eq_u hx
  · exact D.toInitialData.tgt_arcOf_eq_image
  · exact D.toInitialData.source_closure_cell_inter'
  · exact D.toInitialData.target_closure_cell_inter'

end Schoenflies

end

