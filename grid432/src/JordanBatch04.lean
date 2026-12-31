import JordanBatch01
import JordanBatch02
import JordanBatch03
import Schoenflies.Concatenate

-- Schoenflies.Graph.K33
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/



/-!
# The utility graph `K(3,3)` inside a plane graph

The blueprint's proof of `lem:k33` is four sentences: regard `K(3,3)` as the six-cycle
`x₀y₀x₁y₁x₂y₂x₀` together with the three remaining edges `x₀y₁, x₁y₂, x₂y₀`; the six-cycle is
a Jordan curve; each remaining edge lies wholly on one side of it; two of the three lie on the
same side, and their endpoints alternate on the six-cycle, contrary to
`cor:alternating-crosscuts`.

**Everything in that proof except the last two citations is established here.** What is left is
the polygonal Jordan curve theorem — which supplies "the two sides" — and the alternating
crosscut corollary itself; neither exists yet, so `lem:k33` is not stated. See the note at the
end of this docstring for exactly how the last step will read.

## `K(3,3)` is a configuration, not a graph

There is no `K33 : Graph α β`. A copy of `K(3,3)` inside `G` is `Graph.IsK33Config G x y e`:
six vertices `x 0, x 1, x 2, y 0, y 1, y 2`, all distinct, and nine edge names `e i j` with
`e i j` linking `x i` to `y j`. Nothing says `G` has no other vertex or edge.

This is the shape the theorem is used in — one always *finds* a `K(3,3)` inside a graph one
already has, never constructs the abstract one — and it is also what makes the drawing
hypothesis land correctly: `Graph.IsDrawing G drawing` is a hypothesis about all of `G`, so
taking `G` larger only strengthens it.

Two economies follow from stating the configuration this way. The nine edge names are
automatically distinct (`Graph.IsK33Config.eq_of_e_eq`): an edge has only two ends, so two
names coinciding would force the index pairs to agree. And no looplessness clause is needed:
`x i ≠ y j` is one of the four fields.

## The indexing is arithmetic in `Fin 3`, so that `decide` can do the bookkeeping

The six-cycle uses the edges `e i i` and `e (i+1) i`; the three remaining edges are
`e s (s+1)` for `s : Fin 3`. Every combinatorial side condition below — that a remaining edge
is not a cycle edge, that the two arcs of the cut cycle cover it and meet only at the cut
points — is a statement about index pairs quantified over `Fin 3`, and is discharged by
`decide`. The edges themselves never have to be compared.

The two arcs into which the ends of the remaining edge `e s (s+1)` cut the six-cycle are named
by their index pairs as well (`Graph.arcAPairs`, `Graph.arcBPairs`); `Graph.arcA` and
`Graph.arcB` are the corresponding edge lists, `rfl`-equal to the mapped pair lists so that
both presentations are available with no conversion lemma.

## Blueprint

* `Graph.IsK33Config` — a copy of the utility graph.
* `Graph.IsK33Config.hexagon_isCycleThrough` — §"Plane graphs and the utility graph": "regard
  `K(3,3)` as the six-cycle `x₁y₁x₂y₂x₃y₃x₁` together with the three remaining edges".
* `Graph.IsK33Config.hexagon_isJordanCurve` — `lem:k33`, "the six-cycle is a polygonal Jordan
  curve". Polygonality plays no part; it is needed only where the *polygonal* Jordan curve
  theorem is applied to the result.
* `Graph.IsK33Config.chord_inter_hexSet`, `Graph.IsK33Config.chord_openArc_eq`,
  `Graph.IsK33Config.chord_openArc_subset_connectedComponentIn` — `lem:k33`, "each remaining
  edge lies wholly on one side": a remaining edge meets the six-cycle in exactly its own two
  ends, so its interior is a connected subset of the complement, hence lies in one component.
  This is also the crosscut hypothesis of `thm:polygonal-crosscut` and
  `cor:alternating-crosscuts`.
* `Graph.IsK33Config.exists_two_chords_same_side` — `lem:k33`, "two of the three lie on the
  same side". The two sides arrive as an arbitrary pair of disjoint open sets covering the
  complement, which is the form `thm:polygonal-jordan` will supply them in.
* `Graph.IsK33Config.chords_alternate` — `lem:k33`, "their endpoints alternate on the
  six-cycle", in the form `cor:alternating-crosscuts` consumes: the ends of one remaining edge
  cut the cycle into two arcs meeting only at those ends, and the two ends of another remaining
  edge lie one interior to each. Every pair of remaining edges is of the form `(s, s+1)`, so
  the single index `s` covers all three pairs.
* `Graph.IsK33Config.chords_disjoint` — the disjointness that `cor:alternating-crosscuts`
  contradicts: two remaining edges have four distinct ends, and distinct edges of a plane graph
  meet only at a shared end.

**How `lem:k33` will close.** Given a plane drawing of a graph with a `K(3,3)` configuration,
make it polygonal (`Graph.polygonal_redrawing`, `lem:polygonal-redrawing`); the six-cycle is
then a polygonal Jordan curve, and `thm:polygonal-jordan` gives the two disjoint open sides
that `exists_two_chords_same_side` wants. It returns two remaining edges on the same side;
`chords_alternate` says their ends alternate, so `cor:alternating-crosscuts` makes them meet,
and `chords_disjoint` says they do not.
-/

open Set Schoenflies unitInterval
open scoped Graph

namespace Graph

variable {α β : Type*} {G : Graph α β} {x y : Fin 3 → α} {e : Fin 3 → Fin 3 → β}
variable {i j k l s t : Fin 3} {z : α}

/-- A copy of the utility graph `K(3,3)` inside `G`. -/
structure IsK33Config (G : Graph α β) (x y : Fin 3 → α) (e : Fin 3 → Fin 3 → β) : Prop where
  /-- `e i j` joins the `i`-th vertex of one side to the `j`-th vertex of the other. -/
  isLink : ∀ i j, G.IsLink (e i j) (x i) (y j)
  /-- The three vertices of the first side are distinct. -/
  x_injective : Function.Injective x
  /-- The three vertices of the second side are distinct. -/
  y_injective : Function.Injective y
  /-- The two sides are disjoint. -/
  ne : ∀ i j, x i ≠ y j

namespace IsK33Config

theorem x_ne_x (h : IsK33Config G x y e) (hik : i ≠ k) : x i ≠ x k :=
  fun he ↦ hik (h.x_injective he)

theorem y_ne_y (h : IsK33Config G x y e) (hjl : j ≠ l) : y j ≠ y l :=
  fun he ↦ hjl (h.y_injective he)

theorem x_ne_y (h : IsK33Config G x y e) (i j : Fin 3) : x i ≠ y j := h.ne i j

theorem y_ne_x (h : IsK33Config G x y e) (j i : Fin 3) : y j ≠ x i := (h.ne i j).symm

/-- **The nine edges carry nine different names.** This is not an axiom of the configuration:
an edge has only two ends, so two of the nine names being equal would force the two index
pairs to agree. -/
theorem eq_of_e_eq (h : IsK33Config G x y e) (heq : e i j = e k l) : i = k ∧ j = l := by
  have h' : G.IsLink (e i j) (x k) (y l) := by rw [heq]; exact h.isLink k l
  rcases (h.isLink i j).eq_and_eq_or_eq_and_eq h' with ⟨h1, h2⟩ | ⟨h1, -⟩
  · exact ⟨h.x_injective h1, h.y_injective h2⟩
  · exact absurd h1 (h.ne i l)

theorem e_ne (h : IsK33Config G x y e) (hne : ¬ (i = k ∧ j = l)) : e i j ≠ e k l :=
  fun heq ↦ hne (h.eq_of_e_eq heq)

/-- A vertex on one of the nine edges is one of that edge's two ends. -/
theorem inc_elim (h : IsK33Config G x y e) (hz : G.Inc (e i j) z) : z = x i ∨ z = y j :=
  hz.eq_or_eq_of_isLink (h.isLink i j)

/-- **Freshness, in the form the path constructor asks for.** A vertex which is neither the
source of the rest of the walk nor an end of any of its edges is not among the vertices that
rest visits. -/
theorem notMem_walkVertices (h : IsK33Config G x y e) {W : List β} {w : α} (hzw : z ≠ w)
    (hW : ∀ f ∈ W, ∃ i j, f = e i j ∧ z ≠ x i ∧ z ≠ y j) :
    z ∉ G.walkVertices w W := by
  intro hz
  rcases mem_walkVertices_iff.1 hz with rfl | ⟨f, hf, hinc⟩
  · exact hzw rfl
  obtain ⟨i, j, rfl, hxi, hyj⟩ := hW f hf
  rcases h.inc_elim hinc with hh | hh
  exacts [hxi hh, hyj hh]

end IsK33Config

/-! ### The six-cycle

The blueprint reads `K(3,3)` as the six-cycle `x₀y₀x₁y₁x₂y₂x₀` together with the three
remaining edges. The cycle is presented as `Schoenflies/Graph/Cycle.lean` presents one:
through the edge `e 0 0`, with a detour path running the other way round. -/

/-- The index pairs of the six edges of the six-cycle, in the order the cycle is traversed
starting from `e 0 0`. Kept as index pairs, not as edges, because every question about which
edges the cycle uses is then decidable. -/
def hexPairs : List (Fin 3 × Fin 3) := [(0, 0), (0, 2), (2, 2), (2, 1), (1, 1), (1, 0)]

/-- The five edges of the detour of the six-cycle: the path
`x₀ → y₂ → x₂ → y₁ → x₁ → y₀` that returns to the other end of `e 0 0`. -/
def hexDetour (e : Fin 3 → Fin 3 → β) : List β := [e 0 2, e 2 2, e 2 1, e 1 1, e 1 0]

/-- The six edges of the six-cycle. -/
def hexList (e : Fin 3 → Fin 3 → β) : List β := e 0 0 :: hexDetour e

theorem hexList_eq_map (e : Fin 3 → Fin 3 → β) :
    hexList e = hexPairs.map fun p ↦ e p.1 p.2 := rfl

theorem mem_hexList_iff {f : β} : f ∈ hexList e ↔ ∃ p ∈ hexPairs, f = e p.1 p.2 := by
  rw [hexList_eq_map]
  simp only [List.mem_map, eq_comm]

namespace IsK33Config

/-- The detour of the six-cycle is a path. Each freshness clause says that the vertex a step
departs from is none of the six vertices the rest of the detour meets. -/
theorem hexDetour_isPath (h : IsK33Config G x y e) : G.IsPath (x 0) (hexDetour e) (y 0) := by
  have h5 : G.IsPath (x 1) [e 1 0] (y 0) := .single (h.isLink 1 0) (h.x_ne_y 1 0)
  have h4 : G.IsPath (y 1) [e 1 1, e 1 0] (y 0) := by
    refine .cons (h.isLink 1 1).symm h5 (h.notMem_walkVertices (h.y_ne_x 1 1) ?_)
    rintro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl
    exact ⟨1, 0, rfl, h.y_ne_x 1 1, h.y_ne_y (by decide)⟩
  have h3 : G.IsPath (x 2) [e 2 1, e 1 1, e 1 0] (y 0) := by
    refine .cons (h.isLink 2 1) h4 (h.notMem_walkVertices (h.x_ne_y 2 1) ?_)
    rintro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨1, 1, rfl, h.x_ne_x (by decide), h.x_ne_y 2 1⟩
    · exact ⟨1, 0, rfl, h.x_ne_x (by decide), h.x_ne_y 2 0⟩
  have h2 : G.IsPath (y 2) [e 2 2, e 2 1, e 1 1, e 1 0] (y 0) := by
    refine .cons (h.isLink 2 2).symm h3 (h.notMem_walkVertices (h.y_ne_x 2 2) ?_)
    rintro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨2, 1, rfl, h.y_ne_x 2 2, h.y_ne_y (by decide)⟩
    · exact ⟨1, 1, rfl, h.y_ne_x 2 1, h.y_ne_y (by decide)⟩
    · exact ⟨1, 0, rfl, h.y_ne_x 2 1, h.y_ne_y (by decide)⟩
  refine .cons (h.isLink 0 2) h2 (h.notMem_walkVertices (h.x_ne_y 0 2) ?_)
  rintro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact ⟨2, 2, rfl, h.x_ne_x (by decide), h.x_ne_y 0 2⟩
  · exact ⟨2, 1, rfl, h.x_ne_x (by decide), h.x_ne_y 0 1⟩
  · exact ⟨1, 1, rfl, h.x_ne_x (by decide), h.x_ne_y 0 1⟩
  · exact ⟨1, 0, rfl, h.x_ne_x (by decide), h.x_ne_y 0 0⟩

/-- **The six-cycle is a cycle**, presented through the edge `e 0 0`. -/
theorem hexagon_isCycleThrough (h : IsK33Config G x y e) :
    G.IsCycleThrough (e 0 0) (x 0) (y 0) (hexDetour e) := by
  refine ⟨h.isLink 0 0, h.hexDetour_isPath, ?_⟩
  simp only [hexDetour, List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨h.e_ne (by decide), h.e_ne (by decide), h.e_ne (by decide), h.e_ne (by decide),
    h.e_ne (by decide)⟩

/-! ### The three remaining edges

`e s (s+1)`, for `s : Fin 3`, are the three edges of `K(3,3)` that the six-cycle leaves out. -/

/-- The three remaining edges are not edges of the six-cycle. -/
theorem chord_notMem_hexList (h : IsK33Config G x y e) (s : Fin 3) : e s (s + 1) ∉ hexList e := by
  intro hmem
  obtain ⟨p, hp, heq⟩ := mem_hexList_iff.1 hmem
  have key : ∀ (s : Fin 3) (p : Fin 3 × Fin 3), p ∈ hexPairs → ¬ (s = p.1 ∧ s + 1 = p.2) := by
    decide
  exact key s p hp (h.eq_of_e_eq heq)

/-- Two distinct remaining edges carry distinct names, and share no end. -/
theorem chord_ne (h : IsK33Config G x y e) (hst : s ≠ t) : e s (s + 1) ≠ e t (t + 1) :=
  h.e_ne (fun hc ↦ hst hc.1)

/-- The edges of the six-cycle are edges of the graph. -/
theorem hexList_edge_mem (h : IsK33Config G x y e) {f : β} (hf : f ∈ hexList e) : f ∈ E(G) := by
  obtain ⟨p, -, rfl⟩ := mem_hexList_iff.1 hf
  exact (h.isLink p.1 p.2).edge_mem

end IsK33Config

theorem mem_hexList (e : Fin 3 → Fin 3 → β) {p : Fin 3 × Fin 3} (hp : p ∈ hexPairs) :
    e p.1 p.2 ∈ hexList e :=
  mem_hexList_iff.2 ⟨p, hp, rfl⟩

/-! ### The six-cycle cut at the ends of one remaining edge

The two ends of the remaining edge `e s (s+1)` are `x s` and `y (s+1)`, and they cut the
six-cycle into two paths: `x s → y s → x (s+1) → y (s+1)` and
`x s → y (s+2) → x (s+2) → y (s+1)`. The other two remaining edges each have one end interior
to the first and one end interior to the second — this is the blueprint's "their endpoints
alternate on the six-cycle". -/

/-- Index pairs of the first of the two paths the ends of `e s (s+1)` cut the six-cycle into. -/
def arcAPairs (s : Fin 3) : List (Fin 3 × Fin 3) := [(s, s), (s + 1, s), (s + 1, s + 1)]

/-- Index pairs of the second of the two paths. -/
def arcBPairs (s : Fin 3) : List (Fin 3 × Fin 3) := [(s, s + 2), (s + 2, s + 2), (s + 2, s + 1)]

/-- The edges of the first path. -/
def arcA (e : Fin 3 → Fin 3 → β) (s : Fin 3) : List β := [e s s, e (s + 1) s, e (s + 1) (s + 1)]

/-- The edges of the second path. -/
def arcB (e : Fin 3 → Fin 3 → β) (s : Fin 3) : List β :=
  [e s (s + 2), e (s + 2) (s + 2), e (s + 2) (s + 1)]

theorem arcA_eq_map (e : Fin 3 → Fin 3 → β) (s : Fin 3) :
    arcA e s = (arcAPairs s).map fun p ↦ e p.1 p.2 := rfl

theorem arcB_eq_map (e : Fin 3 → Fin 3 → β) (s : Fin 3) :
    arcB e s = (arcBPairs s).map fun p ↦ e p.1 p.2 := rfl

namespace IsK33Config

/-- The first of the two paths is a path. -/
theorem arcA_isPath (h : IsK33Config G x y e) (s : Fin 3) :
    G.IsPath (x s) (arcA e s) (y (s + 1)) := by
  have hab : s ≠ s + 1 := by revert s; decide
  have p3 : G.IsPath (x (s + 1)) [e (s + 1) (s + 1)] (y (s + 1)) :=
    .single (h.isLink (s + 1) (s + 1)) (h.x_ne_y _ _)
  have p2 : G.IsPath (y s) [e (s + 1) s, e (s + 1) (s + 1)] (y (s + 1)) := by
    refine .cons (h.isLink (s + 1) s).symm p3 (h.notMem_walkVertices (h.y_ne_x _ _) ?_)
    rintro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl
    exact ⟨s + 1, s + 1, rfl, h.y_ne_x _ _, h.y_ne_y hab⟩
  refine .cons (h.isLink s s) p2 (h.notMem_walkVertices (h.x_ne_y _ _) ?_)
  rintro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact ⟨s + 1, s, rfl, h.x_ne_x hab, h.x_ne_y _ _⟩
  · exact ⟨s + 1, s + 1, rfl, h.x_ne_x hab, h.x_ne_y _ _⟩

/-- The second of the two paths is a path. -/
theorem arcB_isPath (h : IsK33Config G x y e) (s : Fin 3) :
    G.IsPath (x s) (arcB e s) (y (s + 1)) := by
  have hac : s ≠ s + 2 := by revert s; decide
  have hcb : s + 2 ≠ s + 1 := by revert s; decide
  have q3 : G.IsPath (x (s + 2)) [e (s + 2) (s + 1)] (y (s + 1)) :=
    .single (h.isLink (s + 2) (s + 1)) (h.x_ne_y _ _)
  have q2 : G.IsPath (y (s + 2)) [e (s + 2) (s + 2), e (s + 2) (s + 1)] (y (s + 1)) := by
    refine .cons (h.isLink (s + 2) (s + 2)).symm q3 (h.notMem_walkVertices (h.y_ne_x _ _) ?_)
    rintro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl
    exact ⟨s + 2, s + 1, rfl, h.y_ne_x _ _, h.y_ne_y hcb⟩
  refine .cons (h.isLink s (s + 2)) q2 (h.notMem_walkVertices (h.x_ne_y _ _) ?_)
  rintro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact ⟨s + 2, s + 2, rfl, h.x_ne_x hac, h.x_ne_y _ _⟩
  · exact ⟨s + 2, s + 1, rfl, h.x_ne_x hac, h.x_ne_y _ _⟩

end IsK33Config

end Graph

/-! ## The six-cycle drawn in the plane

Everything from here on is about a *drawing* of the configuration. Nothing in this section
uses more geometry than the three clauses of `Graph.IsDrawing`. -/

namespace Graph

variable {β : Type*} {G : Graph Plane β} {x y : Fin 3 → Plane} {e : Fin 3 → Fin 3 → β}
variable {drawing : β → ℝ → Plane} {s t : Fin 3}

/-- The point set of the six-cycle of a drawn `K(3,3)`. -/
def hexSet (drawing : β → ℝ → Plane) (e : Fin 3 → Fin 3 → β) : Set Plane :=
  edgesCover drawing (hexList e)

theorem mem_edgesCover_map_iff {L : List (Fin 3 × Fin 3)} {p : Plane} :
    p ∈ edgesCover drawing (L.map fun q ↦ e q.1 q.2) ↔
      ∃ q ∈ L, p ∈ edgeArc drawing (e q.1 q.2) := by
  constructor
  · intro hp
    obtain ⟨f, hf, hpf⟩ := mem_edgesCover_iff.1 hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hf
    exact ⟨q, hq, hpf⟩
  · rintro ⟨q, hq, hpq⟩
    exact mem_edgesCover (List.mem_map_of_mem hq) hpq

theorem mem_hexSet_iff {p : Plane} :
    p ∈ hexSet drawing e ↔ ∃ q ∈ hexPairs, p ∈ edgeArc drawing (e q.1 q.2) := by
  rw [hexSet, hexList_eq_map]; exact mem_edgesCover_map_iff

theorem mem_arcA_iff {p : Plane} :
    p ∈ edgesCover drawing (arcA e s) ↔ ∃ q ∈ arcAPairs s, p ∈ edgeArc drawing (e q.1 q.2) := by
  rw [arcA_eq_map]; exact mem_edgesCover_map_iff

theorem mem_arcB_iff {p : Plane} :
    p ∈ edgesCover drawing (arcB e s) ↔ ∃ q ∈ arcBPairs s, p ∈ edgeArc drawing (e q.1 q.2) := by
  rw [arcB_eq_map]; exact mem_edgesCover_map_iff

namespace IsK33Config

/-- **The six-cycle of a drawn `K(3,3)` is a Jordan curve.** This is the blueprint's "the
six-cycle is a polygonal Jordan curve"; polygonality plays no part in it, and is needed only
where the *polygonal* Jordan curve theorem is applied to the result. -/
theorem hexagon_isJordanCurve (h : IsK33Config G x y e) (hd : IsDrawing G drawing) :
    IsJordanCurve (hexSet drawing e) :=
  hd.cycle_isJordanCurve h.hexagon_isCycleThrough

/-- The `i`-th vertex of the first side lies on the six-cycle. -/
theorem x_mem_hexSet (h : IsK33Config G x y e) (hd : IsDrawing G drawing) (i : Fin 3) :
    x i ∈ hexSet drawing e := by
  have hp : ∀ i : Fin 3, ((i, i) : Fin 3 × Fin 3) ∈ hexPairs := by decide
  exact mem_edgesCover (mem_hexList e (hp i)) (hd.edge_isArcBetween (h.isLink i i)).left_mem

/-- The `j`-th vertex of the second side lies on the six-cycle. -/
theorem y_mem_hexSet (h : IsK33Config G x y e) (hd : IsDrawing G drawing) (j : Fin 3) :
    y j ∈ hexSet drawing e := by
  have hp : ∀ j : Fin 3, ((j, j) : Fin 3 × Fin 3) ∈ hexPairs := by decide
  exact mem_edgesCover (mem_hexList e (hp j)) (hd.edge_isArcBetween (h.isLink j j)).right_mem

/-- **Each of the three remaining edges is a crosscut of the six-cycle**: its arc meets the
cycle in exactly its own two ends. -/
theorem chord_inter_hexSet (h : IsK33Config G x y e) (hd : IsDrawing G drawing) (s : Fin 3) :
    edgeArc drawing (e s (s + 1)) ∩ hexSet drawing e = {x s, y (s + 1)} := by
  refine Set.eq_of_subset_of_subset ?_ ?_
  · rintro p ⟨hpe, hph⟩
    obtain ⟨f, hf, hpf⟩ := mem_edgesCover_iff.1 hph
    have hne : e s (s + 1) ≠ f := fun hc ↦ h.chord_notMem_hexList s (hc ▸ hf)
    obtain ⟨-, hinc, -⟩ :=
      hd.edge_inter (h.isLink s (s + 1)).edge_mem (h.hexList_edge_mem hf) hne hpe hpf
    exact h.inc_elim hinc
  · rintro p (rfl | rfl)
    · exact ⟨(hd.edge_isArcBetween (h.isLink s (s + 1))).left_mem, h.x_mem_hexSet hd s⟩
    · exact ⟨(hd.edge_isArcBetween (h.isLink s (s + 1))).right_mem, h.y_mem_hexSet hd (s + 1)⟩

/-- The interior of a remaining edge, as the blueprint reads it: its arc without its two
ends. -/
theorem chord_openArc_eq (h : IsK33Config G x y e) (hd : IsDrawing G drawing) (s : Fin 3) :
    openArc (drawing (e s (s + 1))) = edgeArc drawing (e s (s + 1)) \ {x s, y (s + 1)} := by
  obtain ⟨-, hi, hlink⟩ := hd.edge_param (h.isLink s (s + 1)).edge_mem
  have hpair : ({drawing (e s (s + 1)) 0, drawing (e s (s + 1)) 1} : Set Plane)
      = {x s, y (s + 1)} := by
    rcases hlink.eq_and_eq_or_eq_and_eq (h.isLink s (s + 1)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, Set.pair_comm]
  rw [openArc_eq_diff hi, hpair]
  rfl

/-- **A remaining edge lies wholly off the six-cycle except at its ends.** -/
theorem chord_openArc_subset_compl (h : IsK33Config G x y e) (hd : IsDrawing G drawing)
    (s : Fin 3) : openArc (drawing (e s (s + 1))) ⊆ (hexSet drawing e)ᶜ := by
  rw [h.chord_openArc_eq hd s]
  rintro p ⟨hpe, hpn⟩ hph
  exact hpn ((h.chord_inter_hexSet hd s).subset ⟨hpe, hph⟩)

theorem chord_openArc_isPreconnected (h : IsK33Config G x y e) (hd : IsDrawing G drawing)
    (s : Fin 3) : IsPreconnected (openArc (drawing (e s (s + 1)))) :=
  isPreconnected_Ioo.image _
    ((hd.edge_param (h.isLink s (s + 1)).edge_mem).1.mono Ioo_subset_I)

theorem chord_openArc_nonempty (s : Fin 3) :
    (openArc (drawing (e s (s + 1)))).Nonempty :=
  ⟨drawing (e s (s + 1)) (1 / 2), 1 / 2, by norm_num, rfl⟩

/-- **Each of the three remaining edges lies wholly on one side of the six-cycle**: its
interior, being connected and disjoint from the cycle, lies in a single connected component of
the complement. -/
theorem chord_openArc_subset_connectedComponentIn (h : IsK33Config G x y e)
    (hd : IsDrawing G drawing) (s : Fin 3) {p : Plane}
    (hp : p ∈ openArc (drawing (e s (s + 1)))) :
    openArc (drawing (e s (s + 1))) ⊆ connectedComponentIn (hexSet drawing e)ᶜ p :=
  (h.chord_openArc_isPreconnected hd s).subset_connectedComponentIn hp
    (h.chord_openArc_subset_compl hd s)

/-- **Two distinct remaining edges are disjoint.** Their four ends are distinct, and two
distinct edges of a plane graph meet only at a shared end. -/
theorem chords_disjoint (h : IsK33Config G x y e) (hd : IsDrawing G drawing) (hst : s ≠ t) :
    edgeArc drawing (e s (s + 1)) ∩ edgeArc drawing (e t (t + 1)) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun p ⟨hps, hpt⟩ ↦ ?_
  obtain ⟨-, hincs, hinct⟩ := hd.edge_inter (h.isLink s (s + 1)).edge_mem
    (h.isLink t (t + 1)).edge_mem (h.chord_ne hst) hps hpt
  have hne1 : s ≠ t := hst
  have hne2 : s + 1 ≠ t + 1 := fun hc ↦ hst (by simpa using hc)
  rcases h.inc_elim hincs with rfl | rfl <;> rcases h.inc_elim hinct with hh | hh
  · exact (h.x_ne_x hne1) hh
  · exact (h.x_ne_y s (t + 1)) hh
  · exact (h.y_ne_x (s + 1) t) hh
  · exact (h.y_ne_y hne2) hh

/-! ### The two arcs the ends of a remaining edge cut the six-cycle into -/

theorem arcA_isArcBetween (h : IsK33Config G x y e) (hd : IsDrawing G drawing) (s : Fin 3) :
    IsArcBetween (edgesCover drawing (arcA e s)) (x s) (y (s + 1)) :=
  hd.path_isArcBetween (h.arcA_isPath s) (by simp [arcA])

theorem arcB_isArcBetween (h : IsK33Config G x y e) (hd : IsDrawing G drawing) (s : Fin 3) :
    IsArcBetween (edgesCover drawing (arcB e s)) (x s) (y (s + 1)) :=
  hd.path_isArcBetween (h.arcB_isPath s) (by simp [arcB])

/-- **The two arcs make up the six-cycle.** -/
theorem arcs_union (s : Fin 3) :
    edgesCover drawing (arcA e s) ∪ edgesCover drawing (arcB e s) = hexSet drawing e := by
  have hA : ∀ s : Fin 3, ∀ q ∈ arcAPairs s, q ∈ hexPairs := by decide
  have hB : ∀ s : Fin 3, ∀ q ∈ arcBPairs s, q ∈ hexPairs := by decide
  have hC : ∀ s : Fin 3, ∀ q ∈ hexPairs, q ∈ arcAPairs s ∨ q ∈ arcBPairs s := by decide
  refine Set.eq_of_subset_of_subset ?_ ?_
  · rintro p (hp | hp)
    · obtain ⟨q, hq, hpq⟩ := mem_arcA_iff.1 hp
      exact mem_hexSet_iff.2 ⟨q, hA s q hq, hpq⟩
    · obtain ⟨q, hq, hpq⟩ := mem_arcB_iff.1 hp
      exact mem_hexSet_iff.2 ⟨q, hB s q hq, hpq⟩
  · intro p hp
    obtain ⟨q, hq, hpq⟩ := mem_hexSet_iff.1 hp
    rcases hC s q hq with hq' | hq'
    exacts [Or.inl (mem_arcA_iff.2 ⟨q, hq', hpq⟩), Or.inr (mem_arcB_iff.2 ⟨q, hq', hpq⟩)]

/-- **The two arcs meet exactly in the two ends of the remaining edge that cuts the cycle.** -/
theorem arcs_inter (h : IsK33Config G x y e) (hd : IsDrawing G drawing) (s : Fin 3) :
    edgesCover drawing (arcA e s) ∩ edgesCover drawing (arcB e s) = {x s, y (s + 1)} := by
  have hne : ∀ s : Fin 3, ∀ q ∈ arcAPairs s, ∀ r ∈ arcBPairs s, ¬ (q.1 = r.1 ∧ q.2 = r.2) := by
    decide
  have h1 : ∀ s : Fin 3, ∀ q ∈ arcAPairs s, ∀ r ∈ arcBPairs s, q.1 = r.1 → q.1 = s := by decide
  have h2 : ∀ s : Fin 3, ∀ q ∈ arcAPairs s, ∀ r ∈ arcBPairs s, q.2 = r.2 → q.2 = s + 1 := by
    decide
  refine Set.eq_of_subset_of_subset ?_ ?_
  · rintro p ⟨hpA, hpB⟩
    obtain ⟨q, hq, hpq⟩ := mem_arcA_iff.1 hpA
    obtain ⟨r, hr, hpr⟩ := mem_arcB_iff.1 hpB
    obtain ⟨-, hincq, hincr⟩ := hd.edge_inter (h.isLink q.1 q.2).edge_mem
      (h.isLink r.1 r.2).edge_mem (h.e_ne (hne s q hq r hr)) hpq hpr
    rcases h.inc_elim hincq with hh | hh <;> rcases h.inc_elim hincr with hh' | hh'
    · exact Or.inl (hh.trans (by rw [h1 s q hq r hr (h.x_injective (hh.symm.trans hh'))]))
    · exact absurd (hh.symm.trans hh') (h.x_ne_y _ _)
    · exact absurd (hh.symm.trans hh') (h.y_ne_x _ _)
    · exact Or.inr (hh.trans (by rw [h2 s q hq r hr (h.y_injective (hh.symm.trans hh'))]))
  · rintro p (rfl | rfl)
    · exact ⟨mem_arcA_iff.2 ⟨(s, s), by simp [arcAPairs],
        (hd.edge_isArcBetween (h.isLink s s)).left_mem⟩,
        mem_arcB_iff.2 ⟨(s, s + 2), by simp [arcBPairs],
          (hd.edge_isArcBetween (h.isLink s (s + 2))).left_mem⟩⟩
    · exact ⟨mem_arcA_iff.2 ⟨(s + 1, s + 1), by simp [arcAPairs],
        (hd.edge_isArcBetween (h.isLink (s + 1) (s + 1))).right_mem⟩,
        mem_arcB_iff.2 ⟨(s + 2, s + 1), by simp [arcBPairs],
          (hd.edge_isArcBetween (h.isLink (s + 2) (s + 1))).right_mem⟩⟩

/-- **The endpoints of two of the three remaining edges alternate on the six-cycle.**

The remaining edge indexed by `s` has ends `x s` and `y (s+1)`; they cut the six-cycle into
two arcs `A` and `B` meeting only in those two points. The remaining edge indexed by `s+1`
has ends `x (s+1)` and `y (s+1+1)`, and this says one of them is interior to `A` and the other
interior to `B`. Since the three remaining edges are indexed by `Fin 3`, every *pair* of them
is of this form, which is what the blueprint's "their endpoints alternate on the six-cycle"
asserts. -/
theorem chords_alternate (h : IsK33Config G x y e) (hd : IsDrawing G drawing) (s : Fin 3) :
    ∃ A B : Set Plane,
      IsArcBetween A (x s) (y (s + 1)) ∧ IsArcBetween B (x s) (y (s + 1)) ∧
        A ∪ B = hexSet drawing e ∧ A ∩ B = {x s, y (s + 1)} ∧
        x (s + 1) ∈ A \ ({x s, y (s + 1)} : Set Plane) ∧
        y (s + 1 + 1) ∈ B \ ({x s, y (s + 1)} : Set Plane) := by
  have hsucc : s + 1 + 1 = s + 2 := by revert s; decide
  have hs1 : s + 1 ≠ s := by revert s; decide
  have hs2 : s + 2 ≠ s + 1 := by revert s; decide
  refine ⟨_, _, h.arcA_isArcBetween hd s, h.arcB_isArcBetween hd s, arcs_union s,
    h.arcs_inter hd s, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact mem_arcA_iff.2 ⟨(s + 1, s), by simp [arcAPairs],
      (hd.edge_isArcBetween (h.isLink (s + 1) s)).left_mem⟩
  · rintro (hc | hc)
    exacts [h.x_ne_x hs1 hc, h.x_ne_y _ _ hc]
  · rw [hsucc]
    exact mem_arcB_iff.2 ⟨(s + 2, s + 2), by simp [arcBPairs],
      (hd.edge_isArcBetween (h.isLink (s + 2) (s + 2))).right_mem⟩
  · rw [hsucc]
    rintro (hc | hc)
    exacts [h.y_ne_x _ _ hc, h.y_ne_y hs2 hc]

/-! ### Two of the three remaining edges lie on the same side -/

/-- A remaining edge lies wholly in one of two disjoint open sets covering the complement of
the six-cycle: its interior is connected and misses the cycle. -/
theorem chord_subset_or (h : IsK33Config G x y e) (hd : IsDrawing G drawing) {U V : Set Plane}
    (hUo : IsOpen U) (hVo : IsOpen V) (hUV : Disjoint U V)
    (hcover : (hexSet drawing e)ᶜ ⊆ U ∪ V) (s : Fin 3) :
    openArc (drawing (e s (s + 1))) ⊆ U ∨ openArc (drawing (e s (s + 1))) ⊆ V := by
  have hsub : openArc (drawing (e s (s + 1))) ⊆ U ∪ V :=
    (h.chord_openArc_subset_compl hd s).trans hcover
  obtain ⟨p, hp⟩ := chord_openArc_nonempty (drawing := drawing) (e := e) s
  rcases hsub hp with hpU | hpV
  · exact Or.inl ((h.chord_openArc_isPreconnected hd s).subset_left_of_subset_union
      hUo hVo hUV hsub ⟨p, hp, hpU⟩)
  · refine Or.inr ((h.chord_openArc_isPreconnected hd s).subset_left_of_subset_union
      hVo hUo hUV.symm (hsub.trans (by rw [Set.union_comm])) ⟨p, hp, hpV⟩)

/-- **Two of the three remaining edges lie on the same side of the six-cycle.** The blueprint's
"two of the three lie on the same side": three edges, two sides. The two sides arrive here as
an arbitrary pair of disjoint open sets covering the complement of the cycle, which is the form
the polygonal Jordan curve theorem supplies them in. -/
theorem exists_two_chords_same_side (h : IsK33Config G x y e) (hd : IsDrawing G drawing)
    {U V : Set Plane} (hUo : IsOpen U) (hVo : IsOpen V) (hUV : Disjoint U V)
    (hcover : (hexSet drawing e)ᶜ ⊆ U ∪ V) :
    ∃ s t : Fin 3, s ≠ t ∧
      ((openArc (drawing (e s (s + 1))) ⊆ U ∧ openArc (drawing (e t (t + 1))) ⊆ U) ∨
        (openArc (drawing (e s (s + 1))) ⊆ V ∧ openArc (drawing (e t (t + 1))) ⊆ V)) := by
  have key := fun s ↦ h.chord_subset_or hd hUo hVo hUV hcover s
  rcases key 0 with h0 | h0 <;> rcases key 1 with h1 | h1 <;> rcases key 2 with h2 | h2
  exacts [⟨0, 1, by decide, Or.inl ⟨h0, h1⟩⟩, ⟨0, 1, by decide, Or.inl ⟨h0, h1⟩⟩,
    ⟨0, 2, by decide, Or.inl ⟨h0, h2⟩⟩, ⟨1, 2, by decide, Or.inr ⟨h1, h2⟩⟩,
    ⟨1, 2, by decide, Or.inl ⟨h1, h2⟩⟩, ⟨0, 2, by decide, Or.inr ⟨h0, h2⟩⟩,
    ⟨0, 1, by decide, Or.inr ⟨h0, h1⟩⟩, ⟨0, 1, by decide, Or.inr ⟨h0, h1⟩⟩]

end IsK33Config

end Graph

end

-- Schoenflies.FaceCycles
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/





/-!
# Face cycles: the base cycle, and the faces of a plane graph that grows by ears

`lem:face-cycles` — *every face of a finite 2-connected polygonal plane graph has a cycle as
its boundary and is one of the two complementary regions of that cycle* — is proved by growing
the graph from a cycle by ears (`Graph.IsTwoConnected.ear_decomposition`) and applying
`thm:polygonal-crosscut` at each step. This file supplies everything in that proof that is not
the crosscut application itself. **The lemma is not proved here**; see "What is missing" below,
which says exactly what is in the way.

## The base cycle

The blueprint's first paragraph, in full. *"First choose a cycle of length at least three.
Such a cycle exists: under our convention the graph has at least three vertices, and every
vertex has at least two distinct neighbors. Indeed, if a vertex `v` had only one distinct
neighbor `w`, then deleting `w` would isolate `v` from some third vertex, contrary to
2-connectivity. Now take a maximal simple path. An endpoint has a neighbor on the path other
than its predecessor, and the resulting closed subpath is a cycle of length at least three."*

`Graph.IsTwoConnected.exists_adj_ne` is the two-neighbours sentence; "take a maximal simple
path" is `Graph.exists_longest_path`, already in `Schoenflies/Graph/Tree.lean` and not rebuilt
here; and `Graph.IsTwoConnected.exists_long_cycle` is the conclusion, packaged as
`Graph.IsLongCycle`, a cycle together with a *named* third vertex. Naming the third vertex
rather than counting is what both consumers want: the counting clause of
`Graph.IsTwoConnected`, and — later — the non-degeneracy of the polygon the cycle draws.

`Graph.cycleGraph` is that cycle as a subgraph, and `Graph.IsLongCycle.isTwoConnected` is
*"the cycle `C` is 2-connected, so Lemma `lem:relative-ear` builds the graph from `C`"*. This
is the one place "length at least three" is used: a two-vertex cycle is a `Graph.banana`, and
`Graph.not_isTwoConnected_banana` says it is not 2-connected.

## One step of the induction

Adding an ear removes the ear's own point set from the exterior and changes nothing else:
`Graph.pointSet_union`, `Graph.exterior_union` and `Graph.face_union_eq_of_disjoint` are
*"all other faces are unchanged"*.

`Graph.IsDrawing.exists_face_of_ear` is *"its interior is connected and disjoint from the
current graph, so it lies in one current face `F`"*: the ear's realisation without its two ends
is the interior of an arc, hence connected
(`Schoenflies.IsArcBetween.isConnected_diff`), and it misses the drawing of the current
subgraph altogether (`Graph.IsDrawing.edgesCover_inter_pointSet`).
`Graph.IsDrawing.ends_mem_frontier_face` is the next sentence, *"the ear's two endpoints are
limits of its interior, which lies in `F`, so they lie on `∂F`"* — which is what makes the ear
a crosscut of that face.

`Graph.IsDrawing.mono` — a subgraph of a plane graph is a plane graph, with the same drawing —
is what lets the induction talk about the faces of the current subgraph at all.

## An interface repair

`Graph.IsTwoConnected.ear_decomposition` hands its step the ear's path but **not** the clause
`∀ g ∈ D, g ∉ E(B)`, which `Graph.IsTwoConnected.relative_ear_exists` proves and which
`Graph.IsTwoConnected.relative_grows_by_ear` drops on the way. A geometric consumer needs it:
without it the ear may be drawn right on top of the current subgraph, and
`Graph.IsDrawing.edgesCover_inter_pointSet` is false. `Graph.ear_edges_notMem_or_union_eq`
recovers it in the only form available from the outside — either every edge of the ear is new,
or the ear is a single edge the subgraph already had and the enlarged graph *is* the old graph,
so the step has nothing to prove. The better fix is for the integrator to add the clause to
`relative_grows_by_ear` and to `ear_decomposition`; that would make this lemma unnecessary.

## What is missing

The crosscut application, and therefore `lem:face-cycles` itself. `thm:polygonal-crosscut` is
available as `Schoenflies.IsPolygonalCrosscut` and `Schoenflies.polygonal_crosscut`, whose
hypotheses are stated for `Schoenflies.ClosedPolygon`s: an explicit cyclic vertex list with
`vertex_inj`, `edges_meet` and `corner` (no two consecutive edges collinear). The realisation
of a graph cycle arrives here as a **set** — `Graph.edgesCover drawing (e :: D)` — which
`Graph.IsDrawing.cycle_isJordanCurve` knows to be a Jordan curve and `Graph.polygonal_redrawing`
knows to be polygonal. Turning such a set into a `ClosedPolygon` (enumerate its vertices
cyclically, delete the redundant collinear ones, and derive `vertex_inj` and `edges_meet` from
simplicity) is a construction `main` does not have, and the same construction is needed again
for the two curves `Aᵢ ∪ P` that the crosscut produces. Nothing below pretends to it, and no
statement below is weaker than its blueprint counterpart.

## Namespace

Root `Graph`, as fixed by `Schoenflies/Graph/Walk.lean`. The two arc lemmas are stated in
`Schoenflies`, where the rest of the arc theory lives.

## Blueprint

* `Graph.IsTwoConnected.exists_adj_ne` — "every vertex has at least two distinct neighbors".
* `Graph.IsLongCycle`, `Graph.IsTwoConnected.exists_long_cycle` — "the resulting closed subpath
  is a cycle of length at least three".
* `Graph.cycleGraph`, `Graph.IsLongCycle.isTwoConnected` — "the cycle `C` is 2-connected, so
  Lemma `lem:relative-ear` builds the graph from `C`".
* `Graph.ear_edges_notMem_or_union_eq` — the ear's edges are new, or the ear is not an ear.
* `Graph.pointSet_union`, `Graph.exterior_union`, `Graph.face_union_subset`,
  `Graph.face_union_eq_of_disjoint` — "all other faces are unchanged".
* `Graph.IsDrawing.mono` — the current subgraph is itself a plane graph.
* `Schoenflies.IsArcBetween.isConnected_diff`,
  `Schoenflies.IsArcBetween.left_mem_closure_diff`, `…right_mem_closure_diff`,
  `Graph.IsDrawing.edgesCover_inter_pointSet`, `Graph.IsDrawing.exists_face_of_ear`,
  `Graph.IsDrawing.ends_mem_frontier_face` — "its interior is connected and disjoint from the
  current graph, so it lies in one current face `F` … the ear's two endpoints are limits of its
  interior, which lies in `F`, so they lie on `∂F`; the ear is therefore a crosscut of that
  side".
-/

open Set
open scoped Graph

namespace Graph

variable {α β : Type*} {G H K B : Graph α β} {u v w x y z c : α} {e f g : β} {D W : List β}

/-! ## Two distinct neighbours -/

/-- **A vertex of a loopless 2-connected graph has a neighbour other than any prescribed
vertex** — in particular it has two distinct neighbours, and neither is itself. -/
theorem IsTwoConnected.exists_adj_ne (h : G.IsTwoConnected)
    (hnl : ∀ ⦃g x⦄, ¬ G.IsLoopAt g x) (hv : v ∈ V(G)) (w : α) :
    ∃ x, G.Adj v x ∧ x ≠ w := by
  rcases eq_or_ne v w with rfl | hvw
  · -- Deleting nothing: a walk to any other vertex leaves along a non-loop.
    obtain ⟨z, hz, hzv, -⟩ := h.hasThreeVertices.exists_ne_ne v v
    obtain ⟨T, hT⟩ := h.connected.reaches hv hz
    cases hT with
    | nil => exact absurd rfl hzv
    | @cons _ y _ g _ hl _ => exact ⟨y, ⟨g, hl⟩, fun hh ↦ hnl (hh ▸ hl)⟩
  · -- Deleting `w`: a walk to a third vertex leaves along an edge that survived it.
    obtain ⟨z, hz, hzv, hzw⟩ := h.hasThreeVertices.exists_ne_ne v w
    obtain ⟨T, hT⟩ := (h.deleteVerts_connected' w).reaches
      (mem_deleteVerts_singleton_of_ne hv hvw) (mem_deleteVerts_singleton_of_ne hz hzw)
    cases hT with
    | nil => exact absurd rfl (Ne.symm hzv)
    | @cons _ y _ g _ hl _ =>
      exact ⟨y, ⟨g, hl.mono deleteVerts_le⟩, (mem_deleteVerts_singleton.1 hl.right_mem).2⟩

/-! ## The base cycle

"Take a maximal simple path" is `Graph.exists_longest_path`, already in
`Schoenflies/Graph/Tree.lean` — it is what the three-leaf lemma runs on — so nothing here
rebuilds it. -/

/-- **A path from a vertex back to itself is empty.** The first step would depart from the
vertex the rest of the path arrives at, which the freshness clause forbids. -/
theorem IsPath.eq_nil_of_eq (h : G.IsPath u W u) : W = [] := by
  cases h with
  | nil => rfl
  | cons _ hT hfresh => exact absurd hT.target_mem_walkVertices hfresh

/-- A cycle with at least three vertices — the blueprint's "cycle of length at least three".
The third vertex is named rather than counted, because that is what both consumers want. -/
structure IsLongCycle (G : Graph α β) (e : β) (u v : α) (D : List β) (w : α) : Prop where
  /-- The edge and the detour form a cycle. -/
  isCycle : G.IsCycleThrough e u v D
  /-- The detour visits a third vertex … -/
  mem : w ∈ G.walkVertices u D
  /-- … distinct from the source of the edge … -/
  ne_left : w ≠ u
  /-- … and from its target. -/
  ne_right : w ≠ v

namespace IsLongCycle

variable (h : G.IsLongCycle e u v D w)
include h

theorem isLink : G.IsLink e u v := h.isCycle.isLink

theorem isPath : G.IsPath u D v := h.isCycle.isPath

theorem notMem : e ∉ D := h.isCycle.notMem

/-- The two ends of the edge are distinct: otherwise the detour would be a path from a vertex
to itself, hence empty, and would visit no third vertex. -/
theorem ne : u ≠ v := by
  rintro rfl
  have hnil : D = [] := h.isPath.eq_nil_of_eq
  have hmem := h.mem
  rw [hnil, walkVertices_nil] at hmem
  exact h.ne_left hmem

end IsLongCycle

/-- **"The resulting closed subpath is a cycle of length at least three."** A finite loopless
2-connected graph has a cycle with three distinct vertices.

Take a maximal path `u —W→ v`. Its source `u` has a neighbour `x` other than the vertex `w₀`
the path first steps to (`Graph.IsTwoConnected.exists_adj_ne`), and `x` lies on the path:
otherwise the edge to it could be prepended, contradicting maximality. Cutting the path at `x`
gives a path from `u` to `x` whose first step is still to `w₀`, and the chord closes it into a
cycle through `u`, `w₀` and `x`. The chord is not an edge of that piece: an edge at `u` in the
tail is what the path's freshness clause forbids, and the first edge is not the chord because
their far ends differ. -/
theorem IsTwoConnected.exists_long_cycle [G.Finite] (h : G.IsTwoConnected)
    (hnl : ∀ ⦃g x⦄, ¬ G.IsLoopAt g x) :
    ∃ g u x D w, G.IsLongCycle g u x D w := by
  obtain ⟨p, hp, -⟩ := h.hasThreeVertices
  obtain ⟨u, v, W, hpath, hmax⟩ := exists_longest_path hp
  -- The maximal path is not empty: an edge at its source could otherwise be prepended.
  obtain ⟨f, W', rfl⟩ : ∃ f W', W = f :: W' := by
    cases hW : W with
    | cons f W' => exact ⟨f, W', rfl⟩
    | nil =>
      obtain ⟨y, ⟨g, hl⟩, hyu⟩ := h.exists_adj_ne hnl hpath.left_mem u
      have hle := hmax _ _ _ (IsPath.single hl.symm hyu)
      rw [hW] at hle
      simp at hle
  obtain ⟨w₀, hl₀, hpath', hfresh⟩ : ∃ w₀, G.IsLink f u w₀ ∧ G.IsPath w₀ W' v ∧
      u ∉ G.walkVertices w₀ W' := by
    cases hpath with
    | cons hl hW hfr => exact ⟨_, hl, hW, hfr⟩
  -- A second neighbour of the source, distinct from the vertex the path first steps to.
  obtain ⟨x, ⟨g, hlg⟩, hxw₀⟩ := h.exists_adj_ne hnl hpath.left_mem w₀
  have hxu : x ≠ u := fun hh ↦ hnl (hh ▸ hlg)
  -- It lies on the path: otherwise the chord would prepend to it.
  have hxW : x ∈ G.walkVertices u (f :: W') := by
    by_contra hx
    have hle := hmax _ _ _ (IsPath.cons hlg.symm hpath hx)
    simp at hle
  obtain ⟨W₁, W₂, hsplit, h₁, -, -⟩ := hpath.split hxW
  have hW₁sub : W₁ ⊆ f :: W' := hsplit ▸ List.subset_append_left _ _
  -- The chord is not an edge of the piece: not the first edge, and not one further along.
  have hgW₁ : g ∉ W₁ := by
    intro hg
    rcases List.mem_cons.1 (hW₁sub hg) with rfl | hg'
    · exact hxw₀ (hlg.right_unique hl₀)
    · exact hfresh (mem_walkVertices_of_mem_covered ⟨g, hg', hlg.inc_left⟩)
  -- The piece starts with the first edge, so it visits the vertex the path first stepped to.
  have hfW₁ : f ∈ W₁ := by
    rcases W₁ with _ | ⟨a, T⟩
    · exact absurd h₁.isWalk.eq_of_nil (Ne.symm hxu)
    · obtain ⟨rfl, -⟩ : f = a ∧ W' = T ++ W₂ := by simpa using hsplit
      exact List.mem_cons_self
  exact ⟨g, u, x, W₁, w₀, ⟨hlg, h₁, hgW₁⟩,
    mem_walkVertices_of_mem_covered ⟨f, hfW₁, hl₀.inc_right⟩,
    fun hh ↦ hnl (hh ▸ hl₀), Ne.symm hxw₀⟩

/-! ## The cycle as a subgraph, and its 2-connectivity

`Graph.IsTwoConnected.ear_decomposition` starts from a 2-connected subgraph. The subgraph the
blueprint starts from is the base cycle, and this section builds it and proves it 2-connected.
This is the one place where "length at least three" is used: a two-vertex cycle is a
`Graph.banana`, and `Graph.not_isTwoConnected_banana` says it is not 2-connected. -/

/-- **A path graph grows with its edge list.** General, and not in
`Schoenflies/Graph/PathGraph.lean`; the integrator may want to hoist it. -/
theorem pathGraphOf_mono (h : W ⊆ D) : G.pathGraphOf u W ≤ G.pathGraphOf u D where
  vertexSet_mono := by
    simpa only [pathGraphOf_vertexSet] using walkVertices_mono (u := u) h
  isLink_mono := by
    intro f x y hl
    obtain ⟨hf, hxy, hx, hy⟩ := pathGraphOf_isLink.1 hl
    exact pathGraphOf_isLink.2
      ⟨h hf, hxy, walkVertices_mono h hx, walkVertices_mono h hy⟩

/-- The subgraph of `G` drawn by a cycle: the detour followed by the edge, as a closed walk.
Exported as the object rather than hidden behind an existential — the consumer of
`lem:face-cycles` needs the graph itself, to feed it to the ear decomposition. -/
def cycleGraph (G : Graph α β) (u : α) (e : β) (D : List β) : Graph α β :=
  G.pathGraphOf u (D ++ [e])

/-- The detour spans a path subgraph of the cycle. -/
theorem pathGraphOf_le_cycleGraph : G.pathGraphOf u D ≤ G.cycleGraph u e D :=
  pathGraphOf_mono (List.subset_append_left _ _)

namespace IsCycleThrough

variable (hc : G.IsCycleThrough e u v D)
include hc

/-- Going round: the detour and then the edge is a closed walk at the source. -/
theorem isWalk_round : G.IsWalk u (D ++ [e]) u :=
  hc.isPath.isWalk.append (IsWalk.single hc.isLink.symm)

/-- Closing the cycle adds no vertex: both ends of the edge are already on the detour. -/
theorem walkVertices_round : G.walkVertices u (D ++ [e]) = G.walkVertices u D := by
  refine Set.Subset.antisymm (fun y hy ↦ ?_) (walkVertices_mono (List.subset_append_left _ _))
  rcases mem_walkVertices_iff.1 hy with rfl | hcov
  · exact mem_walkVertices_self
  rw [coveredVertices_append] at hcov
  rcases hcov with hcov | ⟨g, hg, hinc⟩
  · exact mem_walkVertices_of_mem_covered hcov
  obtain rfl : g = e := by simpa using hg
  rcases hinc.eq_or_eq_of_isLink hc.isLink with rfl | rfl
  · exact mem_walkVertices_self
  · exact hc.isPath.target_mem_walkVertices

@[simp]
theorem cycleGraph_vertexSet : V(G.cycleGraph u e D) = G.walkVertices u D := by
  rw [cycleGraph, pathGraphOf_vertexSet, hc.walkVertices_round]

theorem cycleGraph_le : G.cycleGraph u e D ≤ G := pathGraphOf_le hc.isWalk_round

theorem cycleGraph_edgeSet : E(G.cycleGraph u e D) = {f | f ∈ D ++ [e]} :=
  pathGraphOf_edgeSet hc.isWalk_round

theorem left_mem_cycleGraph : u ∈ V(G.cycleGraph u e D) := by
  rw [hc.cycleGraph_vertexSet]; exact mem_walkVertices_self

theorem right_mem_cycleGraph : v ∈ V(G.cycleGraph u e D) := by
  rw [hc.cycleGraph_vertexSet]; exact hc.isPath.target_mem_walkVertices

/-- The edge of the cycle really is an edge of the cycle graph, joining the same two ends. -/
theorem cycleGraph_isLink : (G.cycleGraph u e D).IsLink e u v :=
  pathGraphOf_isLink.2 ⟨by simp, hc.isLink,
    hc.walkVertices_round ▸ mem_walkVertices_self,
    hc.walkVertices_round ▸ hc.isPath.target_mem_walkVertices⟩

/-- The cycle graph is connected: every vertex it has is visited by the detour, and the
detour's own prefix runs there from the source. -/
theorem cycleGraph_connected : (G.cycleGraph u e D).Connected := by
  refine Connected.of_hub hc.left_mem_cycleGraph fun x hx ↦ ?_
  rw [hc.cycleGraph_vertexSet] at hx
  obtain ⟨W₁, W₂, hcat, h₁, -, -⟩ := hc.isPath.split hx
  refine ⟨W₁, h₁.isWalk.anti hc.cycleGraph_le hc.left_mem_cycleGraph fun g hg ↦ ?_⟩
  rw [hc.cycleGraph_edgeSet]
  exact List.mem_append_left _ (hcat ▸ List.mem_append_left _ hg)

end IsCycleThrough

namespace IsLongCycle

variable (h : G.IsLongCycle e u v D w)
include h

theorem mem_cycleGraph : w ∈ V(G.cycleGraph u e D) := by
  rw [h.isCycle.cycleGraph_vertexSet]; exact h.mem

/-- **A cycle with three vertices is 2-connected**, which is what
`Graph.IsTwoConnected.ear_decomposition` asks of its starting subgraph.

Delete a vertex `c`. One of the two ends of the cycle's edge survives, and it is the hub:
every remaining vertex reaches an end of the *detour* inside the detour
(`Graph.IsPathGraph.reaches_an_end`), an end which — having been reached after the deletion —
survived it too, so the cycle's edge is still there to carry it the rest of the way. -/
theorem isTwoConnected : (G.cycleGraph u e D).IsTwoConnected where
  hasThreeVertices :=
    ⟨u, h.isCycle.left_mem_cycleGraph, v, h.isCycle.right_mem_cycleGraph,
      w, h.mem_cycleGraph, h.ne, Ne.symm h.ne_left, Ne.symm h.ne_right⟩
  connected := h.isCycle.cycleGraph_connected
  deleteVerts_connected := by
    intro c _
    set Kc := G.cycleGraph u e D with hKc
    set Pc := G.pathGraphOf u D with hPc
    have hPK : Pc.deleteVerts {c} ≤ Kc.deleteVerts {c} :=
      deleteVerts_mono pathGraphOf_le_cycleGraph _
    have hPpath : Pc.IsPathGraph u D v := h.isPath.isPathGraph_pathGraphOf
    -- The hub is whichever end of the cycle's edge survived; the argument is symmetric in
    -- the two, so it is done once for a named pair and applied twice.
    have main : ∀ a b : α, Kc.IsLink e a b → a ≠ c →
        (∀ x ∈ V(Kc), x ≠ c →
          (Pc.deleteVerts {c}).Reaches x a ∨ (Pc.deleteVerts {c}).Reaches x b) →
        (Kc.deleteVerts {c}).Connected := by
      intro a b hab hac hends
      refine Connected.of_hub (mem_deleteVerts_singleton_of_ne hab.left_mem hac) fun x hx ↦ ?_
      rw [vertexSet_deleteVerts] at hx
      obtain ⟨hxK, hxc⟩ := hx
      have hxc' : x ≠ c := by simpa using hxc
      rcases hends x hxK hxc' with hr | hr
      · exact (hr.mono hPK).symm
      · -- The far end was reached, so it survived; the cycle's edge joins it to the hub.
        have hbc : b ≠ c := (mem_deleteVerts_singleton.1 (hr.mono hPK).right_mem).2
        have hedge : (Kc.deleteVerts {c}).Reaches b a :=
          ⟨[e], IsWalk.single ((deleteVerts_isLink _ _).2 ⟨hab.symm, by simpa using hbc,
            by simpa using hac⟩)⟩
        exact ((hr.mono hPK).trans hedge).symm
    have hV : ∀ x ∈ V(Kc), x ∈ V(Pc) := fun x hx ↦ by
      rw [hKc, h.isCycle.cycleGraph_vertexSet] at hx; exact hx
    by_cases hcu : u = c
    · -- The source is gone, so the target is the hub.
      refine main v u h.isCycle.cycleGraph_isLink.symm (fun hh ↦ h.ne (hh.trans hcu.symm).symm)
        fun x hx hxc ↦ (hPpath.reaches_an_end (hV x hx) hxc).symm
    · exact main u v h.isCycle.cycleGraph_isLink hcu
        fun x hx hxc ↦ hPpath.reaches_an_end (hV x hx) hxc

end IsLongCycle


/-- A machine check that the two halves fit: the base cycle really is a legal starting point
for `Graph.IsTwoConnected.ear_decomposition`, so a consumer that can do the base case on
`G.cycleGraph u e D` and the ear step gets the conclusion for `G`. Nothing but the two
theorems is used. -/
example {motive : Graph α β → Prop} [G.Finite] (hG : G.IsTwoConnected)
    (hnl : ∀ ⦃g x⦄, ¬ G.IsLoopAt g x)
    (base : ∀ (e : β) (u v : α) (D : List β) (w : α), G.IsLongCycle e u v D w →
      motive (G.cycleGraph u e D))
    (step : ∀ (B : Graph α β) (a b : α) (D : List β), B.IsTwoConnected → B ≤ G → motive B →
      G.IsPath a D b → a ≠ b → a ∈ V(B) → b ∈ V(B) →
      (∀ y ∈ G.walkVertices a D, y ≠ a → y ≠ b → y ∉ V(B)) →
      motive (B.union (G.pathGraphOf a D))) :
    motive G := by
  obtain ⟨e, u, v, D, w, hcyc⟩ := hG.exists_long_cycle hnl
  exact hG.ear_decomposition hnl hcyc.isTwoConnected hcyc.isCycle.cycleGraph_le
    (base e u v D w hcyc)
    fun B a b D' hB _ hBG hmot hpath hab ha hb hint ↦
      step B a b D' hB hBG hmot hpath hab ha hb hint

/-! ## An ear that is not new

`Graph.IsTwoConnected.ear_decomposition` hands its step the ear's path but **not** the clause
`∀ g ∈ D, g ∉ E(B)` that `Graph.IsTwoConnected.relative_ear_exists` proves and that
`Graph.IsTwoConnected.relative_grows_by_ear` drops. A *geometric* consumer needs it: the ear's
drawing has to miss the drawing of the current subgraph, and an edge shared with `B` would sit
right on it.

It is recoverable, and this section recovers it. An edge of the ear that `B` already has must
join the ear's two ends; the ear is then that single edge, and the enlarged graph is the old
one, so the step has nothing to prove. The integrator may prefer to add the clause to
`relative_grows_by_ear` and to `ear_decomposition` instead — that is the better fix, and it
makes this section unnecessary. -/

/-- **An edge of a path incident to its source is the path's first edge**, in the form that
decomposes the path — `Graph.IsPath.eq_head_of_inc_source` says the same about a list already
known to be a cons, and is what does the work here. -/
theorem IsPath.eq_cons_of_inc_left (h : G.IsPath u D v) (hg : g ∈ D) (hinc : G.Inc g u) :
    ∃ w T, D = g :: T ∧ G.IsLink g u w ∧ G.IsPath w T v := by
  cases D with
  | nil => simp at hg
  | cons a T =>
    obtain rfl : g = a := h.eq_head_of_inc_source hg hinc
    cases h with
    | cons hl hT _ => exact ⟨_, T, rfl, hl, hT⟩

/-- **An edge of an ear that the subgraph already has is the whole ear.** Both ends of such an
edge lie in the subgraph, so the ear's freshness clause makes them the ear's own two ends; the
edge is then the ear's first edge and its far end is the ear's target, so nothing follows it.
-/
theorem IsPath.eq_singleton_of_edge_mem (hBG : B ≤ G) (hpath : G.IsPath u D v) (huv : u ≠ v)
    (hint : ∀ y ∈ G.walkVertices u D, y ≠ u → y ≠ v → y ∉ V(B))
    (hg : g ∈ D) (hgB : g ∈ E(B)) : D = [g] ∧ G.IsLink g u v := by
  -- Both ends of the edge lie in the subgraph, so both are ends of the path.
  have hends : ∀ y, G.Inc g y → y = u ∨ y = v := by
    intro y hy
    by_contra hcon
    push Not at hcon
    exact hint y (mem_walkVertices_of_mem_covered ⟨g, hg, hy⟩) hcon.1 hcon.2
      (mem_vertexSet_of_inc_of_mem_edgeSet hBG hgB hy)
  -- The edge is not a loop, so its two ends are exactly the two ends of the path.
  obtain ⟨p, q, hpq⟩ := exists_isLink_of_mem_edgeSet (hpath.edge_mem hg)
  have hpqne : p ≠ q := by rintro rfl; exact hpath.not_isLoopAt hg p hpq
  have hincu : G.Inc g u := by
    rcases hends p hpq.inc_left with rfl | rfl
    · exact hpq.inc_left
    · rcases hends q hpq.inc_right with rfl | rfl
      · exact hpq.inc_right
      · exact absurd rfl hpqne
  -- So it is the path's first edge, and its far end is the path's target.
  obtain ⟨w, T, rfl, hl, hT⟩ := hpath.eq_cons_of_inc_left hg hincu
  have hwv : w = v := by
    rcases hends w hl.inc_right with rfl | hh
    · exact absurd hl (hpath.not_isLoopAt List.mem_cons_self _)
    · exact hh
  subst hwv
  exact ⟨by rw [hT.eq_nil_of_eq], hl⟩

/-- **Either every edge of the ear is new, or the ear changes nothing.** The disjunction the
step of `Graph.IsTwoConnected.ear_decomposition` has to open before it can do any geometry. -/
theorem ear_edges_notMem_or_union_eq (hBG : B ≤ G) (hpath : G.IsPath u D v) (huv : u ≠ v)
    (hu : u ∈ V(B)) (hv : v ∈ V(B))
    (hint : ∀ y ∈ G.walkVertices u D, y ≠ u → y ≠ v → y ∉ V(B)) :
    (∀ g ∈ D, g ∉ E(B)) ∨ B.union (G.pathGraphOf u D) = B := by
  by_cases hall : ∀ g ∈ D, g ∉ E(B)
  · exact Or.inl hall
  refine Or.inr ?_
  push Not at hall
  obtain ⟨g, hg, hgB⟩ := hall
  obtain ⟨rfl, hl⟩ := hpath.eq_singleton_of_edge_mem hBG huv hint hg hgB
  -- The ear is a single edge the subgraph already carries, joining two of its own vertices.
  refine le_antisymm (union_le le_rfl ?_) (left_le_union _ _)
  refine ⟨fun y hy ↦ ?_, fun f x y hf ↦ ?_⟩
  · rcases mem_walkVertices_iff.1 (pathGraphOf_vertexSet ▸ hy) with rfl | ⟨f, hf, hinc⟩
    · exact hu
    · obtain rfl : f = g := by simpa using hf
      rcases hinc.eq_or_eq_of_isLink hl with rfl | rfl
      exacts [hu, hv]
  · obtain ⟨hfg, hxy, -, -⟩ := pathGraphOf_isLink.1 hf
    obtain rfl : f = g := by simpa using hfg
    exact (hBG.isLink_iff hgB).2 hxy

/-! ## The faces of a graph that grows

Adding an ear removes the ear's own point set from the exterior and changes nothing else. That
is the whole of "all other faces are unchanged", and the half of "its interior is connected and
disjoint from the current graph, so it lies in one current face `F`" that is pure topology. -/

section Plane

open Schoenflies

variable {β : Type*} {G B P : Graph Plane β} {drawing : β → ℝ → Plane} {z a b : Plane}
  {S : Set Plane} {D : List β}

/-- What a union of two plane graphs occupies is what the two of them occupy. -/
@[simp]
theorem pointSet_union (B P : Graph Plane β) (drawing : β → ℝ → Plane) :
    pointSet (B.union P) drawing = pointSet B drawing ∪ pointSet P drawing := by
  simp only [pointSet, vertexSet_union, edgeSet_union, Set.biUnion_union]
  ext w
  simp only [Set.mem_union]
  tauto

/-- Adding a graph removes exactly its own point set from the exterior. -/
theorem exterior_union (B P : Graph Plane β) (drawing : β → ℝ → Plane) :
    exterior (B.union P) drawing = exterior B drawing \ pointSet P drawing := by
  rw [exterior, exterior, pointSet_union, Set.compl_union]
  rfl

/-- A face of the enlarged graph lies inside a face of the old one. -/
theorem face_union_subset : face (B.union P) drawing z ⊆ face B drawing z := by
  by_cases hz : z ∈ exterior (B.union P) drawing
  · refine IsPreconnected.subset_connectedComponentIn isPreconnected_connectedComponentIn
      (mem_face hz) fun w hw ↦ ?_
    exact ((exterior_union B P drawing) ▸ face_subset_exterior _ _ _ hw).1
  · rw [face, connectedComponentIn_eq_empty hz]
    exact Set.empty_subset _

/-- **"All other faces are unchanged."** A face the ear does not touch survives the ear. -/
theorem face_union_eq_of_disjoint (hz : z ∈ exterior B drawing)
    (hdis : Disjoint (face B drawing z) (pointSet P drawing)) :
    face (B.union P) drawing z = face B drawing z := by
  refine Set.Subset.antisymm face_union_subset ?_
  refine IsPreconnected.subset_connectedComponentIn isPreconnected_connectedComponentIn
    (mem_face hz) fun w hw ↦ ?_
  rw [exterior_union]
  exact ⟨face_subset_exterior _ _ _ hw, fun hwP ↦ Set.disjoint_left.1 hdis hw hwP⟩

/-- **"Its interior is connected and disjoint from the current graph, so it lies in one current
face."** The topological half: a nonempty preconnected subset of the exterior lies in one
face. -/
theorem exists_face_of_isPreconnected (hS : IsPreconnected S) (hSne : S.Nonempty)
    (hsub : S ⊆ exterior B drawing) :
    ∃ z ∈ exterior B drawing, S ⊆ face B drawing z := by
  obtain ⟨z, hz⟩ := hSne
  exact ⟨z, hsub hz, hS.subset_connectedComponentIn hz hsub⟩

/-! ### The ear lies in one face

The blueprint's *"its interior is connected and disjoint from the current graph, so it lies in
one current face `F`"*, in full. -/

/- "An arc without its two endpoints is connected" is
`Schoenflies.IsArcBetween.isConnected_diff`, now in `Schoenflies/Subarc.lean`. -/

/-- **The ear's realisation meets the drawing of the current subgraph only in the ear's two
ends.** Two cases, and both come down to the ear's freshness clause: a point of the ear on a
*vertex* of `B` is an end of the edge of the ear it lies on
(`Graph.IsDrawing.vertex_mem_edgeArc`), and a point of the ear on an *edge* of `B` is a vertex
incident with both (`Graph.IsDrawing.edge_inter`) — the two edges being distinct because no
edge of the ear belongs to `B`. Either way the point is a vertex of `B` that the ear visits,
which the freshness clause makes one of the ear's two ends. -/
theorem IsDrawing.edgesCover_inter_pointSet (hG : IsDrawing G drawing) (hBG : B ≤ G)
    (hpath : G.IsPath a D b)
    (hint : ∀ y ∈ G.walkVertices a D, y ≠ a → y ≠ b → y ∉ V(B))
    (hnew : ∀ g ∈ D, g ∉ E(B)) :
    edgesCover drawing D ∩ pointSet B drawing ⊆ {a, b} := by
  -- A vertex of `B` that an edge of the ear is incident with is one of the ear's two ends.
  have key : ∀ p, (∃ f ∈ D, G.Inc f p) → p ∈ V(B) → p = a ∨ p = b := by
    rintro p ⟨f, hf, hinc⟩ hpB
    by_contra hcon
    push Not at hcon
    exact hint p (mem_walkVertices_of_mem_covered ⟨f, hf, hinc⟩) hcon.1 hcon.2 hpB
  rintro p ⟨hpD, hpB⟩
  obtain ⟨f, hf, hpf⟩ := mem_edgesCover_iff.1 hpD
  have hfG : f ∈ E(G) := hpath.edge_mem hf
  rcases hpB with hpV | hpE
  · obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet hfG
    have hinc : G.Inc f p := by
      rcases hG.vertex_mem_edgeArc hxy (hBG.vertexSet_mono hpV) hpf with rfl | rfl
      exacts [hxy.inc_left, hxy.inc_right]
    exact key p ⟨f, hf, hinc⟩ hpV
  · simp only [Set.mem_iUnion, exists_prop] at hpE
    obtain ⟨g, hgB, hpg⟩ := hpE
    have hfg : f ≠ g := fun hh ↦ hnew f hf (hh ▸ hgB)
    obtain ⟨-, hincf, hincg⟩ := hG.edge_inter hfG (hBG.edgeSet_mono hgB) hfg hpf hpg
    exact key p ⟨f, hf, hincf⟩ (mem_vertexSet_of_inc_of_mem_edgeSet hBG hgB hincg)

/-- **"Its interior is connected and disjoint from the current graph, so it lies in one current
face `F`."** The ear's realisation without its two ends is an arc's interior, hence connected,
and it misses the drawing of `B` altogether, so it lies in a single face. -/
theorem IsDrawing.exists_face_of_ear (hG : IsDrawing G drawing) (hBG : B ≤ G)
    (hpath : G.IsPath a D b) (hab : a ≠ b)
    (hint : ∀ y ∈ G.walkVertices a D, y ≠ a → y ≠ b → y ∉ V(B))
    (hnew : ∀ g ∈ D, g ∉ E(B)) :
    ∃ z ∈ exterior B drawing, edgesCover drawing D \ {a, b} ⊆ face B drawing z := by
  have harc : IsArcBetween (edgesCover drawing D) a b :=
    hG.path_isArcBetween hpath (hpath.ne_nil hab)
  have hconn := harc.isConnected_diff
  refine exists_face_of_isPreconnected hconn.isPreconnected hconn.nonempty fun w hw hwB ↦ ?_
  exact hw.2 (hG.edgesCover_inter_pointSet hBG hpath hint hnew ⟨hw.1, hwB⟩)

/-! ### A subgraph of a plane graph is a plane graph

The induction speaks of the faces of the *current* subgraph, so every step needs the current
subgraph to be a plane graph in its own right. Nothing has to be redrawn: the same drawing
serves. General, and not in `Schoenflies/Graph/Drawing.lean`; the integrator may want to hoist
it. -/

/-- **A subgraph of a plane graph is a plane graph**, with the same drawing. -/
theorem IsDrawing.mono (hG : IsDrawing G drawing) (hBG : B ≤ G) : IsDrawing B drawing where
  edge_param := fun e he ↦ by
    obtain ⟨hc, hi, hl⟩ := hG.edge_param (hBG.edgeSet_mono he)
    exact ⟨hc, hi, (hBG.isLink_iff he).2 hl⟩
  vertex_mem_edgeArc := fun _ _ _ _ hl hv hmem ↦
    hG.vertex_mem_edgeArc (hl.mono hBG) (hBG.vertexSet_mono hv) hmem
  edge_inter := fun e f he hf hef p hpe hpf ↦ by
    obtain ⟨-, hince, hincf⟩ :=
      hG.edge_inter (hBG.edgeSet_mono he) (hBG.edgeSet_mono hf) hef hpe hpf
    obtain ⟨y, hy⟩ := hince
    obtain ⟨y', hy'⟩ := hincf
    exact ⟨mem_vertexSet_of_inc_of_mem_edgeSet hBG he ⟨y, hy⟩,
      ⟨y, (hBG.isLink_iff he).2 hy⟩, ⟨y', (hBG.isLink_iff hf).2 hy'⟩⟩

/-! ### The ear's ends lie on the boundary of the face its interior lies in -/

/- "An endpoint of an arc is a limit of the arc's interior" is
`Schoenflies.IsArcBetween.left_mem_closure_diff` / `…right_mem_closure_diff`, hoisted into
`Schoenflies/Subarc.lean` alongside `…isConnected_diff`. This module had its own copy, with the
same statement as the one in `Schoenflies/AlternatingCrosscuts.lean`; the two modules do not
import each other, so the build accepted both. -/

/-- **"The ear's two endpoints are limits of its interior, which lies in `F`, so they lie on
`∂F`."** This is the hypothesis `thm:polygonal-crosscut` needs of a crosscut: its two ends are
on the boundary curve of the region it cuts. -/
theorem IsDrawing.ends_mem_frontier_face (hG : IsDrawing G drawing)
    (hopen : IsOpen (face B drawing z)) (hpath : G.IsPath a D b) (hab : a ≠ b)
    (ha : a ∈ V(B)) (hb : b ∈ V(B))
    (hsub : edgesCover drawing D \ {a, b} ⊆ face B drawing z) :
    a ∈ frontier (face B drawing z) ∧ b ∈ frontier (face B drawing z) := by
  have harc : IsArcBetween (edgesCover drawing D) a b :=
    hG.path_isArcBetween hpath (hpath.ne_nil hab)
  have hnot : ∀ y ∈ V(B), y ∉ face B drawing z := fun y hy hyf ↦
    face_subset_exterior _ _ _ hyf (vertexSet_subset_pointSet hy)
  refine ⟨⟨closure_mono hsub harc.left_mem_closure_diff, ?_⟩,
    ⟨closure_mono hsub harc.right_mem_closure_diff, ?_⟩⟩
  · rw [hopen.interior_eq]; exact hnot a ha
  · rw [hopen.interior_eq]; exact hnot b hb

end Plane

end Graph

end

-- Schoenflies.Graph.Redrawing
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/






/-!
# The polygonal redrawing of a finite plane graph

Bricks B7 and B8 of `lem:polygonal-redrawing`, and the headline theorem: every finite plane
graph is drawn again, on the same abstract graph and the same vertices, with polygonal edges.
Since the vertices of a plane graph *are* plane points and the redrawing leaves them where
they are, the blueprint's "isomorphic plane drawing" is the identity isomorphism, and no
`Graph.IsIsomorphism` is built or needed.

## Three things the design did not have, and this module supplies

**Simple polygonal paths.** `Graph.IsDrawing.edge_param` asks for an *injective*
parametrisation, and brick B6 delivers only a `poly` vertex list, which may cross itself. The
blueprint's Lemma 1.1 makes the path simple "by subdividing at self-intersections and taking a
simple path in the resulting finite graph"; `Schoenflies/PolyPath.lean` deferred that half, and
without it brick B8 cannot discharge the drawing condition at all. `IsArcList` and
`PolyReaches.exists_arcList` supply it, by an induction over the inductive relation rather than
by an overlay graph: at each `step` the new segment is run *backwards* from its far end and
stopped the first time it meets the polygon already built, and the old path is truncated
there. That needs no plane geometry beyond `exists_first_mem_Icc`, and in particular no
connectivity theorem for the overlay graph.

**The contact point is on the frame.** `Graph.IsDrawing.exists_core` states that the core meets
the square about a vertex in exactly one point, but not that this point is on the square's
boundary — and if it were interior the core would not lie in the plane minus the open squares,
which is the carrier brick B5 speaks about, nor would the radial segment from the vertex reach
it. `Plane.supDist_eq_of_inter_eq_singleton` closes the gap by connectedness: an interior
contact point would make the core's trace on the square a nonempty proper clopen piece.

**Radial arithmetic.** That two radials of one square meet only at the centre, and that a
radial meets the plane minus the open squares only at its far end, are both the statement that
the sup distance to the centre is a faithful coordinate along a radius
(`Plane.supDist_lt_of_mem_segment`, `Plane.radial_meet`). These are the "distinct radials in
one square meet only at `v`" and "radials meet the replacement paths only at the designated
boundary points" of brick B8's design, and neither is free.

## Blueprint

Bricks B7 and B8 of `lem:polygonal-redrawing` (H6), and the lemma itself.

* `Plane.supNorm_smul`, `Plane.supDist_add_smul`, `Plane.supDist_lt_of_mem_segment`,
  `Plane.segment_subset_closedSquare`, `Plane.radial_meet` — the radial segments of brick B8.
* `Plane.supDist_eq_of_inter_eq_singleton` — a core's contact point lies on the frame of its
  square; the missing clause of brick B4.
* `lastP`, `poly_snoc`, `IsArcList` — a **simple** polygonal path, in the `u :: t`
  presentation that keeps every statement free of dependent nonemptiness proofs.
* `isArcBetween_poly` — the carrier of a simple polygonal path is an arc between its ends.
* `IsArcList.truncate`, `IsArcList.snoc` — cutting one at any of its points, and extending one
  by a segment that touches it only at its last vertex.
* `PolyReaches.exists_arcList` — **every polygonal path contains a simple one**; the deferred
  half of Lemma 1.1.
* `Graph.polygonal_redrawing` — `lem:polygonal-redrawing`, with bricks B7 and B8 inside its
  proof: the `ε` making the tubes about the cores pairwise disjoint, the component `U e` of
  the core inside its tube, and the assembly of radial, replacement path and radial.
-/

open Metric Set unitInterval
open scoped Graph

namespace Schoenflies

/-! ### Radial segments in a square

A segment from the centre of a square to a point of its boundary frame leaves the open square
only at its far end, and two such segments in one square meet only at the centre. Those two
facts are the whole of the "radials" half of brick B8, and both are statements about the sup
distance scaling along a segment. -/

namespace Plane

theorem supNorm_smul (a : ℝ) (x : Plane) : supNorm (a • x) = |a| * supNorm x := by
  have h0 : (a • x) 0 = a * x 0 := by simp
  have h1 : (a • x) 1 = a * x 1 := by simp
  simp only [supNorm, h0, h1, abs_mul]
  exact (mul_max_of_nonneg _ _ (abs_nonneg a)).symm

theorem supDist_add_smul (c u : Plane) (t : ℝ) : supDist (c + t • u) c = |t| * supNorm u := by
  have h : c + t • u - c = t • u := by abel
  rw [supDist, h, supNorm_smul]

/-- Everything on the segment from `c` to `p` except `p` itself is strictly nearer to `c` than
`p` is, in the sup metric. This is why a radial segment meets the frame of its square only at
its far end. -/
theorem supDist_lt_of_mem_segment {c p x : Plane} (hpc : 0 < supDist p c)
    (hx : x ∈ segment ℝ c p) (hne : x ≠ p) : supDist x c < supDist p c := by
  rw [segment_eq_image' ℝ c p] at hx
  obtain ⟨t, ht, hxt⟩ := hx
  have hxt' : c + t • (p - c) = x := hxt
  have hval : supDist x c = t * supDist p c := by
    rw [← hxt', supDist_add_smul, abs_of_nonneg ht.1]; rfl
  have ht1 : t < 1 := by
    rcases eq_or_lt_of_le ht.2 with heq | h
    · refine absurd ?_ hne
      rw [← hxt', heq]
      module
    · exact h
  rw [hval]
  nlinarith

/-- A radial segment stays inside its square. -/
theorem openSquare_subset_closedSquare (c : Plane) (r : ℝ) :
    openSquare c r ⊆ closedSquare c r := fun x hx => show supDist x c ≤ r from le_of_lt hx

theorem segment_subset_closedSquare {c p : Plane} {r : ℝ} (hr : 0 ≤ r)
    (hpc : supDist p c ≤ r) : segment ℝ c p ⊆ closedSquare c r :=
  (convex_closedSquare c r).segment_subset (mem_closedSquare_self c hr) hpc

/-- **Two radials meet only at the centre.** Two segments from the centres of two squares of a
common radius `r` to points of their frames meet only where they can: if the centres are
distinct the squares are disjoint, and if they agree the two far ends are pinned by the sup
distance, which is injective along a radius. -/
theorem radial_meet {c c' p p' z : Plane} {r : ℝ} (hr : 0 < r) (hp : supDist p c = r)
    (hp' : supDist p' c' = r) (hpp' : p ≠ p')
    (hdisj : c ≠ c' → Disjoint (closedSquare c r) (closedSquare c' r))
    (hz : z ∈ segment ℝ c p) (hz' : z ∈ segment ℝ c' p') : z = c := by
  rcases eq_or_ne c c' with rfl | hcc'
  · -- One square: the two representations of `z` have the same parameter, which must be `0`.
    rw [segment_eq_image' ℝ c p] at hz
    rw [segment_eq_image' ℝ c p'] at hz'
    obtain ⟨t, ht, hzt⟩ := hz
    obtain ⟨s, hs, hzs⟩ := hz'
    have hzt' : c + t • (p - c) = z := hzt
    have hzs' : c + s • (p' - c) = z := hzs
    have h₁ : supDist z c = t * r := by
      rw [← hzt', supDist_add_smul, abs_of_nonneg ht.1, ← hp]; rfl
    have h₂ : supDist z c = s * r := by
      rw [← hzs', supDist_add_smul, abs_of_nonneg hs.1, ← hp']; rfl
    have hEq : t = s := mul_right_cancel₀ hr.ne' (h₁.symm.trans h₂)
    subst hEq
    have hsmul : t • (p - c) = t • (p' - c) := add_left_cancel (hzt'.trans hzs'.symm)
    have hkey : t • (p - p') = 0 := by linear_combination (norm := module) hsmul
    rcases smul_eq_zero.1 hkey with ht0 | hpp
    · rw [← hzt', ht0]; module
    · exact absurd (sub_eq_zero.1 hpp) hpp'
  · exact absurd (Set.disjoint_left.1 (hdisj hcc')
      (segment_subset_closedSquare hr.le hp.le hz)
      (segment_subset_closedSquare hr.le hp'.le hz')) not_false

end Plane

/-! ### Simple polygonal paths

`poly vs` is the carrier of a vertex list, and a general vertex list crosses itself. The
drawing condition of a plane graph asks for an *injective* parametrisation, so what brick B8
needs is a vertex list whose carrier is an **arc**. `IsArcList` is exactly the condition that
makes the concatenation of `Schoenflies/Concatenate.lean` apply at every step: consecutive
vertices differ, and each segment meets the rest of the polygon only at the vertex they
share.

The work of this section is `PolyReaches.exists_arcList`: *any* polygonal path inside a set
contains a simple one with the same ends. That is the half of the blueprint's Lemma 1.1 which
`Schoenflies/PolyPath.lean` deferred, and without it nothing downstream can discharge
`Graph.IsDrawing`. The induction is over the inductive relation `PolyReaches`, and the step
takes the *first* point at which the new segment, run backwards from its far end, meets the
polygon already built, truncates there and appends. -/

/-- The last vertex of a nonempty vertex list, with the nonemptiness discharged by the
`cons`. Carrying the list in the form `u :: t` removes every dependent proof argument from
the statements below. -/
def lastP (u : Plane) (t : List Plane) : Plane := (u :: t).getLast (List.cons_ne_nil u t)

@[simp] theorem lastP_nil (u : Plane) : lastP u [] = u := rfl

@[simp] theorem lastP_cons (u v : Plane) (t : List Plane) : lastP u (v :: t) = lastP v t :=
  List.getLast_cons (List.cons_ne_nil v t)

theorem lastP_append : ∀ (u : Plane) (t : List Plane) (z : Plane), lastP u (t ++ [z]) = z
  | _, [], _ => rfl
  | u, v :: t, z => by
    rw [List.cons_append, lastP_cons, lastP_append v t z]

theorem lastP_mem_poly (u : Plane) (t : List Plane) : lastP u t ∈ poly (u :: t) :=
  getLast_mem_poly (List.cons_ne_nil u t)

/-- Appending one vertex, in the `u :: t` presentation. -/
theorem poly_snoc (u : Plane) (t : List Plane) (z : Plane) :
    poly (u :: (t ++ [z])) = poly (u :: t) ∪ segment ℝ (lastP u t) z := by
  rw [← List.cons_append, poly_concat (List.cons_ne_nil u t) z]
  rfl

/-- A **simple** polygonal path: consecutive vertices are distinct, and each segment meets the
rest of the polygon exactly in the vertex where they are joined. That is precisely the
hypothesis `Schoenflies.IsArcBetween.concatenate` asks for, one step at a time. -/
def IsArcList : List Plane → Prop
  | [] => True
  | [_] => True
  | u :: v :: rest => u ≠ v ∧ segment ℝ u v ∩ poly (v :: rest) = {v} ∧ IsArcList (v :: rest)

@[simp] theorem isArcList_nil : IsArcList [] := trivial

@[simp] theorem isArcList_singleton (v : Plane) : IsArcList [v] := trivial

theorem isArcList_cons_cons {u v : Plane} {rest : List Plane} :
    IsArcList (u :: v :: rest) ↔
      u ≠ v ∧ segment ℝ u v ∩ poly (v :: rest) = {v} ∧ IsArcList (v :: rest) := Iff.rfl

/-- The carrier of a simple polygonal path is an arc between its ends. The induction glues one
segment at a time with `Schoenflies.IsArcBetween.concatenate`; the meeting hypothesis is the
second clause of `IsArcList`. -/
theorem isArcBetween_poly : ∀ (u v : Plane) (rest : List Plane), IsArcList (u :: v :: rest) →
    IsArcBetween (poly (u :: v :: rest)) u (lastP v rest)
  | u, v, [], h => by
    rw [poly_cons_cons, poly_singleton]
    have : segment ℝ u v ∪ {v} = segment ℝ u v :=
      union_eq_self_of_subset_right (singleton_subset_iff.2 (right_mem_segment ℝ u v))
    rw [this]
    exact isArcBetween_segment h.1
  | u, v, w :: rest, h => by
    rw [poly_cons_cons, lastP_cons]
    refine (isArcBetween_segment h.1).concatenate (isArcBetween_poly v w rest h.2.2) ?_
    intro z hz hz'
    have : z ∈ segment ℝ u v ∩ poly (v :: w :: rest) := ⟨hz, hz'⟩
    rw [h.2.1] at this
    exact this

/-- **Truncation.** A simple polygonal path may be cut at any point of its carrier: the piece
up to that point is again a simple polygonal path, inside the original one. -/
theorem IsArcList.truncate : ∀ (u : Plane) (t : List Plane), IsArcList (u :: t) →
    ∀ {w : Plane}, w ∈ poly (u :: t) →
      ∃ t' : List Plane, IsArcList (u :: t') ∧ poly (u :: t') ⊆ poly (u :: t) ∧
        lastP u t' = w
  | u, [], _, w, hw => by
    rw [poly_singleton, mem_singleton_iff] at hw
    exact ⟨[], isArcList_singleton u, subset_rfl, hw.symm⟩
  | u, v :: rest, h, w, hw => by
    by_cases hrest : w ∈ poly (v :: rest)
    · obtain ⟨rest', hlist, hsub, hlast⟩ := IsArcList.truncate v rest h.2.2 hrest
      refine ⟨v :: rest', ⟨h.1, ?_, hlist⟩, ?_, by rw [lastP_cons, hlast]⟩
      · refine Subset.antisymm ?_ ?_
        · exact fun z hz => h.2.1 ▸ ⟨hz.1, hsub hz.2⟩
        · rintro z rfl
          exact ⟨right_mem_segment ℝ u z, head_mem_poly (List.cons_ne_nil z rest')⟩
      · rw [poly_cons_cons, poly_cons_cons]
        exact union_subset_union_right _ hsub
    · rw [poly_cons_cons] at hw
      have hseg : w ∈ segment ℝ u v := hw.resolve_right hrest
      rcases eq_or_ne w u with heq | hwu
      · refine ⟨[], isArcList_singleton u, ?_, heq.symm⟩
        rw [poly_singleton, poly_cons_cons]
        exact singleton_subset_iff.2 (Or.inl (left_mem_segment ℝ u v))
      · refine ⟨[w], ⟨Ne.symm hwu, ?_, isArcList_singleton w⟩, ?_, rfl⟩
        · rw [poly_singleton]
          exact Subset.antisymm inter_subset_right
            (singleton_subset_iff.2 ⟨right_mem_segment ℝ u w, rfl⟩)
        · rw [poly_cons_cons, poly_singleton, poly_cons_cons]
          have : segment ℝ u w ∪ {w} = segment ℝ u w :=
            union_eq_self_of_subset_right (singleton_subset_iff.2 (right_mem_segment ℝ u w))
          rw [this]
          exact subset_union_of_subset_left
            ((convex_segment u v).segment_subset (left_mem_segment ℝ u v) hseg) _

/-- **Extension.** A simple polygonal path may be extended by a segment that meets it only at
its own last vertex. -/
theorem IsArcList.snoc : ∀ (u : Plane) (t : List Plane), IsArcList (u :: t) →
    ∀ {z : Plane}, z ≠ lastP u t →
      segment ℝ (lastP u t) z ∩ poly (u :: t) = {lastP u t} →
      IsArcList (u :: (t ++ [z]))
  | u, [], _, z, hz, _ => by
    refine ⟨Ne.symm hz, ?_, isArcList_singleton z⟩
    rw [poly_singleton]
    exact Subset.antisymm inter_subset_right
      (singleton_subset_iff.2 ⟨right_mem_segment ℝ u z, rfl⟩)
  | u, v :: rest, h, z, hz, hmeet => by
    rw [List.cons_append]
    refine ⟨h.1, ?_, ?_⟩
    · -- The first segment still meets the rest only at `v`: the new piece is barred from it
      -- because it meets the whole old polygon only at its last vertex, which lies on the
      -- rest and hence, if it were on the first segment, would have to be `v`.
      rw [lastP_cons] at hz hmeet
      rw [poly_snoc]
      refine Subset.antisymm ?_ ?_
      · rintro y ⟨hy1, hy2 | hy2⟩
        · exact h.2.1 ▸ ⟨hy1, hy2⟩
        · have hylast : y = lastP v rest := by
            have : y ∈ segment ℝ (lastP v rest) z ∩ poly (u :: v :: rest) :=
              ⟨hy2, Or.inl hy1⟩
            rw [hmeet] at this
            exact this
          have : lastP v rest ∈ segment ℝ u v ∩ poly (v :: rest) :=
            ⟨hylast ▸ hy1, lastP_mem_poly v rest⟩
          rw [h.2.1] at this
          rw [hylast]
          exact this
      · rintro y rfl
        exact ⟨right_mem_segment ℝ u y, Or.inl (head_mem_poly (List.cons_ne_nil y rest))⟩
    · rw [lastP_cons] at hz hmeet
      refine IsArcList.snoc v rest h.2.2 hz (Subset.antisymm ?_ ?_)
      · exact fun y hy => hmeet ▸ ⟨hy.1, Or.inr hy.2⟩
      · exact singleton_subset_iff.2
          ⟨left_mem_segment ℝ _ _, lastP_mem_poly v rest⟩

/-- **Every polygonal path contains a simple one.** This is the half of Lemma 1.1 that
`Schoenflies/PolyPath.lean` deferred, and the reason brick B8 can discharge the injectivity
clause of `Graph.IsDrawing`.

The induction is on `PolyReaches`. At a `step` the new segment is run *backwards* from its far
end and stopped the first time it touches the polygon already built — `exists_first_mem_Icc`
of `Schoenflies/Graph/VertexSquares.lean` is exactly that. The old path is truncated there and
the stub appended; the stub meets the truncation only at the join, because everything strictly
before the stopping parameter misses the old polygon altogether. -/
theorem PolyReaches.exists_arcList {S : Set Plane} {x y : Plane} (h : PolyReaches S x y) :
    ∃ t : List Plane, IsArcList (x :: t) ∧ poly (x :: t) ⊆ S ∧ lastP x t = y := by
  induction h with
  | refl hx => exact ⟨[], isArcList_singleton x, by simpa using hx, rfl⟩
  | @step w z _ hseg ih =>
    obtain ⟨t, hlist, hsub, hlast⟩ := ih
    -- The straight run from `z` back to `w`, stopped the first time it meets the old polygon.
    set γ : ℝ → Plane := fun a => z + a • (w - z) with hγ
    have hγc : ContinuousOn γ (Icc 0 1) := (by fun_prop : Continuous γ).continuousOn
    have hγ1 : γ 1 = w := by simp [hγ]
    have hclosed : IsClosed (poly (x :: t)) := (isCompact_poly _).isClosed
    have hmem1 : γ 1 ∈ poly (x :: t) := by
      rw [hγ1, ← hlast]; exact lastP_mem_poly x t
    obtain ⟨s, hs, -, hsmem, hbefore⟩ :=
      exists_first_mem_Icc hγc hclosed (right_mem_Icc.2 zero_le_one) hmem1
    -- Everything on the stub, bar its far end, is before the stopping parameter.
    have himg : segment ℝ (γ s) z ⊆ γ '' Icc 0 s := by
      rw [segment_symm, segment_eq_image' ℝ z (γ s)]
      rintro u ⟨θ, hθ, rfl⟩
      refine ⟨θ * s, ⟨mul_nonneg hθ.1 hs.1, mul_le_of_le_one_left hs.1 hθ.2⟩, ?_⟩
      simp only [hγ]
      module
    have hstub : ∀ u ∈ segment ℝ (γ s) z, u ∈ poly (x :: t) → u = γ s := by
      intro u hu humem
      obtain ⟨a, ha, rfl⟩ := himg hu
      rcases eq_or_lt_of_le ha.2 with heq | hlt
      · rw [heq]
      · exact absurd humem (hbefore a ⟨ha.1, le_trans ha.2 hs.2⟩ hlt)
    -- The stub lies on the new segment, since `γ s` does.
    have hγs_seg : γ s ∈ segment ℝ z w := by
      rw [segment_eq_image' ℝ z w]
      exact ⟨s, hs, rfl⟩
    have hsegzw : segment ℝ z w ⊆ S := by rw [segment_symm]; exact hseg
    have hstubsub : segment ℝ (γ s) z ⊆ S :=
      Subset.trans ((convex_segment z w).segment_subset hγs_seg (left_mem_segment ℝ z w)) hsegzw
    obtain ⟨t', hlist', hsub', hlast'⟩ := IsArcList.truncate x t hlist hsmem
    rcases eq_or_ne z (γ s) with heq | hzne
    · exact ⟨t', hlist', hsub'.trans hsub, by rw [hlast']; exact heq.symm⟩
    · refine ⟨t' ++ [z], ?_, ?_, lastP_append x t' z⟩
      · refine IsArcList.snoc x t' hlist' (by rw [hlast']; exact hzne) ?_
        rw [hlast']
        refine Subset.antisymm (fun u hu => hstub u hu.1 (hsub' hu.2)) ?_
        exact singleton_subset_iff.2 ⟨left_mem_segment ℝ _ _, hlast' ▸ lastP_mem_poly x t'⟩
      · rw [poly_snoc, hlast']
        exact union_subset (hsub'.trans hsub) hstubsub

/-! ### The contact point of a core sits on the frame of its square

`Graph.IsDrawing.exists_core` says the core meets the square about `v` in exactly one point.
That point is on the *frame* of the square and not in its interior, which is what puts the
core in the plane minus the open squares and what makes the radial segment reach the core.
The argument is connectedness, not the parametrisation: were the contact point interior, it
would be a nonempty proper clopen piece of the core. -/

namespace Plane

/-- If a connected set meets a closed square in exactly one point and is not contained in that
square, the meeting point is on the frame: its sup distance to the centre is exactly the
radius. -/
theorem supDist_eq_of_inter_eq_singleton {K : Set Plane} {c p q : Plane} {r : ℝ}
    (hK : IsPreconnected K) (hp : K ∩ closedSquare c r = {p}) (hq : q ∈ K)
    (hqc : q ∉ closedSquare c r) : supDist p c = r := by
  have hpmem : p ∈ K ∩ closedSquare c r := by rw [hp]; rfl
  refine le_antisymm hpmem.2 (le_of_not_gt fun hlt => ?_)
  obtain ⟨w, hwK, hw1, hw2⟩ := hK (openSquare c r) (closedSquare c r)ᶜ
    (isOpen_openSquare c r) (isClosed_closedSquare c r).isOpen_compl
    (fun z hz => by
      by_cases hzc : z ∈ closedSquare c r
      · refine Or.inl ?_
        have hzp : z ∈ K ∩ closedSquare c r := ⟨hz, hzc⟩
        rw [hp, mem_singleton_iff] at hzp
        rw [hzp]
        exact hlt
      · exact Or.inr hzc)
    ⟨p, hpmem.1, hlt⟩ ⟨q, hq, hqc⟩
  exact hw2 (openSquare_subset_closedSquare c r hw1)

end Plane

end Schoenflies

/-! ### Bricks B7 and B8, and the redrawing itself -/

open Schoenflies

namespace Graph

/-- **The polygonal redrawing of a finite plane graph** (`lem:polygonal-redrawing`). A finite
plane graph is drawn again, on the *same* abstract graph and the *same* vertices, with every
edge a polygonal arc. The blueprint speaks of an isomorphic plane drawing; since the vertices
of a plane graph are plane points and the redrawing leaves them where they are, the
isomorphism is the identity and no `Graph.IsIsomorphism` appears.

The construction, in the order the proof takes it.

* **The squares** (brick B2). One radius `r` serves every vertex: the square about a vertex
  meets no other vertex, meets no arc of an edge it is not incident with, and distinct squares
  are disjoint.
* **The cores** (brick B4). Each edge's arc, cut back to what lies between its last exit from
  the square at one end and its first entry into the square at the other. A core carries no
  vertex, so distinct cores are disjoint; and — `Plane.supDist_eq_of_inter_eq_singleton` — its
  two contact points sit on the *frames* of the two squares, so the core lies in the plane `M`
  minus the open squares.
* **The tubes** (brick B7). One `ε` makes the `ε`-tubes about the cores pairwise disjoint, by
  compact separation and the single-bound lemma. `U e` is the connected component, inside
  `M ∩ tube e`, of the core; it is relatively open in `M`, so the strengthened brick B5 joins
  the two contact points by a polygonal path *inside* `U e`.
* **The assembly** (brick B8). The path is straightened to a simple one
  (`Schoenflies.PolyReaches.exists_arcList`), then a radial segment is prepended at each end.
  A radial meets `M` only at its far end and two radials meet only at their common centre, so
  the three pieces glue to an arc; `Schoenflies.isArcBetween_poly` produces the
  parametrisation that `IsDrawing.edge_param` demands. -/
theorem polygonal_redrawing {β : Type*} (G : Graph Plane β) [G.Finite]
    (drawing : β → ℝ → Plane) (h : IsDrawing G drawing) :
    ∃ redrawing : β → ℝ → Plane, IsDrawing G redrawing ∧
      ∀ e ∈ E(G), IsPolygonal (edgeArc redrawing e) := by
  classical
  obtain ⟨r, hr, hvert, hnoninc, hsqdisj⟩ := h.exists_vertexSquares
  -- The core of every edge, with the edge's two ends and the core's two contact points.
  have hdata : ∀ e ∈ E(G), ∃ a b p q : Plane, ∃ Kc : Set Plane,
      G.IsLink e a b ∧ Kc ⊆ edgeArc drawing e ∧ IsCompact Kc ∧ IsArcBetween Kc p q ∧
        Kc ∩ Plane.closedSquare a r = {p} ∧ Kc ∩ Plane.closedSquare b r = {q} ∧
        Disjoint Kc V(G) := by
    intro e he
    obtain ⟨a, b, hl⟩ := G.exists_isLink_of_mem_edgeSet he
    obtain ⟨Kc, p, q, h1, h2, h3, h4, h5, h6⟩ :=
      h.exists_core hr hl (hsqdisj a hl.left_mem b hl.right_mem (h.ne_of_isLink hl))
    exact ⟨a, b, p, q, Kc, hl, h1, h2, h3, h4, h5, h6⟩
  choose! va vb pa pb core hlink hcoresub hcorecpt hcorearc hcoreA hcoreB hcoreV using hdata
  have hvaV : ∀ e ∈ E(G), va e ∈ V(G) := fun e he => (hlink e he).left_mem
  have hvbV : ∀ e ∈ E(G), vb e ∈ V(G) := fun e he => (hlink e he).right_mem
  have hvab : ∀ e ∈ E(G), va e ≠ vb e := fun e he => h.ne_of_isLink (hlink e he)
  have hpamem : ∀ e ∈ E(G), pa e ∈ core e ∩ Plane.closedSquare (va e) r := by
    intro e he; rw [hcoreA e he]; rfl
  have hpbmem : ∀ e ∈ E(G), pb e ∈ core e ∩ Plane.closedSquare (vb e) r := by
    intro e he; rw [hcoreB e he]; rfl
  have hcoreconn : ∀ e ∈ E(G), IsPreconnected (core e) :=
    fun e he => (hcorearc e he).isArc.isConnected.isPreconnected
  -- The contact points sit on the frames of their squares.
  have hpar : ∀ e ∈ E(G), Plane.supDist (pa e) (va e) = r := by
    intro e he
    refine Plane.supDist_eq_of_inter_eq_singleton (hcoreconn e he) (hcoreA e he)
      (hpbmem e he).1 fun hcon => ?_
    exact Set.disjoint_left.1 (hsqdisj (va e) (hvaV e he) (vb e) (hvbV e he) (hvab e he))
      hcon (hpbmem e he).2
  have hpbr : ∀ e ∈ E(G), Plane.supDist (pb e) (vb e) = r := by
    intro e he
    refine Plane.supDist_eq_of_inter_eq_singleton (hcoreconn e he) (hcoreB e he)
      (hpamem e he).1 fun hcon => ?_
    exact Set.disjoint_left.1 (hsqdisj (vb e) (hvbV e he) (va e) (hvaV e he)
      (Ne.symm (hvab e he))) hcon (hpamem e he).2
  -- The plane minus the open squares, and its local polygonal connectedness (brick B5).
  set M : Set Plane := (⋃ c ∈ V(G), Plane.openSquare c r)ᶜ with hMdef
  have hMloc : IsLocallyPolyConn' M :=
    isLocallyPolyConn'_compl_biUnion (Graph.finite_vertexSet (G := G)) (fun _ => r) hsqdisj
  have hMV : ∀ c ∈ V(G), c ∉ M := fun c hc hcM =>
    hcM (mem_biUnion hc (Plane.mem_openSquare_self hr))
  -- The cores avoid the open squares.
  have hcoreM : ∀ e ∈ E(G), core e ⊆ M := by
    intro e he z hz hcon
    obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1 hcon
    have hzc' : z ∈ Plane.closedSquare c r := Plane.openSquare_subset_closedSquare c r hzc
    rcases eq_or_ne c (va e) with rfl | hca
    · have hzp : z ∈ core e ∩ Plane.closedSquare (va e) r := ⟨hz, hzc'⟩
      rw [hcoreA e he, mem_singleton_iff] at hzp
      rw [hzp] at hzc
      exact absurd (hpar e he) (ne_of_lt hzc)
    · rcases eq_or_ne c (vb e) with rfl | hcb
      · have hzp : z ∈ core e ∩ Plane.closedSquare (vb e) r := ⟨hz, hzc'⟩
        rw [hcoreB e he, mem_singleton_iff] at hzp
        rw [hzp] at hzc
        exact absurd (hpbr e he) (ne_of_lt hzc)
      · exact Set.disjoint_left.1
          (hnoninc c hc e he (not_inc_of_ne (hlink e he) hca hcb)) hzc' (hcoresub e he hz)
  -- Brick B7: one `ε` making the tubes about the cores pairwise disjoint.
  obtain ⟨ε, hε, hεall⟩ : ∃ ε > 0, ∀ e ∈ E(G), ∀ f ∈ E(G), f ≠ e →
      ∀ a ∈ core e, ∀ b ∈ core f, 2 * ε ≤ dist a b := by
    refine exists_pos_forall_of_finite (Graph.finite_edgeSet (G := G))
      (P := fun e ε => ∀ f ∈ E(G), f ≠ e → ∀ a ∈ core e, ∀ b ∈ core f, 2 * ε ≤ dist a b)
      (fun e δ ε _ hδε hP f hf hfe a ha b hb =>
        le_trans (by linarith) (hP f hf hfe a ha b hb)) ?_
    intro e he
    refine exists_pos_forall_of_finite (Graph.finite_edgeSet (G := G))
      (P := fun f ε => f ≠ e → ∀ a ∈ core e, ∀ b ∈ core f, 2 * ε ≤ dist a b)
      (fun f δ ε _ hδε hP hfe a ha b hb => le_trans (by linarith) (hP hfe a ha b hb)) ?_
    intro f hf
    by_cases hfe : f = e
    · exact ⟨1, one_pos, fun hcon => absurd hfe hcon⟩
    · obtain ⟨ρ, hρ, hsep⟩ := Plane.exists_dist_pos (hcorecpt e he) (hcorecpt f hf)
        (h.disjoint_of_subset_edgeArc he hf (Ne.symm hfe) (hcoresub e he) (hcoreV e he)
          (hcoresub f hf))
      exact ⟨ρ / 2, by linarith, fun _ a ha b hb => by have := hsep a ha b hb; linarith⟩
  set tube : β → Set Plane := fun e => ⋃ z ∈ core e, ball z ε with htubedef
  have htubeopen : ∀ e, IsOpen (tube e) := fun _ => isOpen_biUnion fun _ _ => isOpen_ball
  have htubedisj : ∀ e ∈ E(G), ∀ f ∈ E(G), e ≠ f → Disjoint (tube e) (tube f) := by
    intro e he f hf hef
    refine Set.disjoint_left.2 fun z hze hzf => ?_
    obtain ⟨a, ha, hza⟩ := mem_iUnion₂.1 hze
    obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.1 hzf
    have h1 : dist a z < ε := by rw [dist_comm]; exact hza
    have h2 : dist z b < ε := hzb
    have h3 := hεall e he f hf (Ne.symm hef) a ha b hb
    have h4 := dist_triangle a z b
    linarith
  -- `U e` is the component of the core inside the tube, relatively open in `M`.
  set U : β → Set Plane := fun e => connectedComponentIn (M ∩ tube e) (pa e) with hUdef
  have hrel : ∀ e, IsRelOpenIn M (M ∩ tube e) := fun e => ⟨tube e, htubeopen e, rfl⟩
  have hcoreO : ∀ e ∈ E(G), core e ⊆ M ∩ tube e := fun e he z hz =>
    ⟨hcoreM e he hz, mem_iUnion₂.2 ⟨z, hz, mem_ball_self hε⟩⟩
  have hcoreU : ∀ e ∈ E(G), core e ⊆ U e := fun e he =>
    (hcoreconn e he).subset_connectedComponentIn (hpamem e he).1 (hcoreO e he)
  have hUM : ∀ e, U e ⊆ M := fun _ =>
    (connectedComponentIn_subset _ _).trans inter_subset_left
  have hUdisj : ∀ e ∈ E(G), ∀ f ∈ E(G), e ≠ f → Disjoint (U e) (U f) := fun e he f hf hef =>
    Set.disjoint_of_subset ((connectedComponentIn_subset _ _).trans inter_subset_right)
      ((connectedComponentIn_subset _ _).trans inter_subset_right) (htubedisj e he f hf hef)
  have hpaU : ∀ e ∈ E(G), pa e ∈ U e := fun e he => hcoreU e he (hpamem e he).1
  have hpbU : ∀ e ∈ E(G), pb e ∈ U e := fun e he => hcoreU e he (hpbmem e he).1
  have hpath : ∀ e ∈ E(G), PolyReaches (U e) (pa e) (pb e) := fun e he =>
    polyReaches_connectedComponentIn hMloc (hrel e) (hpaU e he) (hpbU e he)
  -- A radial segment meets `M` only at its far end, and stays inside its square.
  have hsegM : ∀ c p : Plane, c ∈ V(G) → Plane.supDist p c = r →
      ∀ z ∈ segment ℝ c p, z ∈ M → z = p := by
    intro c p hc hpc z hz hzM
    by_contra hne
    refine hzM (mem_biUnion hc ?_)
    have hlt := Plane.supDist_lt_of_mem_segment (by rw [hpc]; exact hr) hz hne
    rw [hpc] at hlt
    exact hlt
  have hsegSq : ∀ c p : Plane, Plane.supDist p c = r →
      segment ℝ c p ⊆ Plane.closedSquare c r :=
    fun c p hpc => Plane.segment_subset_closedSquare hr.le hpc.le
  -- The point set of a redrawn edge, before it is built.
  set Sset : β → Set Plane := fun e =>
    segment ℝ (va e) (pa e) ∪ U e ∪ segment ℝ (vb e) (pb e) with hSsetdef
  have hUcase : ∀ e ∈ E(G), ∀ f ∈ E(G), e ≠ f → ∀ z ∈ U e, z ∉ Sset f := by
    intro e he f hf hef z hz hzf
    have hzM : z ∈ M := hUM e hz
    have hdis := Set.disjoint_left.1 (hUdisj e he f hf hef) hz
    rcases hzf with (hzf | hzf) | hzf
    · exact hdis ((hsegM (va f) (pa f) (hvaV f hf) (hpar f hf) z hzf hzM) ▸ hpaU f hf)
    · exact hdis hzf
    · exact hdis ((hsegM (vb f) (pb f) (hvbV f hf) (hpbr f hf) z hzf hzM) ▸ hpbU f hf)
  have hRadial : ∀ e ∈ E(G), ∀ c p : Plane, c ∈ V(G) → Plane.supDist p c = r → p ∈ U e →
      ∀ f ∈ E(G), e ≠ f → ∀ z ∈ segment ℝ c p, z ∈ Sset f → z = c := by
    intro e he c p hc hpc hpU f hf hef z hz hzf
    have hdis := Set.disjoint_left.1 (hUdisj e he f hf hef) hpU
    rcases hzf with (hzf | hzf) | hzf
    · exact Plane.radial_meet hr hpc (hpar f hf)
        (fun hEq => hdis (hEq ▸ hpaU f hf)) (fun hne => hsqdisj c hc _ (hvaV f hf) hne) hz hzf
    · exact absurd (hdis ((hsegM c p hc hpc z hz (hUM f hzf)) ▸ hzf)) not_false
    · exact Plane.radial_meet hr hpc (hpbr f hf)
        (fun hEq => hdis (hEq ▸ hpbU f hf)) (fun hne => hsqdisj c hc _ (hvbV f hf) hne) hz hzf
  have hSmeet : ∀ e ∈ E(G), ∀ f ∈ E(G), e ≠ f → ∀ z ∈ Sset e, z ∈ Sset f →
      z = va e ∨ z = vb e := by
    intro e he f hf hef z hze hzf
    rcases hze with (hze | hze) | hze
    · exact Or.inl (hRadial e he (va e) (pa e) (hvaV e he) (hpar e he) (hpaU e he)
        f hf hef z hze hzf)
    · exact absurd hzf (hUcase e he f hf hef z hze)
    · exact Or.inr (hRadial e he (vb e) (pb e) (hvbV e he) (hpbr e he) (hpbU e he)
        f hf hef z hze hzf)
  have hSvert : ∀ e ∈ E(G), ∀ v ∈ V(G), v ∈ Sset e → v = va e ∨ v = vb e := by
    intro e he v hv hvS
    rcases hvS with (hvS | hvS) | hvS
    · refine Or.inl (by_contra fun hne => ?_)
      exact hvert (va e) (hvaV e he) v hv hne (hsegSq (va e) (pa e) (hpar e he) hvS)
    · exact absurd (hUM e hvS) (hMV v hv)
    · refine Or.inr (by_contra fun hne => ?_)
      exact hvert (vb e) (hvbV e he) v hv hne (hsegSq (vb e) (pb e) (hpbr e he) hvS)
  -- Brick B8: the redrawn edge, as a parametrisation.
  have harc : ∀ e ∈ E(G), ∃ g : ℝ → Plane,
      ContinuousOn g I ∧ InjOn g I ∧ g 0 = va e ∧ g 1 = vb e ∧
        IsPolygonal (g '' I) ∧ g '' I ⊆ Sset e := by
    intro e he
    obtain ⟨t, hlist, hsub, hlast⟩ := (hpath e he).exists_arcList
    have hpaM : ∀ z ∈ poly (pa e :: t), z ∈ M := fun z hz => hUM e (hsub hz)
    have hAP : va e ≠ pa e := by
      intro hEq
      have hx := hpar e he
      rw [← hEq, Plane.supDist_self] at hx
      exact hr.ne' hx.symm
    have hBQ : vb e ≠ pb e := by
      intro hEq
      have hx := hpbr e he
      rw [← hEq, Plane.supDist_self] at hx
      exact hr.ne' hx.symm
    have hpbpoly : pb e ∈ poly (pa e :: t) := hlast ▸ lastP_mem_poly (pa e) t
    -- The far radial meets the straightened path only at the far contact point.
    have hmeetQ : segment ℝ (pb e) (vb e) ∩ poly (pa e :: t) = {pb e} := by
      refine Subset.antisymm (fun z hz => ?_) ?_
      · rw [segment_symm] at hz
        exact hsegM (vb e) (pb e) (hvbV e he) (hpbr e he) z hz.1 (hpaM z hz.2)
      · exact singleton_subset_iff.2 ⟨left_mem_segment ℝ _ _, hpbpoly⟩
    have hlist2 : IsArcList (pa e :: (t ++ [vb e])) :=
      IsArcList.snoc (pa e) t hlist (by rw [hlast]; exact hBQ)
        (by rw [hlast]; exact hmeetQ)
    have hpolysnoc : poly (pa e :: (t ++ [vb e]))
        = poly (pa e :: t) ∪ segment ℝ (pb e) (vb e) := by
      rw [poly_snoc, hlast]
    -- The near radial meets the rest only at the near contact point: the straightened path
    -- lives in `M`, and the far radial lives in the other square.
    have hmeetP : segment ℝ (va e) (pa e) ∩ poly (pa e :: (t ++ [vb e])) = {pa e} := by
      rw [hpolysnoc]
      refine Subset.antisymm ?_ ?_
      · rintro z ⟨hz1, hz2 | hz2⟩
        · exact hsegM (va e) (pa e) (hvaV e he) (hpar e he) z hz1 (hpaM z hz2)
        · rw [segment_symm] at hz2
          exact absurd (Set.disjoint_left.1
            (hsqdisj (va e) (hvaV e he) (vb e) (hvbV e he) (hvab e he))
            (hsegSq (va e) (pa e) (hpar e he) hz1)
            (hsegSq (vb e) (pb e) (hpbr e he) hz2)) not_false
      · exact singleton_subset_iff.2 ⟨right_mem_segment ℝ _ _,
          Or.inl (head_mem_poly (List.cons_ne_nil _ _))⟩
    have hlist3 : IsArcList (va e :: pa e :: (t ++ [vb e])) := ⟨hAP, hmeetP, hlist2⟩
    have harcb := isArcBetween_poly (va e) (pa e) (t ++ [vb e]) hlist3
    rw [lastP_append] at harcb
    obtain ⟨g, hgc, hgi, hgim, hg0, hg1⟩ := harcb
    refine ⟨g, hgc, hgi, hg0, hg1, ⟨_, hgim⟩, ?_⟩
    rw [hgim, poly_cons_cons, hpolysnoc]
    refine union_subset (subset_union_of_subset_left subset_union_left _)
      (union_subset (hsub.trans (subset_union_of_subset_left subset_union_right _)) ?_)
    rw [segment_symm]
    exact subset_union_right
  choose! F hFc hFi hF0 hF1 hFpoly hFsub using harc
  refine ⟨F, ⟨fun e he => ⟨hFc e he, hFi e he, ?_⟩, ?_, ?_⟩, fun e he => hFpoly e he⟩
  · rw [hF0 e he, hF1 e he]; exact hlink e he
  · intro e a b v hl hv hvarc
    have he : e ∈ E(G) := hl.edge_mem
    rcases hSvert e he v hv (hFsub e he hvarc) with hEq | hEq <;>
      rcases hl.eq_and_eq_or_eq_and_eq (hlink e he) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (hEq.trans h1.symm)
    · exact Or.inr (hEq.trans h2.symm)
    · exact Or.inr (hEq.trans h2.symm)
    · exact Or.inl (hEq.trans h1.symm)
  · intro e f he hf hef z hze hzf
    have h1 := hSmeet e he f hf hef z (hFsub e he hze) (hFsub f hf hzf)
    have h2 := hSmeet f hf e he (Ne.symm hef) z (hFsub f hf hzf) (hFsub e he hze)
    refine ⟨?_, ?_, ?_⟩
    · rcases h1 with hEq | hEq
      · rw [hEq]; exact hvaV e he
      · rw [hEq]; exact hvbV e he
    · rcases h1 with hEq | hEq
      · rw [hEq]; exact (hlink e he).inc_left
      · rw [hEq]; exact (hlink e he).inc_right
    · rcases h2 with hEq | hEq
      · rw [hEq]; exact (hlink f hf).inc_left
      · rw [hEq]; exact (hlink f hf).inc_right

end Graph

end

-- Schoenflies.GeneratedStructure
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/




/-!
# Generated matched cell structures

The spine of Part II. `def:generated-structure` says that every cell structure the Schönflies
construction ever meets is obtained from the initial two-face structure of
`prop:initial-pair` by a finite sequence of two elementary operations — *edge subdivision* and
*2-cell splitting by an ear* — performed simultaneously in the two realizations. This module
builds the two operations as `def`s on `Schoenflies.CellStructure`, closes them into the
inductive `Schoenflies.GeneratedStructure`, and proves the assertions of
`lem:cellulation-invariants` that are within reach.

## Blueprint

* `Schoenflies.CellStructure.SubdivData`, `Schoenflies.CellStructure.subdivideEdge` — the first
  elementary operation of `def:generated-structure` (tex, operation 1).
* `Schoenflies.CellStructure.SplitData`, `Schoenflies.CellStructure.splitFace` — the second
  (tex, operation 2).
* `Schoenflies.GeneratedStructure` — `def:generated-structure`, as the inductive closure of a
  base structure under the two operations.
* `Schoenflies.CellStructure.SubdivData.parent`,
  `Schoenflies.CellStructure.SplitData.parent`,
  `Schoenflies.CellStructure.SubdivData.sub_parent`,
  `Schoenflies.CellStructure.SplitData.sub_parent` — assertion (iv) of
  `lem:cellulation-invariants`, the parent map of one elementary refinement and the
  compatibility `σ ≼ τ → par σ ≼ par τ`.
* `Schoenflies.CellStructure.CombInvariants`, its two preservation theorems
  `Schoenflies.CellStructure.SubdivData.combInvariants` and
  `Schoenflies.CellStructure.SplitData.combInvariants`, and
  `Schoenflies.GeneratedStructure.combInvariants`, which closes the induction — assertions
  (iii), (v), (vi), together with the abstract form of (viii) and the bookkeeping facts about
  `≼_abs` that the blueprint uses silently.
* `Schoenflies.GeneratedStructure.trans` — refinement sequences compose.
* `Schoenflies.CellStructure.Realization.IsCellDecomposition` — assertion (i) for one
  realization, and from it, with no further geometry:
  `.frontier_property` (assertion (ii)), `.sub_iff_subset_closure` and
  `Schoenflies.CellStructure.subset_closure_congr` (assertion (ix)), and `.face_eq`
  (assertion (viii)).
* `Schoenflies.CellStructure.SubdivData.IsRefinement` and
  `Schoenflies.CellStructure.SubdivData.IsRefinement.isCellDecomposition` — the induction step
  of assertion (i) over the *first* constructor: a realization of the subdivided structure that
  refines a realization of the old one inherits (i).
* `Schoenflies.crosscut_cell_partition` — the geometric content of one 2-cell split, from
  `Schoenflies.general_crosscut`, in the shape assertion (i) consumes.

**Not here.** The induction step of (i) over the *second* constructor, and assertion (vii) in
either. `crosscut_cell_partition` is the geometric input the split step needs; what is missing
is the `SplitData` analogue of `IsRefinement` — a relation between a realization of
`S.splitFace d` and one of `S`, saying that the ear is drawn as a crosscut of the realized open
2-cell — and the identification of the abstract boundary walk of a 2-cell with the Jordan curve
of assertion (vii). Assertions (ii), (viii) and (ix) are stated here against `(i)` as a
hypothesis, so later constructors can use the resulting theorem directly.

Two general graph facts are proved here for want of a home: `Schoenflies.subdivGraph` (with
`Schoenflies.subdivGraph_mono` and `Schoenflies.subdivGraph_eq_self`) and
`Schoenflies.isLink_of_le_of_mem_edgeSet`. The second belongs in `Schoenflies/Graph/`; nothing
on `main` states it.

## Design

**The base case is a parameter.** `prop:initial-pair` is being built elsewhere, so
`GeneratedStructure S₀ S` is relative to an arbitrary base `S₀`, and every invariant theorem
reads "the invariants of `S₀` propagate to `S`". That is both cleaner and independent of the
initial pair's schedule: the consumer supplies `S₀` and the base case, and gets the invariant
at every stage.

**`rem:intermediate-disconnection` is honoured by omission.** Nothing in this module mentions
`Realization.nonboundary`, let alone its connectedness: an intermediate stage really can have
disconnected open nonboundary part, and every statement here is proved without that hypothesis.

**`≼_abs` stays a raw datum.** `CellStructure.sub` is not made a preorder. The reflexivity and
transitivity facts that the blueprint uses are fields of `CombInvariants`, established for the
base and propagated, never assumed of an arbitrary `CellStructure`.

**Fidelity note on reflexivity.** The blueprint's two update lists (tex, operations 1 and 2)
do not mention the reflexive pairs of the *new* cells, while the base relation is declared to
contain "the reflexive pairs". Assertion (i) forces them: the closure of a new open cell
contains that cell, and (i) says a closed cell is the union of its open subcells. Both `subRel`
definitions below therefore declare `σ ≼ σ` for every new cell; that is the only place where
this module adds a pair the blueprint's prose does not list.
-/

open Set Schoenflies
open scoped Graph

namespace Schoenflies

variable {γ : Type*}

/-! ### Subdividing an edge of a graph

The graph-theoretic half of the first elementary operation, stated for an arbitrary graph so
that one definition serves both the skeleton and the outer cycle: when `H` does not carry `e`
from `x` to `y` — which is the case for the outer cycle whenever the subdivided edge is not an
outer edge — the construction leaves `H` alone (`subdivGraph_eq_self`). Without that, the
definition of `CellStructure.subdivideEdge` would need a case split on whether the subdivided
edge is outer, and every lemma about it would inherit the split. -/

/-- The graph `H` with the edge `e`, running from `x` to `y`, replaced by a new vertex `v` and
two new edges `e₁ : x — v`, `e₂ : v — y`.

The three guards `f ≠ e`, `f ≠ e₁`, `f ≠ e₂` on the surviving links make the three disjuncts
mutually exclusive with no hypotheses, and `hne` does the same for the last two. The freshness
hypotheses `h₁`, `h₂` are what make `edgeSet` right. -/
def subdivGraph (H : Graph γ γ) (e x y v e₁ e₂ : γ) (hne : e₁ ≠ e₂)
    (h₁ : e₁ ∉ E(H)) (h₂ : e₂ ∉ E(H)) : Graph γ γ where
  vertexSet := V(H) ∪ {z | z = v ∧ H.IsLink e x y}
  edgeSet := (E(H) \ {e}) ∪ {f | (f = e₁ ∨ f = e₂) ∧ H.IsLink e x y}
  IsLink f a b :=
    (H.IsLink f a b ∧ f ≠ e ∧ f ≠ e₁ ∧ f ≠ e₂) ∨
      (f = e₁ ∧ H.IsLink e x y ∧ s(a, b) = s(x, v)) ∨
      (f = e₂ ∧ H.IsLink e x y ∧ s(a, b) = s(v, y))
  isLink_symm _ _ :=
    { symm := by
        rintro a b (⟨hl, hf, hf₁, hf₂⟩ | ⟨rfl, hl, hs⟩ | ⟨rfl, hl, hs⟩)
        · exact Or.inl ⟨hl.symm, hf, hf₁, hf₂⟩
        · exact Or.inr (Or.inl ⟨rfl, hl, Sym2.eq_swap.trans hs⟩)
        · exact Or.inr (Or.inr ⟨rfl, hl, Sym2.eq_swap.trans hs⟩) }
  eq_or_eq_of_isLink_of_isLink := by
    rintro f a b c d h h'
    rcases h with ⟨hl, -, hf₁, hf₂⟩ | ⟨hfe, -, hs⟩ | ⟨hfe, -, hs⟩ <;>
      rcases h' with ⟨hl', -, hg₁, hg₂⟩ | ⟨hge, -, hs'⟩ | ⟨hge, -, hs'⟩
    · exact hl.left_eq_or_eq hl'
    · exact absurd hge hf₁
    · exact absurd hge hf₂
    · exact absurd hfe hg₁
    · have := Sym2.eq_iff.1 (hs.trans hs'.symm); tauto
    · exact absurd (hfe.symm.trans hge) hne
    · exact absurd hfe hg₂
    · exact absurd (hge.symm.trans hfe) hne
    · have := Sym2.eq_iff.1 (hs.trans hs'.symm); tauto
  edge_mem_iff_exists_isLink f := by
    constructor
    · rintro (⟨hf, hfe⟩ | ⟨hf, hl⟩)
      · obtain ⟨a, b, hab⟩ := Graph.exists_isLink_of_mem_edgeSet hf
        exact ⟨a, b, Or.inl ⟨hab, hfe, fun h => h₁ (h ▸ hf), fun h => h₂ (h ▸ hf)⟩⟩
      · rcases hf with rfl | rfl
        · exact ⟨x, v, Or.inr (Or.inl ⟨rfl, hl, rfl⟩)⟩
        · exact ⟨v, y, Or.inr (Or.inr ⟨rfl, hl, rfl⟩)⟩
    · rintro ⟨a, b, (⟨hl, hf, -, -⟩ | ⟨rfl, hl, -⟩ | ⟨rfl, hl, -⟩)⟩
      · exact Or.inl ⟨hl.edge_mem, hf⟩
      · exact Or.inr ⟨Or.inl rfl, hl⟩
      · exact Or.inr ⟨Or.inr rfl, hl⟩
  left_mem_of_isLink := by
    rintro f a b (⟨hl, -, -, -⟩ | ⟨rfl, hl, hs⟩ | ⟨rfl, hl, hs⟩)
    · exact Or.inl hl.left_mem
    · rcases Sym2.eq_iff.1 hs with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Or.inl hl.left_mem
      · exact Or.inr ⟨rfl, hl⟩
    · rcases Sym2.eq_iff.1 hs with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Or.inr ⟨rfl, hl⟩
      · exact Or.inl hl.right_mem

variable {H K : Graph γ γ} {e x y v e₁ e₂ : γ}

@[simp] theorem subdivGraph_vertexSet {hne h₁ h₂} :
    V(subdivGraph H e x y v e₁ e₂ hne h₁ h₂) = V(H) ∪ {z | z = v ∧ H.IsLink e x y} := rfl

@[simp] theorem subdivGraph_edgeSet {hne h₁ h₂} :
    E(subdivGraph H e x y v e₁ e₂ hne h₁ h₂) =
      (E(H) \ {e}) ∪ {f | (f = e₁ ∨ f = e₂) ∧ H.IsLink e x y} := rfl

theorem subdivGraph_isLink {hne h₁ h₂} {f a b : γ} :
    (subdivGraph H e x y v e₁ e₂ hne h₁ h₂).IsLink f a b ↔
      (H.IsLink f a b ∧ f ≠ e ∧ f ≠ e₁ ∧ f ≠ e₂) ∨
        (f = e₁ ∧ H.IsLink e x y ∧ s(a, b) = s(x, v)) ∨
        (f = e₂ ∧ H.IsLink e x y ∧ s(a, b) = s(v, y)) := Iff.rfl

/-- Subdividing is monotone in the graph: a subgraph carrying the subdivided edge is subdivided
along with the whole, and one that does not carry it is left alone and still fits inside. This
is what gives `CellStructure.subdivideEdge` its `outerGraph_le`. -/
theorem subdivGraph_mono (hHK : H ≤ K) {hne h₁ h₂ h₁' h₂'} :
    subdivGraph H e x y v e₁ e₂ hne h₁ h₂ ≤ subdivGraph K e x y v e₁ e₂ hne h₁' h₂' where
  vertexSet_mono := by
    rintro z (hz | ⟨rfl, hl⟩)
    · exact Or.inl (hHK.vertexSet_mono hz)
    · exact Or.inr ⟨rfl, hHK.isLink_mono hl⟩
  isLink_mono := by
    rintro f a b (⟨hl, hf, hf₁, hf₂⟩ | ⟨rfl, hl, hs⟩ | ⟨rfl, hl, hs⟩)
    · exact Or.inl ⟨hHK.isLink_mono hl, hf, hf₁, hf₂⟩
    · exact Or.inr (Or.inl ⟨rfl, hHK.isLink_mono hl, hs⟩)
    · exact Or.inr (Or.inr ⟨rfl, hHK.isLink_mono hl, hs⟩)

/-- A graph that does not carry the subdivided edge is untouched. -/
theorem subdivGraph_eq_self {hne h₁ h₂} (he : e ∉ E(H)) :
    subdivGraph H e x y v e₁ e₂ hne h₁ h₂ = H := by
  have hno : ¬ H.IsLink e x y := fun h => he h.edge_mem
  refine Graph.ext ?_ fun f a b => ?_
  · simp [hno]
  · simp only [subdivGraph_isLink, hno, and_false, false_and, or_false]
    refine ⟨fun hl => hl.1, fun hl => ⟨hl, ?_, ?_, ?_⟩⟩
    exacts [fun h => he (h ▸ hl.edge_mem), fun h => h₁ (h ▸ hl.edge_mem),
      fun h => h₂ (h ▸ hl.edge_mem)]

/-- An edge of a subgraph has the same ends there as in the ambient graph. General; it is
here because nothing on `main` states it, and both elementary operations need it to know that
the outer cycle carries the subdivided edge with its own endpoints. -/
theorem isLink_of_le_of_mem_edgeSet (hHK : H ≤ K) (he : e ∈ E(H)) (h : K.IsLink e x y) :
    H.IsLink e x y := by
  obtain ⟨a, b, hab⟩ := Graph.exists_isLink_of_mem_edgeSet he
  rcases (hHK.isLink_mono hab).eq_and_eq_or_eq_and_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hab, hab.symm]

/-! ### The cells of an abstract structure -/

namespace CellStructure

variable (S : CellStructure γ)

theorem mem_cells_of_mem_vertexSet {z : γ} (h : z ∈ V(S.skel)) : z ∈ S.cells :=
  Or.inl (Or.inl h)

theorem mem_cells_of_mem_edgeSet {z : γ} (h : z ∈ E(S.skel)) : z ∈ S.cells :=
  Or.inl (Or.inr h)

theorem mem_cells_of_mem_faces {z : γ} (h : z ∈ S.faces) : z ∈ S.cells := Or.inr h

theorem vertexSet_ne_edgeSet {z w : γ} (hz : z ∈ V(S.skel)) (hw : w ∈ E(S.skel)) : z ≠ w :=
  fun h => Set.disjoint_left.1 S.disjoint_vertexSet_edgeSet hz (h ▸ hw)

theorem faces_ne_vertexSet {z w : γ} (hz : z ∈ S.faces) (hw : w ∈ V(S.skel)) : z ≠ w :=
  fun h => Set.disjoint_left.1 S.disjoint_faces_vertexSet hz (h ▸ hw)

theorem faces_ne_edgeSet {z w : γ} (hz : z ∈ S.faces) (hw : w ∈ E(S.skel)) : z ≠ w :=
  fun h => Set.disjoint_left.1 S.disjoint_faces_edgeSet hz (h ▸ hw)

/-- The cells of a walk: its edges, and the vertices it visits. This is what the blueprint
calls "the cells of the boundary walk `Bᵢ`". -/
def pathCells (u : γ) (W : List γ) : Set γ := {c | c ∈ W} ∪ S.skel.walkVertices u W

variable {S}

theorem pathCells_subset_cells {u : γ} {W : List γ} (h : S.skel.IsWalk u W v) :
    S.pathCells u W ⊆ S.cells := by
  rintro z (hz | hz)
  · exact S.mem_cells_of_mem_edgeSet (h.edge_mem hz)
  · exact S.mem_cells_of_mem_vertexSet (h.walkVertices_subset hz)

/-! ### Elementary operation 1: edge subdivision

Blueprint, `def:generated-structure`, operation 1: "the edge `e` is replaced by a new vertex
`v` and two new edges `e₁, e₂`, whose endpoints are `v` together with one old endpoint of `e`
each; the relation `≼_abs` is extended by declaring `v ≼ e₁` and `v ≼ e₂`, each old endpoint of
`e` a subcell of its adjacent new edge, and `v, e₁, e₂` subcells of exactly the old strict
supercells of `e`; all pairs not involving `e` are unchanged." -/

/-- **The orientation-aware replacement of a subdivided edge in a walk.**
`SubstWalk S edge left right newEdge₁ newEdge₂ u W W'` says that `W'` is obtained from `W`
by replacing each traversal of `edge` by the two new edges in the order in which the walk
crosses them.  The departing vertex `u` supplies the orientation information that the edge
list alone does not contain. -/
inductive SubstWalk (S : CellStructure γ) (edge left right newEdge₁ newEdge₂ : γ) :
    γ → List γ → List γ → Prop
  /-- The empty walk is unchanged. -/
  | nil (u : γ) : SubstWalk S edge left right newEdge₁ newEdge₂ u [] []
  /-- Crossing the subdivided edge from `left` to `right`. -/
  | forward {W W' : List γ}
      (h : SubstWalk S edge left right newEdge₁ newEdge₂ right W W') :
      SubstWalk S edge left right newEdge₁ newEdge₂ left (edge :: W)
        (newEdge₁ :: newEdge₂ :: W')
  /-- Crossing the subdivided edge from `right` to `left`. -/
  | backward {W W' : List γ}
      (h : SubstWalk S edge left right newEdge₁ newEdge₂ left W W') :
      SubstWalk S edge left right newEdge₁ newEdge₂ right (edge :: W)
        (newEdge₂ :: newEdge₁ :: W')
  /-- Any other edge is kept. -/
  | other {u w f : γ} {W W' : List γ} (hl : S.skel.IsLink f u w) (hf : f ≠ edge)
      (h : SubstWalk S edge left right newEdge₁ newEdge₂ w W W') :
      SubstWalk S edge left right newEdge₁ newEdge₂ u (f :: W) (f :: W')

/-- The data of one **edge subdivision**: the edge to be subdivided together with its two
endpoints, and three names — fresh, i.e. not cells of `S` — for the new vertex and the two new
edges. It also carries the orientation-aware replacement of every 2-cell boundary walk: the
direction in which a walk traverses an edge cannot be recovered from the edge list alone.

The operation is a `def` of this data, not an existential: everything downstream refers to
`d.newVertex`, `d.newEdge₁`, `d.newEdge₂` and `d.newBoundary` by name. -/
structure SubdivData (S : CellStructure γ) where
  /-- The subdivided 1-cell. -/
  edge : γ
  /-- One endpoint of the subdivided edge. -/
  left : γ
  /-- The other endpoint. -/
  right : γ
  /-- The inserted 0-cell. -/
  newVertex : γ
  /-- The new 1-cell from `left` to `newVertex`. -/
  newEdge₁ : γ
  /-- The new 1-cell from `newVertex` to `right`. -/
  newEdge₂ : γ
  /-- `edge` really runs from `left` to `right`. -/
  isLink : S.skel.IsLink edge left right
  /-- The new vertex is a fresh name. -/
  newVertex_notMem : newVertex ∉ S.cells
  /-- The first new edge is a fresh name. -/
  newEdge₁_notMem : newEdge₁ ∉ S.cells
  /-- The second new edge is a fresh name. -/
  newEdge₂_notMem : newEdge₂ ∉ S.cells
  /-- The three new names are distinct. -/
  newVertex_ne₁ : newVertex ≠ newEdge₁
  /-- The three new names are distinct. -/
  newVertex_ne₂ : newVertex ≠ newEdge₂
  /-- The three new names are distinct. -/
  newEdge_ne : newEdge₁ ≠ newEdge₂
  /-- The boundary lists after subdivision, chosen with the orientation of each old walk. -/
  newBoundary : γ → List γ
  /-- Every face boundary is a closed walk, and its new boundary is obtained by the
  orientation-aware edge replacement from the same starting vertex. -/
  boundary_subst : ∀ ⦃F⦄, F ∈ S.faces → ∃ u,
    S.skel.IsWalk u (S.boundary F) u ∧
      SubstWalk S edge left right newEdge₁ newEdge₂ u (S.boundary F) (newBoundary F)

namespace SubdivData

variable {S : CellStructure γ} (d : S.SubdivData)

/-- The orientation-aware replacement relation specialized to the subdivision data. -/
abbrev SubstWalk : γ → List γ → List γ → Prop :=
  CellStructure.SubstWalk S d.edge d.left d.right d.newEdge₁ d.newEdge₂

/-- The three cells the subdivision creates. -/
def newCells : Set γ := {d.newVertex, d.newEdge₁, d.newEdge₂}

variable {d}

theorem notMem_cells_of_mem_newCells {z : γ} (h : z ∈ d.newCells) : z ∉ S.cells := by
  rcases h with rfl | rfl | rfl
  exacts [d.newVertex_notMem, d.newEdge₁_notMem, d.newEdge₂_notMem]

theorem notMem_newCells_of_mem_cells {z : γ} (h : z ∈ S.cells) : z ∉ d.newCells := fun hz =>
  notMem_cells_of_mem_newCells hz h

variable (d)

theorem edge_mem_edgeSet : d.edge ∈ E(S.skel) := d.isLink.edge_mem

theorem edge_mem_cells : d.edge ∈ S.cells := S.mem_cells_of_mem_edgeSet d.edge_mem_edgeSet

theorem left_mem_cells : d.left ∈ S.cells := S.mem_cells_of_mem_vertexSet d.isLink.left_mem

theorem right_mem_cells : d.right ∈ S.cells := S.mem_cells_of_mem_vertexSet d.isLink.right_mem

theorem newEdge₁_notMem_edgeSet : d.newEdge₁ ∉ E(S.skel) := fun h =>
  d.newEdge₁_notMem (S.mem_cells_of_mem_edgeSet h)

theorem newEdge₂_notMem_edgeSet : d.newEdge₂ ∉ E(S.skel) := fun h =>
  d.newEdge₂_notMem (S.mem_cells_of_mem_edgeSet h)

theorem newEdge₁_notMem_outer : d.newEdge₁ ∉ E(S.outerGraph) := fun h =>
  d.newEdge₁_notMem_edgeSet (S.outerGraph_le.edgeSet_mono h)

theorem newEdge₂_notMem_outer : d.newEdge₂ ∉ E(S.outerGraph) := fun h =>
  d.newEdge₂_notMem_edgeSet (S.outerGraph_le.edgeSet_mono h)

/-- The subdivided skeleton. -/
def skeleton : Graph γ γ :=
  subdivGraph S.skel d.edge d.left d.right d.newVertex d.newEdge₁ d.newEdge₂
    d.newEdge_ne d.newEdge₁_notMem_edgeSet d.newEdge₂_notMem_edgeSet

/-- The subdivided outer cycle. When the subdivided edge is not an outer edge this is the old
outer cycle unchanged (`SubdivData.outer_eq`). -/
def outer : Graph γ γ :=
  subdivGraph S.outerGraph d.edge d.left d.right d.newVertex d.newEdge₁ d.newEdge₂
    d.newEdge_ne d.newEdge₁_notMem_outer d.newEdge₂_notMem_outer

theorem outer_le_skeleton : d.outer ≤ d.skeleton := subdivGraph_mono S.outerGraph_le

@[simp] theorem skeleton_vertexSet : V(d.skeleton) = insert d.newVertex V(S.skel) := by
  ext z
  simp only [skeleton, subdivGraph_vertexSet, Set.mem_union, Set.mem_setOf_eq,
    Set.mem_insert_iff, d.isLink, and_true]
  tauto

@[simp] theorem skeleton_edgeSet :
    E(d.skeleton) = insert d.newEdge₁ (insert d.newEdge₂ (E(S.skel) \ {d.edge})) := by
  ext f
  simp only [skeleton, subdivGraph_edgeSet, Set.mem_union, Set.mem_setOf_eq,
    Set.mem_insert_iff, d.isLink, and_true]
  tauto

theorem skeleton_isLink {f a b : γ} :
    d.skeleton.IsLink f a b ↔
      (S.skel.IsLink f a b ∧ f ≠ d.edge ∧ f ≠ d.newEdge₁ ∧ f ≠ d.newEdge₂) ∨
        (f = d.newEdge₁ ∧ s(a, b) = s(d.left, d.newVertex)) ∨
        (f = d.newEdge₂ ∧ s(a, b) = s(d.newVertex, d.right)) := by
  simp only [skeleton, subdivGraph_isLink, d.isLink, true_and]

/-- The outer cycle is untouched when the subdivided edge is not outer. -/
theorem outer_eq (he : d.edge ∉ E(S.outerGraph)) : d.outer = S.outerGraph :=
  subdivGraph_eq_self he

/-- The subdivided edge, when it is outer, is outer with its own two endpoints. -/
theorem outer_isLink (he : d.edge ∈ E(S.outerGraph)) :
    S.outerGraph.IsLink d.edge d.left d.right :=
  isLink_of_le_of_mem_edgeSet S.outerGraph_le he d.isLink

theorem outer_edgeSet_of_mem (he : d.edge ∈ E(S.outerGraph)) :
    E(d.outer) = insert d.newEdge₁ (insert d.newEdge₂ (E(S.outerGraph) \ {d.edge})) := by
  ext f
  simp only [outer, subdivGraph_edgeSet, Set.mem_union, Set.mem_setOf_eq,
    Set.mem_insert_iff, d.outer_isLink he, and_true]
  tauto

/-- **The abstract subcell relation after an edge subdivision.** Read off the blueprint's
update list, in order: the old pairs that involve neither `e` nor a new cell; the reflexive
pairs of the new cells (see the fidelity note in the module docstring); `v ≼ e₁, e₂`; each old
endpoint below its adjacent new edge; and the new cells below exactly the old *strict*
supercells of `e`. -/
def subRel : γ → γ → Prop := fun σ τ =>
  (σ ∉ d.newCells ∧ τ ∉ d.newCells ∧ σ ≠ d.edge ∧ τ ≠ d.edge ∧ S.sub σ τ) ∨
    (σ = τ ∧ σ ∈ d.newCells) ∨
    (σ = d.newVertex ∧ (τ = d.newEdge₁ ∨ τ = d.newEdge₂)) ∨
    (σ = d.left ∧ τ = d.newEdge₁) ∨
    (σ = d.right ∧ τ = d.newEdge₂) ∨
    (σ ∈ d.newCells ∧ τ ≠ d.edge ∧ S.sub d.edge τ)

end SubdivData

open scoped Classical in
/-- **Elementary operation 1: edge subdivision.** The abstract-data update of
`def:generated-structure`, operation 1.

The boundary walks are the orientation-aware replacements carried by `SubdivData`.  They must
arrive as data because an edge list does not determine the direction in which its walk crosses
the subdivided edge; the two incident face boundaries can traverse it in opposite directions. -/
noncomputable def subdivideEdge (S : CellStructure γ) (d : S.SubdivData) : CellStructure γ where
  skel := d.skeleton
  faces := S.faces
  outerGraph := d.outer
  outerGraph_le := d.outer_le_skeleton
  boundary := d.newBoundary
  sub := d.subRel
  finite_vertexSet := by
    rw [d.skeleton_vertexSet]; exact S.finite_vertexSet.insert _
  finite_edgeSet := by
    rw [d.skeleton_edgeSet]
    exact ((S.finite_edgeSet.sdiff).insert _).insert _
  finite_faces := S.finite_faces
  disjoint_vertexSet_edgeSet := by
    rw [Set.disjoint_left]
    intro z hz hz'
    rw [d.skeleton_vertexSet, Set.mem_insert_iff] at hz
    rw [d.skeleton_edgeSet, Set.mem_insert_iff, Set.mem_insert_iff] at hz'
    rcases hz with rfl | hz
    · rcases hz' with h | h | hz'
      · exact d.newVertex_ne₁ h
      · exact d.newVertex_ne₂ h
      · exact d.newVertex_notMem (S.mem_cells_of_mem_edgeSet hz'.1)
    · rcases hz' with rfl | rfl | hz'
      · exact d.newEdge₁_notMem (S.mem_cells_of_mem_vertexSet hz)
      · exact d.newEdge₂_notMem (S.mem_cells_of_mem_vertexSet hz)
      · exact Set.disjoint_left.1 S.disjoint_vertexSet_edgeSet hz hz'.1
  disjoint_faces_vertexSet := by
    rw [Set.disjoint_left]
    intro z hz hz'
    rw [d.skeleton_vertexSet, Set.mem_insert_iff] at hz'
    rcases hz' with rfl | hz'
    · exact d.newVertex_notMem (S.mem_cells_of_mem_faces hz)
    · exact Set.disjoint_left.1 S.disjoint_faces_vertexSet hz hz'
  disjoint_faces_edgeSet := by
    rw [Set.disjoint_left]
    intro z hz hz'
    rw [d.skeleton_edgeSet, Set.mem_insert_iff, Set.mem_insert_iff] at hz'
    rcases hz' with rfl | rfl | hz'
    · exact d.newEdge₁_notMem (S.mem_cells_of_mem_faces hz)
    · exact d.newEdge₂_notMem (S.mem_cells_of_mem_faces hz)
    · exact Set.disjoint_left.1 S.disjoint_faces_edgeSet hz hz'.1

variable {S : CellStructure γ} (d : S.SubdivData)

@[simp] theorem subdivideEdge_skel : (S.subdivideEdge d).skel = d.skeleton := rfl

@[simp] theorem subdivideEdge_faces : (S.subdivideEdge d).faces = S.faces := rfl

@[simp] theorem subdivideEdge_outerGraph : (S.subdivideEdge d).outerGraph = d.outer := rfl

@[simp] theorem subdivideEdge_sub {σ τ : γ} :
    (S.subdivideEdge d).sub σ τ ↔ d.subRel σ τ := Iff.rfl

/-- The cells after a subdivision: the old ones except the subdivided edge, plus the three new
ones. -/
theorem subdivideEdge_cells : (S.subdivideEdge d).cells = (S.cells \ {d.edge}) ∪ d.newCells := by
  ext z
  simp only [cells, subdivideEdge_skel, subdivideEdge_faces, d.skeleton_vertexSet,
    d.skeleton_edgeSet, SubdivData.newCells, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_sdiff]
  constructor
  · rintro ((hz | hz) | hz)
    · rcases hz with rfl | hz
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl ⟨S.mem_cells_of_mem_vertexSet hz,
          S.vertexSet_ne_edgeSet hz d.edge_mem_edgeSet⟩
    · rcases hz with rfl | rfl | ⟨hz, hz'⟩
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl ⟨S.mem_cells_of_mem_edgeSet hz, hz'⟩
    · exact Or.inl ⟨S.mem_cells_of_mem_faces hz, S.faces_ne_edgeSet hz d.edge_mem_edgeSet⟩
  · rintro (⟨hz, hz'⟩ | rfl | rfl | rfl)
    · rcases hz with (hz | hz) | hz
      · exact Or.inl (Or.inl (Or.inr hz))
      · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨hz, hz'⟩)))
      · exact Or.inr hz
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))

/-! ### Elementary operation 2: splitting a 2-cell by an ear

Blueprint, `def:generated-structure`, operation 2: "the 2-cell `R` is replaced by `R₁, R₂`; the
new interior vertices and edges of the ear `P` are added with their incidences along `P` (each
interior vertex a subcell of its two adjacent ear edges, each ear endpoint a subcell of its
adjacent ear edge); the relation `≼_abs` is extended by declaring every cell of the boundary
walk of `Rᵢ`, together with every cell of `P`, a subcell of `Rᵢ`, for `i = 1, 2`; no 2-cell is
declared a subcell of another, and all pairs not involving `R` or the new cells are unchanged."

The ear enters as a *graph* `ear` together with `Graph.IsPathGraph`, rather than as a bare list
of names: the incidences "along `P`" are then `ear.Inc`, and the union `S.skel.union ear` is
the new skeleton with no further bookkeeping. -/

/-- The data of one **2-cell split by an ear**: the split 2-cell, two fresh names for the two
new 2-cells, and the ear — a path graph whose two ends are old vertices and all of whose other
cells are fresh — together with the two boundary paths of the split cell between the ends of
the ear.

`sub_face` is the statement that the two boundary paths carry exactly the cells of the split
2-cell; `paths_meet` that they meet exactly at the two ends of the ear. Both are consequences of
the invariants at the stage being refined, and both are what the blueprint means by "the two
boundary paths between its endpoints".

**`paths_meet` used to read `paths_disjoint`** — that the two paths share no *edge* — and that
is too weak. Two edge-disjoint paths between the same two vertices may still share an interior
vertex: take parallel edges `e₁, f₁ : u — a` and `e₂, f₂ : a — v` and the paths `[e₁, e₂]`,
`[f₁, f₂]`. Every other field holds, and the two realized boundary paths then meet in three
points, so `IsCutPair.inter_eq` — which asks that the two arcs meet exactly at the two cut
points — is **false**, and with it the `isCutPair` field of `SplitData.IsCrosscutSplit`, hence
assertion (i) at the split constructor. The stronger clause is what a producer actually has,
since it picks the two paths as the two arcs of one boundary cycle; `paths_disjoint` below is
recovered from it. Found by the first module that ever built a realization of a split
(`Schoenflies/RealizeSplit.lean`), which had to carry it as a hypothesis. -/
structure SplitData (S : CellStructure γ) where
  /-- The 2-cell being split. -/
  face : γ
  /-- The first new 2-cell, bounded by `path₁` and the ear. -/
  face₁ : γ
  /-- The second new 2-cell, bounded by `path₂` and the ear. -/
  face₂ : γ
  /-- The inserted ear, as an abstract path graph. -/
  ear : Graph γ γ
  /-- One end of the ear. -/
  source : γ
  /-- The other end of the ear. -/
  target : γ
  /-- The ear's own edges, in order. -/
  earWalk : List γ
  /-- The first boundary path of the split 2-cell, from `source` to `target`. -/
  path₁ : List γ
  /-- The second boundary path. -/
  path₂ : List γ
  /-- The ear is a path graph between its two ends. -/
  isPathGraph : ear.IsPathGraph source earWalk target
  /-- The first boundary path really is a path of the skeleton between the ear's ends. -/
  isPath₁ : S.skel.IsPath source path₁ target
  /-- So is the second. -/
  isPath₂ : S.skel.IsPath source path₂ target
  /-- The ear's vertex names and edge names are distinct. -/
  ear_disjoint : Disjoint V(ear) E(ear)
  /-- The two ends of the ear are distinct. -/
  source_ne_target : source ≠ target
  /-- The split cell is a 2-cell. -/
  face_mem : face ∈ S.faces
  /-- The ear meets the old skeleton exactly in its two ends. -/
  vertexSet_inter : V(ear) ∩ V(S.skel) = {source, target}
  /-- Every edge of the ear is a fresh name. -/
  edge_fresh : ∀ ⦃f⦄, f ∈ E(ear) → f ∉ S.cells
  /-- Every interior vertex of the ear is a fresh name. -/
  vertex_fresh : ∀ ⦃z⦄, z ∈ V(ear) → z ≠ source → z ≠ target → z ∉ S.cells
  /-- The first new 2-cell has a fresh name. -/
  face₁_notMem : face₁ ∉ S.cells
  /-- The second new 2-cell has a fresh name. -/
  face₂_notMem : face₂ ∉ S.cells
  /-- The first new 2-cell is not a cell of the ear either. -/
  face₁_notMem_ear : face₁ ∉ V(ear) ∪ E(ear)
  /-- Nor is the second. -/
  face₂_notMem_ear : face₂ ∉ V(ear) ∪ E(ear)
  /-- The two new 2-cells are distinct. -/
  face_ne : face₁ ≠ face₂
  /-- The cells below the split 2-cell are exactly the cells of its two boundary paths. -/
  sub_face : ∀ ⦃σ⦄, S.sub σ face ↔
    σ = face ∨ σ ∈ S.pathCells source path₁ ∪ S.pathCells source path₂
  /-- **The two boundary paths meet exactly at the two ends of the ear.** Not merely that they
  share no edge — see the counterexample in the docstring above. -/
  paths_meet : S.pathCells source path₁ ∩ S.pathCells source path₂ = {source, target}

namespace SplitData

variable {S : CellStructure γ} (d : S.SplitData)

/-- **The two boundary paths share no edge**, recovered from `paths_meet`: a common edge would
lie in the intersection, hence be one of the two ends, which are 0-cells. -/
theorem paths_disjoint ⦃f : γ⦄ (h₁ : f ∈ d.path₁) (h₂ : f ∈ d.path₂) : False := by
  have hmem : f ∈ S.pathCells d.source d.path₁ ∩ S.pathCells d.source d.path₂ :=
    ⟨Or.inl h₁, Or.inl h₂⟩
  rw [d.paths_meet] at hmem
  have hfE : f ∈ E(S.skel) := d.isPath₁.isWalk.edge_mem h₁
  rcases hmem with rfl | rfl
  exacts [S.disjoint_vertexSet_edgeSet.ne_of_mem d.isPath₁.left_mem hfE rfl,
    S.disjoint_vertexSet_edgeSet.ne_of_mem d.isPath₁.right_mem hfE rfl]

/-- All cells of the ear: its vertices, including its two old ends, and its edges. -/
def earCells : Set γ := V(d.ear) ∪ E(d.ear)

/-- The cells the split creates: the interior cells of the ear, its edges, and the two new
2-cells. The ear's two ends are *not* new — they are old vertices, and the blueprint is
explicit that they are their own parents. -/
def newCells : Set γ := (V(d.ear) \ {d.source, d.target}) ∪ E(d.ear) ∪ {d.face₁, d.face₂}

/-- The cells of the first boundary path. -/
def cells₁ : Set γ := S.pathCells d.source d.path₁

/-- The cells of the second boundary path. -/
def cells₂ : Set γ := S.pathCells d.source d.path₂

theorem source_mem_skel : d.source ∈ V(S.skel) := d.isPath₁.left_mem

theorem target_mem_skel : d.target ∈ V(S.skel) := d.isPath₁.right_mem

theorem source_mem_cells : d.source ∈ S.cells := S.mem_cells_of_mem_vertexSet d.source_mem_skel

theorem target_mem_cells : d.target ∈ S.cells := S.mem_cells_of_mem_vertexSet d.target_mem_skel

theorem face_mem_cells : d.face ∈ S.cells := S.mem_cells_of_mem_faces d.face_mem

theorem cells₁_subset : d.cells₁ ⊆ S.cells := pathCells_subset_cells d.isPath₁.isWalk

theorem cells₂_subset : d.cells₂ ⊆ S.cells := pathCells_subset_cells d.isPath₂.isWalk

/-- A vertex of the ear other than its two ends is a fresh name; an end is an old vertex. -/
theorem mem_cells_of_mem_ear_vertexSet {z : γ} (hz : z ∈ V(d.ear)) (h : z ∈ S.cells) :
    z = d.source ∨ z = d.target := by
  by_contra hcon
  push Not at hcon
  exact d.vertex_fresh hz hcon.1 hcon.2 h

variable {d}

theorem notMem_cells_of_mem_newCells {z : γ} (h : z ∈ d.newCells) : z ∉ S.cells := by
  rcases h with (⟨hz, hz'⟩ | hz) | hz
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz'
    push Not at hz'
    exact d.vertex_fresh hz hz'.1 hz'.2
  · exact d.edge_fresh hz
  · rcases hz with rfl | rfl
    exacts [d.face₁_notMem, d.face₂_notMem]

theorem notMem_newCells_of_mem_cells {z : γ} (h : z ∈ S.cells) : z ∉ d.newCells := fun hz =>
  notMem_cells_of_mem_newCells hz h

variable (d)

theorem face_notMem_newCells : d.face ∉ d.newCells := notMem_newCells_of_mem_cells d.face_mem_cells

theorem face₁_mem_newCells : d.face₁ ∈ d.newCells := Or.inr (Or.inl rfl)

theorem face₂_mem_newCells : d.face₂ ∈ d.newCells := Or.inr (Or.inr rfl)

theorem disjoint_edgeSet : Disjoint E(S.skel) E(d.ear) :=
  Set.disjoint_left.2 fun _ hz hz' => d.edge_fresh hz' (S.mem_cells_of_mem_edgeSet hz)

theorem compatible : S.skel.Compatible d.ear :=
  Graph.Compatible.of_disjoint_edgeSet d.disjoint_edgeSet

/-- The skeleton after the split: the old skeleton with the ear glued in along its two ends. -/
def skeleton : Graph γ γ := S.skel.union d.ear

@[simp] theorem skeleton_vertexSet : V(d.skeleton) = V(S.skel) ∪ V(d.ear) := rfl

@[simp] theorem skeleton_edgeSet : E(d.skeleton) = E(S.skel) ∪ E(d.ear) := rfl

theorem le_skeleton : S.skel ≤ d.skeleton := Graph.left_le_union _ _

theorem ear_le_skeleton : d.ear ≤ d.skeleton := d.compatible.right_le_union

theorem finite_ear_vertexSet : V(d.ear).Finite := by
  rw [d.isPathGraph.vertexSet_eq]; exact d.isPathGraph.isWalk.finite_walkVertices

theorem finite_ear_edgeSet : E(d.ear).Finite := by
  rw [d.isPathGraph.edgeSet_eq]; exact d.earWalk.finite_toSet

/-- **The abstract subcell relation after a 2-cell split.** Read off the blueprint's update
list, in order: the old pairs involving neither `R` nor a new cell; the reflexive pairs of the
new cells (see the fidelity note in the module docstring); the incidences along the ear; and
the cells of `P` and of `Bᵢ`, together with `Rᵢ` itself, below `Rᵢ`. No 2-cell is below
another. -/
def subRel : γ → γ → Prop := fun σ τ =>
  (σ ∉ d.newCells ∧ τ ∉ d.newCells ∧ σ ≠ d.face ∧ τ ≠ d.face ∧ S.sub σ τ) ∨
    (σ = τ ∧ σ ∈ d.newCells) ∨
    d.ear.Inc τ σ ∨
    (τ = d.face₁ ∧ (σ = d.face₁ ∨ σ ∈ d.earCells ∨ σ ∈ d.cells₁)) ∨
    (τ = d.face₂ ∧ (σ = d.face₂ ∨ σ ∈ d.earCells ∨ σ ∈ d.cells₂))

end SplitData

open scoped Classical in
/-- **Elementary operation 2: 2-cell splitting by an ear.** The abstract-data update of
`def:generated-structure`, operation 2.

As with `CellStructure.subdivideEdge`, the boundary walks are a raw datum: the two new 2-cells
get the concatenation of their boundary path with the reversed ear, and nothing below reads
the orientation. -/
noncomputable def splitFace (S : CellStructure γ) (d : S.SplitData) : CellStructure γ where
  skel := d.skeleton
  faces := insert d.face₁ (insert d.face₂ (S.faces \ {d.face}))
  outerGraph := S.outerGraph
  outerGraph_le := S.outerGraph_le.trans d.le_skeleton
  boundary F :=
    if F = d.face₁ then d.path₁ ++ d.earWalk.reverse
    else if F = d.face₂ then d.path₂ ++ d.earWalk.reverse
    else S.boundary F
  sub := d.subRel
  finite_vertexSet := S.finite_vertexSet.union d.finite_ear_vertexSet
  finite_edgeSet := S.finite_edgeSet.union d.finite_ear_edgeSet
  finite_faces := ((S.finite_faces.sdiff).insert _).insert _
  disjoint_vertexSet_edgeSet := by
    rw [Set.disjoint_left]
    rintro z (hz | hz) (hz' | hz')
    · exact Set.disjoint_left.1 S.disjoint_vertexSet_edgeSet hz hz'
    · exact d.edge_fresh hz' (S.mem_cells_of_mem_vertexSet hz)
    · rcases d.mem_cells_of_mem_ear_vertexSet hz (S.mem_cells_of_mem_edgeSet hz') with rfl | rfl
      · exact Set.disjoint_left.1 S.disjoint_vertexSet_edgeSet d.source_mem_skel hz'
      · exact Set.disjoint_left.1 S.disjoint_vertexSet_edgeSet d.target_mem_skel hz'
    · exact Set.disjoint_left.1 d.ear_disjoint hz hz'
  disjoint_faces_vertexSet := by
    rw [Set.disjoint_left]
    rintro z hz (hz' | hz')
    · rcases hz with rfl | rfl | ⟨hz, -⟩
      · exact d.face₁_notMem (S.mem_cells_of_mem_vertexSet hz')
      · exact d.face₂_notMem (S.mem_cells_of_mem_vertexSet hz')
      · exact Set.disjoint_left.1 S.disjoint_faces_vertexSet hz hz'
    · rcases hz with rfl | rfl | ⟨hz, -⟩
      · exact d.face₁_notMem_ear (Or.inl hz')
      · exact d.face₂_notMem_ear (Or.inl hz')
      · rcases d.mem_cells_of_mem_ear_vertexSet hz' (S.mem_cells_of_mem_faces hz) with rfl | rfl
        · exact Set.disjoint_left.1 S.disjoint_faces_vertexSet hz d.source_mem_skel
        · exact Set.disjoint_left.1 S.disjoint_faces_vertexSet hz d.target_mem_skel
  disjoint_faces_edgeSet := by
    rw [Set.disjoint_left]
    rintro z hz (hz' | hz')
    · rcases hz with rfl | rfl | ⟨hz, -⟩
      · exact d.face₁_notMem (S.mem_cells_of_mem_edgeSet hz')
      · exact d.face₂_notMem (S.mem_cells_of_mem_edgeSet hz')
      · exact Set.disjoint_left.1 S.disjoint_faces_edgeSet hz hz'
    · rcases hz with rfl | rfl | ⟨hz, -⟩
      · exact d.face₁_notMem_ear (Or.inr hz')
      · exact d.face₂_notMem_ear (Or.inr hz')
      · exact d.edge_fresh hz' (S.mem_cells_of_mem_faces hz)

variable {S : CellStructure γ} (c : S.SplitData)

@[simp] theorem splitFace_skel : (S.splitFace c).skel = c.skeleton := rfl

@[simp] theorem splitFace_faces :
    (S.splitFace c).faces = insert c.face₁ (insert c.face₂ (S.faces \ {c.face})) := rfl

@[simp] theorem splitFace_outerGraph : (S.splitFace c).outerGraph = S.outerGraph := rfl

@[simp] theorem splitFace_sub {σ τ : γ} : (S.splitFace c).sub σ τ ↔ c.subRel σ τ := Iff.rfl

/-- The cells after a split: the old ones except the split 2-cell, plus the ear's cells and the
two new 2-cells. (The ear's two ends are old cells and appear on both sides.) -/
theorem splitFace_cells : (S.splitFace c).cells = (S.cells \ {c.face}) ∪ c.newCells := by
  ext z
  simp only [cells, splitFace_skel, splitFace_faces, c.skeleton_vertexSet, c.skeleton_edgeSet,
    SplitData.newCells, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff]
  constructor
  · rintro ((hz | hz) | hz)
    · rcases hz with hz | hz
      · exact Or.inl ⟨S.mem_cells_of_mem_vertexSet hz,
          fun h => S.faces_ne_vertexSet c.face_mem hz h.symm⟩
      · by_cases hcell : z ∈ S.cells
        · rcases c.mem_cells_of_mem_ear_vertexSet hz hcell with rfl | rfl
          · exact Or.inl ⟨c.source_mem_cells,
              fun h => S.faces_ne_vertexSet c.face_mem c.source_mem_skel h.symm⟩
          · exact Or.inl ⟨c.target_mem_cells,
              fun h => S.faces_ne_vertexSet c.face_mem c.target_mem_skel h.symm⟩
        · refine Or.inr (Or.inl (Or.inl ⟨hz, ?_⟩))
          rintro (rfl | rfl)
          exacts [hcell c.source_mem_cells, hcell c.target_mem_cells]
    · rcases hz with hz | hz
      · exact Or.inl ⟨S.mem_cells_of_mem_edgeSet hz,
          fun h => S.faces_ne_edgeSet c.face_mem hz h.symm⟩
      · exact Or.inr (Or.inl (Or.inr hz))
    · rcases hz with rfl | rfl | ⟨hz, hz'⟩
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl ⟨S.mem_cells_of_mem_faces hz, hz'⟩
  · rintro (⟨hz, hz'⟩ | ((⟨hz, -⟩ | hz) | (rfl | rfl)))
    · rcases hz with (hz | hz) | hz
      · exact Or.inl (Or.inl (Or.inl hz))
      · exact Or.inl (Or.inr (Or.inl hz))
      · exact Or.inr (Or.inr (Or.inr ⟨hz, hz'⟩))
    · exact Or.inl (Or.inl (Or.inr hz))
    · exact Or.inl (Or.inr (Or.inr hz))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))

end CellStructure

/-! ### Generated matched cell structures -/

/-- **`def:generated-structure`**: the closure of a base structure under the two elementary
operations.

The base is a *parameter*. The blueprint's base is the initial matched cellulation of
`prop:initial-pair`, which is being built elsewhere; parameterising over it makes every theorem
below read "the invariants propagate", with the base case supplied by the producer of `S₀`.

`rem:intermediate-disconnection` is honoured by omission: the realizations of a generated
structure are required only to be weakly admissible — connectedness of the open nonboundary
part is waived — and nothing in this file, or in any statement about
`GeneratedStructure`, mentions that connectedness. -/
inductive GeneratedStructure (S₀ : CellStructure γ) : CellStructure γ → Prop
  /-- The base structure is generated, by the empty sequence of operations. -/
  | base : GeneratedStructure S₀ S₀
  /-- Subdividing an edge of a generated structure gives a generated structure. -/
  | subdivideEdge {S : CellStructure γ} (h : GeneratedStructure S₀ S) (d : S.SubdivData) :
      GeneratedStructure S₀ (S.subdivideEdge d)
  /-- Splitting a 2-cell of a generated structure by an ear gives a generated structure. -/
  | splitFace {S : CellStructure γ} (h : GeneratedStructure S₀ S) (d : S.SplitData) :
      GeneratedStructure S₀ (S.splitFace d)

namespace CellStructure

/-! ### The combinatorial invariants

Assertions (iii), (v) and (vi) of `lem:cellulation-invariants`, together with the abstract form
of (viii) and the bookkeeping facts about `≼_abs` that the blueprint's proof uses without
comment (the relation relates cells to cells, it is reflexive, and a vertex is below each edge
it bounds). They are bundled because the induction propagates them together: the preservation
proof of each one reads the others at the previous stage. -/

/-- The combinatorial invariants of `lem:cellulation-invariants`. -/
structure CombInvariants (S : CellStructure γ) : Prop where
  /-- `≼_abs` relates cells to cells. -/
  sub_mem_left : ∀ ⦃σ τ⦄, S.sub σ τ → σ ∈ S.cells
  /-- `≼_abs` relates cells to cells. -/
  sub_mem_right : ∀ ⦃σ τ⦄, S.sub σ τ → τ ∈ S.cells
  /-- `≼_abs` is reflexive on cells. The blueprint declares the reflexive pairs in the base
  relation and preserves them under both constructors. -/
  sub_refl : ∀ ⦃σ⦄, σ ∈ S.cells → S.sub σ σ
  /-- Each endpoint of an edge is a subcell of it. -/
  sub_isLink : ∀ ⦃f a b⦄, S.skel.IsLink f a b → S.sub a f
  /-- **Abstract (viii)**: no 2-cell is a subcell of anything but itself. -/
  face_maximal : ∀ ⦃F τ⦄, F ∈ S.faces → S.sub F τ → τ = F
  /-- **(iii)**: every 2-cell boundary contains a nonboundary edge. -/
  nonboundary_edge : ∀ ⦃F⦄, F ∈ S.faces → ∃ f ∈ E(S.skel), f ∉ E(S.outerGraph) ∧ S.sub f F
  /-- **(v)**: every cell is a subcell of at least one 2-cell. -/
  mem_face : ∀ ⦃σ⦄, σ ∈ S.cells → ∃ F ∈ S.faces, S.sub σ F
  /-- **(vi)**: every outer edge is a subcell of exactly one 2-cell. -/
  outerEdge_unique : OuterEdgeUniqueFace S

namespace CombInvariants

/-- The other endpoint of an edge is below it too. -/
theorem sub_isLink' {S : CellStructure γ} (hS : S.CombInvariants) ⦃f a b : γ⦄
    (h : S.skel.IsLink f a b) : S.sub b f := hS.sub_isLink h.symm

end CombInvariants

/-! ### Edge subdivision preserves the combinatorial invariants -/

namespace SubdivData

variable {S : CellStructure γ} (d : S.SubdivData)

theorem subRel_of_old {σ τ : γ} (hσc : σ ∈ S.cells) (hτc : τ ∈ S.cells)
    (hσ : σ ≠ d.edge) (hτ : τ ≠ d.edge) (h : S.sub σ τ) : d.subRel σ τ :=
  Or.inl ⟨notMem_newCells_of_mem_cells hσc, notMem_newCells_of_mem_cells hτc, hσ, hτ, h⟩

/-- On old cells other than the subdivided edge, the relation is unchanged: "all pairs not
involving `e` are unchanged". -/
theorem old_subRel_iff {σ τ : γ} (hσc : σ ∈ S.cells) (hτc : τ ∈ S.cells)
    (hσ : σ ≠ d.edge) (hτ : τ ≠ d.edge) : d.subRel σ τ ↔ S.sub σ τ := by
  refine ⟨fun h => ?_, d.subRel_of_old hσc hτc hσ hτ⟩
  rcases h with ⟨-, -, -, -, h⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -, -⟩
  · exact h
  · exact absurd hσc (notMem_cells_of_mem_newCells h)
  · exact absurd (h ▸ hσc) d.newVertex_notMem
  · exact absurd (h ▸ hτc) d.newEdge₁_notMem
  · exact absurd (h ▸ hτc) d.newEdge₂_notMem
  · exact absurd hσc (notMem_cells_of_mem_newCells h)

/-- A new cell is below exactly the old strict supercells of the subdivided edge. -/
theorem newCells_subRel_iff {σ τ : γ} (hσ : σ ∈ d.newCells) (hτc : τ ∈ S.cells) :
    d.subRel σ τ ↔ (τ ≠ d.edge ∧ S.sub d.edge τ) := by
  refine ⟨fun h => ?_, fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hσ, h.1, h.2⟩))))⟩
  rcases h with ⟨h, -, -, -, -⟩ | ⟨h, -⟩ | ⟨-, h | h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | h
  · exact absurd hσ h
  · exact absurd (h ▸ hσ) (notMem_newCells_of_mem_cells hτc)
  · exact absurd (h ▸ hτc) d.newEdge₁_notMem
  · exact absurd (h ▸ hτc) d.newEdge₂_notMem
  · exact absurd (h ▸ hτc) d.newEdge₁_notMem
  · exact absurd (h ▸ hτc) d.newEdge₂_notMem
  · exact h.2

theorem mem_subdivideEdge_cells_of_old {z : γ} (hz : z ∈ S.cells) (hze : z ≠ d.edge) :
    z ∈ (S.subdivideEdge d).cells := by
  rw [subdivideEdge_cells]; exact Or.inl ⟨hz, hze⟩

theorem mem_subdivideEdge_cells_of_new {z : γ} (hz : z ∈ d.newCells) :
    z ∈ (S.subdivideEdge d).cells := by
  rw [subdivideEdge_cells]; exact Or.inr hz

theorem left_ne_edge : d.left ≠ d.edge :=
  S.vertexSet_ne_edgeSet d.isLink.left_mem d.edge_mem_edgeSet

theorem right_ne_edge : d.right ≠ d.edge :=
  S.vertexSet_ne_edgeSet d.isLink.right_mem d.edge_mem_edgeSet

/-- **Edge subdivision preserves the combinatorial invariants**: the induction step of
assertions (iii), (v), (vi) — and of abstract (viii) — over the first constructor. -/
theorem combInvariants (hS : S.CombInvariants) : (S.subdivideEdge d).CombInvariants where
  sub_mem_left := by
    rintro σ τ (⟨-, -, hσ, -, h⟩ | ⟨-, h⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨h, -, -⟩)
    · exact d.mem_subdivideEdge_cells_of_old (hS.sub_mem_left h) hσ
    · exact d.mem_subdivideEdge_cells_of_new h
    · exact d.mem_subdivideEdge_cells_of_new (Or.inl rfl)
    · exact d.mem_subdivideEdge_cells_of_old d.left_mem_cells d.left_ne_edge
    · exact d.mem_subdivideEdge_cells_of_old d.right_mem_cells d.right_ne_edge
    · exact d.mem_subdivideEdge_cells_of_new h
  sub_mem_right := by
    rintro σ τ (⟨-, -, -, hτ, h⟩ | ⟨rfl, h⟩ | ⟨-, rfl | rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, hτ, h⟩)
    · exact d.mem_subdivideEdge_cells_of_old (hS.sub_mem_right h) hτ
    · exact d.mem_subdivideEdge_cells_of_new h
    · exact d.mem_subdivideEdge_cells_of_new (Or.inr (Or.inl rfl))
    · exact d.mem_subdivideEdge_cells_of_new (Or.inr (Or.inr rfl))
    · exact d.mem_subdivideEdge_cells_of_new (Or.inr (Or.inl rfl))
    · exact d.mem_subdivideEdge_cells_of_new (Or.inr (Or.inr rfl))
    · exact d.mem_subdivideEdge_cells_of_old (hS.sub_mem_right h) hτ
  sub_refl := by
    intro σ hσ
    rw [subdivideEdge_cells] at hσ
    rcases hσ with ⟨hσ, hσe⟩ | hσ
    · exact d.subRel_of_old hσ hσ hσe hσe (hS.sub_refl hσ)
    · exact Or.inr (Or.inl ⟨rfl, hσ⟩)
  sub_isLink := by
    intro f a b hl
    rw [subdivideEdge_skel, d.skeleton_isLink] at hl
    rcases hl with ⟨hl, hfe, -, -⟩ | ⟨rfl, hs⟩ | ⟨rfl, hs⟩
    · exact d.subRel_of_old (S.mem_cells_of_mem_vertexSet hl.left_mem)
        (S.mem_cells_of_mem_edgeSet hl.edge_mem)
        (S.vertexSet_ne_edgeSet hl.left_mem d.edge_mem_edgeSet) hfe (hS.sub_isLink hl)
    · rcases Sym2.eq_iff.1 hs with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
    · rcases Sym2.eq_iff.1 hs with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  face_maximal := by
    intro F τ hF h
    rw [subdivideEdge_faces] at hF
    have hFc : F ∈ S.cells := S.mem_cells_of_mem_faces hF
    have hFe : F ≠ d.edge := S.faces_ne_edgeSet hF d.edge_mem_edgeSet
    rcases h with ⟨-, -, -, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -, -⟩
    · exact hS.face_maximal hF h
    · exact h.symm
    · exact absurd (h ▸ hFc) d.newVertex_notMem
    · exact absurd (S.faces_ne_vertexSet hF d.isLink.left_mem) (not_not.2 h)
    · exact absurd (S.faces_ne_vertexSet hF d.isLink.right_mem) (not_not.2 h)
    · exact absurd hFc (notMem_cells_of_mem_newCells h)
  nonboundary_edge := by
    intro F hF
    rw [subdivideEdge_faces] at hF
    obtain ⟨f, hfE, hfO, hfsub⟩ := hS.nonboundary_edge hF
    have hFc : F ∈ S.cells := S.mem_cells_of_mem_faces hF
    have hFe : F ≠ d.edge := S.faces_ne_edgeSet hF d.edge_mem_edgeSet
    by_cases hfe : f = d.edge
    · subst hfe
      refine ⟨d.newEdge₁, ?_, ?_, ?_⟩
      · rw [subdivideEdge_skel, d.skeleton_edgeSet]; exact Set.mem_insert _ _
      · rw [subdivideEdge_outerGraph, d.outer_eq hfO]; exact d.newEdge₁_notMem_outer
      · exact (d.newCells_subRel_iff (Or.inr (Or.inl rfl)) hFc).2 ⟨hFe, hfsub⟩
    · refine ⟨f, ?_, ?_, ?_⟩
      · rw [subdivideEdge_skel, d.skeleton_edgeSet]
        exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨hfE, hfe⟩)
      · rw [subdivideEdge_outerGraph]
        rintro (⟨hz, -⟩ | ⟨hz, -⟩)
        · exact hfO hz
        · rcases hz with rfl | rfl
          exacts [d.newEdge₁_notMem (S.mem_cells_of_mem_edgeSet hfE),
            d.newEdge₂_notMem (S.mem_cells_of_mem_edgeSet hfE)]
      · exact d.subRel_of_old (S.mem_cells_of_mem_edgeSet hfE) hFc hfe hFe hfsub
  mem_face := by
    intro σ hσ
    rw [subdivideEdge_cells] at hσ
    rcases hσ with ⟨hσ, hσe⟩ | hσ
    · obtain ⟨F, hF, hsub⟩ := hS.mem_face hσ
      exact ⟨F, hF, d.subRel_of_old hσ (S.mem_cells_of_mem_faces hF) hσe
        (S.faces_ne_edgeSet hF d.edge_mem_edgeSet) hsub⟩
    · obtain ⟨F, hF, hsub⟩ := hS.mem_face d.edge_mem_cells
      exact ⟨F, hF, (d.newCells_subRel_iff hσ (S.mem_cells_of_mem_faces hF)).2
        ⟨S.faces_ne_edgeSet hF d.edge_mem_edgeSet, hsub⟩⟩
  outerEdge_unique := by
    intro f hf
    rw [subdivideEdge_outerGraph, outer, subdivGraph_edgeSet] at hf
    rcases hf with ⟨hfO, hfe⟩ | ⟨hfnew, hlink⟩
    · obtain ⟨F, ⟨hF, hsub⟩, huniq⟩ := hS.outerEdge_unique hfO
      have hfc : f ∈ S.cells :=
        S.mem_cells_of_mem_edgeSet (S.outerGraph_le.edgeSet_mono hfO)
      refine ⟨F, ⟨hF, d.subRel_of_old hfc (S.mem_cells_of_mem_faces hF) hfe
        (S.faces_ne_edgeSet hF d.edge_mem_edgeSet) hsub⟩, fun T hT => ?_⟩
      exact huniq T ⟨hT.1, (d.old_subRel_iff hfc (S.mem_cells_of_mem_faces hT.1) hfe
        (S.faces_ne_edgeSet hT.1 d.edge_mem_edgeSet)).1 hT.2⟩
    · have hfnew' : f ∈ d.newCells := by
        rcases hfnew with rfl | rfl
        exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
      obtain ⟨F, ⟨hF, hsub⟩, huniq⟩ := hS.outerEdge_unique hlink.edge_mem
      refine ⟨F, ⟨hF, (d.newCells_subRel_iff hfnew' (S.mem_cells_of_mem_faces hF)).2
        ⟨S.faces_ne_edgeSet hF d.edge_mem_edgeSet, hsub⟩⟩, fun T hT => ?_⟩
      exact huniq T ⟨hT.1, ((d.newCells_subRel_iff hfnew'
        (S.mem_cells_of_mem_faces hT.1)).1 hT.2).2⟩

/-! #### The parent map of an edge subdivision -/

open scoped Classical in
/-- **The parent map of one edge subdivision** — assertion (iv). The three new cells have the
subdivided edge as parent; every surviving cell is its own parent. -/
noncomputable def parent : γ → γ := fun σ => if σ ∈ d.newCells then d.edge else σ

theorem parent_of_mem_newCells {σ : γ} (h : σ ∈ d.newCells) : d.parent σ = d.edge := by
  rw [parent]; exact if_pos h

theorem parent_of_notMem_newCells {σ : γ} (h : σ ∉ d.newCells) : d.parent σ = σ := by
  rw [parent]; exact if_neg h

theorem parent_of_mem_cells {σ : γ} (h : σ ∈ S.cells) : d.parent σ = σ :=
  d.parent_of_notMem_newCells (notMem_newCells_of_mem_cells h)

/-- **Assertion (iv), the compatibility clause**: `σ ≼ τ` in the refined structure implies
`par σ ≼ par τ` in the old one. -/
theorem sub_parent (hS : S.CombInvariants) {σ τ : γ} (h : (S.subdivideEdge d).sub σ τ) :
    S.sub (d.parent σ) (d.parent τ) := by
  rcases h with ⟨hσ, hτ, -, -, h⟩ | ⟨rfl, hσ⟩ | ⟨rfl, hτ⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hσ, -, h⟩
  · rw [d.parent_of_notMem_newCells hσ, d.parent_of_notMem_newCells hτ]; exact h
  · rw [d.parent_of_mem_newCells hσ]; exact hS.sub_refl d.edge_mem_cells
  · rw [d.parent_of_mem_newCells (Or.inl rfl)]
    rcases hτ with rfl | rfl
    · rw [d.parent_of_mem_newCells (Or.inr (Or.inl rfl))]; exact hS.sub_refl d.edge_mem_cells
    · rw [d.parent_of_mem_newCells (Or.inr (Or.inr rfl))]; exact hS.sub_refl d.edge_mem_cells
  · rw [d.parent_of_mem_cells d.left_mem_cells, d.parent_of_mem_newCells (Or.inr (Or.inl rfl))]
    exact hS.sub_isLink d.isLink
  · rw [d.parent_of_mem_cells d.right_mem_cells, d.parent_of_mem_newCells (Or.inr (Or.inr rfl))]
    exact hS.sub_isLink' d.isLink
  · rw [d.parent_of_mem_newCells hσ, d.parent_of_mem_cells (hS.sub_mem_right h)]; exact h

end SubdivData

/-! ### A 2-cell split preserves the combinatorial invariants -/

namespace SplitData

variable {S : CellStructure γ} (d : S.SplitData)

theorem source_mem_cells₁ : d.source ∈ d.cells₁ := Or.inr Graph.mem_walkVertices_self

theorem target_mem_cells₁ : d.target ∈ d.cells₁ := Or.inr d.isPath₁.target_mem_walkVertices

theorem cells₁_ne_face {σ : γ} (h : σ ∈ d.cells₁) : σ ≠ d.face := by
  rcases h with h | h
  · exact fun heq => S.faces_ne_edgeSet d.face_mem (d.isPath₁.edge_mem h) heq.symm
  · exact fun heq =>
      S.faces_ne_vertexSet d.face_mem (d.isPath₁.isWalk.walkVertices_subset h) heq.symm

theorem cells₂_ne_face {σ : γ} (h : σ ∈ d.cells₂) : σ ≠ d.face := by
  rcases h with h | h
  · exact fun heq => S.faces_ne_edgeSet d.face_mem (d.isPath₂.edge_mem h) heq.symm
  · exact fun heq =>
      S.faces_ne_vertexSet d.face_mem (d.isPath₂.isWalk.walkVertices_subset h) heq.symm

theorem notMem_faces_of_mem_cells₁ {σ : γ} (h : σ ∈ d.cells₁) (hσ : σ ∈ S.faces) : False := by
  rcases h with h | h
  · exact S.faces_ne_edgeSet hσ (d.isPath₁.edge_mem h) rfl
  · exact S.faces_ne_vertexSet hσ (d.isPath₁.isWalk.walkVertices_subset h) rfl

theorem notMem_faces_of_mem_cells₂ {σ : γ} (h : σ ∈ d.cells₂) (hσ : σ ∈ S.faces) : False := by
  rcases h with h | h
  · exact S.faces_ne_edgeSet hσ (d.isPath₂.edge_mem h) rfl
  · exact S.faces_ne_vertexSet hσ (d.isPath₂.isWalk.walkVertices_subset h) rfl

/-- An edge of the skeleton belongs to the cells of a boundary path exactly when it is one of
that path's edges — a vertex of the walk cannot be an edge name. -/
theorem edge_mem_cells₁_iff {f : γ} (hf : f ∈ E(S.skel)) : f ∈ d.cells₁ ↔ f ∈ d.path₁ := by
  refine ⟨fun h => ?_, fun h => Or.inl h⟩
  rcases h with h | h
  · exact h
  · exact absurd rfl (S.vertexSet_ne_edgeSet (d.isPath₁.isWalk.walkVertices_subset h) hf)

theorem edge_mem_cells₂_iff {f : γ} (hf : f ∈ E(S.skel)) : f ∈ d.cells₂ ↔ f ∈ d.path₂ := by
  refine ⟨fun h => ?_, fun h => Or.inl h⟩
  rcases h with h | h
  · exact h
  · exact absurd rfl (S.vertexSet_ne_edgeSet (d.isPath₂.isWalk.walkVertices_subset h) hf)

/-- The ear has at least one edge: its two ends are distinct, so its walk is not empty. -/
theorem exists_ear_edge : ∃ f, f ∈ E(d.ear) := by
  rcases hw : d.earWalk with _ | ⟨f, rest⟩
  · exfalso
    have hmem := d.isPathGraph.target_mem
    rw [d.isPathGraph.vertexSet_eq, hw, Graph.walkVertices_nil, Set.mem_singleton_iff] at hmem
    exact d.source_ne_target hmem.symm
  · exact ⟨f, d.isPathGraph.mem_edgeSet (by rw [hw]; exact List.mem_cons_self ..)⟩

theorem subRel_of_old {σ τ : γ} (hσc : σ ∈ S.cells) (hτc : τ ∈ S.cells)
    (hσ : σ ≠ d.face) (hτ : τ ≠ d.face) (h : S.sub σ τ) : d.subRel σ τ :=
  Or.inl ⟨notMem_newCells_of_mem_cells hσc, notMem_newCells_of_mem_cells hτc, hσ, hτ, h⟩

/-- On old cells other than the split 2-cell, the relation is unchanged: "all pairs not
involving `R` or the new cells are unchanged". -/
theorem old_subRel_iff {σ τ : γ} (hσc : σ ∈ S.cells) (hτc : τ ∈ S.cells)
    (hσ : σ ≠ d.face) (hτ : τ ≠ d.face) : d.subRel σ τ ↔ S.sub σ τ := by
  refine ⟨fun h => ?_, d.subRel_of_old hσc hτc hσ hτ⟩
  rcases h with ⟨-, -, -, -, h⟩ | ⟨-, h⟩ | h | ⟨h, -⟩ | ⟨h, -⟩
  · exact h
  · exact absurd hσc (notMem_cells_of_mem_newCells h)
  · exact absurd hτc (d.edge_fresh h.edge_mem)
  · exact absurd (h ▸ hτc) d.face₁_notMem
  · exact absurd (h ▸ hτc) d.face₂_notMem

/-- The cells below the first new 2-cell are exactly the ear's cells, the first boundary path's
cells, and itself. -/
theorem subRel_face₁_iff {σ : γ} :
    d.subRel σ d.face₁ ↔ (σ = d.face₁ ∨ σ ∈ d.earCells ∨ σ ∈ d.cells₁) := by
  refine ⟨fun h => ?_, fun h => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))⟩
  rcases h with ⟨-, h, -, -, -⟩ | ⟨h, -⟩ | h | ⟨-, h⟩ | ⟨h, -⟩
  · exact absurd d.face₁_mem_newCells h
  · exact Or.inl h
  · exact absurd h.edge_mem fun hh => d.face₁_notMem_ear (Or.inr hh)
  · exact h
  · exact absurd h d.face_ne

theorem subRel_face₂_iff {σ : γ} :
    d.subRel σ d.face₂ ↔ (σ = d.face₂ ∨ σ ∈ d.earCells ∨ σ ∈ d.cells₂) := by
  refine ⟨fun h => ?_, fun h => Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h⟩)))⟩
  rcases h with ⟨-, h, -, -, -⟩ | ⟨h, -⟩ | h | ⟨h, -⟩ | ⟨-, h⟩
  · exact absurd d.face₂_mem_newCells h
  · exact Or.inl h
  · exact absurd h.edge_mem fun hh => d.face₂_notMem_ear (Or.inr hh)
  · exact absurd h.symm d.face_ne
  · exact h

theorem mem_splitFace_cells_of_old {z : γ} (hz : z ∈ S.cells) (hzf : z ≠ d.face) :
    z ∈ (S.splitFace d).cells := by
  rw [splitFace_cells]; exact Or.inl ⟨hz, hzf⟩

theorem mem_splitFace_cells_of_new {z : γ} (hz : z ∈ d.newCells) :
    z ∈ (S.splitFace d).cells := by
  rw [splitFace_cells]; exact Or.inr hz

theorem mem_splitFace_cells_of_ear {z : γ} (hz : z ∈ d.earCells) :
    z ∈ (S.splitFace d).cells := by
  rcases hz with hz | hz
  · by_cases hc : z ∈ S.cells
    · rcases d.mem_cells_of_mem_ear_vertexSet hz hc with rfl | rfl
      · exact d.mem_splitFace_cells_of_old hc fun h =>
          S.faces_ne_vertexSet d.face_mem d.source_mem_skel h.symm
      · exact d.mem_splitFace_cells_of_old hc fun h =>
          S.faces_ne_vertexSet d.face_mem d.target_mem_skel h.symm
    · refine d.mem_splitFace_cells_of_new (Or.inl (Or.inl ⟨hz, ?_⟩))
      rintro (rfl | rfl)
      exacts [hc d.source_mem_cells, hc d.target_mem_cells]
  · exact d.mem_splitFace_cells_of_new (Or.inl (Or.inr hz))

/-- **A 2-cell split preserves the combinatorial invariants**: the induction step of assertions
(iii), (v), (vi) — and of abstract (viii) — over the second constructor. -/
theorem combInvariants (hS : S.CombInvariants) : (S.splitFace d).CombInvariants where
  sub_mem_left := by
    rintro σ τ (⟨-, -, hσ, -, h⟩ | ⟨-, h⟩ | h | ⟨-, h⟩ | ⟨-, h⟩)
    · exact d.mem_splitFace_cells_of_old (hS.sub_mem_left h) hσ
    · exact d.mem_splitFace_cells_of_new h
    · exact d.mem_splitFace_cells_of_ear (Or.inl h.vertex_mem)
    · rcases h with rfl | h | h
      · exact d.mem_splitFace_cells_of_new d.face₁_mem_newCells
      · exact d.mem_splitFace_cells_of_ear h
      · exact d.mem_splitFace_cells_of_old (d.cells₁_subset h) (d.cells₁_ne_face h)
    · rcases h with rfl | h | h
      · exact d.mem_splitFace_cells_of_new d.face₂_mem_newCells
      · exact d.mem_splitFace_cells_of_ear h
      · exact d.mem_splitFace_cells_of_old (d.cells₂_subset h) (d.cells₂_ne_face h)
  sub_mem_right := by
    rintro σ τ (⟨-, -, -, hτ, h⟩ | ⟨rfl, h⟩ | h | ⟨rfl, -⟩ | ⟨rfl, -⟩)
    · exact d.mem_splitFace_cells_of_old (hS.sub_mem_right h) hτ
    · exact d.mem_splitFace_cells_of_new h
    · exact d.mem_splitFace_cells_of_ear (Or.inr h.edge_mem)
    · exact d.mem_splitFace_cells_of_new d.face₁_mem_newCells
    · exact d.mem_splitFace_cells_of_new d.face₂_mem_newCells
  sub_refl := by
    intro σ hσ
    rw [splitFace_cells] at hσ
    rcases hσ with ⟨hσ, hσf⟩ | hσ
    · exact d.subRel_of_old hσ hσ hσf hσf (hS.sub_refl hσ)
    · exact Or.inr (Or.inl ⟨rfl, hσ⟩)
  sub_isLink := by
    intro f a b hl
    rw [splitFace_skel, skeleton, d.compatible.union_isLink] at hl
    rcases hl with hl | hl
    · exact d.subRel_of_old (S.mem_cells_of_mem_vertexSet hl.left_mem)
        (S.mem_cells_of_mem_edgeSet hl.edge_mem)
        (fun h => S.faces_ne_vertexSet d.face_mem hl.left_mem h.symm)
        (fun h => S.faces_ne_edgeSet d.face_mem hl.edge_mem h.symm) (hS.sub_isLink hl)
    · exact Or.inr (Or.inr (Or.inl ⟨b, hl⟩))
  face_maximal := by
    intro F τ hF h
    rw [splitFace_faces] at hF
    rcases hF with rfl | rfl | ⟨hF, hFne⟩
    · rcases h with ⟨h, -, -, -, -⟩ | ⟨h, -⟩ | h | ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd d.face₁_mem_newCells h
      · exact h.symm
      · exact absurd h.vertex_mem fun hh => d.face₁_notMem_ear (Or.inl hh)
      · exact h
      · rcases h with h | h | h
        · exact absurd h d.face_ne
        · exact absurd h d.face₁_notMem_ear
        · exact absurd (d.cells₂_subset h) d.face₁_notMem
    · rcases h with ⟨h, -, -, -, -⟩ | ⟨h, -⟩ | h | ⟨-, h⟩ | ⟨h, -⟩
      · exact absurd d.face₂_mem_newCells h
      · exact h.symm
      · exact absurd h.vertex_mem fun hh => d.face₂_notMem_ear (Or.inl hh)
      · rcases h with h | h | h
        · exact absurd h.symm d.face_ne
        · exact absurd h d.face₂_notMem_ear
        · exact absurd (d.cells₁_subset h) d.face₂_notMem
      · exact h
    · have hFc : F ∈ S.cells := S.mem_cells_of_mem_faces hF
      have hFear : F ∉ d.earCells := by
        rintro (hh | hh)
        · rcases d.mem_cells_of_mem_ear_vertexSet hh hFc with rfl | rfl
          exacts [S.faces_ne_vertexSet hF d.source_mem_skel rfl,
            S.faces_ne_vertexSet hF d.target_mem_skel rfl]
        · exact d.edge_fresh hh hFc
      rcases h with ⟨-, -, -, -, h⟩ | ⟨-, h⟩ | h | ⟨-, h⟩ | ⟨-, h⟩
      · exact hS.face_maximal hF h
      · exact absurd hFc (notMem_cells_of_mem_newCells h)
      · exact absurd (Or.inl h.vertex_mem) hFear
      · rcases h with rfl | h | h
        · exact absurd hFc d.face₁_notMem
        · exact absurd h hFear
        · exact (d.notMem_faces_of_mem_cells₁ h hF).elim
      · rcases h with rfl | h | h
        · exact absurd hFc d.face₂_notMem
        · exact absurd h hFear
        · exact (d.notMem_faces_of_mem_cells₂ h hF).elim
  nonboundary_edge := by
    intro F hF
    rw [splitFace_faces] at hF
    obtain ⟨f, hf⟩ := d.exists_ear_edge
    have hfnew : f ∈ E((S.splitFace d).skel) := Or.inr hf
    have hfout : f ∉ E((S.splitFace d).outerGraph) := by
      rw [splitFace_outerGraph]
      exact fun hh => d.edge_fresh hf (S.mem_cells_of_mem_edgeSet (S.outerGraph_le.edgeSet_mono hh))
    rcases hF with rfl | rfl | ⟨hF, hFne⟩
    · exact ⟨f, hfnew, hfout, d.subRel_face₁_iff.2 (Or.inr (Or.inl (Or.inr hf)))⟩
    · exact ⟨f, hfnew, hfout, d.subRel_face₂_iff.2 (Or.inr (Or.inl (Or.inr hf)))⟩
    · obtain ⟨g, hgE, hgO, hgsub⟩ := hS.nonboundary_edge hF
      refine ⟨g, Or.inl hgE, hgO, d.subRel_of_old (S.mem_cells_of_mem_edgeSet hgE)
        (S.mem_cells_of_mem_faces hF) (fun h => S.faces_ne_edgeSet d.face_mem hgE h.symm)
        hFne hgsub⟩
  mem_face := by
    intro σ hσ
    rw [splitFace_cells] at hσ
    rcases hσ with ⟨hσ, hσf⟩ | hσ
    · obtain ⟨F, hF, hsub⟩ := hS.mem_face hσ
      by_cases hFf : F = d.face
      · subst hFf
        rcases d.sub_face.1 hsub with h | h | h
        · exact absurd h hσf
        · exact ⟨d.face₁, Set.mem_insert _ _, d.subRel_face₁_iff.2 (Or.inr (Or.inr h))⟩
        · exact ⟨d.face₂, Set.mem_insert_of_mem _ (Set.mem_insert _ _),
            d.subRel_face₂_iff.2 (Or.inr (Or.inr h))⟩
      · exact ⟨F, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨hF, hFf⟩),
          d.subRel_of_old hσ (S.mem_cells_of_mem_faces hF) hσf
            hFf hsub⟩
    · rcases hσ with (⟨hσ, -⟩ | hσ) | hσ
      · exact ⟨d.face₁, Set.mem_insert _ _,
          d.subRel_face₁_iff.2 (Or.inr (Or.inl (Or.inl hσ)))⟩
      · exact ⟨d.face₁, Set.mem_insert _ _,
          d.subRel_face₁_iff.2 (Or.inr (Or.inl (Or.inr hσ)))⟩
      · rcases hσ with rfl | rfl
        · exact ⟨d.face₁, Set.mem_insert _ _, d.subRel_face₁_iff.2 (Or.inl rfl)⟩
        · exact ⟨d.face₂, Set.mem_insert_of_mem _ (Set.mem_insert _ _),
            d.subRel_face₂_iff.2 (Or.inl rfl)⟩
  outerEdge_unique := by
    intro f hf
    rw [splitFace_outerGraph] at hf
    have hfE : f ∈ E(S.skel) := S.outerGraph_le.edgeSet_mono hf
    have hfc : f ∈ S.cells := S.mem_cells_of_mem_edgeSet hfE
    have hff : f ≠ d.face := fun h => S.faces_ne_edgeSet d.face_mem hfE h.symm
    have hfear : f ∉ d.earCells := by
      rintro (hh | hh)
      · rcases d.mem_cells_of_mem_ear_vertexSet hh hfc with rfl | rfl
        exacts [S.vertexSet_ne_edgeSet d.source_mem_skel hfE rfl,
          S.vertexSet_ne_edgeSet d.target_mem_skel hfE rfl]
      · exact d.edge_fresh hh hfc
    obtain ⟨F, ⟨hF, hsub⟩, huniq⟩ := hS.outerEdge_unique hf
    by_cases hFf : F = d.face
    · subst hFf
      -- the old incident 2-cell is the one being split: exactly one boundary path carries `f`
      have hcells : f ∈ d.cells₁ ∨ f ∈ d.cells₂ := by
        rcases d.sub_face.1 hsub with h | h | h
        exacts [absurd h hff, Or.inl h, Or.inr h]
      have hexcl : ¬ (f ∈ d.cells₁ ∧ f ∈ d.cells₂) := fun ⟨h₁, h₂⟩ =>
        d.paths_disjoint ((d.edge_mem_cells₁_iff hfE).1 h₁) ((d.edge_mem_cells₂_iff hfE).1 h₂)
      have hother : ∀ T, T ∈ S.faces → T ≠ d.face → ¬ S.sub f T := fun T hT hTf hsubT =>
        hTf (huniq T ⟨hT, hsubT⟩ ▸ rfl)
      rcases hcells with h | h
      · refine ⟨d.face₁, ⟨Set.mem_insert _ _, d.subRel_face₁_iff.2 (Or.inr (Or.inr h))⟩,
          fun T hT => ?_⟩
        rcases hT.1 with rfl | rfl | ⟨hT', hT''⟩
        · rfl
        · rcases d.subRel_face₂_iff.1 hT.2 with hh | hh | hh
          · exact absurd (hh ▸ hfc) d.face₂_notMem
          · exact absurd hh hfear
          · exact absurd ⟨h, hh⟩ hexcl
        · exact absurd ((d.old_subRel_iff hfc (S.mem_cells_of_mem_faces hT') hff hT'').1 hT.2)
            (hother T hT' hT'')
      · refine ⟨d.face₂, ⟨Set.mem_insert_of_mem _ (Set.mem_insert _ _),
          d.subRel_face₂_iff.2 (Or.inr (Or.inr h))⟩, fun T hT => ?_⟩
        rcases hT.1 with rfl | rfl | ⟨hT', hT''⟩
        · rcases d.subRel_face₁_iff.1 hT.2 with hh | hh | hh
          · exact absurd (hh ▸ hfc) d.face₁_notMem
          · exact absurd hh hfear
          · exact absurd ⟨hh, h⟩ hexcl
        · rfl
        · exact absurd ((d.old_subRel_iff hfc (S.mem_cells_of_mem_faces hT') hff hT'').1 hT.2)
            (hother T hT' hT'')
    · refine ⟨F, ⟨Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨hF, hFf⟩),
        d.subRel_of_old hfc (S.mem_cells_of_mem_faces hF) hff hFf hsub⟩, fun T hT => ?_⟩
      rcases hT.1 with rfl | rfl | ⟨hT', hT''⟩
      · rcases d.subRel_face₁_iff.1 hT.2 with hh | hh | hh
        · exact absurd (hh ▸ hfc) d.face₁_notMem
        · exact absurd hh hfear
        · exact absurd (huniq d.face ⟨d.face_mem, d.sub_face.2 (Or.inr (Or.inl hh))⟩).symm hFf
      · rcases d.subRel_face₂_iff.1 hT.2 with hh | hh | hh
        · exact absurd (hh ▸ hfc) d.face₂_notMem
        · exact absurd hh hfear
        · exact absurd (huniq d.face ⟨d.face_mem, d.sub_face.2 (Or.inr (Or.inr hh))⟩).symm hFf
      · exact huniq T ⟨hT', (d.old_subRel_iff hfc (S.mem_cells_of_mem_faces hT') hff hT'').1 hT.2⟩

/-! #### The parent map of a 2-cell split -/

open scoped Classical in
/-- **The parent map of one 2-cell split** — assertion (iv). The ear's interior cells and both
new 2-cells have the split 2-cell as parent; every surviving cell — including the ear's two
endpoints, which the split does not create — is its own parent. -/
noncomputable def parent : γ → γ := fun σ => if σ ∈ d.newCells then d.face else σ

theorem parent_of_mem_newCells {σ : γ} (h : σ ∈ d.newCells) : d.parent σ = d.face := by
  rw [parent]; exact if_pos h

theorem parent_of_notMem_newCells {σ : γ} (h : σ ∉ d.newCells) : d.parent σ = σ := by
  rw [parent]; exact if_neg h

theorem parent_of_mem_cells {σ : γ} (h : σ ∈ S.cells) : d.parent σ = σ :=
  d.parent_of_notMem_newCells (notMem_newCells_of_mem_cells h)

theorem sub_parent_of_mem_cells₁ {σ : γ} (h : σ ∈ d.cells₁) : S.sub (d.parent σ) d.face := by
  rw [d.parent_of_mem_cells (d.cells₁_subset h)]; exact d.sub_face.2 (Or.inr (Or.inl h))

theorem sub_parent_of_mem_cells₂ {σ : γ} (h : σ ∈ d.cells₂) : S.sub (d.parent σ) d.face := by
  rw [d.parent_of_mem_cells (d.cells₂_subset h)]; exact d.sub_face.2 (Or.inr (Or.inr h))

theorem sub_parent_of_mem_earCells (hS : S.CombInvariants) {σ : γ} (h : σ ∈ d.earCells) :
    S.sub (d.parent σ) d.face := by
  rcases h with h | h
  · by_cases hc : σ ∈ S.cells
    · rcases d.mem_cells_of_mem_ear_vertexSet h hc with rfl | rfl
      · exact d.sub_parent_of_mem_cells₁ d.source_mem_cells₁
      · exact d.sub_parent_of_mem_cells₁ d.target_mem_cells₁
    · rw [d.parent_of_mem_newCells (Or.inl (Or.inl ⟨h, by
        rintro (rfl | rfl)
        exacts [hc d.source_mem_cells, hc d.target_mem_cells]⟩))]
      exact hS.sub_refl d.face_mem_cells
  · rw [d.parent_of_mem_newCells (Or.inl (Or.inr h))]; exact hS.sub_refl d.face_mem_cells

/-- **Assertion (iv), the compatibility clause**, for a 2-cell split. -/
theorem sub_parent (hS : S.CombInvariants) {σ τ : γ} (h : (S.splitFace d).sub σ τ) :
    S.sub (d.parent σ) (d.parent τ) := by
  rcases h with ⟨hσ, hτ, -, -, h⟩ | ⟨rfl, hσ⟩ | h | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rw [d.parent_of_notMem_newCells hσ, d.parent_of_notMem_newCells hτ]; exact h
  · rw [d.parent_of_mem_newCells hσ]; exact hS.sub_refl d.face_mem_cells
  · rw [d.parent_of_mem_newCells (Or.inl (Or.inr h.edge_mem))]
    exact d.sub_parent_of_mem_earCells hS (Or.inl h.vertex_mem)
  · rw [d.parent_of_mem_newCells d.face₁_mem_newCells]
    rcases h with rfl | h | h
    · rw [d.parent_of_mem_newCells d.face₁_mem_newCells]; exact hS.sub_refl d.face_mem_cells
    · exact d.sub_parent_of_mem_earCells hS h
    · exact d.sub_parent_of_mem_cells₁ h
  · rw [d.parent_of_mem_newCells d.face₂_mem_newCells]
    rcases h with rfl | h | h
    · rw [d.parent_of_mem_newCells d.face₂_mem_newCells]; exact hS.sub_refl d.face_mem_cells
    · exact d.sub_parent_of_mem_earCells hS h
    · exact d.sub_parent_of_mem_cells₂ h

end SplitData

/-! ### The invariants at every stage -/

/-- **Assertions (iii), (v), (vi) and abstract (viii) hold at every generated stage.** The
induction is over the two constructors; the base case is supplied by the producer of `S₀` —
`prop:initial-pair` for the blueprint's own generated structures. -/
theorem _root_.Schoenflies.GeneratedStructure.combInvariants {S₀ S : CellStructure γ}
    (h : GeneratedStructure S₀ S) (h₀ : S₀.CombInvariants) : S.CombInvariants := by
  induction h with
  | base => exact h₀
  | subdivideEdge _ d ih => exact d.combInvariants ih
  | splitFace _ d ih => exact d.combInvariants ih

/-- **Refinement sequences compose.** A structure generated from `S₁`, itself generated from
`S₀`, is generated from `S₀`. `thm:finite-transfer` builds its stages one ear at a time and
needs exactly this. -/
theorem _root_.Schoenflies.GeneratedStructure.trans {S₀ S₁ S₂ : CellStructure γ}
    (h₁ : GeneratedStructure S₀ S₁) (h₂ : GeneratedStructure S₁ S₂) :
    GeneratedStructure S₀ S₂ := by
  induction h₂ with
  | base => exact h₁
  | subdivideEdge _ d ih => exact ih.subdivideEdge d
  | splitFace _ d ih => exact ih.splitFace d

/-- **The composite parent map of a full ear insertion.** The blueprint inserts an ear only
after subdividing its endpoint cells if necessary, and remarks that the composite parent map
then sends such an endpoint to the pre-subdivision edge. Compatibility composes along with it:
this is assertion (iv) for the two-step refinement. -/
theorem sub_parent_comp {S : CellStructure γ} (hS : S.CombInvariants) (d₁ : S.SubdivData)
    (d₂ : (S.subdivideEdge d₁).SplitData) {σ τ : γ}
    (h : ((S.subdivideEdge d₁).splitFace d₂).sub σ τ) :
    S.sub (d₁.parent (d₂.parent σ)) (d₁.parent (d₂.parent τ)) :=
  d₁.sub_parent hS (d₂.sub_parent (d₁.combInvariants hS) h)

/-! ### The geometric assertions

Assertion (i) is the only geometric input the rest need: (ii), (viii) and (ix) follow from it
formally, with no further topology beyond "a nonempty open set contained in a closure meets the
set". That is why they are stated here for an arbitrary realization satisfying (i), rather than
by induction: the induction is entirely in (i) and (vii), and those are the standing gap of this
module. -/

namespace Realization

/-- **Assertion (i)** of `lem:cellulation-invariants`, for one realization: the open cells are
nonempty and pairwise disjoint, they cover the closed domain `D`, and every closed cell is the
union of its open subcells — the last clause read against the *abstract* relation `≼_abs`,
which is what makes (ix) a formal consequence. -/
structure IsCellDecomposition {S : CellStructure γ} (R : S.Realization) (D : Set Plane) :
    Prop where
  /-- Every open cell is nonempty. -/
  nonempty : ∀ ⦃σ⦄, σ ∈ S.cells → (R.cell σ).Nonempty
  /-- Distinct open cells are disjoint. -/
  disjoint : ∀ ⦃σ τ⦄, σ ∈ S.cells → τ ∈ S.cells → σ ≠ τ → Disjoint (R.cell σ) (R.cell τ)
  /-- The open cells cover the closed domain. -/
  iUnion_eq : ⋃ σ ∈ S.cells, R.cell σ = D
  /-- Every closed cell is the union of its open subcells. -/
  closure_eq : ∀ ⦃τ⦄, τ ∈ S.cells →
    closure (R.cell τ) = ⋃ σ ∈ {σ | σ ∈ S.cells ∧ S.sub σ τ}, R.cell σ

namespace IsCellDecomposition

variable {S : CellStructure γ} {R : S.Realization} {D : Set Plane} {σ τ ρ : γ}

theorem subset_closure (h : R.IsCellDecomposition D) (hσ : σ ∈ S.cells) (hτ : τ ∈ S.cells)
    (hsub : S.sub σ τ) : R.cell σ ⊆ closure (R.cell τ) := by
  rw [h.closure_eq hτ]
  exact Set.subset_biUnion_of_mem (u := fun ρ => R.cell ρ) (show σ ∈ _ from ⟨hσ, hsub⟩)

/-- A point of an open cell lying in a closed cell forces the abstract relation. This is the
one step of the argument; everything below is a corollary of it. -/
theorem sub_of_mem (h : R.IsCellDecomposition D) (hσ : σ ∈ S.cells) (hτ : τ ∈ S.cells)
    {z : Plane} (hzσ : z ∈ R.cell σ) (hzτ : z ∈ closure (R.cell τ)) : S.sub σ τ := by
  rw [h.closure_eq hτ] at hzτ
  obtain ⟨ρ, hρ, hzρ⟩ := Set.mem_iUnion₂.1 hzτ
  by_cases hne : σ = ρ
  · exact hne ▸ hρ.2
  · exact absurd hzρ (Set.disjoint_left.1 (h.disjoint hσ hρ.1 hne) hzσ)

theorem sub_of_subset_closure (h : R.IsCellDecomposition D) (hσ : σ ∈ S.cells)
    (hτ : τ ∈ S.cells) (hsub : R.cell σ ⊆ closure (R.cell τ)) : S.sub σ τ := by
  obtain ⟨z, hz⟩ := h.nonempty hσ
  exact h.sub_of_mem hσ hτ hz (hsub hz)

/-- **Assertion (ix)** for one realization: the abstract subcell relation *is* geometric
containment. -/
theorem sub_iff_subset_closure (h : R.IsCellDecomposition D) (hσ : σ ∈ S.cells)
    (hτ : τ ∈ S.cells) : S.sub σ τ ↔ R.cell σ ⊆ closure (R.cell τ) :=
  ⟨h.subset_closure hσ hτ, h.sub_of_subset_closure hσ hτ⟩

/-- **Assertion (ii)**, the frontier property: an open cell is either inside a closed cell or
misses it. It is a formal consequence of (i) — a closed cell is a union of open cells, and two
open cells that meet are equal. -/
theorem frontier_property (h : R.IsCellDecomposition D) (hσ : σ ∈ S.cells) (hτ : τ ∈ S.cells) :
    R.cell σ ⊆ closure (R.cell τ) ∨ Disjoint (R.cell σ) (closure (R.cell τ)) := by
  by_cases hd : Disjoint (R.cell σ) (closure (R.cell τ))
  · exact Or.inr hd
  · refine Or.inl (h.subset_closure hσ hτ ?_)
    rw [Set.not_disjoint_iff] at hd
    obtain ⟨z, hzσ, hzτ⟩ := hd
    exact h.sub_of_mem hσ hτ hzσ hzτ

/-- On a structure with a cell decomposition `≼_abs` *is* reflexive on cells — the blueprint's
"each geometric relation is reflexive". It is not assumed of a `CellStructure`; it is read off
(i). -/
theorem sub_refl (h : R.IsCellDecomposition D) (hσ : σ ∈ S.cells) : S.sub σ σ :=
  h.sub_of_subset_closure hσ hσ _root_.subset_closure

/-- …and transitive, for the same reason. -/
theorem sub_trans (h : R.IsCellDecomposition D) (hσ : σ ∈ S.cells) (hτ : τ ∈ S.cells)
    (hρ : ρ ∈ S.cells) (h₁ : S.sub σ τ) (h₂ : S.sub τ ρ) : S.sub σ ρ := by
  refine h.sub_of_subset_closure hσ hρ ((h.subset_closure hσ hτ h₁).trans ?_)
  simpa using closure_mono (h.subset_closure hτ hρ h₂)

/-- **Assertion (viii)**: distinct open 2-cells are never comparable.

The hypothesis is that the lower 2-cell is *open*, which is what assertion (vii) supplies — it
realizes each open 2-cell as the bounded complementary region of a Jordan curve. Given that,
`thm:jordan` is not needed a second time: a nonempty open set inside a closure meets the set. -/
theorem face_eq (h : R.IsCellDecomposition D) {F T : γ} (hF : F ∈ S.faces) (hT : T ∈ S.faces)
    (hopen : IsOpen (R.cell F)) (hsub : R.cell F ⊆ closure (R.cell T)) : F = T := by
  by_contra hne
  obtain ⟨z, hz⟩ := h.nonempty (S.mem_cells_of_mem_faces hF)
  obtain ⟨w, hwF, hwT⟩ := mem_closure_iff.1 (hsub hz) (R.cell F) hopen hz
  exact Set.disjoint_left.1
    (h.disjoint (S.mem_cells_of_mem_faces hF) (S.mem_cells_of_mem_faces hT) hne) hwF hwT

end IsCellDecomposition

end Realization

/-- **Assertion (ix)**, in full: geometric containment in the source realization, geometric
containment in the target realization, and the abstract relation, all coincide. Both
realizations realize the *same* abstract `S`, so there is nothing to transport — the two
geometric relations are equal because each equals `≼_abs`. -/
theorem subset_closure_congr {S : CellStructure γ} {R₁ R₂ : S.Realization} {D₁ D₂ : Set Plane}
    (h₁ : R₁.IsCellDecomposition D₁) (h₂ : R₂.IsCellDecomposition D₂) {σ τ : γ}
    (hσ : σ ∈ S.cells) (hτ : τ ∈ S.cells) :
    (R₁.cell σ ⊆ closure (R₁.cell τ) ↔ R₂.cell σ ⊆ closure (R₂.cell τ)) ∧
      (S.sub σ τ ↔ R₁.cell σ ⊆ closure (R₁.cell τ)) ∧
      (S.sub σ τ ↔ R₂.cell σ ⊆ closure (R₂.cell τ)) :=
  ⟨(h₁.sub_iff_subset_closure hσ hτ).symm.trans (h₂.sub_iff_subset_closure hσ hτ),
    h₁.sub_iff_subset_closure hσ hτ, h₂.sub_iff_subset_closure hσ hτ⟩

/-! ### Assertion (i) is preserved by an edge subdivision

The induction step of (i) over the first constructor. It relates two realizations of two
different structures, so it needs a name for "`R'` refines `R` along `d`": that is
`SubdivData.IsRefinement`, whose fields are exactly the blueprint's sentence "the corresponding
point is inserted into the corresponding edge using the edge parametrization", read as a
statement about the resulting open cells and their closures. -/

namespace SubdivData

variable {S : CellStructure γ} {d : S.SubdivData}

/-- **`R'` refines `R` along the subdivision `d`.** Every surviving cell stays where it was;
the old open edge is cut into the two new open edges and the new vertex; and the closure of
each new cell is the new cell together with the cells the update declares below it. -/
structure IsRefinement (d : S.SubdivData) (R : S.Realization)
    (R' : (S.subdivideEdge d).Realization) : Prop where
  /-- Surviving cells are unmoved. -/
  cell_eq : ∀ ⦃σ⦄, σ ∈ S.cells → σ ≠ d.edge → R'.cell σ = R.cell σ
  /-- The old open edge is cut in three. -/
  cell_edge : R.cell d.edge = R'.cell d.newEdge₁ ∪ R'.cell d.newVertex ∪ R'.cell d.newEdge₂
  /-- The three new open cells are nonempty. -/
  nonempty : ∀ ⦃σ⦄, σ ∈ d.newCells → (R'.cell σ).Nonempty
  /-- …and pairwise disjoint. -/
  disjoint : ∀ ⦃σ τ⦄, σ ∈ d.newCells → τ ∈ d.newCells → σ ≠ τ → Disjoint (R'.cell σ) (R'.cell τ)
  /-- The new vertex is a closed cell. -/
  closure_newVertex : closure (R'.cell d.newVertex) = R'.cell d.newVertex
  /-- The closure of the first new edge is it, the new vertex and the old left endpoint. -/
  closure_newEdge₁ : closure (R'.cell d.newEdge₁) =
    R'.cell d.newEdge₁ ∪ R'.cell d.newVertex ∪ R.cell d.left
  /-- The closure of the second new edge is it, the new vertex and the old right endpoint. -/
  closure_newEdge₂ : closure (R'.cell d.newEdge₂) =
    R'.cell d.newEdge₂ ∪ R'.cell d.newVertex ∪ R.cell d.right

/-- Nothing is below the new vertex but the new vertex. -/
theorem subRel_newVertex_iff (hS : S.CombInvariants) (d : S.SubdivData) {σ : γ} :
    d.subRel σ d.newVertex ↔ σ = d.newVertex := by
  refine ⟨fun h => ?_, fun h => Or.inr (Or.inl ⟨h.trans rfl, Or.inl h⟩)⟩
  rcases h with ⟨-, h, -, -, -⟩ | ⟨h, -⟩ | ⟨-, h | h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, -, h⟩
  · exact absurd (Or.inl rfl) h
  · exact h
  · exact absurd h d.newVertex_ne₁
  · exact absurd h d.newVertex_ne₂
  · exact absurd h d.newVertex_ne₁
  · exact absurd h d.newVertex_ne₂
  · exact absurd (hS.sub_mem_right h) d.newVertex_notMem

/-- The cells below the first new edge are it, the new vertex, and the old left endpoint. -/
theorem subRel_newEdge₁_iff (hS : S.CombInvariants) (d : S.SubdivData) {σ : γ} :
    d.subRel σ d.newEdge₁ ↔ (σ = d.newEdge₁ ∨ σ = d.newVertex ∨ σ = d.left) := by
  constructor
  · intro h
    rcases h with ⟨-, h, -, -, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, -, h⟩
    · exact absurd (Or.inr (Or.inl rfl)) h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact absurd h d.newEdge_ne
    · exact absurd (hS.sub_mem_right h) d.newEdge₁_notMem
  · rintro (rfl | rfl | rfl)
    · exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

/-- The cells below the second new edge are it, the new vertex, and the old right endpoint. -/
theorem subRel_newEdge₂_iff (hS : S.CombInvariants) (d : S.SubdivData) {σ : γ} :
    d.subRel σ d.newEdge₂ ↔ (σ = d.newEdge₂ ∨ σ = d.newVertex ∨ σ = d.right) := by
  constructor
  · intro h
    rcases h with ⟨-, h, -, -, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, -, h⟩
    · exact absurd (Or.inr (Or.inr rfl)) h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact absurd h d.newEdge_ne.symm
    · exact Or.inr (Or.inr h)
    · exact absurd (hS.sub_mem_right h) d.newEdge₂_notMem
  · rintro (rfl | rfl | rfl)
    · exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))

namespace IsRefinement

variable {R : S.Realization} {R' : (S.subdivideEdge d).Realization} {D : Set Plane}

theorem cell_subset_edge (href : d.IsRefinement R R') {σ : γ} (hσ : σ ∈ d.newCells) :
    R'.cell σ ⊆ R.cell d.edge := by
  rw [href.cell_edge]
  rcases hσ with rfl | rfl | rfl
  · exact fun _ hz => Or.inl (Or.inr hz)
  · exact fun _ hz => Or.inl (Or.inl hz)
  · exact fun _ hz => Or.inr hz

/-- **Assertion (i) is preserved by an edge subdivision.** -/
theorem isCellDecomposition (hS : S.CombInvariants) (href : d.IsRefinement R R')
    (h : R.IsCellDecomposition D) : R'.IsCellDecomposition D where
  nonempty := by
    intro σ hσ
    rw [subdivideEdge_cells] at hσ
    rcases hσ with ⟨hσc, hσe⟩ | hσn
    · rw [href.cell_eq hσc hσe]; exact h.nonempty hσc
    · exact href.nonempty hσn
  disjoint := by
    intro σ τ hσ hτ hne
    rw [subdivideEdge_cells] at hσ hτ
    rcases hσ with ⟨hσc, hσe⟩ | hσn <;> rcases hτ with ⟨hτc, hτe⟩ | hτn
    · rw [href.cell_eq hσc hσe, href.cell_eq hτc hτe]; exact h.disjoint hσc hτc hne
    · rw [href.cell_eq hσc hσe]
      exact (h.disjoint hσc d.edge_mem_cells hσe).mono_right (href.cell_subset_edge hτn)
    · rw [href.cell_eq hτc hτe]
      exact (h.disjoint d.edge_mem_cells hτc (Ne.symm hτe)).mono_left
        (href.cell_subset_edge hσn)
    · exact href.disjoint hσn hτn hne
  iUnion_eq := by
    rw [← h.iUnion_eq]
    ext z
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨σ, hσ, hz⟩
      rw [subdivideEdge_cells] at hσ
      rcases hσ with ⟨hσc, hσe⟩ | hσn
      · exact ⟨σ, hσc, by rwa [href.cell_eq hσc hσe] at hz⟩
      · exact ⟨d.edge, d.edge_mem_cells, href.cell_subset_edge hσn hz⟩
    · rintro ⟨σ, hσ, hz⟩
      by_cases hσe : σ = d.edge
      · subst hσe
        rw [href.cell_edge] at hz
        rcases hz with hz | hz
        · rcases hz with hz | hz
          · exact ⟨d.newEdge₁, d.mem_subdivideEdge_cells_of_new (Or.inr (Or.inl rfl)), hz⟩
          · exact ⟨d.newVertex, d.mem_subdivideEdge_cells_of_new (Or.inl rfl), hz⟩
        · exact ⟨d.newEdge₂, d.mem_subdivideEdge_cells_of_new (Or.inr (Or.inr rfl)), hz⟩
      · exact ⟨σ, d.mem_subdivideEdge_cells_of_old hσ hσe, by rwa [href.cell_eq hσ hσe]⟩
  closure_eq := by
    intro τ hτ
    rw [subdivideEdge_cells] at hτ
    ext z
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
    rcases hτ with ⟨hτc, hτe⟩ | hτn
    · -- a surviving cell: the index set gains the new cells exactly when it had `e`
      rw [href.cell_eq hτc hτe, h.closure_eq hτc]
      simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
      constructor
      · rintro ⟨σ, ⟨hσc, hσsub⟩, hz⟩
        by_cases hσe : σ = d.edge
        · subst hσe
          rw [href.cell_edge] at hz
          have hnew : ∀ ρ ∈ d.newCells, ((S.subdivideEdge d).sub ρ τ) := fun ρ hρ =>
            (d.newCells_subRel_iff hρ hτc).2 ⟨hτe, hσsub⟩
          rcases hz with hz | hz
          · rcases hz with hz | hz
            · exact ⟨d.newEdge₁, ⟨d.mem_subdivideEdge_cells_of_new (Or.inr (Or.inl rfl)),
                hnew _ (Or.inr (Or.inl rfl))⟩, hz⟩
            · exact ⟨d.newVertex, ⟨d.mem_subdivideEdge_cells_of_new (Or.inl rfl),
                hnew _ (Or.inl rfl)⟩, hz⟩
          · exact ⟨d.newEdge₂, ⟨d.mem_subdivideEdge_cells_of_new (Or.inr (Or.inr rfl)),
              hnew _ (Or.inr (Or.inr rfl))⟩, hz⟩
        · exact ⟨σ, ⟨d.mem_subdivideEdge_cells_of_old hσc hσe,
            d.subRel_of_old hσc hτc hσe hτe hσsub⟩, by rwa [href.cell_eq hσc hσe]⟩
      · rintro ⟨σ, ⟨hσ, hσsub⟩, hz⟩
        rw [subdivideEdge_cells] at hσ
        rcases hσ with ⟨hσc, hσe⟩ | hσn
        · exact ⟨σ, ⟨hσc, (d.old_subRel_iff hσc hτc hσe hτe).1 hσsub⟩,
            by rwa [href.cell_eq hσc hσe] at hz⟩
        · exact ⟨d.edge, ⟨d.edge_mem_cells, ((d.newCells_subRel_iff hσn hτc).1 hσsub).2⟩,
            href.cell_subset_edge hσn hz⟩
    · -- a new cell: its closure is read off the refinement, and so is the index set
      have hleft : d.left ∈ (S.subdivideEdge d).cells :=
        d.mem_subdivideEdge_cells_of_old d.left_mem_cells d.left_ne_edge
      have hright : d.right ∈ (S.subdivideEdge d).cells :=
        d.mem_subdivideEdge_cells_of_old d.right_mem_cells d.right_ne_edge
      rcases hτn with rfl | rfl | rfl
      · rw [href.closure_newVertex]
        refine ⟨fun hz => ⟨d.newVertex, ⟨d.mem_subdivideEdge_cells_of_new (Or.inl rfl),
          (d.subRel_newVertex_iff hS).2 rfl⟩, hz⟩, ?_⟩
        rintro ⟨σ, ⟨-, hσsub⟩, hz⟩
        rwa [(d.subRel_newVertex_iff hS).1 hσsub] at hz
      · rw [href.closure_newEdge₁, ← href.cell_eq d.left_mem_cells d.left_ne_edge]
        constructor
        · rintro (hz | hz)
          · rcases hz with hz | hz
            · exact ⟨d.newEdge₁, ⟨d.mem_subdivideEdge_cells_of_new (Or.inr (Or.inl rfl)),
                (d.subRel_newEdge₁_iff hS).2 (Or.inl rfl)⟩, hz⟩
            · exact ⟨d.newVertex, ⟨d.mem_subdivideEdge_cells_of_new (Or.inl rfl),
                (d.subRel_newEdge₁_iff hS).2 (Or.inr (Or.inl rfl))⟩, hz⟩
          · exact ⟨d.left, ⟨hleft, (d.subRel_newEdge₁_iff hS).2 (Or.inr (Or.inr rfl))⟩, hz⟩
        · rintro ⟨σ, ⟨-, hσsub⟩, hz⟩
          rcases (d.subRel_newEdge₁_iff hS).1 hσsub with rfl | rfl | rfl
          · exact Or.inl (Or.inl hz)
          · exact Or.inl (Or.inr hz)
          · exact Or.inr hz
      · rw [href.closure_newEdge₂, ← href.cell_eq d.right_mem_cells d.right_ne_edge]
        constructor
        · rintro (hz | hz)
          · rcases hz with hz | hz
            · exact ⟨d.newEdge₂, ⟨d.mem_subdivideEdge_cells_of_new (Or.inr (Or.inr rfl)),
                (d.subRel_newEdge₂_iff hS).2 (Or.inl rfl)⟩, hz⟩
            · exact ⟨d.newVertex, ⟨d.mem_subdivideEdge_cells_of_new (Or.inl rfl),
                (d.subRel_newEdge₂_iff hS).2 (Or.inr (Or.inl rfl))⟩, hz⟩
          · exact ⟨d.right, ⟨hright, (d.subRel_newEdge₂_iff hS).2 (Or.inr (Or.inr rfl))⟩, hz⟩
        · rintro ⟨σ, ⟨-, hσsub⟩, hz⟩
          rcases (d.subRel_newEdge₂_iff hS).1 hσsub with rfl | rfl | rfl
          · exact Or.inl (Or.inl hz)
          · exact Or.inl (Or.inr hz)
          · exact Or.inr hz

end IsRefinement

end SubdivData

end CellStructure

/-! ### The geometric content of one 2-cell split

`thm:general-crosscut` is what the induction step of assertions (i) and (vii) applies at each
split. The two hypotheses it still carries on `main` — `thm:jordan` and `HasArcCollars` — are
threaded through verbatim; both are being discharged elsewhere. -/

variable {C P A₁ A₂ : Set Plane} {p q : Plane}

/-- The crosscut meets the Jordan domain exactly in its own interior points. -/
theorem IsCrosscut.inside_inter (h : IsCrosscut C P p q) : inside C ∩ P = P \ {p, q} := by
  refine Set.Subset.antisymm (fun z hz => ⟨hz.2, fun hzpq => ?_⟩) fun z hz =>
    ⟨h.sdiff_subset hz, hz.1⟩
  rcases hzpq with rfl | rfl
  exacts [inside_subset_compl hz.1 h.left_mem, inside_subset_compl hz.1 h.right_mem]

/-- **The Jordan domain is the disjoint union of the two sides and the open crosscut.** This is
the shape assertion (i) consumes at a 2-cell split: the old open 2-cell is partitioned into the
two new open 2-cells together with the open cells of the ear (here the ear is one open edge,
its two endpoints being old cells). -/
theorem IsCrosscut.inside_eq_split (hjordan : ∀ S : Set Plane, IsJordanCurve S → IsSeparating S)
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A₁ A₂)
    (hcollars : HasArcCollars (inside C) P) :
    inside C = inside (A₁ ∪ P) ∪ inside (A₂ ∪ P) ∪ (P \ {p, q}) := by
  conv_lhs => rw [← Set.sdiff_union_inter (inside C) P]
  rw [h.inside_diff_eq hjordan hcut hcollars, h.inside_inter]

/-- Each side misses the crosscut. -/
theorem IsCrosscut.disjoint_side_crosscut
    (hjordan : ∀ S : Set Plane, IsJordanCurve S → IsSeparating S)
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A₁ A₂) :
    Disjoint (inside (A₁ ∪ P)) (P \ {p, q}) :=
  Set.disjoint_left.2 fun _ hz hz' => (h.side_subset hjordan hcut hz).2 hz'.1

/-- **One 2-cell split, geometrically** — the induction step of assertions (i) and (vii),
assembled from `Schoenflies.general_crosscut`.

The old open 2-cell `Int(C)` is the disjoint union of the two new open 2-cells and the open
crosscut; each new open 2-cell is open and nonempty; and the closure of each is that open
2-cell together with its own boundary curve `Aᵢ ∪ P`, which is "every closed cell is the union
of its open subcells" for the two new 2-cells. -/
theorem crosscut_cell_partition (hjordan : ∀ S : Set Plane, IsJordanCurve S → IsSeparating S)
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A₁ A₂)
    (hcollars : HasArcCollars (inside C) P) :
    inside C = inside (A₁ ∪ P) ∪ inside (A₂ ∪ P) ∪ (P \ {p, q}) ∧
      Disjoint (inside (A₁ ∪ P)) (inside (A₂ ∪ P)) ∧
      Disjoint (inside (A₁ ∪ P)) (P \ {p, q}) ∧
      Disjoint (inside (A₂ ∪ P)) (P \ {p, q}) ∧
      IsOpen (inside (A₁ ∪ P)) ∧ IsOpen (inside (A₂ ∪ P)) ∧
      (inside (A₁ ∪ P)).Nonempty ∧ (inside (A₂ ∪ P)).Nonempty ∧
      closure (inside (A₁ ∪ P)) = inside (A₁ ∪ P) ∪ (A₁ ∪ P) ∧
      closure (inside (A₂ ∪ P)) = inside (A₂ ∪ P) ∪ (A₂ ∪ P) :=
  ⟨h.inside_eq_split hjordan hcut hcollars, h.disjoint_sides hjordan hcut,
    h.disjoint_side_crosscut hjordan hcut, h.disjoint_side_crosscut hjordan hcut.symm,
    h.isOpen_side hjordan hcut, h.isOpen_side hjordan hcut.symm,
    h.side_nonempty hjordan hcut, h.side_nonempty hjordan hcut.symm,
    h.closure_side hjordan hcut, h.closure_side hjordan hcut.symm⟩

end Schoenflies

end

