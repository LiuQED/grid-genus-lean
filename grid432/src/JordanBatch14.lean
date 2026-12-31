import JordanBatch01
import JordanBatch02
import JordanBatch06
import JordanBatch07
import JordanBatch09
import JordanBatch12
import JordanBatch13
import Schoenflies.Graph.Drawing
import Schoenflies.Topology

-- Schoenflies.BoundaryContinuity
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/







/-!
# `lem:skeleton-crosscuts`: a crosscut inside one stage of the skeleton

Two anchors lying in a common finite stage are joined by a polygonal crosscut of the Jordan
domain that lies *in that stage's skeleton* (`jordan_schoenflies.tex` 2857-2872). This file
proves the first clause, for the source side.

Everything here concerns **one finite plane graph**: a stage is a
finite plane graph whose point set carries the Jordan curve `C` as its outer boundary
(`Graph.IsStageOn`), and nothing below mentions the sequence of stages that produces it.

The blueprint's proof splits on whether some *nonboundary* edge — one whose arc is not
contained in `C` — has both of its ends on `C`. If one does, its open interior is a whole
component of the open nonboundary part, so it is the only nonboundary edge and is itself the
crosscut. Otherwise every nonboundary edge meeting `C` has its other end inside, and the
interior subgraph `interiorPart` is connected because the half-open attached edges partition
the open nonboundary part into relatively clopen pieces.

## What is here, and what is not

This module was written in one sitting that ended early, and it stops after the source-side
crosscut. The rest of the section — the target crosscut of clause 2,
`lem:crosscut-side-correspondence`, `prop:boundary-continuity`, and the assembly of
`thm:square-extension` — is in `Schoenflies/BoundaryContinuity2.lean`, which imports this one.
An earlier version of this docstring listed those as if they were here; they never were.

## Blueprint

* `Graph.IsStageOn` — a finite plane graph carrying `C` as its outer boundary.
* `Graph.Nonboundary`, `Graph.interiorPart`, `Graph.attachEdges`,
  `Graph.isPreconnected_interiorPart` — the interior subgraph and its connectedness, which is
  the substance of the second case.
* `Graph.IsStageOn.exists_crosscut` — **`lem:skeleton-crosscuts`, clause 1**: the source-side
  polygonal crosscut between two prescribed points of `C` that the stage joins. Clause 2, the
  target crosscut, is in `Schoenflies/BoundaryContinuity2.lean`.
-/

open Metric Set Schoenflies
open scoped Graph

/-! ## `lem:skeleton-crosscuts`

A stage of the skeleton is a finite plane graph whose point set carries the Jordan curve `C` as
its outer boundary. The blueprint's proof splits on whether some *nonboundary* edge — an edge
whose arc is not contained in `C` — has both of its ends on `C`.

Everything in this section speaks about one finite plane graph and never
about the stages that produce it.
-/

namespace Graph

variable {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane} {C D : Set Plane}

/-- An edge is **nonboundary** when its arc is not contained in the outer boundary. -/
def Nonboundary (drawing : β → ℝ → Plane) (C : Set Plane) (e : β) : Prop :=
  ¬ edgeArc drawing e ⊆ C

/-- **One finite stage of the skeleton**, as `lem:skeleton-crosscuts` uses it.

`C` is the outer boundary and `D` the region it bounds. The two substantive clauses are
`edge_split` — every edge either runs inside `C` or has all of its non-endpoint points in `D` —
and `isConnected_diff`, the admissibility hypothesis that the *open nonboundary part*
`|Γ| ∖ C` is connected.

`D` is an arbitrary set disjoint from `C`, not `Schoenflies.inside C`: the proof uses nothing
about it, and the consumer instantiates it with the Jordan domain. -/
structure IsStageOn (G : Graph Plane β) (drawing : β → ℝ → Plane) (C D : Set Plane) : Prop where
  /-- the graph is drawn in the plane -/
  isDrawing : IsDrawing G drawing
  /-- every **nonboundary** edge is drawn as a polygonal arc.

  Only the nonboundary edges: `def:admissible-graph` says "its edges *not contained in `C`* are
  polygonal arcs", and for a source stage that restriction is not a convenience but a necessity.
  The outer edges of a source stage are subarcs of the wild Jordan curve `C`, which is in general
  nowhere polygonal, so a field asking `IsPolygonal` of every edge would make `IsStageOn`
  unsatisfiable for exactly the graphs `lem:skeleton-crosscuts` is about. It was stated that way
  and is repaired here; both proofs below already applied it only to nonboundary edges. -/
  polygonal : ∀ ⦃e⦄, e ∈ E(G) → Nonboundary drawing C e →
    Schoenflies.IsPolygonal (edgeArc drawing e)
  /-- the outer boundary and the region it bounds are disjoint -/
  disjoint : Disjoint C D
  /-- a vertex off the outer boundary lies in the region -/
  vertex_mem : ∀ ⦃v⦄, v ∈ V(G) → v ∉ C → v ∈ D
  /-- an edge either lies on the outer boundary or has its interior in the region -/
  edge_split : ∀ ⦃e x y⦄, G.IsLink e x y →
    edgeArc drawing e ⊆ C ∨ edgeArc drawing e \ {x, y} ⊆ D
  /-- **admissibility**: the open nonboundary part is connected -/
  isConnected_diff : IsConnected (pointSet G drawing \ C)

namespace IsStageOn

theorem notMem_of_mem_curve (h : IsStageOn G drawing C D) {z : Plane} (hz : z ∈ C) : z ∉ D :=
  fun hD => (h.disjoint.ne_of_mem hz hD) rfl

theorem notMem_curve (h : IsStageOn G drawing C D) {z : Plane} (hz : z ∈ D) : z ∉ C :=
  fun hzC => h.notMem_of_mem_curve hzC hz

/-- Off the outer boundary, the point set of the stage lies in the region. This is the reading
of `edge_split` and `vertex_mem` the crosscut extraction needs. -/
theorem pointSet_diff_subset (h : IsStageOn G drawing C D) :
    pointSet G drawing \ C ⊆ D := by
  rintro p ⟨hp, hpC⟩
  rcases hp with hv | hp
  · exact h.vertex_mem hv hpC
  · obtain ⟨e, he, hpe⟩ := mem_iUnion₂.1 hp
    obtain ⟨x, y, hl⟩ := G.exists_isLink_of_mem_edgeSet he
    rcases h.edge_split hl with hsub | hsub
    · exact absurd (hsub hpe) hpC
    · -- `p` is on the edge and off the curve; if it is an end, the end is off the curve too.
      by_cases hpxy : p ∈ ({x, y} : Set Plane)
      · rcases hpxy with rfl | rfl
        · exact h.vertex_mem hl.left_mem hpC
        · exact h.vertex_mem hl.right_mem hpC
      · exact hsub ⟨hpe, hpxy⟩

/-- On a nonboundary edge the outer boundary is met only at the two ends. -/
theorem edgeArc_inter_curve (h : IsStageOn G drawing C D) {e : β} {x y : Plane}
    (hl : G.IsLink e x y) (hnb : Nonboundary drawing C e) :
    edgeArc drawing e ∩ C ⊆ {x, y} := by
  rcases h.edge_split hl with hsub | hsub
  · exact absurd hsub hnb
  · rintro p ⟨hpe, hpC⟩
    by_contra hp
    exact h.notMem_of_mem_curve hpC (hsub ⟨hpe, hp⟩)

/-- The two ends of an edge lie on its arc. -/
theorem left_mem_edgeArc (h : IsStageOn G drawing C D) {e : β} {x y : Plane}
    (hl : G.IsLink e x y) : x ∈ edgeArc drawing e :=
  (h.isDrawing.edge_isArcBetween hl).left_mem

theorem right_mem_edgeArc (h : IsStageOn G drawing C D) {e : β} {x y : Plane}
    (hl : G.IsLink e x y) : y ∈ edgeArc drawing e :=
  (h.isDrawing.edge_isArcBetween hl).right_mem

/-- A nonboundary edge whose two ends lie in the region runs entirely inside it. -/
theorem edgeArc_subset_of_ends (h : IsStageOn G drawing C D) {e : β} {x y : Plane}
    (hl : G.IsLink e x y) (hnb : Nonboundary drawing C e) (hx : x ∈ D) (hy : y ∈ D) :
    edgeArc drawing e ⊆ D := by
  intro p hp
  by_cases hpxy : p ∈ ({x, y} : Set Plane)
  · simp only [mem_insert_iff, mem_singleton_iff] at hpxy
    rcases hpxy with rfl | rfl
    · exact hx
    · exact hy
  · rcases h.edge_split hl with hc | hd
    · exact absurd hc hnb
    · exact hd ⟨hp, hpxy⟩

/-! ### Case 1: a nonboundary edge with both ends on the outer boundary

*Its open interior `e°` is a connected component of `X = |Γ| ∖ C`, because an edge interior
meets the rest of the graph only at its endpoints, and those endpoints have been removed. Hence
`X = e°`, and there is then only one nonboundary edge.* -/

/-- **Case 1, first half.** If a nonboundary edge `e` has both ends on `C`, the whole open
nonboundary part lies on `e`.

The proof is `lem:clopen-component` in the closed-set form: `edgeArc e` and the rest of the
drawing are two closed sets covering the point set whose common part misses `X`. -/
theorem diff_subset_edgeArc [G.Finite] (h : IsStageOn G drawing C D)
    {e : β} {x y : Plane} (hl : G.IsLink e x y) (hnb : Nonboundary drawing C e)
    (hx : x ∈ C) (hy : y ∈ C) : pointSet G drawing \ C ⊆ edgeArc drawing e := by
  classical
  -- Everything the drawing occupies apart from the interior of `e`.
  set R : Set Plane := V(G) ∪ ⋃ f ∈ {f | f ∈ E(G) ∧ f ≠ e}, edgeArc drawing f with hRdef
  have hRclosed : IsClosed R := by
    refine (Graph.finite_vertexSet (G := G)).isCompact.isClosed.union ?_
    refine (Set.Finite.isCompact_biUnion ?_
      fun f hf => h.isDrawing.isCompact_edgeArc hf.1).isClosed
    exact (Graph.finite_edgeSet (G := G)).subset fun f hf => hf.1
  have hcover : pointSet G drawing ⊆ edgeArc drawing e ∪ R := by
    rintro p (hv | hp)
    · exact Or.inr (Or.inl hv)
    · obtain ⟨f, hf, hpf⟩ := mem_iUnion₂.1 hp
      by_cases hfe : f = e
      · exact Or.inl (hfe ▸ hpf)
      · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨f, ⟨hf, hfe⟩, hpf⟩))
  -- The two closed sets meet only at vertices, and both ends of `e` were removed.
  have hmeet : (pointSet G drawing \ C) ∩ (edgeArc drawing e ∩ R) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro p ⟨⟨-, hpC⟩, hpe, hpR⟩
    have hpV : p ∈ V(G) := by
      rcases hpR with hv | hp
      · exact hv
      · obtain ⟨f, ⟨hf, hfe⟩, hpf⟩ := mem_iUnion₂.1 hp
        exact h.isDrawing.arcs_meet_at_vertex hl.edge_mem hf (Ne.symm hfe) hpe hpf
    rcases h.isDrawing.vertex_mem_edgeArc hl hpV hpe with h1 | h1
    · exact hpC (h1 ▸ hx)
    · exact hpC (h1 ▸ hy)
  intro p hp
  by_contra hpe
  have hne1 : ((pointSet G drawing \ C) ∩ edgeArc drawing e).Nonempty := by
    obtain ⟨z, hze, hzC⟩ := not_subset.1 hnb
    exact ⟨z, ⟨edgeArc_subset_pointSet hl.edge_mem hze, hzC⟩, hze⟩
  have hne2 : ((pointSet G drawing \ C) ∩ R).Nonempty :=
    ⟨p, hp, (hcover hp.1).resolve_left hpe⟩
  have hcon := isPreconnected_closed_iff.1 h.isConnected_diff.2 _ _
    (h.isDrawing.isCompact_edgeArc hl.edge_mem).isClosed hRclosed
    (fun z hz => hcover hz.1) hne1 hne2
  rw [hmeet] at hcon
  exact hcon.ne_empty rfl

/-- **Case 1, second half.** With `X` reduced to one edge interior there is only one nonboundary
edge, so the two prescribed boundary points are exactly the ends of `e`. -/
theorem isLink_of_ends_mem [G.Finite] (h : IsStageOn G drawing C D)
    {e : β} {x y : Plane} (hl : G.IsLink e x y) (hnb : Nonboundary drawing C e)
    (hx : x ∈ C) (hy : y ∈ C) {a b : Plane} (hab : a ≠ b)
    (ha : ∃ f, G.Inc f a ∧ Nonboundary drawing C f)
    (hb : ∃ f, G.Inc f b ∧ Nonboundary drawing C f) : G.IsLink e a b := by
  have hsub := h.diff_subset_edgeArc hl hnb hx hy
  -- Any nonboundary edge carries a point of `X`, hence a point of `e` off the vertices.
  have key : ∀ f, f ∈ E(G) → Nonboundary drawing C f → f = e := by
    intro f hfE hf
    obtain ⟨z, hzf, hzC⟩ := not_subset.1 hf
    have hze : z ∈ edgeArc drawing e :=
      hsub ⟨edgeArc_subset_pointSet hfE hzf, hzC⟩
    by_contra hfe
    have hzV : z ∈ V(G) :=
      h.isDrawing.arcs_meet_at_vertex hl.edge_mem hfE (Ne.symm hfe) hze hzf
    rcases h.isDrawing.vertex_mem_edgeArc hl hzV hze with h1 | h1
    · exact hzC (h1 ▸ hx)
    · exact hzC (h1 ▸ hy)
  obtain ⟨fa, hfa, hfanb⟩ := ha
  obtain ⟨fb, hfb, hfbnb⟩ := hb
  have hia : G.Inc e a := key fa hfa.edge_mem hfanb ▸ hfa
  have hib : G.Inc e b := key fb hfb.edge_mem hfbnb ▸ hfb
  have h1 := hia.eq_or_eq_of_isLink hl
  have h2 := hib.eq_or_eq_of_isLink hl
  rw [hl.isLink_iff]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact absurd (h1.trans h2.symm) hab
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h2.symm, h1.symm⟩
  · exact absurd (h1.trans h2.symm) hab

end IsStageOn

/-! ### Case 2: the interior subgraph

*Let `Λ` be the finite subgraph consisting of all vertices in `D` and all edges whose two
endpoints lie in `D`, allowing isolated interior vertices.* Only its point set is ever needed,
so `interiorPart` is that set rather than a `Graph`. -/

/-- The point set of the blueprint's interior subgraph `Λ`: the vertices lying in the region,
together with the edges that run entirely inside it. -/
def interiorPart (G : Graph Plane β) (drawing : β → ℝ → Plane) (D : Set Plane) : Set Plane :=
  (V(G) ∩ D) ∪ ⋃ e ∈ {e | e ∈ E(G) ∧ edgeArc drawing e ⊆ D}, edgeArc drawing e

theorem interiorPart_subset : interiorPart G drawing D ⊆ D := by
  rintro p (⟨-, hp⟩ | hp)
  · exact hp
  · obtain ⟨e, ⟨-, hsub⟩, hpe⟩ := mem_iUnion₂.1 hp
    exact hsub hpe

theorem interiorPart_subset_pointSet : interiorPart G drawing D ⊆ pointSet G drawing := by
  rintro p (⟨hp, -⟩ | hp)
  · exact Or.inl hp
  · obtain ⟨e, ⟨heE, -⟩, hpe⟩ := mem_iUnion₂.1 hp
    exact edgeArc_subset_pointSet heE hpe

theorem isClosed_interiorPart [G.Finite] (h : IsDrawing G drawing) :
    IsClosed (interiorPart G drawing D) := by
  refine ((Graph.finite_vertexSet (G := G)).inter_of_left D).isCompact.isClosed.union ?_
  refine (Set.Finite.isCompact_biUnion ?_ fun e he => h.isCompact_edgeArc he.1).isClosed
  exact (Graph.finite_edgeSet (G := G)).subset fun e he => he.1

/-- The union of a subset of `Λ` with the closed edges meeting it. The blueprint attaches the
*half-open* edges; taking the whole closed edge instead gives a set that is closed in the
plane, and intersecting back with `X = |Γ| ∖ C` recovers the blueprint's set, because the
removed ends are exactly the points of those edges lying on `C`. -/
def attachEdges (G : Graph Plane β) (drawing : β → ℝ → Plane) (S : Set Plane) : Set Plane :=
  S ∪ ⋃ e ∈ {e | e ∈ E(G) ∧ (edgeArc drawing e ∩ S).Nonempty}, edgeArc drawing e

theorem subset_attachEdges {S : Set Plane} : S ⊆ attachEdges G drawing S := subset_union_left

theorem isClosed_attachEdges [G.Finite] (h : IsDrawing G drawing) {S : Set Plane}
    (hS : IsClosed S) : IsClosed (attachEdges G drawing S) := by
  refine hS.union ?_
  refine (Set.Finite.isCompact_biUnion ?_ fun e he => h.isCompact_edgeArc he.1).isClosed
  exact (Graph.finite_edgeSet (G := G)).subset fun e he => he.1

namespace IsStageOn

variable (hcase : ∀ ⦃e : β⦄ ⦃x y : Plane⦄, G.IsLink e x y → Nonboundary drawing C e →
  x ∈ C → y ∉ C)

/-- A **half edge** — a nonboundary edge with exactly one end on `C` — meets `Λ` only in its
other end. This is what makes the attached pieces of `X` half-open. -/
theorem edgeArc_inter_interiorPart (h : IsStageOn G drawing C D) {e : β} {x y : Plane}
    (hl : G.IsLink e x y) (hx : x ∈ C) :
    edgeArc drawing e ∩ interiorPart G drawing D ⊆ {y} := by
  rintro p ⟨hpe, hpL⟩
  have hpD : p ∈ D := interiorPart_subset hpL
  have hpV : p ∈ V(G) := by
    rcases hpL with ⟨hv, -⟩ | hp
    · exact hv
    · obtain ⟨f, ⟨hfE, hfD⟩, hpf⟩ := mem_iUnion₂.1 hp
      by_cases hfe : f = e
      · -- `e` would run inside `D`, yet its end `x` is on `C`
        exact absurd (hfD (hfe ▸ h.left_mem_edgeArc hl)) (h.notMem_of_mem_curve hx)
      · exact h.isDrawing.arcs_meet_at_vertex hl.edge_mem hfE (Ne.symm hfe) hpe hpf
  rcases h.isDrawing.vertex_mem_edgeArc hl hpV hpe with h1 | h1
  · exact absurd (h1 ▸ hpD) (h.notMem_of_mem_curve hx)
  · exact h1

/-- **The selection step.** If `Λ` is split into two disjoint closed pieces `S`, `S'` and an
edge meets `S`, then everything that edge shares with `Λ` lies in `S`.

An edge running inside `D` is connected and contained in `S ∪ S'`, so it lies in one piece; a
half edge meets `Λ` in a single point. -/
theorem edgeArc_inter_interiorPart_subset (h : IsStageOn G drawing C D)
    {S S' : Set Plane} (hSc : IsClosed S) (hS'c : IsClosed S')
    (hunion : S ∪ S' = interiorPart G drawing D) (hinter : S ∩ S' = ∅)
    {e : β} (heE : e ∈ E(G)) (hmeet : (edgeArc drawing e ∩ S).Nonempty) :
    edgeArc drawing e ∩ interiorPart G drawing D ⊆ S := by
  obtain ⟨x, y, hl⟩ := G.exists_isLink_of_mem_edgeSet heE
  obtain ⟨z, hze, hzS⟩ := hmeet
  have hzL : z ∈ interiorPart G drawing D := hunion ▸ Or.inl hzS
  have hzD : z ∈ D := interiorPart_subset hzL
  have hnb : Nonboundary drawing C e := fun hsub => h.notMem_of_mem_curve (hsub hze) hzD
  by_cases hxC : x ∈ C
  · -- half edge with `C`-end `x`; `Λ` is met only at `y`
    have hy := h.edgeArc_inter_interiorPart hl hxC
    intro p hp
    rw [show p = y from hy hp, ← show z = y from hy ⟨hze, hzL⟩]
    exact hzS
  · by_cases hyC : y ∈ C
    · -- half edge with `C`-end `y`; `Λ` is met only at `x`
      have hx := h.edgeArc_inter_interiorPart hl.symm hyC
      intro p hp
      rw [show p = x from hx hp, ← show z = x from hx ⟨hze, hzL⟩]
      exact hzS
    · -- an interior edge: connected, so it lies in one of the two pieces
      have hxD : x ∈ D := h.vertex_mem hl.left_mem hxC
      have hyD : y ∈ D := h.vertex_mem hl.right_mem hyC
      have heD : edgeArc drawing e ⊆ D := h.edgeArc_subset_of_ends hl hnb hxD hyD
      have heL : edgeArc drawing e ⊆ interiorPart G drawing D :=
        fun p hp => Or.inr (mem_iUnion₂.2 ⟨e, ⟨heE, heD⟩, hp⟩)
      have hconn : IsPreconnected (edgeArc drawing e) :=
        ((h.isDrawing.edge_isArcBetween hl).isArc.isConnected).2
      have hsub : edgeArc drawing e ⊆ S := by
        by_contra hcon
        obtain ⟨w, hwe, hwS⟩ := not_subset.1 hcon
        have hwS' : w ∈ S' := by
          have := heL hwe
          rw [← hunion] at this
          exact this.resolve_left hwS
        have := isPreconnected_closed_iff.1 hconn S S' hSc hS'c
          (fun p hp => by rw [← hunion] at heL; exact heL hp) ⟨z, hze, hzS⟩ ⟨w, hwe, hwS'⟩
        obtain ⟨v, -, hv⟩ := this
        rw [hinter] at hv
        exact hv
      exact fun p hp => hsub hp.1

include hcase in
/-- **Case 2, the connectedness of `Λ`.** *For each component `L` of `|Λ|`, the union of `L`
with all half-open edges attached to vertices of `L` is both open and closed in `X`; these sets
partition `X`. Connectedness of `X` therefore implies that `|Λ|` is connected.* -/
theorem isPreconnected_interiorPart [G.Finite] (h : IsStageOn G drawing C D) :
    IsPreconnected (interiorPart G drawing D) := by
  classical
  rw [isPreconnected_closed_iff]
  intro t t' ht ht' hcov hmt hmt'
  by_contra hempty
  rw [not_nonempty_iff_eq_empty] at hempty
  set S : Set Plane := interiorPart G drawing D ∩ t with hSdef
  set S' : Set Plane := interiorPart G drawing D ∩ t' with hS'def
  have hSc : IsClosed S := (isClosed_interiorPart h.isDrawing).inter ht
  have hS'c : IsClosed S' := (isClosed_interiorPart h.isDrawing).inter ht'
  have hunion : S ∪ S' = interiorPart G drawing D := by
    refine subset_antisymm (fun p hp => hp.elim (fun h' => h'.1) (fun h' => h'.1)) ?_
    intro p hp
    rcases hcov hp with h' | h'
    · exact Or.inl ⟨hp, h'⟩
    · exact Or.inr ⟨hp, h'⟩
  have hinter : S ∩ S' = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro p ⟨⟨hp, hpt⟩, -, hpt'⟩
    rw [eq_empty_iff_forall_notMem] at hempty
    exact hempty p ⟨hp, hpt, hpt'⟩
  have hSsub : S ⊆ interiorPart G drawing D := fun p hp => hp.1
  have hS'sub : S' ⊆ interiorPart G drawing D := fun p hp => hp.1
  -- The two attached pieces are closed, cover `X`, and meet it in disjoint sets.
  have hsel : ∀ R R' : Set Plane, IsClosed R → IsClosed R' → R ∪ R' = interiorPart G drawing D →
      R ∩ R' = ∅ → ∀ e ∈ E(G), (edgeArc drawing e ∩ R).Nonempty →
      edgeArc drawing e ∩ interiorPart G drawing D ⊆ R :=
    fun R R' hR hR' hu hi e he hm =>
      h.edgeArc_inter_interiorPart_subset hR hR' hu hi he hm
  have hSsel := hsel S S' hSc hS'c hunion hinter
  have hS'sel := hsel S' S hS'c hSc (by rw [union_comm]; exact hunion)
    (by rw [inter_comm]; exact hinter)
  -- `X` is covered by the two attached pieces.
  have hcovX : pointSet G drawing \ C ⊆
      attachEdges G drawing S ∪ attachEdges G drawing S' := by
    rintro p hp
    have hpD : p ∈ D := h.pointSet_diff_subset hp
    rcases hp.1 with hv | hpe
    · have : p ∈ interiorPart G drawing D := Or.inl ⟨hv, hpD⟩
      rw [← hunion] at this
      exact this.elim (fun h' => Or.inl (subset_attachEdges h'))
        (fun h' => Or.inr (subset_attachEdges h'))
    · obtain ⟨e, heE, hpe⟩ := mem_iUnion₂.1 hpe
      obtain ⟨x, y, hl⟩ := G.exists_isLink_of_mem_edgeSet heE
      have hnb : Nonboundary drawing C e := fun hsub => h.notMem_of_mem_curve (hsub hpe) hpD
      -- Locate an end of `e` inside `Λ`; the edge follows it.
      have hend : ∃ w, w ∈ edgeArc drawing e ∧ w ∈ interiorPart G drawing D := by
        by_cases hxC : x ∈ C
        · have hyC : y ∉ C := hcase hl hnb hxC
          exact ⟨y, h.right_mem_edgeArc hl, Or.inl ⟨hl.right_mem, h.vertex_mem hl.right_mem hyC⟩⟩
        · exact ⟨x, h.left_mem_edgeArc hl, Or.inl ⟨hl.left_mem, h.vertex_mem hl.left_mem hxC⟩⟩
      obtain ⟨w, hwe, hwL⟩ := hend
      rw [← hunion] at hwL
      rcases hwL with hwS | hwS
      · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨e, ⟨heE, ⟨w, hwe, hwS⟩⟩, hpe⟩))
      · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨e, ⟨heE, ⟨w, hwe, hwS⟩⟩, hpe⟩))
  -- and meets the two of them in disjoint sets.
  have hdisjX : (pointSet G drawing \ C) ∩
      (attachEdges G drawing S ∩ attachEdges G drawing S') = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro p ⟨hp, hpT, hpT'⟩
    have hpD : p ∈ D := h.pointSet_diff_subset hp
    -- In every case `p` ends up in `Λ`, and then in both `S` and `S'`.
    have hkey : ∀ R R' : Set Plane, R ⊆ interiorPart G drawing D →
        (∀ e ∈ E(G), (edgeArc drawing e ∩ R).Nonempty →
          edgeArc drawing e ∩ interiorPart G drawing D ⊆ R) →
        p ∈ attachEdges G drawing R → p ∈ attachEdges G drawing R' →
        p ∈ interiorPart G drawing D → p ∈ R := by
      rintro R R' hRsub hRsel (hpR | hpR) - hpL
      · exact hpR
      · obtain ⟨e, ⟨heE, hme⟩, hpe⟩ := mem_iUnion₂.1 hpR
        exact hRsel e heE hme ⟨hpe, hpL⟩
    have hpL : p ∈ interiorPart G drawing D := by
      rcases hpT with hpS | hpe
      · exact hSsub hpS
      · obtain ⟨e, ⟨heE, hme⟩, hpe⟩ := mem_iUnion₂.1 hpe
        rcases hpT' with hpS' | hpe'
        · exact hS'sub hpS'
        · obtain ⟨f, ⟨hfE, hmf⟩, hpf⟩ := mem_iUnion₂.1 hpe'
          by_cases hef : e = f
          · -- the same edge meets both pieces, so the two pieces already meet
            obtain ⟨v, hve, hvS⟩ := hme
            have hvL : v ∈ interiorPart G drawing D := hSsub hvS
            have := hS'sel f hfE hmf ⟨hef ▸ hve, hvL⟩
            rw [eq_empty_iff_forall_notMem] at hinter
            exact absurd ⟨hvS, this⟩ (hinter v)
          · have : p ∈ V(G) := h.isDrawing.arcs_meet_at_vertex heE hfE hef hpe hpf
            exact Or.inl ⟨this, hpD⟩
    have h1 := hkey S S' hSsub hSsel hpT hpT' hpL
    have h2 := hkey S' S hS'sub hS'sel hpT' hpT hpL
    rw [eq_empty_iff_forall_notMem] at hinter
    exact hinter p ⟨h1, h2⟩
  obtain ⟨p, hpL, hpt⟩ := hmt
  obtain ⟨q, hqL, hqt'⟩ := hmt'
  have hne1 : ((pointSet G drawing \ C) ∩ attachEdges G drawing S).Nonempty :=
    ⟨p, ⟨interiorPart_subset_pointSet hpL, h.notMem_curve (interiorPart_subset hpL)⟩,
      subset_attachEdges ⟨hpL, hpt⟩⟩
  have hne2 : ((pointSet G drawing \ C) ∩ attachEdges G drawing S').Nonempty :=
    ⟨q, ⟨interiorPart_subset_pointSet hqL, h.notMem_curve (interiorPart_subset hqL)⟩,
      subset_attachEdges ⟨hqL, hqt'⟩⟩
  have hcon := isPreconnected_closed_iff.1 h.isConnected_diff.2 _ _
    (isClosed_attachEdges h.isDrawing hSc) (isClosed_attachEdges h.isDrawing hS'c)
    hcovX hne1 hne2
  rw [hdisjX] at hcon
  exact hcon.ne_empty rfl

/-! ### `lem:skeleton-crosscuts` -/

/-- **`lem:skeleton-crosscuts`.** Two distinct points of the outer boundary, each incident with
a nonboundary edge of the stage, are joined by a polygonal crosscut lying in the stage's
skeleton: a simple polygonal arc between them meeting `C` only at its two ends.

In case 1 the crosscut is a single edge; in case 2 it is extracted from
`Y = e_a ∪ |Λ| ∪ e_b` by `lem:finite-polygonal-union`
(`Schoenflies.exists_crosscut_arc_of_biUnion_finite`). -/
theorem exists_crosscut [G.Finite] (h : IsStageOn G drawing C D) {a b : Plane}
    (hab : a ≠ b) (haC : a ∈ C) (hbC : b ∈ C)
    (ha : ∃ e, G.Inc e a ∧ Nonboundary drawing C e)
    (hb : ∃ e, G.Inc e b ∧ Nonboundary drawing C e) :
    ∃ P ⊆ pointSet G drawing, IsPolygonal P ∧ IsArcBetween P a b ∧
      P ∩ C = {a, b} ∧ P \ {a, b} ⊆ D := by
  classical
  by_cases hbig : ∃ (e : β) (x y : Plane),
      G.IsLink e x y ∧ Nonboundary drawing C e ∧ x ∈ C ∧ y ∈ C
  · -- Case 1: the single nonboundary edge is itself the crosscut.
    obtain ⟨e, x, y, hl, hnb, hx, hy⟩ := hbig
    have hlab : G.IsLink e a b := h.isLink_of_ends_mem hl hnb hx hy hab ha hb
    refine ⟨edgeArc drawing e, edgeArc_subset_pointSet hlab.edge_mem,
      h.polygonal hlab.edge_mem hnb, h.isDrawing.edge_isArcBetween hlab, ?_, ?_⟩
    · refine subset_antisymm (h.edgeArc_inter_curve hlab hnb) ?_
      rintro p (rfl | rfl)
      · exact ⟨h.left_mem_edgeArc hlab, haC⟩
      · exact ⟨h.right_mem_edgeArc hlab, hbC⟩
    · rcases h.edge_split hlab with hc | hd
      · exact absurd hc hnb
      · exact hd
  · -- Case 2: extract the crosscut from `Y = e_a ∪ |Λ| ∪ e_b`.
    have hcase : ∀ ⦃e : β⦄ ⦃x y : Plane⦄, G.IsLink e x y → Nonboundary drawing C e →
        x ∈ C → y ∉ C := fun e x y hl hnb hx hy => hbig ⟨e, x, y, hl, hnb, hx, hy⟩
    obtain ⟨ea, ⟨ya, hla⟩, hanb⟩ := ha
    obtain ⟨eb, ⟨yb, hlb⟩, hbnb⟩ := hb
    have hyaD : ya ∈ D := h.vertex_mem hla.right_mem (hcase hla hanb haC)
    have hybD : yb ∈ D := h.vertex_mem hlb.right_mem (hcase hlb hbnb hbC)
    have hyaL : ya ∈ interiorPart G drawing D := Or.inl ⟨hla.right_mem, hyaD⟩
    have hybL : yb ∈ interiorPart G drawing D := Or.inl ⟨hlb.right_mem, hybD⟩
    have hLconn : IsConnected (interiorPart G drawing D) :=
      ⟨⟨ya, hyaL⟩, h.isPreconnected_interiorPart hcase⟩
    set EE : Set β := {e | e ∈ E(G) ∧ (edgeArc drawing e ⊆ D ∨ e = ea ∨ e = eb)} with hEEdef
    set Y : Set Plane := (V(G) ∩ D) ∪ ⋃ e ∈ EE, edgeArc drawing e with hYdef
    have hbi : (⋃ i ∈ (Sum.inl '' (V(G) ∩ D) ∪ Sum.inr '' EE : Set (Plane ⊕ β)),
        Sum.elim (fun v : Plane => ({v} : Set Plane)) (edgeArc drawing) i) = Y := by
      rw [hYdef, biUnion_union, biUnion_image, biUnion_image]
      simp only [Sum.elim_inl, Sum.elim_inr, biUnion_of_singleton]
    -- `Y` is the blueprint's `e_a ∪ |Λ| ∪ e_b`, bracketed so that each step meets the previous.
    have hYeq : Y = (interiorPart G drawing D ∪ edgeArc drawing ea) ∪ edgeArc drawing eb := by
      refine subset_antisymm ?_ ?_
      · rintro p (hp | hp)
        · exact Or.inl (Or.inl (Or.inl hp))
        · obtain ⟨e, ⟨heE, hcond⟩, hpe⟩ := mem_iUnion₂.1 hp
          rcases hcond with hD | rfl | rfl
          · exact Or.inl (Or.inl (Or.inr (mem_iUnion₂.2 ⟨e, ⟨heE, hD⟩, hpe⟩)))
          · exact Or.inl (Or.inr hpe)
          · exact Or.inr hpe
      · rintro p ((hp | hp) | hp)
        · rcases hp with hp | hp
          · exact Or.inl hp
          · obtain ⟨e, ⟨heE, hD⟩, hpe⟩ := mem_iUnion₂.1 hp
            exact Or.inr (mem_iUnion₂.2 ⟨e, ⟨heE, Or.inl hD⟩, hpe⟩)
        · exact Or.inr (mem_iUnion₂.2 ⟨ea, ⟨hla.edge_mem, Or.inr (Or.inl rfl)⟩, hp⟩)
        · exact Or.inr (mem_iUnion₂.2 ⟨eb, ⟨hlb.edge_mem, Or.inr (Or.inr rfl)⟩, hp⟩)
    have hYconn : IsPreconnected Y := by
      rw [hYeq]
      refine (IsConnected.union ⟨yb, Or.inl hybL, h.right_mem_edgeArc hlb⟩
        (IsConnected.union ⟨ya, hyaL, h.right_mem_edgeArc hla⟩ hLconn
          (h.isDrawing.edge_isArcBetween hla).isArc.isConnected)
        (h.isDrawing.edge_isArcBetween hlb).isArc.isConnected).2
    have hYpoint : Y ⊆ pointSet G drawing := by
      rintro p (⟨hp, -⟩ | hp)
      · exact Or.inl hp
      · obtain ⟨e, ⟨heE, -⟩, hpe⟩ := mem_iUnion₂.1 hp
        exact edgeArc_subset_pointSet heE hpe
    have haY : a ∈ Y := hYeq ▸ Or.inl (Or.inr (h.left_mem_edgeArc hla))
    have hbY : b ∈ Y := hYeq ▸ Or.inr (h.left_mem_edgeArc hlb)
    have hYcurve : Y ∩ C ⊆ {a, b} := by
      rintro p ⟨hpY, hpC⟩
      rw [hYeq] at hpY
      rcases hpY with (hp | hp) | hp
      · exact absurd hpC (h.notMem_curve (interiorPart_subset hp))
      · rcases h.edgeArc_inter_curve hla hanb ⟨hp, hpC⟩ with h1 | h1
        · exact Or.inl h1
        · exact absurd (h1 ▸ hpC) (h.notMem_curve hyaD)
      · rcases h.edgeArc_inter_curve hlb hbnb ⟨hp, hpC⟩ with h1 | h1
        · exact Or.inr h1
        · exact absurd (h1 ▸ hpC) (h.notMem_curve hybD)
    -- Every edge of `EE` is nonboundary: one lying in `D` cannot lie in `C`, and `ea`, `eb`
    -- were chosen nonboundary. This is what makes `polygonal` applicable to all of them.
    have hEEnb : ∀ e ∈ EE, Nonboundary drawing C e := by
      rintro e ⟨heG, hD | rfl | rfl⟩
      · intro hC
        obtain ⟨x, y, hl⟩ := G.exists_isLink_of_mem_edgeSet heG
        exact (h.disjoint.ne_of_mem (hC (h.left_mem_edgeArc hl)) (hD (h.left_mem_edgeArc hl))) rfl
      · exact hanb
      · exact hbnb
    have hfin : (Sum.inl '' (V(G) ∩ D) ∪ Sum.inr '' EE : Set (Plane ⊕ β)).Finite :=
      (((Graph.finite_vertexSet (G := G)).inter_of_left D).image _).union
        (((Graph.finite_edgeSet (G := G)).subset fun e he => he.1).image _)
    have hApoly : ∀ i ∈ (Sum.inl '' (V(G) ∩ D) ∪ Sum.inr '' EE : Set (Plane ⊕ β)),
        IsPolygonal (Sum.elim (fun v : Plane => ({v} : Set Plane)) (edgeArc drawing) i) := by
      rintro (v | e) hi
      · exact ⟨[v], rfl⟩
      · have he : e ∈ EE := by
          rcases hi with ⟨w, -, hw⟩ | ⟨w, hw, hw'⟩
          · exact absurd hw (by simp)
          · exact (Sum.inr_injective hw') ▸ hw
        exact h.polygonal he.1 (hEEnb e he)
    obtain ⟨P, hPsub, hPpoly, hParc, hPcut, hPD⟩ :=
      exists_crosscut_arc_of_biUnion_finite (ι := Plane ⊕ β)
        (s := Sum.inl '' (V(G) ∩ D) ∪ Sum.inr '' EE)
        (A := Sum.elim (fun v : Plane => ({v} : Set Plane)) (edgeArc drawing))
        (D := D) hfin hApoly (by rw [hbi]; exact hYconn) hab haC hbC
        (by rw [hbi]; exact haY) (by rw [hbi]; exact hbY)
        (by rw [hbi]; exact hYcurve)
        (by rw [hbi]; exact fun p hp => h.pointSet_diff_subset ⟨hYpoint hp.1, hp.2⟩)
    rw [hbi] at hPsub
    exact ⟨P, hPsub.trans hYpoint, hPpoly, hParc, hPcut, hPD⟩

end IsStageOn

end Graph

end

-- Schoenflies.Endgame
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/






/-!
# The endgame: from the square extension to the relative Jordan–Schönflies theorem

This module carries the whole tail of the manuscript — `prop:square-reduction`,
`thm:closed-interior-extension`, `prop:pointed-extension`, `prop:exterior-extension` and
`thm:main` — parametrically over the square-extension interface.

Every theorem below takes `Schoenflies.SquareExtension` as an explicit hypothesis and assumes
nothing else. In particular the standing hypothesis `harc` that older modules thread is
discharged here at the call site, from `Schoenflies.arc_complement` in
`Schoenflies/JordanClosed.lean`; it no longer appears in any signature. The implication proved
by this module is

    SquareExtension  ⟹  thm:main.

`Schoenflies/JordanSchoenflies.lean` supplies `SquareExtension` from the quantitative
boundary construction and therefore closes this implication without an extra hypothesis.

## What `SquareExtension` says

`Schoenflies.SquareExtension` is `thm:square-extension` written in the `Schoenflies.IsHomeoOn`
style of `Schoenflies/Inversion.lean`: for every Jordan curve `C` and every restricted
homeomorphism `u : C → S` (with named inverse `v`) there are maps `F`, `G` restricting to
mutually inverse homeomorphisms between `C ∪ Int(C)` and `Q`, with `F = u` on `C`. Here
`S = Schoenflies.modelCurve` and `Q = Schoenflies.Plane.closedSquare 0 1`; `S = ∂Q` is
`Schoenflies.modelCurve_eq_frontier`, so this is literally the blueprint's `Q = [-1,1]²`,
`S = ∂Q`.

## The chain

* `prop:square-reduction` is the blueprint's: pick a homeomorphism `h : C' → S`
  (`lem:jordan-circle`), extend `h ∘ f` and `h` to the square, and compose one with the inverse
  of the other. `thm:closed-interior-extension` is the same statement — under the standing
  assumption of `SquareExtension` the reduction *is* the theorem — and is recorded separately
  because everything downstream cites it by that name.
* `prop:pointed-extension` is the interesting one. Given the closed-interior extension `Φ` and
  a square chart `Θ` of the *target* disc, the two points `Θ(Φ(a))` and `Θ(b)` are interior to
  `Q`, because `Θ` carries `C'` onto `∂Q` and hence — being a bijection — `Int(C')` onto
  `Q ∖ ∂Q`. `lem:square-point-mover` then supplies a boundary-fixing self-homeomorphism `M` of
  `Q` moving the first to the second, and `Θ⁻¹ ∘ M ∘ Θ ∘ Φ` is the pointed extension: it agrees
  with `Φ` on `C` because `M` fixes `∂Q` pointwise. This discharges
  `Schoenflies.PointedInteriorExtension`, the last hypothesis of `prop:exterior-extension`.
* `thm:main` is the closed pasting lemma applied twice, once to `F` and once to its inverse.
  The one point the blueprint leaves implicit is that the pasted map is *injective*: the
  interior extension carries `Int(C)` onto `Int(C')` and the exterior extension carries
  `Ext(C)` onto `Ext(C')`, so the two pieces cannot collide. Both facts are instances of
  `Schoenflies.image_eq_diff_of_bijOn_union`, which is the "a bijection matching one part of a
  partition matches the other part" principle.

## The parametric construction interface

Within this deliberately parametric module, every conclusion depends on the *Prop*
`SquareExtension`, so no `def` can produce the maps without an application of choice to that
hypothesis. What is exported as data independently of the interface is
`Schoenflies.paste` (the pasted map itself, with its two evaluation lemmas) and
`Schoenflies.IsHomeoOn.homeomorphOfUniv` (the passage from a global `IsHomeoOn` to a genuine
`Plane ≃ₜ Plane`). The theorems below return the maps in the unbundled `∃ F G, IsHomeoOn F G …`
shape of `Schoenflies.exterior_extension`, which composes.

## Blueprint

* `Schoenflies.SquareExtension` — the **`thm:square-extension`** interface, discharged in
  `Schoenflies/JordanSchoenflies.lean`.
* `Schoenflies.square_reduction` — `prop:square-reduction`.
* `Schoenflies.closed_interior_extension` — **`thm:closed-interior-extension`**.
* `Schoenflies.pointed_extension` — `prop:pointed-extension`; it proves
  `Schoenflies.PointedInteriorExtension` of `Schoenflies/Inversion.lean`.
* `Schoenflies.exterior_extension_of_squareExtension` — `prop:exterior-extension`, restated
  with `harc` discharged and only `SquareExtension` left.
* `Schoenflies.jordan_schoenflies_of_squareExtension`,
  `Schoenflies.jordan_schoenflies_homeomorph_of_squareExtension`,
  `Schoenflies.jordan_schoenflies_of_homeomorph_of_squareExtension` — **`thm:main`**, the relative
  Jordan–Schönflies theorem, in the unbundled, the bundled, and the blueprint's own shape.

Supporting material with no blueprint statement, all general and all candidates for hoisting
into the module that owns `Schoenflies.IsHomeoOn`:
`Schoenflies.exists_isHomeoOn_of_homeomorph`, `Schoenflies.IsHomeoOn.homeomorphOfUniv`,
`Schoenflies.IsHomeoOn.image_inv_eq`, `Schoenflies.image_eq_diff_of_bijOn_union`,
`Schoenflies.paste` and `Schoenflies.Plane.IsSquareMover.isHomeoOn`.
-/

open Bornology Metric Set

namespace Schoenflies

/-! ### Restricted homeomorphisms: three general tools

`Schoenflies.IsHomeoOn` (in `Schoenflies/Inversion.lean`) is the unbundled "restricts to a
homeomorphism of `S` onto `T`". Three facts about it are needed below and are not there; they
are general, and the section comment at `IsHomeoOn` already asks for the whole notion to be
hoisted, so these should travel with it. -/

/-- A `Homeomorph` between two subsets of the plane can always be presented as an
`IsHomeoOn` between honest self-maps of the plane: extend both by the identity.

This is the bridge from `lem:jordan-circle`, which produces `Nonempty (↥C ≃ₜ ↥S)`, to the
unbundled language everything downstream is written in. -/
theorem exists_isHomeoOn_of_homeomorph {S T : Set Plane} (e : ↥S ≃ₜ ↥T) :
    ∃ f g : Plane → Plane, IsHomeoOn f g S T ∧ ∀ (z : Plane) (hz : z ∈ S),
      f z = (e ⟨z, hz⟩ : Plane) := by
  classical
  refine ⟨fun z => if hz : z ∈ S then (e ⟨z, hz⟩ : Plane) else z,
    fun w => if hw : w ∈ T then (e.symm ⟨w, hw⟩ : Plane) else w,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun z hz => dif_pos hz⟩
  · exact fun z hz => by simp only [dif_pos hz]; exact (e ⟨z, hz⟩).2
  · exact fun w hw => by simp only [dif_pos hw]; exact (e.symm ⟨w, hw⟩).2
  · rw [continuousOn_iff_continuous_restrict]
    have heq : (S.restrict fun z => if hz : z ∈ S then (e ⟨z, hz⟩ : Plane) else z) =
        fun z : ↥S => (e z : Plane) := by
      funext z
      simp only [Set.restrict_apply, dif_pos z.2]
    rw [heq]
    exact continuous_subtype_val.comp e.continuous
  · rw [continuousOn_iff_continuous_restrict]
    have heq : (T.restrict fun w => if hw : w ∈ T then (e.symm ⟨w, hw⟩ : Plane) else w) =
        fun w : ↥T => (e.symm w : Plane) := by
      funext w
      simp only [Set.restrict_apply, dif_pos w.2]
    rw [heq]
    exact continuous_subtype_val.comp e.symm.continuous
  · intro z hz
    simp only [dif_pos hz, dif_pos (e ⟨z, hz⟩).2]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨z, hz⟩)
  · intro w hw
    simp only [dif_pos hw, dif_pos (e.symm ⟨w, hw⟩).2]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨w, hw⟩)

namespace IsHomeoOn

variable {f g : Plane → Plane} {S T : Set Plane}

/-- A restricted homeomorphism of the whole plane onto the whole plane *is* a
homeomorphism. This is the last step of `thm:main`. -/
noncomputable def homeomorphOfUniv (h : IsHomeoOn f g univ univ) : Plane ≃ₜ Plane where
  toFun := f
  invFun := g
  left_inv z := h.invOn.1 (mem_univ z)
  right_inv z := h.invOn.2 (mem_univ z)
  continuous_toFun := continuousOn_univ.1 h.continuousOn
  continuous_invFun := continuousOn_univ.1 h.continuousOn_inv

@[simp] theorem homeomorphOfUniv_apply (h : IsHomeoOn f g univ univ) (z : Plane) :
    h.homeomorphOfUniv z = f z := rfl

/-- The inverse of a restricted homeomorphism undoes it on images: if `f` carries `A ⊆ S` onto
`A'`, then `g` carries `A'` back onto `A`. -/
theorem image_inv_eq (h : IsHomeoOn f g S T) {A A' : Set Plane} (hA : A ⊆ S)
    (hA' : f '' A = A') : g '' A' = A := by
  rw [← hA', Set.image_image]
  exact (Set.EqOn.image_eq (fun z hz => h.invOn.1 (hA hz))).trans (Set.image_id A)

end IsHomeoOn

/-- **Matching one part of a partition matches the other.** If `F` is a bijection of `A ∪ B`
onto `T` carrying the disjoint piece `A` onto `A'`, it carries `B` onto `T ∖ A'`.

Used three times below: `Θ` carries `Int(C')` onto `Q ∖ ∂Q`, and each of the interior and the
exterior extension carries a region onto the corresponding region — which is exactly what makes
the two pasted pieces of `thm:main` injective together. -/
theorem image_eq_diff_of_bijOn_union {F : Plane → Plane} {A B T A' : Set Plane}
    (hF : BijOn F (A ∪ B) T) (hA : F '' A = A') (hdisj : Disjoint A B) :
    F '' B = T \ A' := by
  refine Subset.antisymm ?_ ?_
  · rintro y ⟨z, hzB, rfl⟩
    refine ⟨hF.mapsTo (Or.inr hzB), fun hy => ?_⟩
    rw [← hA] at hy
    obtain ⟨w, hwA, hw⟩ := hy
    exact Set.disjoint_left.1 hdisj hwA (hF.injOn (Or.inl hwA) (Or.inr hzB) hw ▸ hzB)
  · rintro y ⟨hyT, hyA'⟩
    obtain ⟨z, hz, rfl⟩ := hF.surjOn hyT
    have hzB : z ∈ B := hz.resolve_left fun hzA => hyA' (by rw [← hA]; exact ⟨z, hzA, rfl⟩)
    exact ⟨z, hzB, rfl⟩

/-! ### The pasted map

`thm:main` glues the interior and the exterior extension. The glued map is `Set.piecewise`
under a different name, spelled so that the two evaluation lemmas below are the only interface
the proof needs. -/

open Classical in
/-- The map that is `f₁` on `S` and `f₂` off it. The blueprint's "defined by `F_int` on the
closed interior and by `F_ext` on the closed exterior". -/
noncomputable def paste (S : Set Plane) (f₁ f₂ : Plane → Plane) : Plane → Plane :=
  fun z => if z ∈ S then f₁ z else f₂ z

theorem paste_of_mem {S : Set Plane} {f₁ f₂ : Plane → Plane} {z : Plane} (hz : z ∈ S) :
    paste S f₁ f₂ z = f₁ z := by
  classical exact if_pos hz

theorem paste_of_notMem {S : Set Plane} {f₁ f₂ : Plane → Plane} {z : Plane} (hz : z ∉ S) :
    paste S f₁ f₂ z = f₂ z := by
  classical exact if_neg hz

/-! ### The square `Q` and its boundary `S`

The blueprint's `Q = [-1,1]²` is `Plane.closedSquare 0 1` and its boundary `S = ∂Q` is
`modelCurve`, by `modelCurve_eq_frontier`. One consequence is needed: removing the boundary
from the closed square leaves the open square, which is where `lem:square-point-mover` wants
its two points. -/

/-- `Q ∖ S = Q°`. -/
theorem closedSquare_sdiff_modelCurve :
    Plane.closedSquare 0 1 \ modelCurve = Plane.openSquare 0 1 := by
  rw [modelCurve_eq_frontier, Plane.frontier_closedSquare]
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    exact lt_of_le_of_ne h1 h2
  · intro h
    have h' : Plane.supDist z 0 < 1 := h
    exact ⟨h'.le, ne_of_lt h'⟩

/-- A mover of the square, read as a restricted homeomorphism. -/
theorem Plane.IsSquareMover.isHomeoOn {c : Plane} {r : ℝ} {M N : Plane → Plane}
    (h : Plane.IsSquareMover c r M N) :
    IsHomeoOn M N (Plane.closedSquare c r) (Plane.closedSquare c r) where
  mapsTo := h.mapsTo
  mapsTo_inv := h.mapsTo_inv
  continuousOn := h.continuousOn
  continuousOn_inv := h.continuousOn_inv
  invOn := h.invOn

/-! ### `thm:square-extension`, assumed

This is the one statement the module assumes, and the only thing standing between the library
and `thm:main`. It is the last big theorem of the manuscript; its proof occupies the whole of
Part II §§"Strongly accessible boundary points"–"Continuity at the Jordan curve". -/

/-- **`thm:square-extension` (square extension)**, as a hypothesis: for every Jordan curve `C`
and every homeomorphism `u : C → S` there is a homeomorphism `C ∪ Int(C) → Q` extending `u`.

Written in the unbundled `Schoenflies.IsHomeoOn` style: `u` comes with its inverse `v`, and the
conclusion produces the extension `F` together with its inverse `G`. `S` is
`Schoenflies.modelCurve` and `Q` is `Schoenflies.Plane.closedSquare 0 1`. -/
def SquareExtension : Prop :=
  ∀ (C : Set Plane) (u v : Plane → Plane), IsJordanCurve C → IsHomeoOn u v C modelCurve →
    ∃ F G : Plane → Plane,
      IsHomeoOn F G (C ∪ inside C) (Plane.closedSquare 0 1) ∧ EqOn F u C

/-! ### Disjointness of a curve from its two regions

A curve is disjoint from either of its two regions, and adding it and removing it again is the
identity. The pastings below use these constantly. -/

variable {C C' : Set Plane}

theorem disjoint_curve_inside (C : Set Plane) : Disjoint C (inside C) :=
  Set.disjoint_left.2 fun _ hzC hz => hz.1 hzC

theorem disjoint_curve_outside (C : Set Plane) : Disjoint C (outside C) :=
  Set.disjoint_left.2 fun _ hzC hz => hz.1 hzC

theorem union_inside_sdiff (C : Set Plane) : (C ∪ inside C) \ C = inside C :=
  Set.union_sdiff_cancel_left (Set.disjoint_iff_inter_eq_empty.1 (disjoint_curve_inside C)).le

theorem union_outside_sdiff (C : Set Plane) : (C ∪ outside C) \ C = outside C :=
  Set.union_sdiff_cancel_left (Set.disjoint_iff_inter_eq_empty.1 (disjoint_curve_outside C)).le

/-- An extension of a boundary homeomorphism to the closed interiors carries the interior onto
the interior. The blueprint never says this; the pointed extension and `thm:main` both need
it. -/
theorem image_inside_eq {F G f : Plane → Plane}
    (hF : IsHomeoOn F G (C ∪ inside C) (C' ∪ inside C')) (hf : EqOn F f C) (hfC : f '' C = C') :
    F '' inside C = inside C' := by
  have hFC : F '' C = C' := (Set.EqOn.image_eq hf).trans hfC
  have := image_eq_diff_of_bijOn_union hF.bijOn hFC (disjoint_curve_inside C)
  rwa [union_inside_sdiff] at this

/-- The same for the closed exteriors. -/
theorem image_outside_eq {F G f : Plane → Plane}
    (hF : IsHomeoOn F G (C ∪ outside C) (C' ∪ outside C')) (hf : EqOn F f C)
    (hfC : f '' C = C') : F '' outside C = outside C' := by
  have hFC : F '' C = C' := (Set.EqOn.image_eq hf).trans hfC
  have := image_eq_diff_of_bijOn_union hF.bijOn hFC (disjoint_curve_outside C)
  rwa [union_outside_sdiff] at this

/-! ### `prop:square-reduction` and `thm:closed-interior-extension`

The blueprint's proof verbatim: choose `h : C' → S` by `lem:jordan-circle`, extend `h ∘ f` and
`h` over the two closed discs by `thm:square-extension`, and take `Ψ⁻¹ ∘ Φ`. -/

/-- **`prop:square-reduction` (reduction to the square).** If every boundary homeomorphism from
a Jordan curve to `S` has a closed-interior extension, then every homeomorphism `f : C → C'`
between Jordan curves extends to a homeomorphism `C ∪ Int(C) → C' ∪ Int(C')`. -/
theorem square_reduction (hsq : SquareExtension) {f g : Plane → Plane} (hC : IsJordanCurve C)
    (hC' : IsJordanCurve C') (hfg : IsHomeoOn f g C C') :
    ∃ F G : Plane → Plane, IsHomeoOn F G (C ∪ inside C) (C' ∪ inside C') ∧ EqOn F f C := by
  obtain ⟨e⟩ := hC'.homeomorph_modelCurve
  obtain ⟨h, k, hhk, -⟩ := exists_isHomeoOn_of_homeomorph e
  obtain ⟨Φ, Φ', hΦ, hΦeq⟩ := hsq C (h ∘ f) (g ∘ k) hC (hfg.comp hhk)
  obtain ⟨Ψ, Ψ', hΨ, hΨeq⟩ := hsq C' h k hC' hhk
  refine ⟨Ψ' ∘ Φ, Φ' ∘ Ψ, hΦ.comp hΨ.symm, fun z hz => ?_⟩
  have h1 : f z ∈ C' := hfg.mapsTo hz
  change Ψ' (Φ z) = f z
  rw [hΦeq hz]
  change Ψ' (h (f z)) = f z
  rw [← hΨeq h1]
  exact hΨ.invOn.1 (Set.mem_union_left _ h1)

/-- **`thm:closed-interior-extension` (closed-interior extension).** Every homeomorphism
`f : C → C'` between Jordan curves extends to a homeomorphism of the closed interiors.

Under the standing assumption `SquareExtension` this is literally `prop:square-reduction`; it
is recorded under its own name because everything downstream cites it by that name. -/
theorem closed_interior_extension (hsq : SquareExtension) {f g : Plane → Plane}
    (hC : IsJordanCurve C) (hC' : IsJordanCurve C') (hfg : IsHomeoOn f g C C') :
    ∃ F G : Plane → Plane, IsHomeoOn F G (C ∪ inside C) (C' ∪ inside C') ∧ EqOn F f C :=
  square_reduction hsq hC hC' hfg

/-! ### `prop:pointed-extension`

The blueprint's proof, with one step made explicit: the square chart `Θ` of the *target* disc
carries `Int(C')` onto `Q ∖ ∂Q = Q°`, because it carries `C'` onto `∂Q` and is a bijection of
the closed disc onto `Q`. That is what puts the two points `Θ(Φ(a))` and `Θ(b)` in the open
square, where `lem:square-point-mover` lives. -/

/-- **`prop:pointed-extension` (pointed closed-interior extension).** A boundary homeomorphism
`f : C → C'` and prescribed points `a ∈ Int(C)`, `b ∈ Int(C')` admit a closed-interior
extension `H` with `H(a) = b`.

This is `Schoenflies.PointedInteriorExtension`, the hypothesis of
`Schoenflies.exterior_extension`, discharged. -/
theorem pointed_extension (hsq : SquareExtension) : PointedInteriorExtension := by
  intro C C' f g a b hC hC' hfg ha hb
  -- The unpointed extension, and a square chart of the target disc.
  obtain ⟨Φ, Φ', hΦ, hΦeq⟩ := square_reduction hsq hC hC' hfg
  obtain ⟨e⟩ := hC'.homeomorph_modelCurve
  obtain ⟨h, k, hhk, -⟩ := exists_isHomeoOn_of_homeomorph e
  obtain ⟨Θ, Θ', hΘ, hΘeq⟩ := hsq C' h k hC' hhk
  -- `Θ` carries the boundary onto `∂Q`, hence the interior onto `Q ∖ ∂Q = Q°`.
  have hΘC : Θ '' C' = modelCurve := (Set.EqOn.image_eq hΘeq).trans hhk.image_eq
  have hΘin : Θ '' inside C' = Plane.openSquare 0 1 := by
    rw [← closedSquare_sdiff_modelCurve]
    exact image_eq_diff_of_bijOn_union hΘ.bijOn hΘC (disjoint_curve_inside C')
  -- `Φ` carries `Int(C)` onto `Int(C')`, so `Φ a` is an interior point of the target.
  have hΦin : Φ '' inside C = inside C' := image_inside_eq hΦ hΦeq hfg.image_eq
  have haΦ : Φ a ∈ inside C' := by rw [← hΦin]; exact ⟨a, ha, rfl⟩
  have hx : Θ (Φ a) ∈ Plane.openSquare 0 1 := by rw [← hΘin]; exact ⟨Φ a, haΦ, rfl⟩
  have hy : Θ b ∈ Plane.openSquare 0 1 := by rw [← hΘin]; exact ⟨b, hb, rfl⟩
  -- `lem:square-point-mover`: a boundary-fixing self-homeomorphism of `Q` moving one to the
  -- other. Conjugating it by `Θ` and composing with `Φ` is the pointed extension.
  obtain ⟨M, N, hM, hMx, -⟩ := Plane.exists_squareMover hx hy
  refine ⟨_, _, ((hΦ.comp hΘ).comp hM.isHomeoOn).comp hΘ.symm, fun z hz => ?_, ?_⟩
  · have h1 : f z ∈ C' := hfg.mapsTo hz
    change Θ' (M (Θ (Φ z))) = f z
    rw [hΦeq hz]
    -- `M` is the identity on `∂Q`, and `Θ (f z)` lies there.
    have h2 : Θ (f z) ∈ frontier (Plane.closedSquare 0 1) := by
      rw [← modelCurve_eq_frontier, ← hΘC]
      exact ⟨f z, h1, rfl⟩
    rw [hM.eqOn_frontier h2]
    exact hΘ.invOn.1 (Set.mem_union_left _ h1)
  · change Θ' (M (Θ (Φ a))) = b
    rw [hMx]
    exact hΘ.invOn.1 (Set.mem_union_right _ hb)

/-! ### `prop:exterior-extension`, from the square extension

`Schoenflies.exterior_extension` in `Schoenflies/Inversion.lean` is proved already; it carries
two hypotheses, the standing `harc` of `thm:jordan` and `PointedInteriorExtension`. Part I
discharges the first (`Schoenflies.arc_complement`) and the previous theorem discharges the
second, so only `SquareExtension` survives. -/

/-- **`prop:exterior-extension` (closed-exterior extension)**, with everything discharged but
the square extension: every homeomorphism between two Jordan curves extends to a homeomorphism
of their closed exteriors. -/
theorem exterior_extension_of_squareExtension (hsq : SquareExtension) {f g : Plane → Plane}
    (hC : IsJordanCurve C) (hC' : IsJordanCurve C') (hfg : IsHomeoOn f g C C') :
    ∃ F G : Plane → Plane, IsHomeoOn F G (C ∪ outside C) (C' ∪ outside C') ∧ EqOn F f C :=
  exterior_extension (fun _ hA => arc_complement hA) (pointed_extension hsq) hC hC' hfg

/-! ### `thm:main`

The closed pasting lemma, twice. The blueprint's proof is three sentences; the two facts it
leaves implicit are that the closed interior and the closed exterior are *closed* (they are the
closures of the two regions, `IsRegionOf.closure_eq`) and that the pasted map is injective,
which is `image_inside_eq` and `image_outside_eq`. -/

/-- The closed interior of a Jordan curve is closed: it is the closure of the interior. -/
theorem isClosed_union_inside (hC : IsSeparating C) : IsClosed (C ∪ inside C) := by
  rw [Set.union_comm, ← (IsRegionOf.inside C).closure_eq hC]
  exact isClosed_closure

/-- The closed exterior of a Jordan curve is closed. -/
theorem isClosed_union_outside (hC : IsSeparating C) : IsClosed (C ∪ outside C) := by
  rw [Set.union_comm, ← (IsRegionOf.outside C).closure_eq hC]
  exact isClosed_closure

/-- The two closed sides cover the plane. -/
theorem union_inside_union_outside (C : Set Plane) :
    (C ∪ inside C) ∪ (C ∪ outside C) = univ := by
  refine Set.eq_univ_of_forall fun z => ?_
  by_cases hz : z ∈ C
  · exact Or.inl (Or.inl hz)
  · have hz' : z ∈ inside C ∪ outside C := by rw [inside_union_outside]; exact hz
    exact hz'.imp Or.inr Or.inr

/-- A point outside the closed interior is exterior. -/
theorem mem_outside_of_notMem_union_inside {z : Plane} (hz : z ∉ C ∪ inside C) :
    z ∈ outside C := by
  have hzC : z ∉ C := fun h => hz (Or.inl h)
  have : z ∈ inside C ∪ outside C := by rw [inside_union_outside]; exact hzC
  exact this.resolve_left fun h => hz (Or.inr h)

/-- **`thm:main`, the relative Jordan–Schönflies theorem.** Every homeomorphism between two
Jordan curves extends to a homeomorphism of the whole plane.

This form takes `Schoenflies.SquareExtension` as its sole auxiliary theorem. It is the unbundled
form; `Schoenflies.jordan_schoenflies_homeomorph_of_squareExtension` packages the result as a
self-homeomorphism of the plane. -/
theorem jordan_schoenflies_of_squareExtension (hsq : SquareExtension)
    {f g : Plane → Plane} (hC : IsJordanCurve C)
    (hC' : IsJordanCurve C') (hfg : IsHomeoOn f g C C') :
    ∃ F G : Plane → Plane, IsHomeoOn F G univ univ ∧ EqOn F f C := by
  have hsC : IsSeparating C := jordan_curve_theorem hC
  have hsC' : IsSeparating C' := jordan_curve_theorem hC'
  obtain ⟨Fi, Gi, hFi, hFieq⟩ := closed_interior_extension hsq hC hC' hfg
  obtain ⟨Fe, Ge, hFe, hFeeq⟩ := exterior_extension_of_squareExtension hsq hC hC' hfg
  -- The four "region onto region" facts that make the paste injective.
  have hFiin : Fi '' inside C = inside C' := image_inside_eq hFi hFieq hfg.image_eq
  have hFeout : Fe '' outside C = outside C' := image_outside_eq hFe hFeeq hfg.image_eq
  have hGiin : Gi '' inside C' = inside C := hFi.image_inv_eq Set.subset_union_right hFiin
  have hGeout : Ge '' outside C' = outside C := hFe.image_inv_eq Set.subset_union_right hFeout
  -- The inverse maps agree on `C'`, where both are `g`.
  have hGieq : EqOn Gi g C' := by
    intro w hw
    have hgw : g w ∈ C := hfg.mapsTo_inv hw
    have hFw : Fi (g w) = w := by rw [hFieq hgw]; exact hfg.invOn.2 hw
    calc Gi w = Gi (Fi (g w)) := by rw [hFw]
      _ = g w := hFi.invOn.1 (Set.mem_union_left _ hgw)
  have hGeeq : EqOn Ge g C' := by
    intro w hw
    have hgw : g w ∈ C := hfg.mapsTo_inv hw
    have hFw : Fe (g w) = w := by rw [hFeeq hgw]; exact hfg.invOn.2 hw
    calc Ge w = Ge (Fe (g w)) := by rw [hFw]
      _ = g w := hFe.invOn.1 (Set.mem_union_left _ hgw)
  -- Evaluation of the two pasted maps on each of the two closed pieces. Off the closed
  -- interior the paste is `Fe` by definition; *on* the closed interior it is `Fi`, and the two
  -- agree on the overlap `C`, where both are `f`.
  have hFint : EqOn (paste (C ∪ inside C) Fi Fe) Fi (C ∪ inside C) := fun _ hz => paste_of_mem hz
  have hFext : EqOn (paste (C ∪ inside C) Fi Fe) Fe (C ∪ outside C) := by
    rintro z (hzC | hzout)
    · rw [paste_of_mem (Set.mem_union_left _ hzC), hFieq hzC, hFeeq hzC]
    · refine paste_of_notMem fun hz => ?_
      exact Set.disjoint_left.1 disjoint_inside_outside
        (hz.resolve_left fun h => Set.disjoint_left.1 (disjoint_curve_outside C) h hzout) hzout
  have hGint : EqOn (paste (C' ∪ inside C') Gi Ge) Gi (C' ∪ inside C') :=
    fun _ hw => paste_of_mem hw
  have hGext : EqOn (paste (C' ∪ inside C') Gi Ge) Ge (C' ∪ outside C') := by
    rintro w (hwC | hwout)
    · rw [paste_of_mem (Set.mem_union_left _ hwC), hGieq hwC, hGeeq hwC]
    · refine paste_of_notMem fun hw => ?_
      exact Set.disjoint_left.1 disjoint_inside_outside
        (hw.resolve_left fun h => Set.disjoint_left.1 (disjoint_curve_outside C') h hwout) hwout
  refine ⟨paste (C ∪ inside C) Fi Fe, paste (C' ∪ inside C') Gi Ge,
    ⟨mapsTo_univ _ _, mapsTo_univ _ _, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- continuity of `F`: the closed pasting lemma on the two closed sides
    rw [← union_inside_union_outside C]
    exact Plane.continuousOn_union_of_isClosed (isClosed_union_inside hsC)
      (isClosed_union_outside hsC) (hFi.continuousOn.congr hFint)
      (hFe.continuousOn.congr hFext)
  · rw [← union_inside_union_outside C']
    exact Plane.continuousOn_union_of_isClosed (isClosed_union_inside hsC')
      (isClosed_union_outside hsC') (hFi.continuousOn_inv.congr hGint)
      (hFe.continuousOn_inv.congr hGext)
  · -- `G ∘ F = id`. The exterior case is where injectivity lives: `Fe z` is *exterior*, so the
    -- paste for `G` reads it with `Ge` and not with `Gi`.
    intro z _
    by_cases hz : z ∈ C ∪ inside C
    · rw [hFint hz, hGint (hFi.mapsTo hz), hFi.invOn.1 hz]
    · have hzout : z ∈ outside C := mem_outside_of_notMem_union_inside hz
      have hzL : z ∈ C ∪ outside C := Or.inr hzout
      have hFz : Fe z ∈ outside C' := by rw [← hFeout]; exact ⟨z, hzout, rfl⟩
      rw [hFext hzL, hGext (Or.inr hFz), hFe.invOn.1 hzL]
  · -- `F ∘ G = id`
    intro w _
    by_cases hw : w ∈ C' ∪ inside C'
    · rw [hGint hw, hFint (hFi.mapsTo_inv hw), hFi.invOn.2 hw]
    · have hwout : w ∈ outside C' := mem_outside_of_notMem_union_inside hw
      have hwL : w ∈ C' ∪ outside C' := Or.inr hwout
      have hGw : Ge w ∈ outside C := by rw [← hGeout]; exact ⟨w, hwout, rfl⟩
      rw [hGext hwL, hFext (Or.inr hGw), hFe.invOn.2 hwL]
  · exact fun z hz => (hFint (Set.mem_union_left _ hz)).trans (hFieq hz)

/-- **`thm:main`**, with the extension packaged as a self-homeomorphism of the plane. This is
the blueprint's statement: *there is a homeomorphism `F : ℝ² → ℝ²` whose restriction to `C` is
`f`*. -/
theorem jordan_schoenflies_homeomorph_of_squareExtension (hsq : SquareExtension)
    {f g : Plane → Plane}
    (hC : IsJordanCurve C) (hC' : IsJordanCurve C') (hfg : IsHomeoOn f g C C') :
    ∃ F : Plane ≃ₜ Plane, EqOn F f C := by
  obtain ⟨F, G, hFG, hFeq⟩ := jordan_schoenflies_of_squareExtension hsq hC hC' hfg
  exact ⟨hFG.homeomorphOfUniv, hFeq⟩

/-- **`thm:main`**, taking the boundary homeomorphism in bundled form, which is how the
blueprint states it: `f : C → C'` a homeomorphism of subspaces. -/
theorem jordan_schoenflies_of_homeomorph_of_squareExtension (hsq : SquareExtension)
    (hC : IsJordanCurve C)
    (hC' : IsJordanCurve C') (e : ↥C ≃ₜ ↥C') :
    ∃ F : Plane ≃ₜ Plane, ∀ z : ↥C, F z = e z := by
  obtain ⟨f, g, hfg, hfe⟩ := exists_isHomeoOn_of_homeomorph e
  obtain ⟨F, hF⟩ := jordan_schoenflies_homeomorph_of_squareExtension hsq hC hC' hfg
  exact ⟨F, fun z => (hF z.2).trans (hfe z z.2)⟩

end Schoenflies

end

-- Schoenflies.Windows
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/



/-!
# The local windows `W_n(p)` of the stage recursion

The paragraph of `jordan_schoenflies.tex` between `thm:finite-transfer` and
`prop:local-grid-attachment` fixes, for each `p ∈ D` and each `n`,

```
r(p)   = dist_∞(p, C),
s_n(p) = r(p) - min(r(p)/2, ε_n),
W_n(p) = { x : ‖x - p‖_∞ ≤ s_n(p) },
```

and records `0 < s_n(p) < r(p)`, `r(p) - s_n(p) ≤ ε_n`, and `W_n(p) ⊆ D`. Those four lines and
the arithmetic that `prop:shrinking-stars` performs on them are all this module contains. It is
entirely metric: no cell structure, no graph, nothing from Part II. That is deliberate — the
window bookkeeping is the one part of the quantitative refinement that can be finished before
the recursion it serves exists, and getting the constants wrong later, inside a proof that also
has to manage cellulations, is expensive.

## Why an ℓ^∞ distance-to-a-set had to be built

`Plane` carries the Euclidean metric, so `Metric.infDist` is the *Euclidean* distance to a set
and `Schoenflies.Plane.supDist` is a bare two-argument function with no set version.
`Schoenflies.supRadius` is the ℓ^∞ distance to a compact set, defined as the infimum of the
attained values. Everything the blueprint uses of it is here: it is attained
(`exists_supRadius_eq`), it is positive off the set (`supRadius_pos`), it is 1-Lipschitz in the
ℓ^∞ metric (`supRadius_le_add`, `abs_supRadius_sub_le`) — *"the distance-to-`C` function is
1-Lipschitz in the ℓ^∞ metric"* — and the open ℓ^∞ ball of radius `r(p)` about a point of the
Jordan domain lies in the Jordan domain (`openSquare_supRadius_subset_inside`), which is the
blueprint's *"since `C = ∂D`, the open axis-parallel square of radius `r(p)` centred at `p`
lies in `D`"*.

The last one is not proved through `C = ∂D` but through the component characterisation: the
square is convex, hence connected, and misses `C` by the very definition of `r(p)`, so it lies
in the connected component of `Cᶜ` containing `p` — which is `inside C` by `thm:jordan`.

## What `prop:shrinking-stars` extracts from this

`Schoenflies.mem_openWindow_of_supDist_lt` is the whole first half of that proof's arithmetic,
with the blueprint's constants:

> Fix `x ∈ D` and put `d = dist_∞(x, C) > 0`. Choose `b ∈ B` with `‖b - x‖_∞ < d/8` … Since
> `r(·)` is 1-Lipschitz, `r(b) ≥ r(x) - ‖b - x‖_∞ > 7d/8`. Consequently
> `s_n(b) ≥ r(b) - ε_n > 3d/4`. Because `‖b - x‖_∞ < d/8`, the point `x` lies in the interior
> of `W_n(b)`.

Nothing here mentions the enumeration `b_1, b_2, …` of `B = ℚ² ∩ D` or the sequence
`ε_n = 2^{-n}`; `windowRadius` takes `ε` as a parameter, so the recursion may pick the sequence.
`Schoenflies.exists_mem_rat_supDist_lt` is the one fact about `B` the proof uses — that a dense
subset of the plane supplies a `b` as close to `x` as asked, inside `D`.

## Blueprint

* `Schoenflies.supRadius`, `.exists_supRadius_eq`, `.supRadius_le`, `.supRadius_nonneg`,
  `.supRadius_pos`, `.notMem_of_supDist_lt_supRadius` — `r(p) = dist_∞(p, C)`.
* `Schoenflies.supRadius_le_add`, `.abs_supRadius_sub_le` — *"the distance-to-`C` function is
  1-Lipschitz in the ℓ^∞ metric"*.
* `Schoenflies.openSquare_supRadius_subset_inside` — *"since `C = ∂D`, the open axis-parallel
  square of radius `r(p)` centred at `p` lies in `D`"*.
* `Schoenflies.windowRadius`, `Schoenflies.window`, `Schoenflies.openWindow` — `s_n(p)`,
  `W_n(p)`, and its interior.
* `Schoenflies.windowRadius_pos`, `.windowRadius_lt_supRadius`, `.sub_windowRadius_le`,
  `.window_subset_inside` — the three displayed inequalities and `W_n(p) ⊆ D`.
* `Schoenflies.mem_openWindow_of_supDist_lt` — the arithmetic of `prop:shrinking-stars`.
* `Schoenflies.exists_mem_rat_supDist_lt` — the only property of `B = ℚ² ∩ D` used.
* `Schoenflies.recur`, `.exists_le_recur_eq` — *"a sequence in which every point of `B` occurs
  infinitely often"*, and the consequence `prop:shrinking-stars` uses.
* `Schoenflies.tendsto_two_pow_neg`, `.two_pow_neg_pos` — `ε_n = 2^{-n}`.
-/

open Filter Metric Set

namespace Schoenflies

variable {C U : Set Plane} {p q x b : Plane} {r ε δ : ℝ}

/-! ### One missing fact about `supDist`

`Schoenflies/Square.lean` has the ℓ^∞ norm, the ℓ^∞ distance, the triangle inequality and the
two comparisons with the Euclidean norm, but not that `supDist` separates points. It is needed
once below, to see that `r(p) > 0` off a compact set. **It belongs in `Square.lean`**; it is
here because this is its first use. -/

/-- The ℓ^∞ distance separates points. -/
theorem Plane.eq_of_supDist_eq_zero (h : Plane.supDist p q = 0) : p = q := by
  have hle : ‖p - q‖ ≤ Real.sqrt 2 * Plane.supNorm (p - q) := Plane.norm_le_sqrt_two_mul_supNorm _
  rw [show Plane.supNorm (p - q) = Plane.supDist p q from rfl, h, mul_zero] at hle
  exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hle (norm_nonneg _)))

/-! ### The ℓ^∞ distance to a compact set -/

/-- **`r(p) = dist_∞(p, C)`**, the ℓ^∞ distance from a point to a set.

Defined as the infimum of the attained values rather than through `Metric.infDist`, which is
the *Euclidean* distance: `Plane` carries the Euclidean metric and the blueprint's windows are
axis-parallel squares. On a compact nonempty set the infimum is attained
(`exists_supRadius_eq`), which is all that is ever used. -/
noncomputable def supRadius (C : Set Plane) (p : Plane) : ℝ := sInf (Plane.supDist p '' C)

theorem supDist_continuousOn (p : Plane) : Continuous (Plane.supDist p) :=
  continuous_supNorm.comp (continuous_const.sub continuous_id)

/-- The ℓ^∞ distance to a nonempty compact set is attained. -/
theorem exists_supRadius_eq (hC : IsCompact C) (hCne : C.Nonempty) (p : Plane) :
    ∃ q ∈ C, supRadius C p = Plane.supDist p q ∧
      ∀ z ∈ C, Plane.supDist p q ≤ Plane.supDist p z := by
  obtain ⟨q, hqC, hmin⟩ := hC.exists_isMinOn hCne (supDist_continuousOn p).continuousOn
  have hle : ∀ z ∈ C, Plane.supDist p q ≤ Plane.supDist p z := fun z hz => isMinOn_iff.1 hmin z hz
  refine ⟨q, hqC, ?_, hle⟩
  refine IsLeast.csInf_eq ⟨⟨q, hqC, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hle z hz

/-- Every point of the set is at least `r(p)` away, in the ℓ^∞ metric. -/
theorem supRadius_le (hC : IsCompact C) (hCne : C.Nonempty) (p : Plane) (hq : q ∈ C) :
    supRadius C p ≤ Plane.supDist p q := by
  obtain ⟨z, -, heq, hmin⟩ := exists_supRadius_eq hC hCne p
  rw [heq]; exact hmin q hq

theorem supRadius_nonneg (hC : IsCompact C) (hCne : C.Nonempty) (p : Plane) :
    0 ≤ supRadius C p := by
  obtain ⟨z, -, heq, -⟩ := exists_supRadius_eq hC hCne p
  rw [heq]; exact Plane.supDist_nonneg _ _

/-- Off a compact set the ℓ^∞ distance to it is positive. -/
theorem supRadius_pos (hC : IsCompact C) (hCne : C.Nonempty) (hp : p ∉ C) :
    0 < supRadius C p := by
  obtain ⟨q, hqC, heq, -⟩ := exists_supRadius_eq hC hCne p
  rw [heq]
  rcases (Plane.supDist_nonneg p q).lt_or_eq with h | h
  · exact h
  · exact absurd (Plane.eq_of_supDist_eq_zero h.symm ▸ hqC) hp

/-- A point strictly nearer than `r(p)` is off the set: this is the definition read backwards,
and it is what makes the window miss `C`. -/
theorem notMem_of_supDist_lt_supRadius (hC : IsCompact C) (hCne : C.Nonempty)
    (h : Plane.supDist x p < supRadius C p) : x ∉ C := by
  intro hx
  exact absurd (supRadius_le hC hCne p hx) (not_le.2 (by rwa [Plane.supDist_comm p x]))

/-! ### 1-Lipschitz

*"The distance-to-`C` function is 1-Lipschitz in the ℓ^∞ metric."* Only the one-sided form is
used — `r(b) ≥ r(x) - ‖b - x‖_∞` — but both are recorded. -/

/-- `r(p) ≤ r(q) + ‖p - q‖_∞`. -/
theorem supRadius_le_add (hC : IsCompact C) (hCne : C.Nonempty) (p q : Plane) :
    supRadius C p ≤ supRadius C q + Plane.supDist p q := by
  obtain ⟨z, hzC, heq, -⟩ := exists_supRadius_eq hC hCne q
  refine (supRadius_le hC hCne p hzC).trans ?_
  rw [heq, add_comm]
  exact Plane.supDist_triangle p q z

/-- The 1-Lipschitz property in its symmetric form. -/
theorem abs_supRadius_sub_le (hC : IsCompact C) (hCne : C.Nonempty) (p q : Plane) :
    |supRadius C p - supRadius C q| ≤ Plane.supDist p q := by
  rw [abs_sub_le_iff]
  refine ⟨by linarith [supRadius_le_add hC hCne p q], ?_⟩
  have := supRadius_le_add hC hCne q p
  rw [Plane.supDist_comm q p] at this
  linarith

/-! ### The square of radius `r(p)` lies in the domain -/

/-- **"The open axis-parallel square of radius `r(p)` centred at `p` lies in `D`."** The square
is convex, hence connected; it misses `C` because every one of its points is nearer to `p` than
`r(p)`; and it contains `p`. So it lies in the connected component of `Cᶜ` through `p`, which
is `inside C` by `thm:jordan`. -/
theorem openSquare_supRadius_subset_inside (hC : IsCompact C) (hCne : C.Nonempty)
    (hsep : IsSeparating C) (hp : p ∈ inside C) :
    Plane.openSquare p (supRadius C p) ⊆ inside C := by
  have hmiss : Plane.openSquare p (supRadius C p) ⊆ Cᶜ := fun x hx =>
    notMem_of_supDist_lt_supRadius hC hCne hx
  have hmem : p ∈ Plane.openSquare p (supRadius C p) := by
    have hpC : p ∉ C := fun h => (inside_subset_compl hp) h
    simpa [Plane.openSquare, Plane.supDist_self] using supRadius_pos hC hCne hpC
  have := (Plane.convex_openSquare p (supRadius C p)).isPreconnected.subset_connectedComponentIn
    hmem hmiss
  rwa [hsep.connectedComponentIn_eq_inside hp] at this

/-! ### The windows

`windowRadius ε p` is the blueprint's `s_n(p)` with `ε_n` a parameter: the recursion chooses the
sequence, and nothing here needs to know that it is `2^{-n}`. -/

/-- **`s_n(p) = r(p) - min(r(p)/2, ε_n)`.** -/
noncomputable def windowRadius (C : Set Plane) (ε : ℝ) (p : Plane) : ℝ :=
  supRadius C p - min (supRadius C p / 2) ε

/-- **`W_n(p)`**, the closed window. -/
noncomputable def window (C : Set Plane) (ε : ℝ) (p : Plane) : Set Plane :=
  Plane.closedSquare p (windowRadius C ε p)

/-- The interior of the window, which is where `lem:grid-star-estimate` places its point. -/
noncomputable def openWindow (C : Set Plane) (ε : ℝ) (p : Plane) : Set Plane :=
  Plane.openSquare p (windowRadius C ε p)

/-- **`0 < s_n(p)`.** -/
theorem windowRadius_pos (hC : IsCompact C) (hCne : C.Nonempty) (hp : p ∉ C) :
    0 < windowRadius C ε p := by
  have hr := supRadius_pos hC hCne hp
  have : min (supRadius C p / 2) ε ≤ supRadius C p / 2 := min_le_left _ _
  rw [windowRadius]; linarith

/-- **`s_n(p) < r(p)`.** -/
theorem windowRadius_lt_supRadius (hC : IsCompact C) (hCne : C.Nonempty) (hp : p ∉ C)
    (hε : 0 < ε) : windowRadius C ε p < supRadius C p := by
  have hr := supRadius_pos hC hCne hp
  have : 0 < min (supRadius C p / 2) ε := lt_min (by linarith) hε
  rw [windowRadius]; linarith

/-- **`r(p) - s_n(p) ≤ ε_n`.** -/
theorem sub_windowRadius_le (C : Set Plane) (ε : ℝ) (p : Plane) :
    supRadius C p - windowRadius C ε p ≤ ε := by
  rw [windowRadius]
  simp

/-- The lower bound `s_n(p) ≥ r(p) - ε_n`, which is the form `prop:shrinking-stars` uses. -/
theorem le_windowRadius (C : Set Plane) (ε : ℝ) (p : Plane) :
    supRadius C p - ε ≤ windowRadius C ε p := by
  have := sub_windowRadius_le C ε p; linarith

/-- **`W_n(p) ⊆ D`**: the closed window sits strictly inside the square of radius `r(p)`. -/
theorem window_subset_inside (hC : IsCompact C) (hCne : C.Nonempty) (hsep : IsSeparating C)
    (hp : p ∈ inside C) (hε : 0 < ε) : window C ε p ⊆ inside C := by
  have hpC : p ∉ C := fun h => (inside_subset_compl hp) h
  refine subset_trans (fun x hx => ?_) (openSquare_supRadius_subset_inside hC hCne hsep hp)
  exact lt_of_le_of_lt hx (windowRadius_lt_supRadius hC hCne hpC hε)

/-! ### The arithmetic of `prop:shrinking-stars` -/

/-- **The window-catching estimate.** If `b` is within `d/8` of `x` in the ℓ^∞ metric and the
mesh parameter `ε` is below `d/8`, where `d = dist_∞(x, C)`, then `x` lies in the *interior* of
the window `W(b)`.

This is the displayed chain of the proof of `prop:shrinking-stars`: `r(b) > 7d/8` by
1-Lipschitzness, hence `s(b) ≥ r(b) - ε > 3d/4`, and `‖b - x‖_∞ < d/8 < 3d/4`. -/
theorem mem_openWindow_of_supDist_lt (hC : IsCompact C) (hCne : C.Nonempty)
    (hbx : Plane.supDist b x < supRadius C x / 8) (hε : ε < supRadius C x / 8) :
    x ∈ openWindow C ε b := by
  set d := supRadius C x with hd
  -- `r(b) ≥ r(x) - ‖b - x‖_∞ > 7d/8`.
  have hlip : d ≤ supRadius C b + Plane.supDist x b := supRadius_le_add hC hCne x b
  rw [Plane.supDist_comm x b] at hlip
  have hrb : 7 * d / 8 < supRadius C b := by linarith
  -- `s(b) ≥ r(b) - ε > 7d/8 - d/8 = 3d/4`.
  have hsb : 3 * d / 4 < windowRadius C ε b :=
    lt_of_lt_of_le (by linarith) (le_windowRadius C ε b)
  -- and `x` is within `d/8` of `b`.
  have hxb : Plane.supDist x b < d / 8 := by rwa [Plane.supDist_comm x b]
  have hdpos : 0 < d := by linarith [Plane.supDist_nonneg b x]
  exact lt_trans hxb (by linarith)

/-! ### The two sequences the recursion fixes

*"Choose a sequence `b_1, b_2, …` in which every point of `B` occurs infinitely often, and put
`ε_n = 2^{-n}`."* Both are here, each with the one property `prop:shrinking-stars` uses: every
value of the enumeration recurs at arbitrarily large indices, and the mesh sequence is null. -/

/-- **An enumeration in which every value of `f` occurs infinitely often.** Cantor pairing, read
off the first component: the value `f k` reappears at `Nat.pair k m` for every `m`. -/
def recur {α : Type*} (f : ℕ → α) (n : ℕ) : α := f (Nat.unpair n).1

/-- **"The point `b` occurs at arbitrarily large indices."** This is the step of
`prop:shrinking-stars` that lets the mesh parameter be taken as small as the point requires: the
window centre is fixed first, and only then is a late enough stage chosen. -/
theorem exists_le_recur_eq {α : Type*} (f : ℕ → α) (k N : ℕ) :
    ∃ n, N ≤ n ∧ recur f n = f k :=
  ⟨Nat.pair k N, Nat.right_le_pair k N, by rw [recur, Nat.unpair_pair]⟩

/-- **`ε_n = 2^{-n}` is a null sequence.** -/
theorem tendsto_two_pow_neg :
    Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))

theorem two_pow_neg_pos (n : ℕ) : 0 < ((2 : ℝ) ^ n)⁻¹ := by positivity

/-- The only property of `B = ℚ² ∩ D` that `prop:shrinking-stars` uses: an open set contains
points of a dense subset of the plane as close to any of its points as asked. -/
theorem exists_mem_rat_supDist_lt {B : Set Plane} (hB : Dense B) (hU : IsOpen U)
    (hx : x ∈ U) (hδ : 0 < δ) : ∃ b ∈ B, b ∈ U ∧ Plane.supDist b x < δ := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨b, hbB, hbmem⟩ :=
    hB.exists_mem_open Metric.isOpen_ball ⟨x, mem_ball_self (lt_min hρ hδ)⟩
  refine ⟨b, hbB, hball (ball_subset_ball (min_le_left _ _) hbmem), ?_⟩
  refine lt_of_le_of_lt (Plane.supNorm_le_norm _) ?_
  rw [← dist_eq_norm]
  exact lt_of_lt_of_le (mem_ball.1 hbmem) (min_le_right _ _)

end Schoenflies

end

-- Schoenflies.BoundaryCyclesGenerated
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/



/-!
# Boundary cycles under the elementary cellulation operations

This module proves that the face-boundary invariant used to construct the two paths of an ear
step is closed under face splitting and edge subdivision.  The split proof is combinatorial:
each new boundary is one old boundary arc followed by the reverse of the inserted ear.

## Blueprint

* `Schoenflies.CellStructure.SplitData.boundaryCycles` — preservation under operation 2 of
  `def:generated-structure`.
* `Schoenflies.CellStructure.SubdivData.boundaryCycles` — preservation under operation 1.
* `Schoenflies.GeneratedStructure.boundaryCycles` — the closed induction.
-/

open Set
open scoped Graph

namespace Schoenflies

namespace CellStructure

variable {γ : Type*} {S : CellStructure γ}

namespace SplitData

variable (d : S.SplitData)

/-- An old walk visits the same vertices when read in the enlarged skeleton. -/
theorem walkVertices_oldWalk {u v : γ} {W : List γ} (h : S.skel.IsWalk u W v) :
    d.skeleton.walkVertices u W = S.skel.walkVertices u W := by
  apply Set.Subset.antisymm
  · intro z hz
    rcases Graph.mem_walkVertices_iff.1 hz with rfl | ⟨f, hf, y, hlink⟩
    · exact Graph.mem_walkVertices_self
    · rw [SplitData.skeleton, d.compatible.union_isLink] at hlink
      rcases hlink with hlink | hlink
      · exact Graph.mem_walkVertices_of_mem_covered ⟨f, hf, y, hlink⟩
      · exact (Set.disjoint_left.1 d.disjoint_edgeSet (h.edge_mem hf)
          hlink.edge_mem).elim
  · exact Graph.walkVertices_mono_of_le d.le_skeleton

/-- The ear walk visits exactly the vertices of the abstract ear graph, even when read in the
enlarged skeleton. -/
theorem walkVertices_earWalk :
    d.skeleton.walkVertices d.source d.earWalk = V(d.ear) := by
  apply Set.Subset.antisymm
  · intro z hz
    rcases Graph.mem_walkVertices_iff.1 hz with rfl | ⟨f, hf, y, hlink⟩
    · exact d.isPathGraph.source_mem
    · rw [SplitData.skeleton, d.compatible.union_isLink] at hlink
      rcases hlink with hlink | hlink
      · exact (Set.disjoint_left.1 d.disjoint_edgeSet hlink.edge_mem
          (d.isPathGraph.mem_edgeSet hf)).elim
      · exact hlink.left_mem
  · rw [d.isPathGraph.vertexSet_eq]
    exact Graph.walkVertices_mono_of_le d.ear_le_skeleton

/-- The reverse ear walk has the same vertex carrier. -/
theorem walkVertices_reverse_earWalk :
    d.skeleton.walkVertices d.target d.earWalk.reverse = V(d.ear) := by
  rw [(d.isPathGraph.isWalk.mono d.ear_le_skeleton).reverse_walkVertices]
  exact d.walkVertices_earWalk

/-- The cells of an old walk are unchanged in the enlarged skeleton. -/
theorem pathCells_oldWalk {u v : γ} {W : List γ} (h : S.skel.IsWalk u W v) :
    (S.splitFace d).pathCells u W = S.pathCells u W := by
  rw [CellStructure.pathCells, CellStructure.pathCells, splitFace_skel,
    d.walkVertices_oldWalk h]

/-- The cells of the ear walk, read in the enlarged skeleton, are exactly the cells of the
abstract ear graph. -/
theorem pathCells_earWalk :
    (S.splitFace d).pathCells d.source d.earWalk = d.earCells := by
  rw [CellStructure.pathCells, splitFace_skel, d.walkVertices_earWalk, SplitData.earCells,
    d.isPathGraph.edgeSet_eq]
  exact Set.union_comm _ _

/-- Reversing the ear walk does not change its cell carrier. -/
theorem pathCells_reverse_earWalk :
    (S.splitFace d).pathCells d.target d.earWalk.reverse = d.earCells := by
  rw [FaceCycle.pathCells_reverse (d.isPathGraph.isPath.mono d.ear_le_skeleton).isWalk]
  exact d.pathCells_earWalk

/-- One old boundary path closed by the reverse ear is a boundary cycle of a new face. -/
theorem faceCycle_of_boundaryPath {newFace : γ} {P : List γ}
    (hface : newFace ∈ (S.splitFace d).faces)
    (hboundary : (S.splitFace d).boundary newFace = P ++ d.earWalk.reverse)
    (hP : S.skel.IsPath d.source P d.target)
    (hsub : ∀ ⦃σ : γ⦄, (S.splitFace d).sub σ newFace ↔
      σ = newFace ∨ σ ∈ d.earCells ∨ σ ∈ S.pathCells d.source P) :
    Nonempty ((S.splitFace d).FaceCycle newFace) := by
  have hPne : P ≠ [] := hP.ne_nil d.source_ne_target
  cases P with
  | nil => exact (hPne rfl).elim
  | cons f R => cases hP with
  | @cons _ w _ _ _ hlink hR hfresh =>
    have hR' := hR.mono d.le_skeleton
    have hQ' := d.isPathGraph.isPath.reverse.mono d.ear_le_skeleton
    have hmeet : ∀ y ∈ d.skeleton.walkVertices w R,
        y ∈ d.skeleton.walkVertices d.target d.earWalk.reverse → y = d.target := by
      intro y hyR hyQ
      have hyOld : y ∈ S.skel.walkVertices w R := by
        rw [← d.walkVertices_oldWalk hR.isWalk]
        exact hyR
      have hyEar : y ∈ V(d.ear) := d.walkVertices_reverse_earWalk ▸ hyQ
      have hyEnds : y ∈ ({d.source, d.target} : Set γ) := by
        rw [← d.vertexSet_inter]
        exact ⟨hyEar, hR.isWalk.walkVertices_subset hyOld⟩
      rcases hyEnds with rfl | rfl
      · exact (hfresh hyOld).elim
      · rfl
    have hpath : d.skeleton.IsPath w (R ++ d.earWalk.reverse) d.source :=
      hR'.append hQ' hmeet
    have hfreshEdge : f ∉ R ++ d.earWalk.reverse := by
      rw [List.mem_append, List.mem_reverse]
      rintro (hfR | hfQ)
      · exact (List.nodup_cons.1 (Graph.IsPath.nodup (.cons hlink hR hfresh))).1 hfR
      · exact Set.disjoint_left.1 d.disjoint_edgeSet hlink.edge_mem
          (d.isPathGraph.mem_edgeSet hfQ)
    have hcarrier : (S.splitFace d).pathCells d.source
          ((f :: R) ++ d.earWalk.reverse) =
        S.pathCells d.source (f :: R) ∪ d.earCells := by
      calc
        (S.splitFace d).pathCells d.source ((f :: R) ++ d.earWalk.reverse) =
            (S.splitFace d).pathCells d.source (f :: R) ∪
              (S.splitFace d).pathCells d.target d.earWalk.reverse :=
          FaceCycle.pathCells_append
            ((Graph.IsWalk.cons hlink hR.isWalk).mono d.le_skeleton)
            hQ'.isWalk
        _ = S.pathCells d.source (f :: R) ∪ d.earCells := by
          rw [d.pathCells_oldWalk (Graph.IsWalk.cons hlink hR.isWalk),
            d.pathCells_reverse_earWalk]
    refine ⟨{
      face_mem := hface
      edge := f
      source := w
      target := d.source
      walk := R ++ d.earWalk.reverse
      boundary_eq := hboundary
      isCycle := ⟨hlink.symm.mono d.le_skeleton, hpath, hfreshEdge⟩
      sub_face := ?_
    }⟩
    intro σ
    rw [hsub]
    change (σ = newFace ∨ σ ∈ d.earCells ∨ σ ∈ S.pathCells d.source (f :: R)) ↔
      σ = newFace ∨ σ ∈ (S.splitFace d).pathCells d.source
        ((f :: R) ++ d.earWalk.reverse)
    rw [hcarrier]
    simp only [Set.mem_union]
    tauto

/-- Face splitting preserves cyclic boundaries. -/
theorem boundaryCycles (hcycles : S.BoundaryCycles) (hS : S.CombInvariants) :
    (S.splitFace d).BoundaryCycles where
  cycle F hF := by
    rw [splitFace_faces] at hF
    rcases hF with rfl | rfl | ⟨hF, hFne⟩
    · apply d.faceCycle_of_boundaryPath (P := d.path₁)
      · rw [splitFace_faces]; exact Set.mem_insert _ _
      · simp [CellStructure.splitFace]
      · exact d.isPath₁
      · intro σ
        rw [splitFace_sub, d.subRel_face₁_iff]
        rfl
    · apply d.faceCycle_of_boundaryPath (P := d.path₂)
      · rw [splitFace_faces]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · simp [CellStructure.splitFace, d.face_ne.symm]
      · exact d.isPath₂
      · intro σ
        rw [splitFace_sub, d.subRel_face₂_iff]
        rfl
    · obtain ⟨c⟩ := hcycles.cycle F hF
      have hFc : F ∈ S.cells := S.mem_cells_of_mem_faces hF
      have hF₁ : F ≠ d.face₁ := fun heq => d.face₁_notMem (heq ▸ hFc)
      have hF₂ : F ≠ d.face₂ := fun heq => d.face₂_notMem (heq ▸ hFc)
      have hsubOld : ∀ σ, (S.splitFace d).sub σ F ↔ S.sub σ F := by
        intro σ
        rw [splitFace_sub, subRel_iff_of_mem_cells hS d hFc hFne]
        constructor
        · exact fun h => h.2.2
        · intro h
          refine ⟨hS.sub_mem_left h, ?_, h⟩
          rintro rfl
          exact hFne (hS.face_maximal d.face_mem h)
      have hclosed : S.skel.IsWalk c.target (c.edge :: c.walk) c.target :=
        .cons c.isCycle.isLink.symm c.isCycle.isPath.isWalk
      refine ⟨{
        face_mem := by
          rw [splitFace_faces]
          exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨hF, hFne⟩)
        edge := c.edge
        source := c.source
        target := c.target
        walk := c.walk
        boundary_eq := by
          simp [CellStructure.splitFace, hF₁, hF₂, c.boundary_eq]
        isCycle := ⟨c.isCycle.isLink.mono d.le_skeleton,
          c.isCycle.isPath.mono d.le_skeleton, c.isCycle.notMem⟩
        sub_face := ?_
      }⟩
      intro σ
      rw [hsubOld, c.sub_face, d.pathCells_oldWalk hclosed]

end SplitData

namespace SubdivData

variable (d : S.SubdivData)

/-- A list which is a path in one orientation is a path in every orientation in which the
same ordered edge list is a walk.  The only alternative first orientation can occur for a
single-edge path. -/
theorem isPath_of_isWalk_of_isPath {G : Graph γ γ} {a b x y : γ} {W : List γ}
    (hP : G.IsPath a W b) (hW : G.IsWalk x W y) : G.IsPath x W y := by
  induction hP generalizing x y with
  | nil ha =>
      cases hW with
      | nil hx => exact .nil hx
  | @cons a w b e W hl hP hfresh ih =>
      cases hW with
      | @cons _ w' _ _ _ hl' hW =>
        rcases hl.eq_and_eq_or_eq_and_eq hl' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .cons hl (ih hW) hfresh
        · have hnil : W = [] := by
            by_contra hne
            obtain ⟨f, hf, hinc⟩ := hW.exists_inc_source hne
            exact hfresh (Graph.mem_walkVertices_of_mem_covered ⟨f, hf, hinc⟩)
          subst W
          cases hW with
          | nil hu => exact Graph.IsPath.single hl.symm (Graph.IsPath.cons_ne hP hfresh).symm

/-- A walk avoiding the subdivided edge visits exactly the same vertices in the subdivided
skeleton. -/
theorem walkVertices_eq_of_notMem {u v : γ} {W : List γ} (h : S.skel.IsWalk u W v)
    (he : d.edge ∉ W) : d.skeleton.walkVertices u W = S.skel.walkVertices u W := by
  apply Set.Subset.antisymm
  · intro z hz
    rcases Graph.mem_walkVertices_iff.1 hz with rfl | ⟨f, hf, y, hl⟩
    · exact Graph.mem_walkVertices_self
    · rw [d.skeleton_isLink] at hl
      rcases hl with ⟨hl, -, -, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Graph.mem_walkVertices_of_mem_covered ⟨f, hf, y, hl⟩
      · exact (d.newEdge₁_notMem_edgeSet (h.edge_mem hf)).elim
      · exact (d.newEdge₂_notMem_edgeSet (h.edge_mem hf)).elim
  · intro z hz
    rcases Graph.mem_walkVertices_iff.1 hz with rfl | ⟨f, hf, y, hl⟩
    · exact Graph.mem_walkVertices_self
    · apply Graph.mem_walkVertices_of_mem_covered
      refine ⟨f, hf, y, d.skeleton_isLink.2 (Or.inl ⟨hl, ?_, ?_, ?_⟩)⟩
      · exact fun hfe => he (hfe ▸ hf)
      · exact fun hfe => d.newEdge₁_notMem_edgeSet (hfe ▸ hl.edge_mem)
      · exact fun hfe => d.newEdge₂_notMem_edgeSet (hfe ▸ hl.edge_mem)

namespace SubstWalk

variable {d : S.SubdivData} {u v : γ} {W W' : List γ}

/-- Every old visited vertex is still visited after subdivision. -/
theorem old_walkVertices_subset (hsub : d.SubstWalk u W W') :
    S.skel.walkVertices u W ⊆ d.skeleton.walkVertices u W' := by
  induction hsub with
  | nil u => intro z hz; simpa only [Graph.walkVertices_nil] using hz
  | forward hs ih =>
      intro z hz
      rcases Graph.mem_walkVertices_cons d.isLink hz with rfl | hz
      · exact Graph.mem_walkVertices_self
      · have hlink₁ : d.skeleton.IsLink d.newEdge₁ d.left d.newVertex :=
          d.skeleton_isLink.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
        have hlink₂ : d.skeleton.IsLink d.newEdge₂ d.newVertex d.right :=
          d.skeleton_isLink.2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
        exact Graph.mem_walkVertices_cons_of_mem hlink₁
          (Graph.mem_walkVertices_cons_of_mem hlink₂ (ih hz))
  | backward hs ih =>
      intro z hz
      rcases Graph.mem_walkVertices_cons d.isLink.symm hz with rfl | hz
      · exact Graph.mem_walkVertices_self
      · have hlink₂ : d.skeleton.IsLink d.newEdge₂ d.right d.newVertex :=
          d.skeleton_isLink.2 (Or.inr (Or.inr ⟨rfl, Sym2.eq_swap⟩))
        have hlink₁ : d.skeleton.IsLink d.newEdge₁ d.newVertex d.left :=
          d.skeleton_isLink.2 (Or.inr (Or.inl ⟨rfl, Sym2.eq_swap⟩))
        exact Graph.mem_walkVertices_cons_of_mem hlink₂
          (Graph.mem_walkVertices_cons_of_mem hlink₁ (ih hz))
  | other hl hf hs ih =>
      intro z hz
      rcases Graph.mem_walkVertices_cons hl hz with rfl | hz
      · exact Graph.mem_walkVertices_self
      · have hlink : d.skeleton.IsLink _ _ _ := d.skeleton_isLink.2 (Or.inl
          ⟨hl, hf, fun h => d.newEdge₁_notMem_edgeSet (h ▸ hl.edge_mem),
            fun h => d.newEdge₂_notMem_edgeSet (h ▸ hl.edge_mem)⟩)
        exact Graph.mem_walkVertices_cons_of_mem hlink (ih hz)

/-- A subdivision introduces no visited vertex except the named subdivision vertex. -/
theorem new_walkVertices_subset (hsub : d.SubstWalk u W W') {z : γ}
    (hz : z ∈ d.skeleton.walkVertices u W') :
    z = d.newVertex ∨ z ∈ S.skel.walkVertices u W := by
  induction hsub with
  | nil u => exact Or.inr (by simpa only [Graph.walkVertices_nil] using hz)
  | forward hs ih =>
      have hlink₁ : d.skeleton.IsLink d.newEdge₁ d.left d.newVertex :=
        d.skeleton_isLink.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have hlink₂ : d.skeleton.IsLink d.newEdge₂ d.newVertex d.right :=
        d.skeleton_isLink.2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
      rcases Graph.mem_walkVertices_cons hlink₁ hz with rfl | hz
      · exact Or.inr Graph.mem_walkVertices_self
      · rcases Graph.mem_walkVertices_cons hlink₂ hz with rfl | hz
        · exact Or.inl rfl
        · rcases ih hz with rfl | hz
          · exact Or.inl rfl
          · exact Or.inr (Graph.mem_walkVertices_cons_of_mem d.isLink hz)
  | backward hs ih =>
      have hlink₂ : d.skeleton.IsLink d.newEdge₂ d.right d.newVertex :=
        d.skeleton_isLink.2 (Or.inr (Or.inr ⟨rfl, Sym2.eq_swap⟩))
      have hlink₁ : d.skeleton.IsLink d.newEdge₁ d.newVertex d.left :=
        d.skeleton_isLink.2 (Or.inr (Or.inl ⟨rfl, Sym2.eq_swap⟩))
      rcases Graph.mem_walkVertices_cons hlink₂ hz with rfl | hz
      · exact Or.inr Graph.mem_walkVertices_self
      · rcases Graph.mem_walkVertices_cons hlink₁ hz with rfl | hz
        · exact Or.inl rfl
        · rcases ih hz with rfl | hz
          · exact Or.inl rfl
          · exact Or.inr (Graph.mem_walkVertices_cons_of_mem d.isLink.symm hz)
  | other hl hf hs ih =>
      have hlink : d.skeleton.IsLink _ _ _ := d.skeleton_isLink.2 (Or.inl
        ⟨hl, hf, fun h => d.newEdge₁_notMem_edgeSet (h ▸ hl.edge_mem),
          fun h => d.newEdge₂_notMem_edgeSet (h ▸ hl.edge_mem)⟩)
      rcases Graph.mem_walkVertices_cons hlink hz with rfl | hz
      · exact Or.inr Graph.mem_walkVertices_self
      · rcases ih hz with rfl | hz
        · exact Or.inl rfl
        · exact Or.inr (Graph.mem_walkVertices_cons_of_mem hl hz)

/-- Replacing one edge of a simple path by its two subdivision edges preserves simplicity. -/
theorem isPath (hsub : d.SubstWalk u W W') (hP : S.skel.IsPath u W v) :
    d.skeleton.IsPath u W' v := by
  induction hsub generalizing v with
  | nil u =>
      cases hP with
      | nil hu =>
          exact .nil (by rw [d.skeleton_vertexSet]; exact Set.mem_insert_of_mem _ hu)
  | forward hs ih =>
      cases hP with
      | @cons _ w _ _ _ hl hP hfresh =>
        have hw : d.right = w := d.isLink.right_unique hl
        subst w
        have heW : d.edge ∉ _ :=
          (List.nodup_cons.1 (Graph.IsPath.nodup (Graph.IsPath.cons hl hP hfresh))).1
        have hEq := SubdivData.SubstWalk.eq_of_notMem hs heW
        rw [hEq] at ih ⊢
        have htail := ih hP
        have hverts := d.walkVertices_eq_of_notMem hP.isWalk heW
        have hlink₁ : d.skeleton.IsLink d.newEdge₁ d.left d.newVertex :=
          d.skeleton_isLink.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
        have hlink₂ : d.skeleton.IsLink d.newEdge₂ d.newVertex d.right :=
          d.skeleton_isLink.2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
        refine .cons hlink₁ (.cons hlink₂ htail ?_) ?_
        · intro hz
          rw [hverts] at hz
          exact d.newVertex_notMem
            (S.mem_cells_of_mem_vertexSet (hP.isWalk.walkVertices_subset hz))
        · intro hz
          rcases Graph.mem_walkVertices_cons hlink₂ hz with hEq | hz
          · exact d.newVertex_notMem (hEq ▸ d.left_mem_cells)
          · apply hfresh
            rw [← hverts]
            exact hz
  | backward hs ih =>
      cases hP with
      | @cons _ w _ _ _ hl hP hfresh =>
        have hw : d.left = w := d.isLink.symm.right_unique hl
        subst w
        have heW : d.edge ∉ _ :=
          (List.nodup_cons.1 (Graph.IsPath.nodup (Graph.IsPath.cons hl hP hfresh))).1
        have hEq := SubdivData.SubstWalk.eq_of_notMem hs heW
        rw [hEq] at ih ⊢
        have htail := ih hP
        have hverts := d.walkVertices_eq_of_notMem hP.isWalk heW
        have hlink₂ : d.skeleton.IsLink d.newEdge₂ d.right d.newVertex :=
          d.skeleton_isLink.2 (Or.inr (Or.inr ⟨rfl, Sym2.eq_swap⟩))
        have hlink₁ : d.skeleton.IsLink d.newEdge₁ d.newVertex d.left :=
          d.skeleton_isLink.2 (Or.inr (Or.inl ⟨rfl, Sym2.eq_swap⟩))
        refine .cons hlink₂ (.cons hlink₁ htail ?_) ?_
        · intro hz
          rw [hverts] at hz
          exact d.newVertex_notMem
            (S.mem_cells_of_mem_vertexSet (hP.isWalk.walkVertices_subset hz))
        · intro hz
          rcases Graph.mem_walkVertices_cons hlink₁ hz with hEq | hz
          · exact d.newVertex_notMem (hEq ▸ d.right_mem_cells)
          · apply hfresh
            rw [← hverts]
            exact hz
  | other hl hf hs ih =>
      cases hP with
      | @cons _ w _ _ _ hl' hP hfresh =>
        have hw : _ = w := hl.right_unique hl'
        subst w
        have htail := ih hP
        have hlink : d.skeleton.IsLink _ _ _ := d.skeleton_isLink.2 (Or.inl
          ⟨hl, hf, fun h => d.newEdge₁_notMem_edgeSet (h ▸ hl.edge_mem),
            fun h => d.newEdge₂_notMem_edgeSet (h ▸ hl.edge_mem)⟩)
        refine .cons hlink htail ?_
        intro hz
        rcases SubdivData.SubstWalk.new_walkVertices_subset hs hz with hEq | hz
        · exact d.newVertex_notMem
            (hEq ▸ S.mem_cells_of_mem_vertexSet hl.left_mem)
        · exact hfresh hz

/-- Every output edge is either one of the two replacement edges or an old input edge. -/
theorem mem_input_of_mem_output (hsub : d.SubstWalk u W W') {x : γ} (hx : x ∈ W') :
    x = d.newEdge₁ ∨ x = d.newEdge₂ ∨ x ∈ W := by
  induction hsub with
  | nil => simp at hx
  | forward hs ih =>
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases ih hx with h | h | h
        exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (List.mem_cons_of_mem _ h))]
  | backward hs ih =>
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · rcases ih hx with h | h | h
        exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (List.mem_cons_of_mem _ h))]
  | other hl hne hs ih =>
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Or.inr (Or.inr (List.mem_cons_self ..))
      · rcases ih hx with h | h | h
        exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (List.mem_cons_of_mem _ h))]

/-- Every surviving old input edge occurs in the output. -/
theorem mem_output_of_mem_input_of_ne (hsub : d.SubstWalk u W W') {x : γ}
    (hx : x ∈ W) (hne : x ≠ d.edge) : x ∈ W' := by
  induction hsub with
  | nil => simp at hx
  | forward hs ih =>
      simp only [List.mem_cons] at hx
      rcases hx with h | hx
      · exact absurd h hne
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih hx))
  | backward hs ih =>
      simp only [List.mem_cons] at hx
      rcases hx with h | hx
      · exact absurd h hne
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih hx))
  | other hl hfe hs ih =>
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hx)

/-- The removed edge name never occurs in the replacement list. -/
theorem edge_notMem_output (hsub : d.SubstWalk u W W') : d.edge ∉ W' := by
  intro he
  induction hsub with
  | nil => simp at he
  | forward hs ih =>
      simp only [List.mem_cons] at he
      rcases he with h | h | he
      · exact d.newEdge₁_notMem (h ▸ d.edge_mem_cells)
      · exact d.newEdge₂_notMem (h ▸ d.edge_mem_cells)
      · exact ih he
  | backward hs ih =>
      simp only [List.mem_cons] at he
      rcases he with h | h | he
      · exact d.newEdge₂_notMem (h ▸ d.edge_mem_cells)
      · exact d.newEdge₁_notMem (h ▸ d.edge_mem_cells)
      · exact ih he
  | other hl hne hs ih =>
      simp only [List.mem_cons] at he
      rcases he with h | he
      · exact hne h.symm
      · exact ih he

/-- If the old walk crosses the subdivided edge, all three replacement cells occur in the
new path carrier. -/
theorem newCells_subset_pathCells (hsub : d.SubstWalk u W W') (he : d.edge ∈ W) :
    d.newCells ⊆ (S.subdivideEdge d).pathCells u W' := by
  induction hsub with
  | nil => simp at he
  | forward hs ih =>
      intro z hz
      rcases hz with rfl | rfl | rfl
      · exact Or.inr (Graph.mem_walkVertices_cons_of_mem
          (d.skeleton_isLink.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))) Graph.mem_walkVertices_self)
      · exact Or.inl (List.mem_cons_self ..)
      · exact Or.inl (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  | backward hs ih =>
      intro z hz
      rcases hz with rfl | rfl | rfl
      · exact Or.inr (Graph.mem_walkVertices_cons_of_mem
          (d.skeleton_isLink.2 (Or.inr (Or.inr ⟨rfl, Sym2.eq_swap⟩)))
          Graph.mem_walkVertices_self)
      · exact Or.inl (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      · exact Or.inl (List.mem_cons_self ..)
  | other hl hne hs ih =>
      simp only [List.mem_cons] at he
      rcases he with h | he
      · exact absurd h.symm hne
      · intro z hz
        rcases ih he hz with hz | hz
        · exact Or.inl (List.mem_cons_of_mem _ hz)
        · have hlink : d.skeleton.IsLink _ _ _ := d.skeleton_isLink.2 (Or.inl
            ⟨hl, hne, fun h => d.newEdge₁_notMem_edgeSet (h ▸ hl.edge_mem),
              fun h => d.newEdge₂_notMem_edgeSet (h ▸ hl.edge_mem)⟩)
          exact Or.inr (Graph.mem_walkVertices_cons_of_mem hlink hz)

/-- The exact cell-carrier update performed by an orientation-aware subdivision. -/
theorem pathCells_eq (hsub : d.SubstWalk u W W') (hW : S.skel.IsWalk u W v) :
    (S.subdivideEdge d).pathCells u W' =
      {z | (z ∈ S.pathCells u W ∧ z ≠ d.edge) ∨
        (d.edge ∈ W ∧ z ∈ d.newCells)} := by
  ext z
  by_cases he : d.edge ∈ W
  · constructor
    · rintro (hzOut | hz)
      · rcases hsub.mem_input_of_mem_output hzOut with rfl | rfl | hz
        · exact Or.inr ⟨he, Or.inr (Or.inl rfl)⟩
        · exact Or.inr ⟨he, Or.inr (Or.inr rfl)⟩
        · exact Or.inl ⟨Or.inl hz, fun h => hsub.edge_notMem_output (h ▸ hzOut)⟩
      · rcases hsub.new_walkVertices_subset hz with rfl | hz
        · exact Or.inr ⟨he, Or.inl rfl⟩
        · exact Or.inl ⟨Or.inr hz, fun h => Set.disjoint_left.1
            S.disjoint_vertexSet_edgeSet (hW.walkVertices_subset hz) (h ▸ d.edge_mem_edgeSet)⟩
    · rintro (⟨hz, hze⟩ | ⟨-, hz⟩)
      · rcases hz with hz | hz
        · exact Or.inl (hsub.mem_output_of_mem_input_of_ne hz hze)
        · exact Or.inr (hsub.old_walkVertices_subset hz)
      · exact hsub.newCells_subset_pathCells he hz
  · have hEq := SubdivData.SubstWalk.eq_of_notMem hsub he
    have hvertices := d.walkVertices_eq_of_notMem hW he
    constructor
    · rintro (hz | hz)
      · refine Or.inl ⟨Or.inl ?_, ?_⟩
        · rwa [hEq] at hz
        · intro h
          subst z
          exact hsub.edge_notMem_output hz
      · refine Or.inl ⟨Or.inr ?_, ?_⟩
        · rw [subdivideEdge_skel, hEq, hvertices] at hz
          exact hz
        · intro h
          subst z
          rw [subdivideEdge_skel, hEq, hvertices] at hz
          exact Set.disjoint_left.1 S.disjoint_vertexSet_edgeSet
            (hW.walkVertices_subset hz) d.edge_mem_edgeSet
    · rintro (⟨hz, -⟩ | ⟨h, -⟩)
      · rcases hz with hz | hz
        · exact Or.inl (hEq.symm ▸ hz)
        · exact Or.inr (by
            rw [subdivideEdge_skel, hEq, hvertices]
            exact hz)
      · exact absurd h he

/-- Substituting an edge in a cyclic boundary list produces another presentation of a simple
cycle, regardless of which admissible start vertex the boundary data selected. -/
theorem exists_isCycleThrough {e a b : γ} {D : List γ}
    (hsub : d.SubstWalk u (e :: D) W') (hW : S.skel.IsWalk u (e :: D) u)
    (hc : S.skel.IsCycleThrough e a b D) :
    ∃ e' a' D', W' = e' :: D' ∧ d.skeleton.IsCycleThrough e' a' u D' := by
  cases hsub with
  | forward hs =>
      cases hW with
      | @cons _ w _ _ _ hl htail =>
        have hw : d.right = w := d.isLink.right_unique hl
        subst w
        have htailP := SubdivData.isPath_of_isWalk_of_isPath hc.isPath htail
        have htail' := SubdivData.SubstWalk.isPath hs htailP
        have hEq := SubdivData.SubstWalk.eq_of_notMem hs hc.notMem
        rw [hEq] at htail'
        have hverts := d.walkVertices_eq_of_notMem htailP.isWalk hc.notMem
        have hlink₁ : d.skeleton.IsLink d.newEdge₁ d.left d.newVertex :=
          d.skeleton_isLink.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
        have hlink₂ : d.skeleton.IsLink d.newEdge₂ d.newVertex d.right :=
          d.skeleton_isLink.2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
        have hfresh : d.newVertex ∉ d.skeleton.walkVertices d.right D := by
          intro hz
          rw [hverts] at hz
          exact d.newVertex_notMem
            (S.mem_cells_of_mem_vertexSet (htailP.isWalk.walkVertices_subset hz))
        have hpath : d.skeleton.IsPath d.newVertex (d.newEdge₂ :: D) d.left :=
          .cons hlink₂ htail' hfresh
        have hnot : d.newEdge₁ ∉ d.newEdge₂ :: D := by
          intro hz
          rcases List.mem_cons.1 hz with hz | hz
          · exact d.newEdge_ne hz
          · exact d.newEdge₁_notMem_edgeSet (htailP.edge_mem hz)
        exact ⟨d.newEdge₁, d.newVertex, d.newEdge₂ :: D, by rw [hEq],
          hlink₁.symm, hpath, hnot⟩
  | backward hs =>
      cases hW with
      | @cons _ w _ _ _ hl htail =>
        have hw : d.left = w := d.isLink.symm.right_unique hl
        subst w
        have htailP := SubdivData.isPath_of_isWalk_of_isPath hc.isPath htail
        have htail' := SubdivData.SubstWalk.isPath hs htailP
        have hEq := SubdivData.SubstWalk.eq_of_notMem hs hc.notMem
        rw [hEq] at htail'
        have hverts := d.walkVertices_eq_of_notMem htailP.isWalk hc.notMem
        have hlink₂ : d.skeleton.IsLink d.newEdge₂ d.right d.newVertex :=
          d.skeleton_isLink.2 (Or.inr (Or.inr ⟨rfl, Sym2.eq_swap⟩))
        have hlink₁ : d.skeleton.IsLink d.newEdge₁ d.newVertex d.left :=
          d.skeleton_isLink.2 (Or.inr (Or.inl ⟨rfl, Sym2.eq_swap⟩))
        have hfresh : d.newVertex ∉ d.skeleton.walkVertices d.left D := by
          intro hz
          rw [hverts] at hz
          exact d.newVertex_notMem
            (S.mem_cells_of_mem_vertexSet (htailP.isWalk.walkVertices_subset hz))
        have hpath : d.skeleton.IsPath d.newVertex (d.newEdge₁ :: D) d.right :=
          .cons hlink₁ htail' hfresh
        have hnot : d.newEdge₂ ∉ d.newEdge₁ :: D := by
          intro hz
          rcases List.mem_cons.1 hz with hz | hz
          · exact d.newEdge_ne hz.symm
          · exact d.newEdge₂_notMem_edgeSet (htailP.edge_mem hz)
        exact ⟨d.newEdge₂, d.newVertex, d.newEdge₁ :: D, by rw [hEq],
          hlink₂.symm, hpath, hnot⟩
  | other hl hne hs =>
      cases hW with
      | @cons _ w _ _ _ hl' htail =>
        have hw : _ = w := hl.right_unique hl'
        subst w
        have htailP := SubdivData.isPath_of_isWalk_of_isPath hc.isPath htail
        have htail' := SubdivData.SubstWalk.isPath hs htailP
        have hlink : d.skeleton.IsLink _ _ _ := d.skeleton_isLink.2 (Or.inl
          ⟨hl, hne, fun h => d.newEdge₁_notMem_edgeSet (h ▸ hl.edge_mem),
            fun h => d.newEdge₂_notMem_edgeSet (h ▸ hl.edge_mem)⟩)
        refine ⟨e, _, _, rfl, hlink.symm, htail', ?_⟩
        show e ∉ _
        intro he
        rcases SubdivData.SubstWalk.mem_input_of_mem_output hs he with h | h | h
        · exact d.newEdge₁_notMem (h ▸ S.mem_cells_of_mem_edgeSet hl.edge_mem)
        · exact d.newEdge₂_notMem (h ▸ S.mem_cells_of_mem_edgeSet hl.edge_mem)
        · exact hc.notMem h

end SubstWalk

/-- Edge subdivision preserves cyclic boundaries. -/
theorem boundaryCycles (d : S.SubdivData) (hcycles : S.BoundaryCycles)
    (hS : S.CombInvariants) : (S.subdivideEdge d).BoundaryCycles where
  cycle F hF := by
    rw [subdivideEdge_faces] at hF
    obtain ⟨c⟩ := hcycles.cycle F hF
    obtain ⟨u, hW, hsub⟩ := d.boundary_subst hF
    rw [c.boundary_eq] at hW hsub
    obtain ⟨e', a', D', hlist, hcycle⟩ :=
      SubdivData.SubstWalk.exists_isCycleThrough hsub hW c.isCycle
    have hclosed : S.skel.IsWalk c.target (c.edge :: c.walk) c.target :=
      .cons c.isCycle.isLink.symm c.isCycle.isPath.isWalk
    have hOldCarrier : S.pathCells u (c.edge :: c.walk) =
        S.pathCells c.target (c.edge :: c.walk) :=
      FaceCycle.pathCells_eq_of_perm hW hclosed (.refl _) (by simp) (by simp)
    have hNewCarrier : (S.subdivideEdge d).pathCells u (e' :: D') =
        {z | (z ∈ S.pathCells u (c.edge :: c.walk) ∧ z ≠ d.edge) ∨
          (d.edge ∈ c.edge :: c.walk ∧ z ∈ d.newCells)} := by
      rw [← hlist]
      exact SubdivData.SubstWalk.pathCells_eq hsub hW
    have hedgeList : d.edge ∈ S.pathCells u (c.edge :: c.walk) ↔
        d.edge ∈ c.edge :: c.walk := by
      constructor
      · rintro (he | hv)
        · exact he
        · exact (Set.disjoint_left.1 S.disjoint_vertexSet_edgeSet
            (hW.walkVertices_subset hv) d.edge_mem_edgeSet).elim
      · exact Or.inl
    have hFc : F ∈ S.cells := S.mem_cells_of_mem_faces hF
    have hFe : F ≠ d.edge := S.faces_ne_edgeSet hF d.edge_mem_edgeSet
    refine ⟨{
      face_mem := by rwa [subdivideEdge_faces]
      edge := e'
      source := a'
      target := u
      walk := D'
      boundary_eq := hlist
      isCycle := hcycle
      sub_face := ?_
    }⟩
    intro σ
    rw [subdivideEdge_sub, hNewCarrier]
    change d.subRel σ F ↔ σ = F ∨
      ((σ ∈ S.pathCells u (c.edge :: c.walk) ∧ σ ≠ d.edge) ∨
        (d.edge ∈ c.edge :: c.walk ∧ σ ∈ d.newCells))
    constructor
    · intro h
      rcases h with ⟨-, -, hσe, -, h⟩ | ⟨heq, hnew⟩ | ⟨hσ, hFnew⟩ |
          ⟨hσ, hFnew⟩ | ⟨hσ, hFnew⟩ | ⟨hnew, -, h⟩
      · rcases c.sub_face.1 h with rfl | hcarrier
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨hOldCarrier.symm ▸ hcarrier, hσe⟩)
      · exact absurd (heq ▸ hnew) (SubdivData.notMem_newCells_of_mem_cells hFc)
      · rcases hFnew with rfl | rfl
        exacts [(d.newEdge₁_notMem hFc).elim, (d.newEdge₂_notMem hFc).elim]
      · exact (d.newEdge₁_notMem (hFnew ▸ hFc)).elim
      · exact (d.newEdge₂_notMem (hFnew ▸ hFc)).elim
      · rcases c.sub_face.1 h with hedge | hcarrier
        · exact absurd hedge.symm hFe
        · exact Or.inr (Or.inr ⟨hedgeList.1 (hOldCarrier.symm ▸ hcarrier), hnew⟩)
    · rintro (rfl | (⟨hcarrier, hσe⟩ | ⟨helist, hnew⟩))
      · exact d.subRel_of_old hFc hFc hFe hFe (hS.sub_refl hFc)
      · have hσc : σ ∈ S.cells := CellStructure.pathCells_subset_cells hW hcarrier
        have hsubOld : S.sub σ F := c.sub_face.2
          (Or.inr (hOldCarrier ▸ hcarrier))
        exact d.subRel_of_old hσc hFc hσe hFe hsubOld
      · have hsubEdge : S.sub d.edge F := c.sub_face.2
          (Or.inr (hOldCarrier ▸ hedgeList.2 helist))
        exact (d.newCells_subRel_iff hnew hFc).2 ⟨hFe, hsubEdge⟩

end SubdivData

/-! ### The invariant at every generated stage -/

/-- Every generated structure has cyclic face boundaries once the base structure does. -/
theorem _root_.Schoenflies.GeneratedStructure.boundaryCycles {S₀ S : CellStructure γ}
    (h : GeneratedStructure S₀ S) (hcycles : S₀.BoundaryCycles)
    (h₀ : S₀.CombInvariants) : S.BoundaryCycles := by
  induction h with
  | base => exact hcycles
  | subdivideEdge h d ih => exact d.boundaryCycles ih (h.combInvariants h₀)
  | splitFace h d ih => exact d.boundaryCycles ih (h.combInvariants h₀)

end CellStructure

end Schoenflies

end

-- Schoenflies.RealizeSplit
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/




/-!
# Realizing a 2-cell split

`Schoenflies/CellulationInvariants.lean` proves the *step* theorems of the second elementary
operation: given a realization `R'` of `S.splitFace d` standing in the relation
`SplitData.IsCrosscutSplit` to a realization `R` of `S`, the two invariants of
`lem:cellulation-invariants` propagate. Nothing built such an `R'`. This module does.

## Blueprint

* `def:generated-structure`, operation 2 — the 2-cell split whose realization is constructed
  here.
* `lem:cellulation-invariants` (i), (vii) — the invariants that
  `SplitData.IsCrosscutSplit.isCellDecomposition_and_isFaceJordan` derives from the output of
  this module.
* `thm:general-crosscut` (`Schoenflies.crosscut_theorem`) — what turns the constructed ear into
  the two new open 2-cells; it is applied inside `IsCrosscutSplit.isRefinement`, and this module
  supplies its hypotheses.

## What is constructed

* `Schoenflies.CellStructure.SplitData.EarCrosscut` — the geometric input: an assignment of
  points to the ear's vertices and of parametrizations to the ear's edges, drawing the ear as a
  polygonal crosscut of the realized open 2-cell.
* `Schoenflies.CellStructure.SplitData.realize` — the realization of `S.splitFace d` built from
  `R` and such an ear. It is a `def` with lemmas, not an existential: `splitPos`,
  `splitDrawing`, `splitCell` are its three components, each with its own reduction lemmas
  (`splitCell_face₁`, `splitCell_of_mem_cells`, `splitCell_earVertex`, `splitCell_earEdge`, …),
  and `realize_pos` / `realize_drawing` / `realize_cell` connect them to the record.
* `Schoenflies.CellStructure.SplitData.isCrosscutSplit_realize` — the constructed realization
  stands in the relation `IsCrosscutSplit` to `R`. Composed with
  `IsCrosscutSplit.isCellDecomposition_and_isFaceJordan` this is the full induction step.

## What is assumed, and who discharges it

`realize` itself asks only for `EarCrosscut`, whose six fields — `pos_source`, `pos_target`,
`injOn`, `isDrawing`, `subset_face`, `polygonal` — say that the ear is drawn as a simple
polygonal arc from `R.pos d.source` to `R.pos d.target` whose interior lies in the open 2-cell,
plus the seventh, `disjoint_skeleton`, which is a fact about `R` alone and is discharged by
`Realization.disjoint_cell_skeletonSet` from assertion (i). A producer that starts from
`Schoenflies.exists_crosscut_of_polyAccessible` — a polygonal arc inside the face with both
ends on its boundary — and cuts that arc into the ear's edges has all seven in hand.

`isCrosscutSplit_realize` asks in addition only for `R.IsCellDecomposition D` and
`R.IsFaceJordan`.

It used to ask for a third thing — that the two boundary paths of the split 2-cell share nothing
but their two ends — because `SplitData` did not imply it: its field `paths_disjoint` forbade
the two paths a common *edge* but said nothing about a common interior *vertex*, and with a
common interior vertex the two realized paths meet in a third point, so the `IsCutPair` clause
of `IsCrosscutSplit` is false. That gap has since been closed at the source: `SplitData` now
carries `paths_meet` and derives `paths_disjoint` from it. What follows is the record of a
condition that
producer of the `SplitData` chooses them (as the two arcs of one boundary cycle) and so can
supply it. If a later wave prefers it as a field of `SplitData`, that is the right place for it.

## The general lemmas this needed

Three facts about drawings and paths had no home on `main` and are proved here in the root
`Graph` namespace. If a second consumer appears they belong in `Schoenflies/Graph/`:

* `Graph.IsPath.map`, `Graph.walkVertices_map`, `Graph.IsPathGraph.map` — a path pushes forward
  along an injective relabelling of the vertices. `Graph.IsWalk.map` was already on `main` (in
  `Schoenflies/CombinatorialInvariance.lean`); the path version needs the injectivity, because
  the freshness clause is a *non*-membership.
* `Graph.IsDrawing.isArcBetween_walkPointSet` — **the point set of a drawn path is a simple
  arc between its two ends.** This is the workhorse: it is what makes the realized ear an arc
  (so `IsCrosscut` applies) and what makes each realized boundary path an arc (so `IsCutPair`
  applies). The induction is on `Graph.IsPath`, and the freshness clause of a path is exactly
  what rules out the returning point that would break `IsArcBetween.concatenate`.
-/

open Set Schoenflies
open scoped Graph

namespace Graph

/-! ### Pushing a path forward along a relabelling -/

section Map

variable {α α' β : Type*} {G : Graph α β} {f : α → α'} {u v : α} {W : List β}

theorem coveredVertices_map (f : α → α') :
    (G.map f).coveredVertices W = f '' G.coveredVertices W := by
  ext x
  simp only [mem_coveredVertices_iff, map_inc, Set.mem_image]
  constructor
  · rintro ⟨e, he, v, hv, rfl⟩
    exact ⟨v, ⟨e, he, hv⟩, rfl⟩
  · rintro ⟨v, ⟨e, he, hv⟩, rfl⟩
    exact ⟨e, he, v, hv, rfl⟩

theorem walkVertices_map (f : α → α') (u : α) (W : List β) :
    (G.map f).walkVertices (f u) W = f '' G.walkVertices u W := by
  rw [walkVertices, walkVertices, coveredVertices_map, Set.image_insert_eq]

/-- **A path pushes forward along an injective relabelling.** Unlike `Graph.IsWalk.map` this
needs the injectivity: the freshness clause is a non-membership, and only an injective map
reflects it. -/
theorem IsPath.map (hf : InjOn f V(G)) (h : G.IsPath u W v) : (G.map f).IsPath (f u) W (f v) := by
  induction h with
  | nil hx => exact .nil (by simpa using Set.mem_image_of_mem f hx)
  | @cons u w v e W hl hW hfresh ih =>
    refine .cons (hl.map f) ih ?_
    rw [walkVertices_map]
    rintro ⟨z, hz, hzf⟩
    have hzV : z ∈ V(G) := walkVertices_subset_vertexSet hW.isWalk.left_mem hz
    exact hfresh (hf hzV hl.left_mem hzf ▸ hz)

/-- Relabelling commutes with the union. Both sides resolve a shared edge name in favour of
the left-hand graph, and `Graph.map` keeps the edge set, so the two resolutions agree. -/
theorem map_union (G H : Graph α β) (f : α → α') :
    (G.union H).map f = (G.map f).union (H.map f) := by
  refine Graph.ext (by simp [Set.image_union]) fun e x y => ?_
  simp only [map_isLink, union_isLink, Relation.map_apply, edgeSet_map]
  constructor
  · rintro ⟨a, b, hab | ⟨he, hab⟩, rfl, rfl⟩
    · exact Or.inl ⟨a, b, hab, rfl, rfl⟩
    · exact Or.inr ⟨he, a, b, hab, rfl, rfl⟩
  · rintro (⟨a, b, hab, rfl, rfl⟩ | ⟨he, a, b, hab, rfl, rfl⟩)
    · exact ⟨a, b, Or.inl hab, rfl, rfl⟩
    · exact ⟨a, b, Or.inr ⟨he, hab⟩, rfl, rfl⟩

theorem IsPathGraph.map {P : Graph α β} (hf : InjOn f V(P)) (h : P.IsPathGraph u W v) :
    (P.map f).IsPathGraph (f u) W (f v) where
  isPath := h.isPath.map hf
  edgeSet_eq := by rw [edgeSet_map]; exact h.edgeSet_eq
  vertexSet_eq := by rw [vertexSet_map, walkVertices_map, h.vertexSet_eq]

end Map

section Drawing

variable {β : Type*} {H K : Graph Plane β} {drw : β → ℝ → Plane}

/-! ### The point set of a drawn path

`Graph.pointSet` reads the vertex set and the edge set of a graph. Along a walk both are read
off the list instead, and that is the form the induction below runs on. -/

/-- The point set a walk occupies: the vertices it visits together with the arcs of its
edges. For a path graph this is the whole of `Graph.pointSet` (`walkPointSet_eq_pointSet`). -/
def walkPointSet (H : Graph Plane β) (drw : β → ℝ → Plane) (u : Plane) (W : List β) : Set Plane :=
  H.walkVertices u W ∪ ⋃ e ∈ ({e | e ∈ W} : Set β), edgeArc drw e

theorem walkPointSet_eq_pointSet {u v : Plane} {W : List β} (h : H.IsPathGraph u W v) :
    walkPointSet H drw u W = pointSet H drw := by
  rw [walkPointSet, pointSet, h.vertexSet_eq, h.edgeSet_eq]

theorem walkPointSet_nil (u : Plane) : walkPointSet H drw u ([] : List β) = {u} := by
  rw [walkPointSet, walkVertices_nil]
  simp

/-- Peeling the first step off a walk peels its arc off the point set. The vertex the step
departs from is an end of that arc, which is why nothing is left behind. -/
theorem walkPointSet_cons (hD : IsDrawing H drw) {e : β} {u w : Plane} {W : List β}
    (hl : H.IsLink e u w) :
    walkPointSet H drw u (e :: W) = edgeArc drw e ∪ walkPointSet H drw w W := by
  have hu : u ∈ edgeArc drw e := (hD.edge_isArcBetween hl).left_mem
  have hset : ({f | f ∈ e :: W} : Set β) = insert e {f | f ∈ W} := by
    ext f; simp [List.mem_cons]
  rw [walkPointSet, walkPointSet, walkVertices_cons hl, hset, Set.biUnion_insert]
  refine Set.Subset.antisymm ?_ ?_
  · rintro z (hz | hz)
    · rcases hz with rfl | hz
      · exact Or.inl hu
      · exact Or.inr (Or.inl hz)
    · rcases hz with hz | hz
      · exact Or.inl hz
      · exact Or.inr (Or.inr hz)
  · rintro z (hz | hz | hz)
    · exact Or.inr (Or.inl hz)
    · exact Or.inl (Or.inr hz)
    · exact Or.inr (Or.inr hz)

/-- **The point set of a drawn path is a simple arc between its two ends.**

The two pieces glued at each step are the arc of the first edge and the point set of the rest
of the path, and `IsArcBetween.concatenate` asks that they meet only at the vertex between
them. That is precisely the freshness clause of `Graph.IsPath`: the vertex the path departs
from is not among those the rest of it visits, and every point the first arc shares with the
rest of the drawing is a vertex the rest visits — a vertex by `vertex_mem_edgeArc` if it is
one of the rest's vertices, and by `edge_inter` if it lies on one of the rest's arcs. -/
theorem IsDrawing.isArcBetween_walkPointSet (hD : IsDrawing H drw) :
    ∀ {u v : Plane} {W : List β}, H.IsPath u W v → u ≠ v →
      IsArcBetween (walkPointSet H drw u W) u v := by
  intro u v W hp
  induction hp with
  | nil => exact fun h => absurd rfl h
  | @cons u w v e W hl hW hfresh ih =>
    intro _
    rw [walkPointSet_cons hD hl]
    have harc : IsArcBetween (edgeArc drw e) u w := hD.edge_isArcBetween hl
    by_cases hwv : w = v
    · subst hwv
      rw [hW.eq_nil_of_eq, walkPointSet_nil,
        Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.2 harc.right_mem)]
      exact harc
    · refine harc.concatenate (ih hwv) ?_
      intro z hz hz'
      -- every point the first arc shares with the rest is a vertex the rest visits
      have hzw : z ∈ H.walkVertices w W := by
        rcases hz' with hz' | hz'
        · exact hz'
        · obtain ⟨f, hf, hzf⟩ := Set.mem_iUnion₂.1 hz'
          have hfe : e ≠ f := by
            rintro rfl
            exact (List.nodup_cons.1 (IsPath.cons hl hW hfresh).nodup).1 hf
          exact mem_walkVertices_of_mem_covered ⟨f, hf,
            (hD.edge_inter hl.edge_mem (hW.isWalk.edge_mem hf) hfe hz hzf).2.2⟩
      have hzV : z ∈ V(H) := walkVertices_subset_vertexSet hW.isWalk.left_mem hzw
      rcases hD.vertex_mem_edgeArc hl hzV hz with rfl | rfl
      · exact absurd hzw hfresh
      · rfl

theorem IsDrawing.isArcBetween_pointSet (hD : IsDrawing H drw) {u v : Plane} {W : List β}
    (h : H.IsPathGraph u W v) (huv : u ≠ v) : IsArcBetween (pointSet H drw) u v := by
  rw [← walkPointSet_eq_pointSet h]
  exact hD.isArcBetween_walkPointSet h.isPath huv

end Drawing

end Graph

namespace Schoenflies

namespace CellStructure

variable {γ : Type*} {S : CellStructure γ}

/-! ## What a realization does to a walk

Two facts about an existing realization, both of the shape "the realized cells of a piece of
the skeleton occupy the point set that piece of the drawing occupies". They are what let the
crosscut theorem, which speaks of point sets, be fed from the cell structure, which speaks of
cells. -/

namespace Realization

variable (R : S.Realization)

theorem walkVertices_graph (u : γ) (W : List γ) :
    R.graph.walkVertices (R.pos u) W = R.pos '' S.skel.walkVertices u W :=
  Graph.walkVertices_map _ _ _

/-- **The realized cells of a path occupy the point set the drawn path occupies.** The two
differ only in the endpoints an open 1-cell drops, and those are the points of the 0-cells the
walk visits. -/
theorem cellUnion_pathCells {u v : γ} {W : List γ} (h : S.skel.IsWalk u W v) :
    R.cellUnion (S.pathCells u W) = Graph.walkPointSet R.graph R.drawing (R.pos u) W := by
  have hsub : S.skel.walkVertices u W ⊆ V(S.skel) :=
    Graph.walkVertices_subset_vertexSet h.left_mem
  have hV : R.cellUnion (S.skel.walkVertices u W) = R.pos '' S.skel.walkVertices u W := by
    refine Set.Subset.antisymm (cellUnion_subset fun z hz => ?_) ?_
    · rw [R.cell_vertex (hsub hz)]
      exact Set.singleton_subset_iff.2 ⟨z, hz, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact cell_subset_cellUnion hz (by rw [R.cell_vertex (hsub hz)]; rfl)
  rw [CellStructure.pathCells, cellUnion_union, hV, Graph.walkPointSet, R.walkVertices_graph]
  refine Set.Subset.antisymm ?_ ?_
  · refine Set.union_subset (cellUnion_subset fun f hf => ?_) Set.subset_union_left
    obtain ⟨a, b, hl⟩ := Graph.exists_isLink_of_mem_edgeSet (h.edge_mem hf)
    rw [R.cell_edge hl]
    exact fun x hx => Or.inr (Set.mem_biUnion hf hx.1)
  · refine Set.union_subset Set.subset_union_right (Set.iUnion₂_subset fun f hf x hx => ?_)
    obtain ⟨a, b, hl⟩ := Graph.exists_isLink_of_mem_edgeSet (h.edge_mem hf)
    by_cases hxab : x ∈ ({R.pos a, R.pos b} : Set Plane)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxab
      rcases hxab with rfl | rfl
      · exact Or.inr ⟨a, Graph.mem_walkVertices_of_mem_covered ⟨f, hf, hl.inc_left⟩, rfl⟩
      · exact Or.inr ⟨b, Graph.mem_walkVertices_of_mem_covered ⟨f, hf, hl.inc_right⟩, rfl⟩
    · exact Or.inl (cell_subset_cellUnion hf (by rw [R.cell_edge hl]; exact ⟨hx, hxab⟩))

/-- The drawn skeleton is covered by the open cells of dimension 0 and 1. -/
theorem skeletonSet_subset_cellUnion :
    R.skeletonSet ⊆ R.cellUnion (V(S.skel) ∪ E(S.skel)) := by
  intro x hx
  rcases hx with hx | hx
  · rw [Realization.vertexSet_graph] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    refine cell_subset_cellUnion (Set.mem_union_left _ hz) ?_
    rw [R.cell_vertex hz]
    rfl
  · obtain ⟨f, hf, hxf⟩ := Set.mem_iUnion₂.1 hx
    rw [Realization.edgeSet_graph] at hf
    obtain ⟨a, b, hl⟩ := Graph.exists_isLink_of_mem_edgeSet hf
    by_cases hxab : x ∈ ({R.pos a, R.pos b} : Set Plane)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxab
      rcases hxab with rfl | rfl
      · refine cell_subset_cellUnion (Set.mem_union_left _ hl.left_mem) ?_
        rw [R.cell_vertex hl.left_mem]
        rfl
      · refine cell_subset_cellUnion (Set.mem_union_left _ hl.right_mem) ?_
        rw [R.cell_vertex hl.right_mem]
        rfl
    · refine cell_subset_cellUnion (Set.mem_union_right _ hf) ?_
      rw [R.cell_edge hl]
      exact ⟨hxf, hxab⟩

/-- **An open 2-cell misses the drawn skeleton.** Immediate from the disjointness clause of
assertion (i): the skeleton is covered by cells of lower dimension. -/
theorem disjoint_cell_skeletonSet {D : Set Plane} (hcd : R.IsCellDecomposition D) {F : γ}
    (hF : F ∈ S.faces) : Disjoint (R.cell F) R.skeletonSet := by
  refine Set.disjoint_right.2 fun x hx hxF => ?_
  obtain ⟨σ, hσ, hxσ⟩ := mem_cellUnion_iff.1 (R.skeletonSet_subset_cellUnion hx)
  have hne : F ≠ σ := by
    rintro rfl
    rcases hσ with hσ | hσ
    exacts [Set.disjoint_left.1 S.disjoint_faces_vertexSet hF hσ,
      Set.disjoint_left.1 S.disjoint_faces_edgeSet hF hσ]
  have hσc : σ ∈ S.cells := by
    rcases hσ with hσ | hσ
    exacts [S.mem_cells_of_mem_vertexSet hσ, S.mem_cells_of_mem_edgeSet hσ]
  exact Set.disjoint_left.1 (hcd.disjoint (S.mem_cells_of_mem_faces hF) hσc hne) hxF hxσ

end Realization

/-! ## The ear, drawn

`SplitData` fixes the *abstract* ear: a path graph `d.ear` glued to the skeleton at
`d.source` and `d.target`. Drawing it means choosing a point for each of its vertices and a
parametrization for each of its edges. `EarCrosscut` is the bundle of conditions under which
that drawing is a polygonal crosscut of the realized open 2-cell `R.cell d.face`. -/

namespace SplitData

variable (d : S.SplitData)

theorem source_mem_ear : d.source ∈ V(d.ear) :=
  (d.vertexSet_inter ▸ (Set.mem_insert _ _ : d.source ∈ ({d.source, d.target} : Set γ))).1

theorem target_mem_ear : d.target ∈ V(d.ear) :=
  (d.vertexSet_inter ▸
    (Set.mem_insert_of_mem _ rfl : d.target ∈ ({d.source, d.target} : Set γ))).1

theorem source_mem_cells₂ : d.source ∈ d.cells₂ :=
  Or.inr Graph.mem_walkVertices_self

theorem target_mem_cells₂ : d.target ∈ d.cells₂ :=
  Or.inr d.isPath₂.isWalk.target_mem_walkVertices

/-- **The cells strictly below the split 2-cell are the cells of its two boundary paths.**
This is `SplitData.sub_face` read as a set identity; with assertion (i) it identifies the
frontier of the old open 2-cell with the two realized boundary paths. -/
theorem subcells_face_diff : S.subcells d.face \ {d.face} = d.cells₁ ∪ d.cells₂ := by
  ext σ
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, CellStructure.mem_subcells_iff, Set.mem_union]
  constructor
  · rintro ⟨⟨-, hsub⟩, hne⟩
    rcases d.sub_face.1 hsub with rfl | h
    · exact absurd rfl hne
    · exact h
  · intro h
    refine ⟨⟨?_, d.sub_face.2 (Or.inr h)⟩, ?_⟩
    · rcases h with h | h
      exacts [d.cells₁_subset h, d.cells₂_subset h]
    · rcases h with h | h
      exacts [d.cells₁_ne_face h, d.cells₂_ne_face h]

/-- The drawn ear: the abstract ear pushed into the plane along the chosen positions. -/
def earGraph (d : S.SplitData) (earPos : γ → Plane) : Graph Plane γ := d.ear.map earPos

@[simp] theorem vertexSet_earGraph (earPos : γ → Plane) :
    V(d.earGraph earPos) = earPos '' V(d.ear) := Graph.vertexSet_map _ _

@[simp] theorem edgeSet_earGraph (earPos : γ → Plane) :
    E(d.earGraph earPos) = E(d.ear) := Graph.edgeSet_map _ _

/-- The point set the drawn ear occupies: the crosscut `P` of `thm:general-crosscut`. -/
def earSet (d : S.SplitData) (earPos : γ → Plane) (earDraw : γ → ℝ → Plane) : Set Plane :=
  Graph.pointSet (d.earGraph earPos) earDraw

/-- **The geometric input of one 2-cell split.** A position for each vertex of the abstract
ear and a parametrization for each of its edges, drawing the ear as a polygonal crosscut of
the realized open 2-cell `R.cell d.face`.

Every clause is a statement about the ear's own drawing, and every one of them is what the
finite-transfer module has in hand when it produces a crosscut from
`Schoenflies.exists_crosscut_of_polyAccessible`: it starts from a simple polygonal arc `P`
inside the face with its two ends on the boundary, and cuts `P` into the ear's edges. -/
structure EarCrosscut (d : S.SplitData) (R : S.Realization) (earPos : γ → Plane)
    (earDraw : γ → ℝ → Plane) : Prop where
  /-- The ear starts where the old 0-cell `d.source` sits. -/
  pos_source : earPos d.source = R.pos d.source
  /-- …and ends where `d.target` sits. -/
  pos_target : earPos d.target = R.pos d.target
  /-- Distinct vertices of the ear are drawn at distinct points. -/
  injOn : InjOn earPos V(d.ear)
  /-- The ear is drawn as a plane graph. -/
  isDrawing : Graph.IsDrawing (d.earGraph earPos) earDraw
  /-- Every point of the drawn ear but its two ends is inside the old open 2-cell. -/
  subset_face : d.earSet earPos earDraw \ {R.pos d.source, R.pos d.target} ⊆ R.cell d.face
  /-- The old open 2-cell misses the old drawn skeleton. This is a property of `R` alone, not
  of the ear; it is carried here so that the construction below depends on no ambient domain.
  `Realization.disjoint_cell_skeletonSet` discharges it from assertion (i). -/
  disjoint_skeleton : Disjoint (R.cell d.face) R.skeletonSet
  /-- The drawn ear is polygonal. -/
  polygonal : IsPolygonal (d.earSet earPos earDraw)

namespace EarCrosscut

variable {d} {R : S.Realization} {earPos : γ → Plane} {earDraw : γ → ℝ → Plane}
theorem source_ne_target_pos : R.pos d.source ≠ R.pos d.target := fun h =>
  d.source_ne_target (R.injOn_pos d.source_mem_skel d.target_mem_skel h)

theorem mem_earSet_of_mem_ear {z : γ} (hz : z ∈ V(d.ear)) : earPos z ∈ d.earSet earPos earDraw :=
  Graph.vertexSet_subset_pointSet (by rw [d.vertexSet_earGraph]; exact ⟨z, hz, rfl⟩)

theorem edgeArc_subset_earSet {f : γ} (hf : f ∈ E(d.ear)) :
    Graph.edgeArc earDraw f ⊆ d.earSet earPos earDraw :=
  Graph.edgeArc_subset_pointSet (by rw [d.edgeSet_earGraph]; exact hf)

variable (hE : d.EarCrosscut R earPos earDraw)

include hE

/-- On the two ends — the only vertices the ear shares with the old skeleton — the ear's
positions agree with the old ones. -/
theorem earPos_eq {z : γ} (hz : z ∈ V(d.ear)) (hz' : z ∈ V(S.skel)) : earPos z = R.pos z := by
  have : z ∈ ({d.source, d.target} : Set γ) := d.vertexSet_inter ▸ ⟨hz, hz'⟩
  rcases this with rfl | rfl
  exacts [hE.pos_source, hE.pos_target]

theorem pos_source_mem_earSet : R.pos d.source ∈ d.earSet earPos earDraw :=
  hE.pos_source ▸ mem_earSet_of_mem_ear d.source_mem_ear

theorem pos_target_mem_earSet : R.pos d.target ∈ d.earSet earPos earDraw :=
  hE.pos_target ▸ mem_earSet_of_mem_ear d.target_mem_ear

/-- An interior vertex of the ear is drawn strictly inside the old open 2-cell. -/
theorem earPos_mem_cell_face {z : γ} (hz : z ∈ V(d.ear)) (hs : z ≠ d.source)
    (ht : z ≠ d.target) : earPos z ∈ R.cell d.face := by
  refine hE.subset_face ⟨mem_earSet_of_mem_ear hz, ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro (h | h)
  · exact hs (hE.injOn hz d.source_mem_ear (h.trans hE.pos_source.symm))
  · exact ht (hE.injOn hz d.target_mem_ear (h.trans hE.pos_target.symm))

/-- **The drawn ear meets the old skeleton exactly in its two ends.** The interior of the ear
is inside the open 2-cell, and an open 2-cell misses the drawn skeleton. -/
theorem earSet_inter_skeletonSet :
    d.earSet earPos earDraw ∩ R.skeletonSet ⊆ {R.pos d.source, R.pos d.target} := by
  rintro x ⟨hx, hx'⟩
  by_contra hcon
  exact Set.disjoint_left.1 hE.disjoint_skeleton (hE.subset_face ⟨hx, hcon⟩) hx'

/-- **An ear edge's arc meets the ear's vertices exactly at its own two ends**, so dropping
all of the ear's vertices from it is the same as dropping its own two ends. This is what makes
the definition of the new open 1-cells independent of a choice of orientation. -/
theorem edgeArc_diff {f a b : γ} (hl : d.ear.IsLink f a b) :
    Graph.edgeArc earDraw f \ earPos '' V(d.ear) =
      Graph.edgeArc earDraw f \ {earPos a, earPos b} := by
  have hlm : (d.earGraph earPos).IsLink f (earPos a) (earPos b) := hl.map earPos
  refine Set.Subset.antisymm (Set.sdiff_subset_sdiff_right ?_) (fun x ⟨hx, hx'⟩ => ⟨hx, ?_⟩)
  · rintro _ (rfl | rfl)
    exacts [⟨a, hl.left_mem, rfl⟩, ⟨b, hl.right_mem, rfl⟩]
  · rintro ⟨w, hw, rfl⟩
    have hwV : earPos w ∈ V(d.earGraph earPos) := by
      rw [d.vertexSet_earGraph]; exact ⟨w, hw, rfl⟩
    exact hx' (hE.isDrawing.vertex_mem_edgeArc hlm hwV hx)

end EarCrosscut

/-! ## The realization built from a drawn ear -/

open scoped Classical in
/-- Where the split puts each 0-cell: the ear's vertices go where the ear's drawing puts them,
everything else stays. On the ear's two ends the two prescriptions agree. -/
noncomputable def splitPos (d : S.SplitData) (R : S.Realization) (earPos : γ → Plane) :
    γ → Plane := fun z => if z ∈ V(d.ear) then earPos z else R.pos z

open scoped Classical in
/-- How the split draws each 1-cell. -/
noncomputable def splitDrawing (d : S.SplitData) (R : S.Realization)
    (earDraw : γ → ℝ → Plane) : γ → ℝ → Plane :=
  fun f => if f ∈ E(d.ear) then earDraw f else R.drawing f

open scoped Classical in
/-- The point set of each open cell after the split: the two new 2-cells are the two sides of
the crosscut, the ear's vertices and edges are their points and their open arcs, and every
surviving cell keeps its old point set. -/
noncomputable def splitCell (d : S.SplitData) (R : S.Realization) (earPos : γ → Plane)
    (earDraw : γ → ℝ → Plane) : γ → Set Plane := fun σ =>
  if σ = d.face₁ then inside (R.cellUnion d.cells₁ ∪ d.earSet earPos earDraw)
  else if σ = d.face₂ then inside (R.cellUnion d.cells₂ ∪ d.earSet earPos earDraw)
  else if σ ∈ V(d.ear) ∧ σ ∉ V(S.skel) then {earPos σ}
  else if σ ∈ E(d.ear) then Graph.edgeArc earDraw σ \ earPos '' V(d.ear)
  else R.cell σ

variable {d} {R : S.Realization} {earPos : γ → Plane} {earDraw : γ → ℝ → Plane}

theorem splitPos_of_mem_ear {z : γ} (hz : z ∈ V(d.ear)) : d.splitPos R earPos z = earPos z := by
  classical
  simp only [splitPos, if_pos hz]

theorem splitPos_of_notMem_ear {z : γ} (hz : z ∉ V(d.ear)) : d.splitPos R earPos z = R.pos z := by
  classical
  simp only [splitPos, if_neg hz]

theorem EarCrosscut.splitPos_eq (hE : d.EarCrosscut R earPos earDraw) {z : γ}
    (hz : z ∈ V(S.skel)) : d.splitPos R earPos z = R.pos z := by
  by_cases hz' : z ∈ V(d.ear)
  · rw [splitPos_of_mem_ear hz', hE.earPos_eq hz' hz]
  · rw [splitPos_of_notMem_ear hz']

theorem splitDrawing_of_mem_ear {f : γ} (hf : f ∈ E(d.ear)) :
    d.splitDrawing R earDraw f = earDraw f := by
  classical
  simp only [splitDrawing, if_pos hf]

theorem splitDrawing_of_mem_skel {f : γ} (hf : f ∈ E(S.skel)) :
    d.splitDrawing R earDraw f = R.drawing f := by
  classical
  simp only [splitDrawing, if_neg (Set.disjoint_left.1 d.disjoint_edgeSet hf)]

theorem splitCell_face₁ : d.splitCell R earPos earDraw d.face₁ =
    inside (R.cellUnion d.cells₁ ∪ d.earSet earPos earDraw) := by
  classical
  unfold splitCell
  rw [if_pos rfl]

theorem splitCell_face₂ : d.splitCell R earPos earDraw d.face₂ =
    inside (R.cellUnion d.cells₂ ∪ d.earSet earPos earDraw) := by
  classical
  unfold splitCell
  rw [if_neg (Ne.symm d.face_ne), if_pos rfl]

theorem splitCell_of_mem_cells {σ : γ} (hσ : σ ∈ S.cells) :
    d.splitCell R earPos earDraw σ = R.cell σ := by
  classical
  have h₁ : σ ≠ d.face₁ := by rintro rfl; exact d.face₁_notMem hσ
  have h₂ : σ ≠ d.face₂ := by rintro rfl; exact d.face₂_notMem hσ
  have h₃ : ¬ (σ ∈ V(d.ear) ∧ σ ∉ V(S.skel)) := by
    rintro ⟨hv, hnv⟩
    rcases d.mem_cells_of_mem_ear_vertexSet hv hσ with rfl | rfl
    exacts [hnv d.source_mem_skel, hnv d.target_mem_skel]
  have h₄ : σ ∉ E(d.ear) := fun h => d.edge_fresh h hσ
  unfold splitCell
  rw [if_neg h₁, if_neg h₂, if_neg h₃, if_neg h₄]

theorem EarCrosscut.splitCell_earVertex (hE : d.EarCrosscut R earPos earDraw) {z : γ}
    (hz : z ∈ V(d.ear)) : d.splitCell R earPos earDraw z = {earPos z} := by
  classical
  by_cases hz' : z ∈ V(S.skel)
  · rw [splitCell_of_mem_cells (S.mem_cells_of_mem_vertexSet hz'), R.cell_vertex hz',
      hE.earPos_eq hz hz']
  · have h₁ : z ≠ d.face₁ := by rintro rfl; exact d.face₁_notMem_ear (Or.inl hz)
    have h₂ : z ≠ d.face₂ := by rintro rfl; exact d.face₂_notMem_ear (Or.inl hz)
    unfold splitCell
    rw [if_neg h₁, if_neg h₂, if_pos (show z ∈ V(d.ear) ∧ z ∉ V(S.skel) from ⟨hz, hz'⟩)]

theorem splitCell_earEdge {f : γ} (hf : f ∈ E(d.ear)) :
    d.splitCell R earPos earDraw f = Graph.edgeArc earDraw f \ earPos '' V(d.ear) := by
  classical
  have h₁ : f ≠ d.face₁ := by rintro rfl; exact d.face₁_notMem_ear (Or.inr hf)
  have h₂ : f ≠ d.face₂ := by rintro rfl; exact d.face₂_notMem_ear (Or.inr hf)
  have h₃ : ¬ (f ∈ V(d.ear) ∧ f ∉ V(S.skel)) := fun h =>
    Set.disjoint_left.1 d.ear_disjoint h.1 hf
  unfold splitCell
  rw [if_neg h₁, if_neg h₂, if_neg h₃, if_pos hf]

theorem edgeArc_splitDrawing_of_mem_skel {f : γ} (hf : f ∈ E(S.skel)) :
    Graph.edgeArc (d.splitDrawing R earDraw) f = Graph.edgeArc R.drawing f := by
  rw [Graph.edgeArc, Graph.edgeArc, splitDrawing_of_mem_skel hf]

theorem edgeArc_splitDrawing_of_mem_ear {f : γ} (hf : f ∈ E(d.ear)) :
    Graph.edgeArc (d.splitDrawing R earDraw) f = Graph.edgeArc earDraw f := by
  rw [Graph.edgeArc, Graph.edgeArc, splitDrawing_of_mem_ear hf]

namespace EarCrosscut

variable (hE : d.EarCrosscut R earPos earDraw)

include hE

/-- The skeleton of the split structure, drawn: the old drawn skeleton with the drawn ear
glued on. -/
theorem splitGraph_eq :
    (S.splitFace d).skel.map (d.splitPos R earPos) = R.graph.union (d.earGraph earPos) := by
  change (S.skel.union d.ear).map (d.splitPos R earPos) = _
  rw [Graph.map_union]
  congr 1
  · exact Graph.map_eq_of_eqOn fun z hz => hE.splitPos_eq hz
  · exact Graph.map_eq_of_eqOn fun z hz => splitPos_of_mem_ear hz

/-- **The old drawn skeleton with the drawn ear glued on is a plane graph.** The three clauses
of `Graph.IsDrawing` all reduce, on a mixed pair, to the same fact: the ear meets the old
drawing only at its two ends, because its interior lies in an open 2-cell and an open 2-cell
misses the drawn skeleton. -/
theorem isDrawing_split :
    Graph.IsDrawing (R.graph.union (d.earGraph earPos)) (d.splitDrawing R earDraw) := by
  have hEskel : E(R.graph) = E(S.skel) := Realization.edgeSet_graph R
  have hcompat : R.graph.Compatible (d.earGraph earPos) :=
    Graph.Compatible.of_disjoint_edgeSet (by
      rw [hEskel, d.edgeSet_earGraph]; exact d.disjoint_edgeSet)
  have hle₁ : R.graph ≤ R.graph.union (d.earGraph earPos) := Graph.left_le_union _ _
  have hle₂ : d.earGraph earPos ≤ R.graph.union (d.earGraph earPos) := hcompat.right_le_union
  have hmeet := hE.earSet_inter_skeletonSet
  have hends : ∀ {x : Plane}, x ∈ ({R.pos d.source, R.pos d.target} : Set Plane) →
      x ∈ V(R.graph) ∧ x ∈ V(d.earGraph earPos) := by
    rintro x (rfl | rfl)
    · exact ⟨by rw [Realization.vertexSet_graph]; exact ⟨_, d.source_mem_skel, rfl⟩,
        by rw [d.vertexSet_earGraph]; exact ⟨d.source, d.source_mem_ear, hE.pos_source⟩⟩
    · exact ⟨by rw [Realization.vertexSet_graph]; exact ⟨_, d.target_mem_skel, rfl⟩,
        by rw [d.vertexSet_earGraph]; exact ⟨d.target, d.target_mem_ear, hE.pos_target⟩⟩
  have hcross : ∀ {x : Plane}, x ∈ d.earSet earPos earDraw → x ∈ R.skeletonSet →
      x ∈ V(R.graph) ∧ x ∈ V(d.earGraph earPos) := fun hx hx' => hends (hmeet ⟨hx, hx'⟩)
  have hmix : ∀ {p : Plane} {e g : γ}, e ∈ E(S.skel) → g ∈ E(d.ear) →
      p ∈ Graph.edgeArc R.drawing e → p ∈ Graph.edgeArc earDraw g →
      p ∈ V(R.graph.union (d.earGraph earPos)) ∧
        (R.graph.union (d.earGraph earPos)).Inc e p ∧
        (R.graph.union (d.earGraph earPos)).Inc g p := by
    intro p e g he hg hpe hpg
    have hp1 : p ∈ R.skeletonSet :=
      Graph.edgeArc_subset_pointSet (by rwa [hEskel]) hpe
    have hp2 : p ∈ d.earSet earPos earDraw := edgeArc_subset_earSet hg hpg
    obtain ⟨hpV1, hpV2⟩ := hcross hp2 hp1
    obtain ⟨a, b, hlab⟩ := Graph.exists_isLink_of_mem_edgeSet (show e ∈ E(R.graph) by rwa [hEskel])
    obtain ⟨c, c', hlcc⟩ := Graph.exists_isLink_of_mem_edgeSet
      (show g ∈ E(d.earGraph earPos) by rwa [d.edgeSet_earGraph])
    have hInc1 : R.graph.Inc e p := by
      rcases R.isDrawing.vertex_mem_edgeArc hlab hpV1 hpe with rfl | rfl
      exacts [hlab.inc_left, hlab.inc_right]
    have hInc2 : (d.earGraph earPos).Inc g p := by
      rcases hE.isDrawing.vertex_mem_edgeArc hlcc hpV2 hpg with rfl | rfl
      exacts [hlcc.inc_left, hlcc.inc_right]
    exact ⟨Or.inl hpV1, hInc1.mono hle₁, hInc2.mono hle₂⟩
  refine ⟨?_, ?_, ?_⟩
  · -- each edge is drawn by its own parametrization
    intro e he
    rcases he with he | he
    · rw [hEskel] at he
      obtain ⟨hc, hi, hl⟩ := R.isDrawing.edge_param (by rwa [Graph.edgeSet_map])
      rw [splitDrawing_of_mem_skel he]
      exact ⟨hc, hi, Graph.union_isLink.2 (Or.inl hl)⟩
    · rw [d.edgeSet_earGraph] at he
      obtain ⟨hc, hi, hl⟩ := hE.isDrawing.edge_param (by rwa [d.edgeSet_earGraph])
      rw [splitDrawing_of_mem_ear he]
      exact ⟨hc, hi, Graph.union_isLink.2
        (Or.inr ⟨by rw [hEskel]; exact Set.disjoint_right.1 d.disjoint_edgeSet he, hl⟩)⟩
  · -- an edge's arc meets the vertices only at its own ends
    intro e x y v hl hv hmem
    rcases Graph.union_isLink.1 hl with hl | ⟨-, hl⟩
    · have he : e ∈ E(S.skel) := by rw [← hEskel]; exact hl.edge_mem
      rw [edgeArc_splitDrawing_of_mem_skel he] at hmem
      have hvg : v ∈ V(R.graph) := by
        rcases hv with hv | hv
        · exact hv
        · exact (hcross (Graph.vertexSet_subset_pointSet hv)
            (Graph.edgeArc_subset_pointSet (by rwa [hEskel]) hmem)).1
      exact R.isDrawing.vertex_mem_edgeArc hl hvg hmem
    · have he : e ∈ E(d.ear) := by rw [← d.edgeSet_earGraph]; exact hl.edge_mem
      rw [edgeArc_splitDrawing_of_mem_ear he] at hmem
      have hvg : v ∈ V(d.earGraph earPos) := by
        rcases hv with hv | hv
        · exact (hcross (edgeArc_subset_earSet he hmem)
            (Graph.vertexSet_subset_pointSet hv)).2
        · exact hv
      exact hE.isDrawing.vertex_mem_edgeArc hl hvg hmem
  · -- two distinct edges meet only at shared vertices
    intro e f he hf hef p hpe hpf
    rcases he with he | he <;> rcases hf with hf | hf
    · rw [hEskel] at he hf
      rw [edgeArc_splitDrawing_of_mem_skel he] at hpe
      rw [edgeArc_splitDrawing_of_mem_skel hf] at hpf
      obtain ⟨hpV, hIe, hIf⟩ := R.isDrawing.edge_inter (by rwa [Graph.edgeSet_map])
        (by rwa [Graph.edgeSet_map]) hef hpe hpf
      exact ⟨Or.inl hpV, hIe.mono hle₁, hIf.mono hle₁⟩
    · rw [hEskel] at he
      rw [d.edgeSet_earGraph] at hf
      rw [edgeArc_splitDrawing_of_mem_skel he] at hpe
      rw [edgeArc_splitDrawing_of_mem_ear hf] at hpf
      exact hmix he hf hpe hpf
    · rw [d.edgeSet_earGraph] at he
      rw [hEskel] at hf
      rw [edgeArc_splitDrawing_of_mem_ear he] at hpe
      rw [edgeArc_splitDrawing_of_mem_skel hf] at hpf
      obtain ⟨hv, h1, h2⟩ := hmix hf he hpf hpe
      exact ⟨hv, h2, h1⟩
    · rw [d.edgeSet_earGraph] at he hf
      rw [edgeArc_splitDrawing_of_mem_ear he] at hpe
      rw [edgeArc_splitDrawing_of_mem_ear hf] at hpf
      obtain ⟨hpV, hIe, hIf⟩ := hE.isDrawing.edge_inter (by rwa [d.edgeSet_earGraph])
        (by rwa [d.edgeSet_earGraph]) hef hpe hpf
      exact ⟨Or.inr hpV, hIe.mono hle₂, hIf.mono hle₂⟩

end EarCrosscut

/-- **The frontier of the old open 2-cell is the union of its two realized boundary paths.**
`SplitData.sub_face` says which cells lie below the split 2-cell, and assertion (i) turns the
union of those open cells into the topological frontier. -/
theorem frontier_cell_face {D : Set Plane} (hcd : R.IsCellDecomposition D)
    (hJ : R.IsFaceJordan) :
    frontier (R.cell d.face) = R.cellUnion d.cells₁ ∪ R.cellUnion d.cells₂ := by
  rw [← hJ.faceBoundary_eq hcd d.face_mem, Realization.faceBoundary, d.subcells_face_diff,
    Realization.cellUnion_union]

theorem pos_source_mem_cellUnion_cells₁ : R.pos d.source ∈ R.cellUnion d.cells₁ :=
  Realization.cell_subset_cellUnion d.source_mem_cells₁
    (by rw [R.cell_vertex d.source_mem_skel]; rfl)

theorem pos_source_mem_cellUnion_cells₂ : R.pos d.source ∈ R.cellUnion d.cells₂ :=
  Realization.cell_subset_cellUnion d.source_mem_cells₂
    (by rw [R.cell_vertex d.source_mem_skel]; rfl)

theorem pos_target_mem_cellUnion_cells₁ : R.pos d.target ∈ R.cellUnion d.cells₁ :=
  Realization.cell_subset_cellUnion d.target_mem_cells₁
    (by rw [R.cell_vertex d.target_mem_skel]; rfl)

theorem pos_target_mem_cellUnion_cells₂ : R.pos d.target ∈ R.cellUnion d.cells₂ :=
  Realization.cell_subset_cellUnion d.target_mem_cells₂
    (by rw [R.cell_vertex d.target_mem_skel]; rfl)

/-- **A realized boundary path is a simple arc between the ear's two ends.** -/
theorem isArcBetween_cellUnion_cells₁ :
    IsArcBetween (R.cellUnion d.cells₁) (R.pos d.source) (R.pos d.target) := by
  rw [cells₁, R.cellUnion_pathCells d.isPath₁.isWalk]
  exact R.isDrawing.isArcBetween_walkPointSet (d.isPath₁.map R.injOn_pos)
    (fun h => d.source_ne_target (R.injOn_pos d.source_mem_skel d.target_mem_skel h))

theorem isArcBetween_cellUnion_cells₂ :
    IsArcBetween (R.cellUnion d.cells₂) (R.pos d.source) (R.pos d.target) := by
  rw [cells₂, R.cellUnion_pathCells d.isPath₂.isWalk]
  exact R.isDrawing.isArcBetween_walkPointSet (d.isPath₂.map R.injOn_pos)
    (fun h => d.source_ne_target (R.injOn_pos d.source_mem_skel d.target_mem_skel h))

/-- **The two boundary paths cut the old 2-cell's boundary curve in two.**

This is where `SplitData.paths_meet` is spent, and it is the only place: `paths_disjoint` alone
forbids the two paths a common *edge* but not a common interior *vertex*, and with a common
interior vertex the two realized paths meet in more than the two cut points. See the module
docstring. -/
theorem isCutPair_of_inter {D : Set Plane} (hcd : R.IsCellDecomposition D)
    (hJ : R.IsFaceJordan) :
    IsCutPair (frontier (R.cell d.face)) (R.pos d.source) (R.pos d.target)
      (R.cellUnion d.cells₁) (R.cellUnion d.cells₂) where
  fst := isArcBetween_cellUnion_cells₁
  snd := isArcBetween_cellUnion_cells₂
  union_eq := (frontier_cell_face hcd hJ).symm
  inter_eq := by
    refine Set.Subset.antisymm (fun x ⟨hx₁, hx₂⟩ => ?_) ?_
    · obtain ⟨σ, hσ, hxσ⟩ := Realization.mem_cellUnion_iff.1 hx₁
      obtain ⟨τ, hτ, hxτ⟩ := Realization.mem_cellUnion_iff.1 hx₂
      have hστ : σ = τ := by
        by_contra hne
        exact Set.disjoint_left.1
          (hcd.disjoint (d.cells₁_subset hσ) (d.cells₂_subset hτ) hne) hxσ hxτ
      subst hστ
      have hmem : σ ∈ ({d.source, d.target} : Set γ) := d.paths_meet ▸ ⟨hσ, hτ⟩
      rcases hmem with rfl | rfl
      · rw [R.cell_vertex d.source_mem_skel] at hxσ
        exact Or.inl hxσ
      · rw [R.cell_vertex d.target_mem_skel] at hxσ
        exact Or.inr hxσ
    · rintro x (rfl | rfl)
      exacts [⟨pos_source_mem_cellUnion_cells₁, pos_source_mem_cellUnion_cells₂⟩,
        ⟨pos_target_mem_cellUnion_cells₁, pos_target_mem_cellUnion_cells₂⟩]

namespace EarCrosscut

variable (hE : d.EarCrosscut R earPos earDraw)

include hE

/-- The drawn ear is a path graph in the plane. -/
theorem isPathGraph_earGraph :
    (d.earGraph earPos).IsPathGraph (R.pos d.source) d.earWalk (R.pos d.target) := by
  have := d.isPathGraph.map hE.injOn
  rwa [hE.pos_source, hE.pos_target] at this

/-- **The drawn ear is a simple arc between the two old 0-cells it is glued to.** -/
theorem isArcBetween_earSet :
    IsArcBetween (d.earSet earPos earDraw) (R.pos d.source) (R.pos d.target) :=
  hE.isDrawing.isArcBetween_pointSet hE.isPathGraph_earGraph source_ne_target_pos

/-- **The drawn ear is a crosscut of the old Jordan face.** -/
theorem isCrosscut_earSet {D : Set Plane} (hcd : R.IsCellDecomposition D)
    (hJ : R.IsFaceJordan) :
    IsCrosscut (frontier (R.cell d.face)) (d.earSet earPos earDraw)
      (R.pos d.source) (R.pos d.target) where
  curve := hJ.isJordanCurve d.face_mem
  arc := hE.isArcBetween_earSet
  polygonal := hE.polygonal
  left_mem := (frontier_cell_face hcd hJ) ▸ Or.inl pos_source_mem_cellUnion_cells₁
  right_mem := (frontier_cell_face hcd hJ) ▸ Or.inl pos_target_mem_cellUnion_cells₁
  sdiff_subset := by
    rw [← hJ.cell_eq_inside d.face_mem]
    exact hE.subset_face

/-- The closure of an ear edge's open arc is the closed arc. -/
theorem closure_edgeArc_diff {f a b : γ} (hl : d.ear.IsLink f a b) :
    closure (Graph.edgeArc earDraw f \ {earPos a, earPos b}) = Graph.edgeArc earDraw f := by
  have harc : IsArcBetween (Graph.edgeArc earDraw f) (earPos a) (earPos b) :=
    hE.isDrawing.edge_isArcBetween (hl.map earPos)
  refine Set.Subset.antisymm (closure_minimal Set.sdiff_subset harc.isArc.isCompact.isClosed) ?_
  intro x hx
  by_cases hxab : x ∈ ({earPos a, earPos b} : Set Plane)
  · rcases hxab with rfl | rfl
    exacts [harc.left_mem_closure_diff, harc.right_mem_closure_diff]
  · exact subset_closure ⟨hx, hxab⟩

end EarCrosscut

/-! ## The realization -/

/-- **The realization of a 2-cell split.**

The old realization `R`, a drawing of the ear as a polygonal crosscut of the old open 2-cell,
and assertion (i) at the old stage produce a realization of `S.splitFace d`:

* the ear's interior 0-cells go where the ear's drawing puts them, and its 1-cells to their
  open arcs;
* the two new 2-cells go to the two sides of the crosscut, `inside (Bᵢ ∪ P)`;
* every surviving cell keeps its old point set.

This is the object the whole split step of `lem:cellulation-invariants` was missing:
`SplitData.isCrosscutSplit_realize` puts it in the relation `IsCrosscutSplit` to `R`, and
`IsCrosscutSplit.isCellDecomposition_and_isFaceJordan` then propagates both invariants. -/
noncomputable def realize (R : S.Realization) (d : S.SplitData) (earPos : γ → Plane)
    (earDraw : γ → ℝ → Plane) (hE : d.EarCrosscut R earPos earDraw) :
    (S.splitFace d).Realization where
  pos := d.splitPos R earPos
  drawing := d.splitDrawing R earDraw
  injOn_pos := by
    have hsep : ∀ ⦃x y : γ⦄, x ∈ V(S.skel) → y ∈ V(d.ear) → y ∉ V(S.skel) →
        d.splitPos R earPos x ≠ d.splitPos R earPos y := by
      intro x y hx hy hyn hxy
      rw [hE.splitPos_eq hx, splitPos_of_mem_ear hy] at hxy
      have h1 : R.pos x ∈ R.cell d.face := by
        rw [hxy]
        exact hE.earPos_mem_cell_face hy (fun h => hyn (h ▸ d.source_mem_skel))
          (fun h => hyn (h ▸ d.target_mem_skel))
      have h2 : R.pos x ∈ R.skeletonSet :=
        Graph.vertexSet_subset_pointSet (by rw [Realization.vertexSet_graph]; exact ⟨x, hx, rfl⟩)
      exact Set.disjoint_left.1 hE.disjoint_skeleton h1 h2
    intro x hx y hy hxy
    have hx' : x ∈ V(S.skel) ∪ V(d.ear) := hx
    have hy' : y ∈ V(S.skel) ∪ V(d.ear) := hy
    rcases hx' with hxs | hxe <;> rcases hy' with hys | hye
    · rw [hE.splitPos_eq hxs, hE.splitPos_eq hys] at hxy
      exact R.injOn_pos hxs hys hxy
    · by_cases hyy : y ∈ V(S.skel)
      · rw [hE.splitPos_eq hxs, hE.splitPos_eq hyy] at hxy
        exact R.injOn_pos hxs hyy hxy
      · exact absurd hxy (hsep hxs hye hyy)
    · by_cases hxx : x ∈ V(S.skel)
      · rw [hE.splitPos_eq hxx, hE.splitPos_eq hys] at hxy
        exact R.injOn_pos hxx hys hxy
      · exact absurd hxy.symm (hsep hys hxe hxx)
    · rw [splitPos_of_mem_ear hxe, splitPos_of_mem_ear hye] at hxy
      exact hE.injOn hxe hye hxy
  isDrawing := by
    rw [hE.splitGraph_eq]
    exact hE.isDrawing_split
  cell := d.splitCell R earPos earDraw
  cell_vertex := by
    intro v hv
    have hv' : v ∈ V(S.skel) ∪ V(d.ear) := hv
    rcases hv' with hv' | hv'
    · rw [splitCell_of_mem_cells (S.mem_cells_of_mem_vertexSet hv'), R.cell_vertex hv',
        hE.splitPos_eq hv']
    · rw [hE.splitCell_earVertex hv', splitPos_of_mem_ear hv']
  cell_edge := by
    intro e x y hl
    have hl' : (S.skel.union d.ear).IsLink e x y := hl
    rcases Graph.union_isLink.1 hl' with hk | ⟨-, hk⟩
    · rw [splitCell_of_mem_cells (S.mem_cells_of_mem_edgeSet hk.edge_mem), R.cell_edge hk,
        edgeArc_splitDrawing_of_mem_skel hk.edge_mem, hE.splitPos_eq hk.left_mem,
        hE.splitPos_eq hk.right_mem]
    · rw [splitCell_earEdge hk.edge_mem, hE.edgeArc_diff hk,
        edgeArc_splitDrawing_of_mem_ear hk.edge_mem, splitPos_of_mem_ear hk.left_mem,
        splitPos_of_mem_ear hk.right_mem]

variable (hE : d.EarCrosscut R earPos earDraw)

@[simp] theorem realize_pos : (realize R d earPos earDraw hE).pos = d.splitPos R earPos := rfl

@[simp] theorem realize_drawing :
    (realize R d earPos earDraw hE).drawing = d.splitDrawing R earDraw := rfl

@[simp] theorem realize_cell :
    (realize R d earPos earDraw hE).cell = d.splitCell R earPos earDraw := rfl

include hE

/-- **The realized ear is the drawn ear.** The open cells of the ear together with the two old
0-cells at its ends occupy exactly the crosscut. -/
theorem cellUnion_earCells :
    (realize R d earPos earDraw hE).cellUnion d.earCells = d.earSet earPos earDraw := by
  refine Set.Subset.antisymm (Realization.cellUnion_subset fun σ hσ => ?_) ?_
  · have hσ' : σ ∈ V(d.ear) ∪ E(d.ear) := hσ
    rcases hσ' with hσ' | hσ'
    · rw [realize_cell, hE.splitCell_earVertex hσ']
      exact Set.singleton_subset_iff.2 (EarCrosscut.mem_earSet_of_mem_ear hσ')
    · rw [realize_cell, splitCell_earEdge hσ']
      exact Set.Subset.trans Set.sdiff_subset (EarCrosscut.edgeArc_subset_earSet hσ')
  · intro x hx
    have hx' : x ∈ V(d.earGraph earPos) ∪
        ⋃ e ∈ E(d.earGraph earPos), Graph.edgeArc earDraw e := hx
    by_cases hxv : x ∈ earPos '' V(d.ear)
    · obtain ⟨z, hz, rfl⟩ := hxv
      refine Realization.cell_subset_cellUnion (Set.mem_union_left _ hz) ?_
      rw [realize_cell, hE.splitCell_earVertex hz]
      rfl
    · rcases hx' with hx' | hx'
      · rw [d.vertexSet_earGraph] at hx'
        exact absurd hx' hxv
      · obtain ⟨f, hf, hxf⟩ := Set.mem_iUnion₂.1 hx'
        rw [d.edgeSet_earGraph] at hf
        refine Realization.cell_subset_cellUnion (Set.mem_union_right _ hf) ?_
        rw [realize_cell, splitCell_earEdge hf]
        exact ⟨hxf, hxv⟩

/-- **The open cells the ear creates are the crosscut minus its two endpoints.** -/
theorem cellUnion_earNewCells :
    (realize R d earPos earDraw hE).cellUnion d.earNewCells =
      d.earSet earPos earDraw \ {R.pos d.source, R.pos d.target} := by
  refine Set.Subset.antisymm (Realization.cellUnion_subset fun σ hσ => ?_) ?_
  · have hσ' : σ ∈ (V(d.ear) \ {d.source, d.target}) ∪ E(d.ear) := hσ
    rcases hσ' with ⟨hσV, hσn⟩ | hσE
    · rw [realize_cell, hE.splitCell_earVertex hσV]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσn
      push Not at hσn
      refine Set.singleton_subset_iff.2 ⟨EarCrosscut.mem_earSet_of_mem_ear hσV, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (h | h)
      · exact hσn.1 (hE.injOn hσV d.source_mem_ear (h.trans hE.pos_source.symm))
      · exact hσn.2 (hE.injOn hσV d.target_mem_ear (h.trans hE.pos_target.symm))
    · rw [realize_cell, splitCell_earEdge hσE]
      rintro x ⟨hxa, hxv⟩
      refine ⟨EarCrosscut.edgeArc_subset_earSet hσE hxa, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl)
      · exact hxv ⟨d.source, d.source_mem_ear, hE.pos_source⟩
      · exact hxv ⟨d.target, d.target_mem_ear, hE.pos_target⟩
  · rintro x ⟨hx, hxn⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxn
    push Not at hxn
    have hx' : x ∈ V(d.earGraph earPos) ∪
        ⋃ e ∈ E(d.earGraph earPos), Graph.edgeArc earDraw e := hx
    by_cases hxv : x ∈ earPos '' V(d.ear)
    · obtain ⟨z, hz, rfl⟩ := hxv
      have hzs : z ≠ d.source := fun h => hxn.1 (by rw [h, hE.pos_source])
      have hzt : z ≠ d.target := fun h => hxn.2 (by rw [h, hE.pos_target])
      have hzmem : z ∈ V(d.ear) \ ({d.source, d.target} : Set γ) := by
        refine ⟨hz, ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        push Not
        exact ⟨hzs, hzt⟩
      refine Realization.cell_subset_cellUnion (Set.mem_union_left _ hzmem) ?_
      rw [realize_cell, hE.splitCell_earVertex hz]
      rfl
    · rcases hx' with hx' | hx'
      · rw [d.vertexSet_earGraph] at hx'
        exact absurd hx' hxv
      · obtain ⟨f, hf, hxf⟩ := Set.mem_iUnion₂.1 hx'
        rw [d.edgeSet_earGraph] at hf
        refine Realization.cell_subset_cellUnion (Set.mem_union_right _ hf) ?_
        rw [realize_cell, splitCell_earEdge hf]
        exact ⟨hxf, hxv⟩

/-- **The constructed realization is a crosscut split of the old one** — every clause of
`SplitData.IsCrosscutSplit`, discharged.

Composed with `IsCrosscutSplit.isCellDecomposition_and_isFaceJordan` this is the whole
induction step of `lem:cellulation-invariants` over the second elementary operation. -/
theorem isCrosscutSplit_realize {D : Set Plane} (hcd : R.IsCellDecomposition D)
    (hJ : R.IsFaceJordan) :
    d.IsCrosscutSplit R (realize R d earPos earDraw hE) where
  cell_eq := fun _ hσ _ => splitCell_of_mem_cells hσ
  isCrosscut := by
    rw [cellUnion_earCells]
    exact hE.isCrosscut_earSet hcd hJ
  isCutPair := isCutPair_of_inter hcd hJ
  cell_face₁ := by rw [realize_cell, splitCell_face₁, cellUnion_earCells]
  cell_face₂ := by rw [realize_cell, splitCell_face₂, cellUnion_earCells]
  cellUnion_earNewCells := by rw [cellUnion_earNewCells, cellUnion_earCells]
  earNonempty := by
    intro σ hσ
    have hσ' : σ ∈ (V(d.ear) \ {d.source, d.target}) ∪ E(d.ear) := hσ
    rcases hσ' with ⟨hσV, -⟩ | hσE
    · rw [realize_cell, hE.splitCell_earVertex hσV]
      exact ⟨earPos σ, rfl⟩
    · obtain ⟨a, b, hl⟩ := Graph.exists_isLink_of_mem_edgeSet hσE
      rw [realize_cell, splitCell_earEdge hσE, hE.edgeArc_diff hl]
      exact (hE.isDrawing.edge_isArcBetween (hl.map earPos)).nonempty_diff
  earDisjoint := by
    intro σ τ hσ hτ hne
    have hσ' : σ ∈ (V(d.ear) \ {d.source, d.target}) ∪ E(d.ear) := hσ
    have hτ' : τ ∈ (V(d.ear) \ {d.source, d.target}) ∪ E(d.ear) := hτ
    rcases hσ' with ⟨hσV, -⟩ | hσE <;> rcases hτ' with ⟨hτV, -⟩ | hτE
    · rw [realize_cell, hE.splitCell_earVertex hσV, hE.splitCell_earVertex hτV]
      refine Set.disjoint_left.2 ?_
      rintro x rfl hx
      exact hne (hE.injOn hσV hτV (Set.mem_singleton_iff.1 hx))
    · rw [realize_cell, hE.splitCell_earVertex hσV, splitCell_earEdge hτE]
      refine Set.disjoint_left.2 ?_
      rintro x rfl hx
      exact hx.2 ⟨σ, hσV, rfl⟩
    · rw [realize_cell, splitCell_earEdge hσE, hE.splitCell_earVertex hτV]
      refine Set.disjoint_right.2 ?_
      rintro x rfl hx
      exact hx.2 ⟨τ, hτV, rfl⟩
    · rw [realize_cell, splitCell_earEdge hσE, splitCell_earEdge hτE]
      refine Set.disjoint_left.2 fun x hx hx' => hx.2 ?_
      have hmem := hE.isDrawing.edge_inter (by rwa [d.edgeSet_earGraph])
        (by rwa [d.edgeSet_earGraph]) hne hx.1 hx'.1
      rw [d.vertexSet_earGraph] at hmem
      exact hmem.1
  closure_earVertex := by
    intro z hz _ _
    rw [realize_cell, hE.splitCell_earVertex hz]
    exact closure_singleton
  closure_earEdge := by
    intro f a b hl
    have harc := hE.isDrawing.edge_isArcBetween (hl.map earPos)
    rw [realize_cell, splitCell_earEdge hl.edge_mem, hE.edgeArc_diff hl,
      hE.splitCell_earVertex hl.left_mem, hE.splitCell_earVertex hl.right_mem,
      hE.closure_edgeArc_diff hl]
    refine Set.Subset.antisymm (fun x hx => ?_) ?_
    · by_cases hxab : x ∈ ({earPos a, earPos b} : Set Plane)
      · rcases hxab with rfl | rfl
        exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
      · exact Or.inl ⟨hx, hxab⟩
    · rintro x (hx | hx | hx)
      · exact hx.1
      · rw [Set.mem_singleton_iff.1 hx]
        exact harc.left_mem
      · rw [Set.mem_singleton_iff.1 hx]
        exact harc.right_mem

/-- **The induction step of `lem:cellulation-invariants` over the second elementary operation,
end to end.** From a realization of `S` satisfying assertions (i) and (vii) and a drawing of
the ear as a polygonal crosscut, a realization of `S.splitFace d` satisfying (i) and (vii),
refining it along `SplitData.parent`. -/
theorem isCellDecomposition_and_isFaceJordan_realize (hS : S.CombInvariants) {D : Set Plane}
    (hcd : R.IsCellDecomposition D) (hJ : R.IsFaceJordan) :
    (realize R d earPos earDraw hE).IsCellDecomposition D ∧
      (realize R d earPos earDraw hE).IsFaceJordan ∧
      (realize R d earPos earDraw hE).Refines R d.parent :=
  (isCrosscutSplit_realize hE hcd hJ).isCellDecomposition_and_isFaceJordan hS hcd hJ

end SplitData

end CellStructure

end Schoenflies

end

-- Schoenflies.RealizeSubdiv
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/



/-!
# Realizing an edge subdivision

`Schoenflies/GeneratedStructure.lean` performs the *abstract* edge subdivision
(`CellStructure.subdivideEdge`) and states what it means for a realization of the subdivided
structure to refine a realization of the old one (`SubdivData.IsRefinement`);
`Schoenflies/CellulationInvariants.lean` propagates assertions (i), (iv) and (vii) across such a
refinement. Nothing built such a realization. This module does.

The construction is the blueprint's own sentence — "the corresponding point is inserted into the
corresponding edge using the edge parametrization" — made into data: pick a parameter
`t ∈ (0,1)`, put the new 0-cell at `R.drawing d.edge t`, and draw the two new 1-cells with the
two halves of the old parametrization, each rescaled to `[0,1]`.

## The orientation of the drawn edge

`IsDrawing.edge_param` is deliberately orientation-free: it says
`G.IsLink e (drawing e 0) (drawing e 1)`, so `drawing d.edge 0` may be *either* `pos d.left` or
`pos d.right`. But `d.newEdge₁` runs from `d.left` to `d.newVertex` by definition of
`subdivideEdge`, so which half of the parametrization draws it is not fixed in advance.

Assuming `drawing d.edge 0 = pos d.left` would be a false hypothesis for half of all inputs, and
the caller cannot repair it (swapping `d.left` with `d.right` in the `SubdivData` also swaps the
two new edge *names*, producing a different abstract structure). So the orientation is read off
instead: `SubdivData.leftParam` is the endpoint parameter, `0` or `1`, at which the drawn edge
sits at `d.left`. Every statement below is orientation-free; only the two lemmas
`SubdivData.drawing_leftParam` and `SubdivData.drawing_rightParam` look inside.

Because of that, the construction is phrased with `Schoenflies.subarc` — the general affine
reparametrization already on `main` — rather than with `firstHalf` / `secondHalf`, which are the
two halves in the standard orientation and are recorded here as the named special case.

## No side conditions

`SubdivData.realize` takes no geometric hypothesis beyond `t ∈ Ioo 0 1`. Everything else it
needs — that `d.edge` is drawn, injectively and continuously, between the positions of `d.left`
and `d.right`, and that an interior point of a drawn edge is not a vertex — is already carried by
`CellStructure.Realization`, and is extracted here rather than assumed.

## The transported skeleton homeomorphism is not here, but it exists

**Closed, in `Schoenflies/RealizeSubdivHomeo.lean`** (`SubdivData.realizeHomeo`), on top of
`Schoenflies/ArcMonotone.lean`, which supplies the missing fact named at the end of this
section. What follows is the record of why it could not be done here.

`SkeletonHomeo.realize` is absent from *this* module. Six of its eight fields are immediate —
`skeletonSet_realize` below says the realized 1-skeleton is *literally the same set* after a
subdivision, so the map, its inverse, both continuity clauses and both inverse clauses transport
verbatim, and
`pos_apply` at the new 0-cell is the statement `g.toFun (R₁.drawing d.edge t₁) =
R₂.drawing d.edge t₂` that a caller choosing corresponding parameters supplies anyway.

What is missing is `edgeArc_image` at the two new edges: that `g` carries the *half* arc from
`R₁.pos d.left` to the new source point onto the half arc from `R₂.pos d.left` to the new target
point. This is true but is not implied by the `SkeletonHomeo` data pointwise: it needs the fact
that a homeomorphism between two arcs matching their endpoints is monotone, hence carries
initial subarcs to initial subarcs. That fact was not on `main` when this module was written,
and assuming the two clauses would have been assuming the conclusion, so nothing was stated
here. `Schoenflies/ArcMonotone.lean`
now proves it — `ArcMatch`, `transferParam`, `image_image_uIcc` — and
`Schoenflies/RealizeSubdivHomeo.lean` builds the transported homeomorphism from it, orientation
of the two realizations handled rather than assumed.

## Blueprint

* `def:generated-structure`, operation 1 (edge subdivision) — the geometric half of the
  operation, whose abstract half is `CellStructure.subdivideEdge`.
* `lem:cellulation-invariants` (i) and (iv), the paragraph "Suppose first that an open edge `e`
  is subdivided at a new vertex `v`": `SubdivData.isRefinement_realize` produces exactly the
  hypotheses that `SubdivData.IsRefinement.isCellDecomposition_and_isFaceJordan` consumes.

Declarations:

* `Schoenflies.uIcc_union_uIcc`, `Schoenflies.uIcc_inter_uIcc` — a parameter interval cut at an
  interior point.
* `Schoenflies.subarc_image_union`, `Schoenflies.subarc_image_inter` — the two subarcs of a cut
  cover the arc and meet exactly at the cut point.
* `Schoenflies.firstHalf`, `Schoenflies.secondHalf` — the two halves of a drawn edge in the
  standard orientation, with their endpoint values, continuity, injectivity, images, meet and
  union.
* `Schoenflies.CellStructure.SubdivData.leftParam` / `rightParam` — the orientation of the drawn
  edge.
* `Schoenflies.CellStructure.SubdivData.realize` — the realization of the subdivided structure.
* `Schoenflies.CellStructure.SubdivData.isRefinement_realize` — it refines the given one.
* `Schoenflies.CellStructure.SubdivData.realize_isCellDecomposition_and_isFaceJordan` — the
  induction step of `lem:cellulation-invariants` over the first constructor, now constructed
  with all necessary data constructed here.
* `Schoenflies.CellStructure.SubdivData.skeletonSet_realize` — a subdivision does not move the
  realized 1-skeleton.
-/

open Set unitInterval
open scoped Graph

namespace Schoenflies

open Graph

/-! ### Cutting a parameter interval at an interior point -/

variable {a b t : ℝ}

/-- The two halves of a parameter interval cut at a point of it cover it. -/
theorem uIcc_union_uIcc (h : t ∈ uIcc a b) : uIcc a t ∪ uIcc t b = uIcc a b := by
  rcases le_total a b with hab | hab
  · rw [uIcc_of_le hab] at h ⊢
    rw [uIcc_of_le h.1, uIcc_of_le h.2, Icc_union_Icc_eq_Icc h.1 h.2]
  · rw [uIcc_of_ge hab] at h ⊢
    rw [uIcc_of_ge h.2, uIcc_of_ge h.1, union_comm, Icc_union_Icc_eq_Icc h.1 h.2]

/-- …and meet exactly at the cut point. -/
theorem uIcc_inter_uIcc (h : t ∈ uIcc a b) : uIcc a t ∩ uIcc t b = {t} := by
  rcases le_total a b with hab | hab
  · rw [uIcc_of_le hab] at h
    rw [uIcc_of_le h.1, uIcc_of_le h.2, Icc_inter_Icc_eq_singleton h.1 h.2]
  · rw [uIcc_of_ge hab] at h
    rw [uIcc_of_ge h.2, uIcc_of_ge h.1, inter_comm, Icc_inter_Icc_eq_singleton h.1 h.2]

/-- The far endpoint is not in the near half. -/
theorem right_notMem_uIcc_left (h : t ∈ uIcc a b) (hb : b ≠ t) : b ∉ uIcc a t := fun hmem =>
  hb (by
    have : b ∈ uIcc a t ∩ uIcc t b := ⟨hmem, right_mem_uIcc⟩
    rwa [uIcc_inter_uIcc h, mem_singleton_iff] at this)

/-- …and symmetrically. -/
theorem left_notMem_uIcc_right (h : t ∈ uIcc a b) (ha : a ≠ t) : a ∉ uIcc t b := fun hmem =>
  ha (by
    have : a ∈ uIcc a t ∩ uIcc t b := ⟨left_mem_uIcc, hmem⟩
    rwa [uIcc_inter_uIcc h, mem_singleton_iff] at this)

theorem uIcc_left_subset (h : t ∈ uIcc a b) : uIcc a t ⊆ uIcc a b :=
  uIcc_subset_uIcc left_mem_uIcc h

theorem uIcc_right_subset (h : t ∈ uIcc a b) : uIcc t b ⊆ uIcc a b :=
  uIcc_subset_uIcc h right_mem_uIcc

/-! ### The two subarcs of a cut -/

variable {f : ℝ → Plane}

/-- **The two subarcs of a cut cover the arc.** -/
theorem subarc_image_union (h : t ∈ uIcc a b) :
    subarc f a t '' I ∪ subarc f t b '' I = f '' uIcc a b := by
  rw [subarc_image, subarc_image, ← image_union, uIcc_union_uIcc h]

/-- **The two subarcs of a cut meet exactly at the cut point.** -/
theorem subarc_image_inter (hi : InjOn f (uIcc a b)) (h : t ∈ uIcc a b) :
    subarc f a t '' I ∩ subarc f t b '' I = {f t} := by
  rw [subarc_image, subarc_image, ← hi.image_inter (uIcc_left_subset h) (uIcc_right_subset h),
    uIcc_inter_uIcc h, image_singleton]

/-- **The closure of an open arc is the closed arc.** General; `Schoenflies/Subarc.lean` has the
two endpoint halves (`IsArcBetween.left_mem_closure_diff` and `…right_mem_closure_diff`) but not
this consequence, and every "closure of a new open edge" computation is this lemma. It belongs
next to those two if a second consumer appears. -/
theorem IsArcBetween.closure_diff_eq {A : Set Plane} {p q : Plane} (h : IsArcBetween A p q) :
    closure (A \ {p, q}) = A := by
  refine subset_antisymm (h.isArc.isClosed.closure_subset_iff.2 sdiff_subset) fun z hz => ?_
  by_cases hzp : z = p
  · exact hzp ▸ h.left_mem_closure_diff
  · by_cases hzq : z = q
    · exact hzq ▸ h.right_mem_closure_diff
    · exact subset_closure ⟨hz, by simp [hzp, hzq]⟩

/-- The three pieces an open arc is cut into put the arc back together. -/
theorem diff_pair_union_union {A : Set Plane} {p q : Plane} (hp : p ∈ A) (hq : q ∈ A) :
    A \ {p, q} ∪ {q} ∪ {p} = A := by
  ext z
  simp only [mem_union, mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]
  constructor
  · rintro ((⟨h, -, -⟩ | rfl) | rfl)
    exacts [h, hq, hp]
  · intro h
    by_cases h₁ : z = p
    · exact Or.inr h₁
    · by_cases h₂ : z = q
      · exact Or.inl (Or.inr h₂)
      · exact Or.inl (Or.inl ⟨h, h₁, h₂⟩)

/-! ### The two halves of a drawn edge

The special case `a = 0`, `b = 1` of the previous section, in the notation a consumer holding a
`Graph.IsDrawing` writes. -/

variable {β : Type*} {drawing : β → ℝ → Plane} {e : β}

theorem uIcc_zero_one : uIcc (0 : ℝ) 1 = I := uIcc_of_le zero_le_one

/-- The first half of a drawn edge, rescaled to `[0, 1]`. -/
def firstHalf (drawing : β → ℝ → Plane) (e : β) (t : ℝ) : ℝ → Plane := subarc (drawing e) 0 t

/-- The second half of a drawn edge, rescaled to `[0, 1]`. -/
def secondHalf (drawing : β → ℝ → Plane) (e : β) (t : ℝ) : ℝ → Plane := subarc (drawing e) t 1

theorem firstHalf_apply (s : ℝ) : firstHalf drawing e t s = drawing e (t * s) := by
  simp only [firstHalf, subarc, reparam]
  congr 1
  ring

theorem secondHalf_apply (s : ℝ) : secondHalf drawing e t s = drawing e (t + (1 - t) * s) := by
  simp only [secondHalf, subarc, reparam]
  congr 1
  ring

@[simp] theorem firstHalf_zero : firstHalf drawing e t 0 = drawing e 0 := subarc_zero

@[simp] theorem firstHalf_one : firstHalf drawing e t 1 = drawing e t := subarc_one

@[simp] theorem secondHalf_zero : secondHalf drawing e t 0 = drawing e t := subarc_zero

@[simp] theorem secondHalf_one : secondHalf drawing e t 1 = drawing e 1 := subarc_one

theorem continuousOn_firstHalf (hc : ContinuousOn (drawing e) I) (ht : t ∈ I) :
    ContinuousOn (firstHalf drawing e t) I := continuousOn_subarc hc zero_mem_I ht

theorem continuousOn_secondHalf (hc : ContinuousOn (drawing e) I) (ht : t ∈ I) :
    ContinuousOn (secondHalf drawing e t) I := continuousOn_subarc hc ht one_mem_I

theorem injOn_firstHalf (hi : InjOn (drawing e) I) (ht : t ∈ I) (h0 : t ≠ 0) :
    InjOn (firstHalf drawing e t) I :=
  injOn_subarc (hi.mono (uIcc_subset_I zero_mem_I ht)) (Ne.symm h0)

theorem injOn_secondHalf (hi : InjOn (drawing e) I) (ht : t ∈ I) (h1 : t ≠ 1) :
    InjOn (secondHalf drawing e t) I :=
  injOn_subarc (hi.mono (uIcc_subset_I ht one_mem_I)) h1

theorem image_firstHalf (ht : t ∈ I) :
    firstHalf drawing e t '' I = drawing e '' Icc 0 t := by
  rw [firstHalf, subarc_image, uIcc_of_le ht.1]

theorem image_secondHalf (ht : t ∈ I) :
    secondHalf drawing e t '' I = drawing e '' Icc t 1 := by
  rw [secondHalf, subarc_image, uIcc_of_le ht.2]

/-- **The two halves cover the drawn edge.** -/
theorem firstHalf_union_secondHalf (ht : t ∈ I) :
    firstHalf drawing e t '' I ∪ secondHalf drawing e t '' I = edgeArc drawing e := by
  rw [firstHalf, secondHalf, subarc_image_union (by rwa [uIcc_zero_one]), uIcc_zero_one, edgeArc]

/-- **The two halves meet exactly at the cut point.** -/
theorem firstHalf_inter_secondHalf (hi : InjOn (drawing e) I) (ht : t ∈ I) :
    firstHalf drawing e t '' I ∩ secondHalf drawing e t '' I = {drawing e t} := by
  rw [firstHalf, secondHalf,
    subarc_image_inter (by rwa [uIcc_zero_one]) (by rwa [uIcc_zero_one])]

/-- Each half is an arc between the corresponding endpoint and the cut point. -/
theorem isArcBetween_firstHalf (hc : ContinuousOn (drawing e) I) (hi : InjOn (drawing e) I)
    (ht : t ∈ I) (h0 : t ≠ 0) :
    IsArcBetween (firstHalf drawing e t '' I) (drawing e 0) (drawing e t) :=
  ⟨firstHalf drawing e t, continuousOn_firstHalf hc ht, injOn_firstHalf hi ht h0, rfl,
    firstHalf_zero, firstHalf_one⟩

theorem isArcBetween_secondHalf (hc : ContinuousOn (drawing e) I) (hi : InjOn (drawing e) I)
    (ht : t ∈ I) (h1 : t ≠ 1) :
    IsArcBetween (secondHalf drawing e t '' I) (drawing e t) (drawing e 1) :=
  ⟨secondHalf drawing e t, continuousOn_secondHalf hc ht, injOn_secondHalf hi ht h1, rfl,
    secondHalf_zero, secondHalf_one⟩

/-! ### The orientation of the drawn subdivided edge -/

namespace CellStructure

namespace SubdivData

variable {γ : Type*} {S : CellStructure γ} (d : S.SubdivData) (R : S.Realization)

/-- What the realization already knows about the subdivided edge: it is an edge of the drawn
skeleton. -/
theorem edge_mem_edgeSet_graph : d.edge ∈ E(R.graph) := by
  rw [Realization.edgeSet_graph]; exact d.edge_mem_edgeSet

theorem continuousOn_drawing_edge : ContinuousOn (R.drawing d.edge) I :=
  (R.isDrawing.edge_param (d.edge_mem_edgeSet_graph R)).1

theorem injOn_drawing_edge : InjOn (R.drawing d.edge) I :=
  (R.isDrawing.edge_param (d.edge_mem_edgeSet_graph R)).2.1

theorem isLink_drawn_edge : R.graph.IsLink d.edge (R.pos d.left) (R.pos d.right) :=
  d.isLink.map R.pos

open scoped Classical in
/-- **The orientation of the drawn subdivided edge**: the endpoint parameter, `0` or `1`, at
which `R.drawing d.edge` sits at `R.pos d.left`.

`IsDrawing.edge_param` fixes only the unordered pair of endpoint values, so this cannot be read
off the structure; it is decided by a case distinction, once, here. -/
noncomputable def leftParam : ℝ := if R.drawing d.edge 0 = R.pos d.left then 0 else 1

/-- The endpoint parameter at which the drawn subdivided edge sits at `R.pos d.right`. -/
noncomputable def rightParam : ℝ := 1 - d.leftParam R

theorem leftParam_eq_zero_or_one : d.leftParam R = 0 ∨ d.leftParam R = 1 := by
  unfold leftParam
  split_ifs
  exacts [Or.inl rfl, Or.inr rfl]

/-- **The two endpoint parameters land on the two endpoints.** The only lemma that looks inside
`leftParam`; everything downstream is orientation-free. -/
theorem drawing_params :
    R.drawing d.edge (d.leftParam R) = R.pos d.left ∧
      R.drawing d.edge (d.rightParam R) = R.pos d.right := by
  have hd := R.isDrawing.edge_param (d.edge_mem_edgeSet_graph R)
  rcases (d.isLink_drawn_edge R).eq_and_eq_or_eq_and_eq hd.2.2 with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have hL : d.leftParam R = 0 := if_pos h0.symm
    refine ⟨by rw [hL]; exact h0.symm, ?_⟩
    have hR : d.rightParam R = 1 := by rw [rightParam, hL]; ring
    rw [hR]; exact h1.symm
  · -- Here `R.pos d.left = R.drawing d.edge 1`; the other reading would collapse the two
    -- endpoint values, which injectivity forbids.
    have hne : ¬ (R.drawing d.edge 0 = R.pos d.left) := fun hcon =>
      zero_ne_one (hd.2.1 zero_mem_I one_mem_I (by rw [hcon, h0]))
    have hL : d.leftParam R = 1 := if_neg hne
    refine ⟨by rw [hL]; exact h0.symm, ?_⟩
    have hR : d.rightParam R = 0 := by rw [rightParam, hL]; ring
    rw [hR]; exact h1.symm

theorem drawing_leftParam : R.drawing d.edge (d.leftParam R) = R.pos d.left :=
  (d.drawing_params R).1

theorem drawing_rightParam : R.drawing d.edge (d.rightParam R) = R.pos d.right :=
  (d.drawing_params R).2

theorem leftParam_mem_I : d.leftParam R ∈ I := by
  rcases d.leftParam_eq_zero_or_one R with h | h <;> rw [h]
  exacts [zero_mem_I, one_mem_I]

theorem rightParam_mem_I : d.rightParam R ∈ I := by
  rcases d.leftParam_eq_zero_or_one R with h | h
  · rw [rightParam, h, sub_zero]; exact one_mem_I
  · rw [rightParam, h, sub_self]; exact zero_mem_I

/-- The two endpoint parameters span the whole parameter interval, in whichever order. -/
theorem uIcc_params : uIcc (d.leftParam R) (d.rightParam R) = I := by
  rcases d.leftParam_eq_zero_or_one R with h | h
  · rw [rightParam, h, sub_zero]; exact uIcc_zero_one
  · rw [rightParam, h, sub_self, uIcc_comm]; exact uIcc_zero_one

theorem leftParam_ne (ht : t ∈ Ioo (0 : ℝ) 1) : d.leftParam R ≠ t := by
  rcases d.leftParam_eq_zero_or_one R with h | h <;> rw [h]
  exacts [ht.1.ne, ht.2.ne']

theorem rightParam_ne (ht : t ∈ Ioo (0 : ℝ) 1) : d.rightParam R ≠ t := by
  rcases d.leftParam_eq_zero_or_one R with h | h
  · rw [rightParam, h, sub_zero]; exact ht.2.ne'
  · rw [rightParam, h, sub_self]; exact ht.1.ne

theorem mem_uIcc_params (ht : t ∈ Ioo (0 : ℝ) 1) : t ∈ uIcc (d.leftParam R) (d.rightParam R) := by
  rw [d.uIcc_params R]; exact Ioo_subset_Icc_self ht

/-- **An interior point of a drawn edge is not a vertex.** The one geometric fact the
construction needs that is not simply read off a field, and the reason `SubdivData.realize`
needs no side condition. -/
theorem newPos_notMem_vertexSet (ht : t ∈ Ioo (0 : ℝ) 1) :
    R.drawing d.edge t ∉ V(R.graph) := by
  intro hmem
  have harc : R.drawing d.edge t ∈ edgeArc R.drawing d.edge :=
    ⟨t, Ioo_subset_Icc_self ht, rfl⟩
  have hinj := d.injOn_drawing_edge R
  rcases R.isDrawing.vertex_mem_edgeArc (d.isLink_drawn_edge R) hmem harc with h | h
  · exact d.leftParam_ne R ht
      (hinj (d.leftParam_mem_I R) (Ioo_subset_Icc_self ht) ((d.drawing_leftParam R).trans h.symm))
  · exact d.rightParam_ne R ht
      (hinj (d.rightParam_mem_I R) (Ioo_subset_Icc_self ht)
        ((d.drawing_rightParam R).trans h.symm))

theorem newPos_ne_pos (ht : t ∈ Ioo (0 : ℝ) 1) {v : γ} (hv : v ∈ V(S.skel)) :
    R.drawing d.edge t ≠ R.pos v := fun h =>
  d.newPos_notMem_vertexSet R ht (by rw [h, Realization.vertexSet_graph]; exact ⟨v, hv, rfl⟩)

/-! ### Freshness of the three new names, in the forms used below -/

theorem newVertex_notMem_vertexSet : d.newVertex ∉ V(S.skel) := fun h =>
  d.newVertex_notMem (S.mem_cells_of_mem_vertexSet h)

theorem ne_newVertex_of_mem_cells {z : γ} (hz : z ∈ S.cells) : z ≠ d.newVertex := fun h =>
  d.newVertex_notMem (h ▸ hz)

theorem ne_newEdge₁_of_mem_cells {z : γ} (hz : z ∈ S.cells) : z ≠ d.newEdge₁ := fun h =>
  d.newEdge₁_notMem (h ▸ hz)

theorem ne_newEdge₂_of_mem_cells {z : γ} (hz : z ∈ S.cells) : z ≠ d.newEdge₂ := fun h =>
  d.newEdge₂_notMem (h ▸ hz)

theorem newEdge₁_ne_edge : d.newEdge₁ ≠ d.edge := fun h =>
  d.newEdge₁_notMem (h ▸ d.edge_mem_cells)

theorem newEdge₂_ne_edge : d.newEdge₂ ≠ d.edge := fun h =>
  d.newEdge₂_notMem (h ▸ d.edge_mem_cells)

/-! ### The links of the subdivided skeleton -/

theorem isLink_newEdge₁ : d.skeleton.IsLink d.newEdge₁ d.left d.newVertex :=
  d.skeleton_isLink.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))

theorem isLink_newEdge₂ : d.skeleton.IsLink d.newEdge₂ d.newVertex d.right :=
  d.skeleton_isLink.2 (Or.inr (Or.inr ⟨rfl, rfl⟩))

/-- An old edge other than the subdivided one keeps its ends. -/
theorem skeleton_isLink_of_old {f x y : γ} (hfe : f ≠ d.edge) (h : S.skel.IsLink f x y) :
    d.skeleton.IsLink f x y :=
  d.skeleton_isLink.2 (Or.inl ⟨h, hfe,
    fun hc => d.newEdge₁_notMem_edgeSet (hc ▸ h.edge_mem),
    fun hc => d.newEdge₂_notMem_edgeSet (hc ▸ h.edge_mem)⟩)

/-- …and gains none: for an old edge the two skeleta have the same links. -/
theorem skeleton_isLink_old_iff {f x y : γ} (hf : f ∈ E(S.skel)) (hfe : f ≠ d.edge) :
    d.skeleton.IsLink f x y ↔ S.skel.IsLink f x y := by
  refine ⟨fun h => ?_, d.skeleton_isLink_of_old hfe⟩
  rcases d.skeleton_isLink.1 h with ⟨h, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact h
  · exact absurd hf d.newEdge₁_notMem_edgeSet
  · exact absurd hf d.newEdge₂_notMem_edgeSet

/-! ### The realization of the subdivided structure -/

open scoped Classical in
/-- The positions after the subdivision: the new 0-cell goes to the point of the drawn edge at
parameter `t`, and every old 0-cell stays where it was. -/
noncomputable def realizePos (d : S.SubdivData) (R : S.Realization) (t : ℝ) : γ → Plane :=
  fun z => if z = d.newVertex then R.drawing d.edge t else R.pos z

open scoped Classical in
/-- The parametrizations after the subdivision: the two new 1-cells are drawn by the two halves
of the old parametrization, cut at `t` and rescaled to `[0, 1]`; every old 1-cell keeps its own.

`d.newEdge₁` runs from `d.left`, so the half that draws it starts at `d.leftParam R`, which is
`0` or `1` according to the orientation of the old parametrization. -/
noncomputable def realizeDrawing (d : S.SubdivData) (R : S.Realization) (t : ℝ) : γ → ℝ → Plane :=
  fun f =>
    if f = d.newEdge₁ then subarc (R.drawing d.edge) (d.leftParam R) t
    else if f = d.newEdge₂ then subarc (R.drawing d.edge) t (d.rightParam R)
    else R.drawing f

open scoped Classical in
/-- The open cells after the subdivision: the new 0-cell is the new point, each new open 1-cell
is its half arc without its two endpoints, and every surviving cell is unchanged. -/
noncomputable def realizeCell (d : S.SubdivData) (R : S.Realization) (t : ℝ) : γ → Set Plane :=
  fun c =>
    if c = d.newVertex then {R.drawing d.edge t}
    else if c = d.newEdge₁ then
      R.drawing d.edge '' uIcc (d.leftParam R) t \ {R.pos d.left, R.drawing d.edge t}
    else if c = d.newEdge₂ then
      R.drawing d.edge '' uIcc t (d.rightParam R) \ {R.drawing d.edge t, R.pos d.right}
    else R.cell c

/-- The drawn skeleton after the subdivision. -/
noncomputable def realizeGraph (d : S.SubdivData) (R : S.Realization) (t : ℝ) : Graph Plane γ :=
  d.skeleton.map (d.realizePos R t)

variable {d R}

@[simp] theorem realizePos_newVertex : d.realizePos R t d.newVertex = R.drawing d.edge t :=
  if_pos rfl

theorem realizePos_of_ne {z : γ} (h : z ≠ d.newVertex) : d.realizePos R t z = R.pos z := if_neg h

theorem realizePos_of_mem_cells {z : γ} (h : z ∈ S.cells) : d.realizePos R t z = R.pos z :=
  realizePos_of_ne (d.ne_newVertex_of_mem_cells h)

theorem realizePos_of_mem_vertexSet {z : γ} (h : z ∈ V(S.skel)) : d.realizePos R t z = R.pos z :=
  realizePos_of_mem_cells (S.mem_cells_of_mem_vertexSet h)

@[simp] theorem realizeDrawing_newEdge₁ :
    d.realizeDrawing R t d.newEdge₁ = subarc (R.drawing d.edge) (d.leftParam R) t := if_pos rfl

@[simp] theorem realizeDrawing_newEdge₂ :
    d.realizeDrawing R t d.newEdge₂ = subarc (R.drawing d.edge) t (d.rightParam R) := by
  rw [realizeDrawing, if_neg d.newEdge_ne.symm, if_pos rfl]

theorem realizeDrawing_of_ne {f : γ} (h₁ : f ≠ d.newEdge₁) (h₂ : f ≠ d.newEdge₂) :
    d.realizeDrawing R t f = R.drawing f := by rw [realizeDrawing, if_neg h₁, if_neg h₂]

theorem realizeDrawing_of_mem_cells {f : γ} (h : f ∈ S.cells) :
    d.realizeDrawing R t f = R.drawing f :=
  realizeDrawing_of_ne (d.ne_newEdge₁_of_mem_cells h) (d.ne_newEdge₂_of_mem_cells h)

@[simp] theorem realizeCell_newVertex : d.realizeCell R t d.newVertex = {R.drawing d.edge t} :=
  if_pos rfl

@[simp] theorem realizeCell_newEdge₁ : d.realizeCell R t d.newEdge₁ =
    R.drawing d.edge '' uIcc (d.leftParam R) t \ {R.pos d.left, R.drawing d.edge t} := by
  rw [realizeCell, if_neg d.newVertex_ne₁.symm, if_pos rfl]

@[simp] theorem realizeCell_newEdge₂ : d.realizeCell R t d.newEdge₂ =
    R.drawing d.edge '' uIcc t (d.rightParam R) \ {R.drawing d.edge t, R.pos d.right} := by
  rw [realizeCell, if_neg d.newVertex_ne₂.symm, if_neg d.newEdge_ne.symm, if_pos rfl]

theorem realizeCell_of_mem_cells {c : γ} (h : c ∈ S.cells) : d.realizeCell R t c = R.cell c := by
  rw [realizeCell, if_neg (d.ne_newVertex_of_mem_cells h), if_neg (d.ne_newEdge₁_of_mem_cells h),
    if_neg (d.ne_newEdge₂_of_mem_cells h)]

/-! ### The two half arcs -/

theorem edgeArc_newEdge₁ : edgeArc (d.realizeDrawing R t) d.newEdge₁ =
    R.drawing d.edge '' uIcc (d.leftParam R) t := by
  rw [edgeArc, realizeDrawing_newEdge₁, subarc_image]

theorem edgeArc_newEdge₂ : edgeArc (d.realizeDrawing R t) d.newEdge₂ =
    R.drawing d.edge '' uIcc t (d.rightParam R) := by
  rw [edgeArc, realizeDrawing_newEdge₂, subarc_image]

theorem edgeArc_of_ne {f : γ} (h₁ : f ≠ d.newEdge₁) (h₂ : f ≠ d.newEdge₂) :
    edgeArc (d.realizeDrawing R t) f = edgeArc R.drawing f := by
  rw [edgeArc, edgeArc, realizeDrawing_of_ne h₁ h₂]

/-! ### The two cell-shape fields of a realization -/

/-- Every 0-cell of the subdivided structure is realized by its point. -/
theorem cell_vertex_realize ⦃v : γ⦄ (hv : v ∈ V(d.skeleton)) :
    d.realizeCell R t v = {d.realizePos R t v} := by
  rw [d.skeleton_vertexSet, mem_insert_iff] at hv
  rcases hv with rfl | hv
  · rw [realizeCell_newVertex, realizePos_newVertex]
  · rw [realizeCell_of_mem_cells (S.mem_cells_of_mem_vertexSet hv),
      realizePos_of_mem_vertexSet hv, R.cell_vertex hv]

/-- Every 1-cell of the subdivided structure is realized by its open arc. -/
theorem cell_edge_realize ⦃g x y : γ⦄ (hl : d.skeleton.IsLink g x y) :
    d.realizeCell R t g =
      edgeArc (d.realizeDrawing R t) g \ {d.realizePos R t x, d.realizePos R t y} := by
  rcases d.skeleton_isLink.1 hl with ⟨hlS, -, hg₁, hg₂⟩ | ⟨rfl, hs⟩ | ⟨rfl, hs⟩
  · rw [realizeCell_of_mem_cells (S.mem_cells_of_mem_edgeSet hlS.edge_mem),
      edgeArc_of_ne hg₁ hg₂, realizePos_of_mem_vertexSet hlS.left_mem,
      realizePos_of_mem_vertexSet hlS.right_mem, R.cell_edge hlS]
  · rw [realizeCell_newEdge₁, edgeArc_newEdge₁]
    rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [realizePos_of_mem_vertexSet d.isLink.left_mem, realizePos_newVertex]
    · rw [realizePos_of_mem_vertexSet d.isLink.left_mem, realizePos_newVertex, pair_comm]
  · rw [realizeCell_newEdge₂, edgeArc_newEdge₂]
    rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [realizePos_of_mem_vertexSet d.isLink.right_mem, realizePos_newVertex]
    · rw [realizePos_of_mem_vertexSet d.isLink.right_mem, realizePos_newVertex, pair_comm]

section

variable (ht : t ∈ Ioo (0 : ℝ) 1)
include ht

/-- Distinct 0-cells of the subdivided structure sit at distinct points: the new one is an
interior point of a drawn edge, so it is none of the old ones. -/
theorem injOn_realizePos : InjOn (d.realizePos R t) V(d.skeleton) := by
  intro p hp q hq hpq
  rw [d.skeleton_vertexSet, mem_insert_iff] at hp hq
  rcases hp with rfl | hp
  · rcases hq with rfl | hq
    · rfl
    · rw [realizePos_newVertex, realizePos_of_mem_vertexSet hq] at hpq
      exact absurd hpq (d.newPos_ne_pos R ht hq)
  · rcases hq with rfl | hq
    · rw [realizePos_of_mem_vertexSet hp, realizePos_newVertex] at hpq
      exact absurd hpq.symm (d.newPos_ne_pos R ht hp)
    · rw [realizePos_of_mem_vertexSet hp, realizePos_of_mem_vertexSet hq] at hpq
      exact R.injOn_pos hp hq hpq

theorem edgeArc_newEdge₁_subset :
    edgeArc (d.realizeDrawing R t) d.newEdge₁ ⊆ edgeArc R.drawing d.edge := by
  rw [edgeArc_newEdge₁, edgeArc]
  exact image_mono ((uIcc_left_subset (d.mem_uIcc_params R ht)).trans (d.uIcc_params R).subset)

theorem edgeArc_newEdge₂_subset :
    edgeArc (d.realizeDrawing R t) d.newEdge₂ ⊆ edgeArc R.drawing d.edge := by
  rw [edgeArc_newEdge₂, edgeArc]
  exact image_mono ((uIcc_right_subset (d.mem_uIcc_params R ht)).trans (d.uIcc_params R).subset)

/-- **The two new arcs cover the old one.** -/
theorem edgeArc_new_union : edgeArc (d.realizeDrawing R t) d.newEdge₁ ∪
    edgeArc (d.realizeDrawing R t) d.newEdge₂ = edgeArc R.drawing d.edge := by
  rw [edgeArc_newEdge₁, edgeArc_newEdge₂, ← image_union,
    uIcc_union_uIcc (d.mem_uIcc_params R ht), d.uIcc_params R, edgeArc]

/-- **The two new arcs meet exactly at the new point.** -/
theorem edgeArc_new_inter : edgeArc (d.realizeDrawing R t) d.newEdge₁ ∩
    edgeArc (d.realizeDrawing R t) d.newEdge₂ = {R.drawing d.edge t} := by
  rw [edgeArc_newEdge₁, edgeArc_newEdge₂,
    ← (d.injOn_drawing_edge R).mono (d.uIcc_params R).subset |>.image_inter
      (uIcc_left_subset (d.mem_uIcc_params R ht)) (uIcc_right_subset (d.mem_uIcc_params R ht)),
    uIcc_inter_uIcc (d.mem_uIcc_params R ht), image_singleton]

omit ht in
theorem posLeft_mem_edgeArc_newEdge₁ :
    R.pos d.left ∈ edgeArc (d.realizeDrawing R t) d.newEdge₁ := by
  rw [edgeArc_newEdge₁, ← d.drawing_leftParam R]
  exact ⟨_, left_mem_uIcc, rfl⟩

omit ht in
theorem posRight_mem_edgeArc_newEdge₂ :
    R.pos d.right ∈ edgeArc (d.realizeDrawing R t) d.newEdge₂ := by
  rw [edgeArc_newEdge₂, ← d.drawing_rightParam R]
  exact ⟨_, right_mem_uIcc, rfl⟩

omit ht in
theorem newPos_mem_edgeArc_newEdge₁ :
    R.drawing d.edge t ∈ edgeArc (d.realizeDrawing R t) d.newEdge₁ := by
  rw [edgeArc_newEdge₁]; exact ⟨t, right_mem_uIcc, rfl⟩

omit ht in
theorem newPos_mem_edgeArc_newEdge₂ :
    R.drawing d.edge t ∈ edgeArc (d.realizeDrawing R t) d.newEdge₂ := by
  rw [edgeArc_newEdge₂]; exact ⟨t, left_mem_uIcc, rfl⟩

/-- The far endpoint of the old edge misses the near half. -/
theorem posRight_notMem_edgeArc_newEdge₁ :
    R.pos d.right ∉ edgeArc (d.realizeDrawing R t) d.newEdge₁ := by
  rw [edgeArc_newEdge₁, ← d.drawing_rightParam R]
  rintro ⟨s, hs, hseq⟩
  have hsI : s ∈ I :=
    ((uIcc_left_subset (d.mem_uIcc_params R ht)).trans (d.uIcc_params R).subset) hs
  have : s = d.rightParam R := d.injOn_drawing_edge R hsI (d.rightParam_mem_I R) hseq
  exact right_notMem_uIcc_left (d.mem_uIcc_params R ht) (d.rightParam_ne R ht) (this ▸ hs)

theorem posLeft_notMem_edgeArc_newEdge₂ :
    R.pos d.left ∉ edgeArc (d.realizeDrawing R t) d.newEdge₂ := by
  rw [edgeArc_newEdge₂, ← d.drawing_leftParam R]
  rintro ⟨s, hs, hseq⟩
  have hsI : s ∈ I :=
    ((uIcc_right_subset (d.mem_uIcc_params R ht)).trans (d.uIcc_params R).subset) hs
  have : s = d.leftParam R := d.injOn_drawing_edge R hsI (d.leftParam_mem_I R) hseq
  exact left_notMem_uIcc_right (d.mem_uIcc_params R ht) (d.leftParam_ne R ht) (this ▸ hs)

/-- The new point lies on no old edge but the subdivided one. -/
theorem newPos_notMem_edgeArc_of_ne {f : γ} (hf : f ∈ E(S.skel)) (hfe : f ≠ d.edge) :
    R.drawing d.edge t ∉ edgeArc R.drawing f := fun hva =>
  d.newPos_notMem_vertexSet R ht
    (R.isDrawing.arcs_meet_at_vertex (d.edge_mem_edgeSet_graph R)
      (by rw [edgeSet_map]; exact hf) (Ne.symm hfe)
      ⟨t, Ioo_subset_Icc_self ht, rfl⟩ hva)

/-! ### The subdivided drawn skeleton -/

omit ht in
theorem realizeGraph_edgeSet : E(d.realizeGraph R t) = E(d.skeleton) := edgeSet_map _ _

omit ht in
theorem realizePos_image_vertexSet : d.realizePos R t '' V(S.skel) = R.pos '' V(S.skel) :=
  image_congr fun _ hv => realizePos_of_mem_vertexSet hv

omit ht in
theorem realizeGraph_vertexSet :
    V(d.realizeGraph R t) = insert (R.drawing d.edge t) V(R.graph) := by
  rw [realizeGraph, vertexSet_map, d.skeleton_vertexSet, image_insert_eq, realizePos_newVertex,
    realizePos_image_vertexSet, Realization.vertexSet_graph]

omit ht in
theorem mem_realizeGraph_vertexSet_of_mem {p : Plane} (hp : p ∈ V(R.graph)) :
    p ∈ V(d.realizeGraph R t) := by
  rw [realizeGraph_vertexSet]; exact mem_insert_of_mem _ hp

omit ht in
/-- An edge of the subdivided drawn skeleton that is neither new is an old edge, and not the
subdivided one. -/
theorem mem_edgeSet_skel_of_ne {f : γ} (hf : f ∈ E(d.realizeGraph R t))
    (h₁ : f ≠ d.newEdge₁) (h₂ : f ≠ d.newEdge₂) : f ∈ E(S.skel) ∧ f ≠ d.edge := by
  rw [realizeGraph_edgeSet, d.skeleton_edgeSet] at hf
  simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff] at hf
  rcases hf with rfl | rfl | h
  exacts [absurd rfl h₁, absurd rfl h₂, h]

omit ht in
/-- For an old edge the two drawn skeleta have the same links. -/
theorem realizeGraph_isLink_old {f : γ} {x y : Plane} (hf : f ∈ E(S.skel)) (hfe : f ≠ d.edge) :
    (d.realizeGraph R t).IsLink f x y ↔ R.graph.IsLink f x y := by
  constructor
  · rintro ⟨p, q, hpq, rfl, rfl⟩
    rw [d.skeleton_isLink_old_iff hf hfe] at hpq
    rw [realizePos_of_mem_vertexSet hpq.left_mem, realizePos_of_mem_vertexSet hpq.right_mem]
    exact hpq.map R.pos
  · rintro ⟨p, q, hpq, rfl, rfl⟩
    exact ⟨p, q, d.skeleton_isLink_of_old hfe hpq,
      realizePos_of_mem_vertexSet hpq.left_mem, realizePos_of_mem_vertexSet hpq.right_mem⟩

omit ht in
theorem realizeGraph_inc_old {f : γ} {p : Plane} (hf : f ∈ E(S.skel)) (hfe : f ≠ d.edge) :
    (d.realizeGraph R t).Inc f p ↔ R.graph.Inc f p :=
  exists_congr fun _ => realizeGraph_isLink_old hf hfe

omit ht in
theorem realizeGraph_isLink_newEdge₁ :
    (d.realizeGraph R t).IsLink d.newEdge₁ (R.pos d.left) (R.drawing d.edge t) := by
  have h := d.isLink_newEdge₁.map (d.realizePos R t)
  rwa [realizePos_of_mem_vertexSet d.isLink.left_mem, realizePos_newVertex] at h

omit ht in
theorem realizeGraph_isLink_newEdge₂ :
    (d.realizeGraph R t).IsLink d.newEdge₂ (R.drawing d.edge t) (R.pos d.right) := by
  have h := d.isLink_newEdge₂.map (d.realizePos R t)
  rwa [realizePos_of_mem_vertexSet d.isLink.right_mem, realizePos_newVertex] at h

/-- A vertex on the first new arc is one of its two ends. -/
theorem mem_edgeArc_newEdge₁_vertex {p : Plane} (hp : p ∈ V(d.realizeGraph R t))
    (hpa : p ∈ edgeArc (d.realizeDrawing R t) d.newEdge₁) :
    p = R.pos d.left ∨ p = R.drawing d.edge t := by
  rw [realizeGraph_vertexSet, mem_insert_iff] at hp
  rcases hp with rfl | hp
  · exact Or.inr rfl
  · rcases R.isDrawing.vertex_mem_edgeArc (d.isLink_drawn_edge R) hp
      (edgeArc_newEdge₁_subset ht hpa) with h | h
    · exact Or.inl h
    · exact absurd (h ▸ hpa) (posRight_notMem_edgeArc_newEdge₁ ht)

/-- A vertex on the second new arc is one of its two ends. -/
theorem mem_edgeArc_newEdge₂_vertex {p : Plane} (hp : p ∈ V(d.realizeGraph R t))
    (hpa : p ∈ edgeArc (d.realizeDrawing R t) d.newEdge₂) :
    p = R.drawing d.edge t ∨ p = R.pos d.right := by
  rw [realizeGraph_vertexSet, mem_insert_iff] at hp
  rcases hp with rfl | hp
  · exact Or.inl rfl
  · rcases R.isDrawing.vertex_mem_edgeArc (d.isLink_drawn_edge R) hp
      (edgeArc_newEdge₂_subset ht hpa) with h | h
    · exact absurd (h ▸ hpa) (posLeft_notMem_edgeArc_newEdge₂ ht)
    · exact Or.inr h

/-! ### Where two edges of the subdivided drawing meet -/

/-- The two new edges meet exactly at the new vertex. -/
theorem edge_inter_new_new {p : Plane}
    (hp₁ : p ∈ edgeArc (d.realizeDrawing R t) d.newEdge₁)
    (hp₂ : p ∈ edgeArc (d.realizeDrawing R t) d.newEdge₂) :
    p ∈ V(d.realizeGraph R t) ∧ (d.realizeGraph R t).Inc d.newEdge₁ p ∧
      (d.realizeGraph R t).Inc d.newEdge₂ p := by
  have hmem : p ∈ ({R.drawing d.edge t} : Set Plane) := by
    rw [← edgeArc_new_inter ht]; exact ⟨hp₁, hp₂⟩
  rw [mem_singleton_iff] at hmem
  subst hmem
  exact ⟨by rw [realizeGraph_vertexSet]; exact mem_insert _ _,
    (realizeGraph_isLink_newEdge₁).inc_right, (realizeGraph_isLink_newEdge₂).inc_left⟩

/-- The first new edge meets an old edge only at the position of `d.left`. -/
theorem edge_inter_newEdge₁_old {g : γ} (hg : g ∈ E(S.skel)) (hge : g ≠ d.edge) {p : Plane}
    (hp₁ : p ∈ edgeArc (d.realizeDrawing R t) d.newEdge₁)
    (hpg : p ∈ edgeArc (d.realizeDrawing R t) g) :
    p ∈ V(d.realizeGraph R t) ∧ (d.realizeGraph R t).Inc d.newEdge₁ p ∧
      (d.realizeGraph R t).Inc g p := by
  have hgc := S.mem_cells_of_mem_edgeSet hg
  rw [edgeArc_of_ne (d.ne_newEdge₁_of_mem_cells hgc) (d.ne_newEdge₂_of_mem_cells hgc)] at hpg
  obtain ⟨hpV, -, hpgInc⟩ := R.isDrawing.edge_inter (d.edge_mem_edgeSet_graph R)
    (by rw [edgeSet_map]; exact hg) (Ne.symm hge)
    (edgeArc_newEdge₁_subset ht hp₁) hpg
  rcases mem_edgeArc_newEdge₁_vertex ht (mem_realizeGraph_vertexSet_of_mem hpV) hp₁ with
    h | h
  · subst h
    exact ⟨mem_realizeGraph_vertexSet_of_mem hpV, (realizeGraph_isLink_newEdge₁).inc_left,
      (realizeGraph_inc_old hg hge).2 hpgInc⟩
  · exact absurd (h ▸ hpV) (d.newPos_notMem_vertexSet R ht)

/-- The second new edge meets an old edge only at the position of `d.right`. -/
theorem edge_inter_newEdge₂_old {g : γ} (hg : g ∈ E(S.skel)) (hge : g ≠ d.edge) {p : Plane}
    (hp₂ : p ∈ edgeArc (d.realizeDrawing R t) d.newEdge₂)
    (hpg : p ∈ edgeArc (d.realizeDrawing R t) g) :
    p ∈ V(d.realizeGraph R t) ∧ (d.realizeGraph R t).Inc d.newEdge₂ p ∧
      (d.realizeGraph R t).Inc g p := by
  have hgc := S.mem_cells_of_mem_edgeSet hg
  rw [edgeArc_of_ne (d.ne_newEdge₁_of_mem_cells hgc) (d.ne_newEdge₂_of_mem_cells hgc)] at hpg
  obtain ⟨hpV, -, hpgInc⟩ := R.isDrawing.edge_inter (d.edge_mem_edgeSet_graph R)
    (by rw [edgeSet_map]; exact hg) (Ne.symm hge)
    (edgeArc_newEdge₂_subset ht hp₂) hpg
  rcases mem_edgeArc_newEdge₂_vertex ht (mem_realizeGraph_vertexSet_of_mem hpV) hp₂ with
    h | h
  · exact absurd (h ▸ hpV) (d.newPos_notMem_vertexSet R ht)
  · subst h
    exact ⟨mem_realizeGraph_vertexSet_of_mem hpV,
      (realizeGraph_isLink_newEdge₂).inc_right, (realizeGraph_inc_old hg hge).2 hpgInc⟩

omit ht in
/-- Two old edges meet where they met before. -/
theorem edge_inter_old_old {f g : γ} (hf : f ∈ E(S.skel)) (hfe : f ≠ d.edge)
    (hg : g ∈ E(S.skel)) (hge : g ≠ d.edge) (hfg : f ≠ g) {p : Plane}
    (hpf : p ∈ edgeArc (d.realizeDrawing R t) f) (hpg : p ∈ edgeArc (d.realizeDrawing R t) g) :
    p ∈ V(d.realizeGraph R t) ∧ (d.realizeGraph R t).Inc f p ∧ (d.realizeGraph R t).Inc g p := by
  have hfc := S.mem_cells_of_mem_edgeSet hf
  have hgc := S.mem_cells_of_mem_edgeSet hg
  rw [edgeArc_of_ne (d.ne_newEdge₁_of_mem_cells hfc) (d.ne_newEdge₂_of_mem_cells hfc)] at hpf
  rw [edgeArc_of_ne (d.ne_newEdge₁_of_mem_cells hgc) (d.ne_newEdge₂_of_mem_cells hgc)] at hpg
  obtain ⟨hpV, h₁, h₂⟩ := R.isDrawing.edge_inter (by rw [edgeSet_map]; exact hf)
    (by rw [edgeSet_map]; exact hg) hfg hpf hpg
  exact ⟨mem_realizeGraph_vertexSet_of_mem hpV, (realizeGraph_inc_old hf hfe).2 h₁,
    (realizeGraph_inc_old hg hge).2 h₂⟩

/-! ### The subdivided drawing -/

/-- **The subdivided data really is a drawing.** -/
theorem isDrawing_realize : IsDrawing (d.realizeGraph R t) (d.realizeDrawing R t) where
  edge_param := by
    intro f hf
    rw [realizeGraph_edgeSet, d.skeleton_edgeSet] at hf
    simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff] at hf
    rcases hf with rfl | rfl | ⟨hfS, hfe⟩
    · rw [realizeDrawing_newEdge₁]
      refine ⟨continuousOn_subarc (d.continuousOn_drawing_edge R) (d.leftParam_mem_I R)
          (Ioo_subset_Icc_self ht),
        injOn_subarc ((d.injOn_drawing_edge R).mono
          (uIcc_subset_I (d.leftParam_mem_I R) (Ioo_subset_Icc_self ht))) (d.leftParam_ne R ht),
        ?_⟩
      rw [subarc_zero, subarc_one, d.drawing_leftParam R]
      exact realizeGraph_isLink_newEdge₁
    · rw [realizeDrawing_newEdge₂]
      refine ⟨continuousOn_subarc (d.continuousOn_drawing_edge R) (Ioo_subset_Icc_self ht)
          (d.rightParam_mem_I R),
        injOn_subarc ((d.injOn_drawing_edge R).mono
          (uIcc_subset_I (Ioo_subset_Icc_self ht) (d.rightParam_mem_I R)))
          (Ne.symm (d.rightParam_ne R ht)), ?_⟩
      rw [subarc_zero, subarc_one, d.drawing_rightParam R]
      exact realizeGraph_isLink_newEdge₂
    · have hfc := S.mem_cells_of_mem_edgeSet hfS
      rw [realizeDrawing_of_mem_cells hfc]
      have hd := R.isDrawing.edge_param
        (show f ∈ E(R.graph) by rw [Realization.edgeSet_graph]; exact hfS)
      exact ⟨hd.1, hd.2.1, (realizeGraph_isLink_old hfS hfe).2 hd.2.2⟩
  vertex_mem_edgeArc := by
    intro f x y v hl hv hva
    by_cases hf₁ : f = d.newEdge₁
    · subst hf₁
      rcases hl.eq_and_eq_or_eq_and_eq (realizeGraph_isLink_newEdge₁) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact mem_edgeArc_newEdge₁_vertex ht hv hva
      · exact (mem_edgeArc_newEdge₁_vertex ht hv hva).symm
    · by_cases hf₂ : f = d.newEdge₂
      · subst hf₂
        rcases hl.eq_and_eq_or_eq_and_eq (realizeGraph_isLink_newEdge₂) with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact mem_edgeArc_newEdge₂_vertex ht hv hva
        · exact (mem_edgeArc_newEdge₂_vertex ht hv hva).symm
      · obtain ⟨hfS, hfe⟩ := mem_edgeSet_skel_of_ne hl.edge_mem hf₁ hf₂
        rw [edgeArc_of_ne hf₁ hf₂] at hva
        rw [realizeGraph_isLink_old hfS hfe] at hl
        rw [realizeGraph_vertexSet, mem_insert_iff] at hv
        rcases hv with rfl | hv
        · exact absurd hva (newPos_notMem_edgeArc_of_ne ht hfS hfe)
        · exact R.isDrawing.vertex_mem_edgeArc hl hv hva
  edge_inter := by
    intro f g hf hg hfg p hpf hpg
    by_cases hf₁ : f = d.newEdge₁
    · subst hf₁
      by_cases hg₂ : g = d.newEdge₂
      · subst hg₂
        exact edge_inter_new_new ht hpf hpg
      · obtain ⟨hgS, hge⟩ := mem_edgeSet_skel_of_ne hg (Ne.symm hfg) hg₂
        exact edge_inter_newEdge₁_old ht hgS hge hpf hpg
    · by_cases hf₂ : f = d.newEdge₂
      · subst hf₂
        by_cases hg₁ : g = d.newEdge₁
        · subst hg₁
          obtain ⟨h₁, h₂, h₃⟩ := edge_inter_new_new ht hpg hpf
          exact ⟨h₁, h₃, h₂⟩
        · obtain ⟨hgS, hge⟩ := mem_edgeSet_skel_of_ne hg hg₁ (Ne.symm hfg)
          exact edge_inter_newEdge₂_old ht hgS hge hpf hpg
      · obtain ⟨hfS, hfe⟩ := mem_edgeSet_skel_of_ne hf hf₁ hf₂
        by_cases hg₁ : g = d.newEdge₁
        · subst hg₁
          obtain ⟨h₁, h₂, h₃⟩ := edge_inter_newEdge₁_old ht hfS hfe hpg hpf
          exact ⟨h₁, h₃, h₂⟩
        · by_cases hg₂ : g = d.newEdge₂
          · subst hg₂
            obtain ⟨h₁, h₂, h₃⟩ := edge_inter_newEdge₂_old ht hfS hfe hpg hpf
            exact ⟨h₁, h₃, h₂⟩
          · obtain ⟨hgS, hge⟩ := mem_edgeSet_skel_of_ne hg hg₁ hg₂
            exact edge_inter_old_old hfS hfe hgS hge hfg hpf hpg

/-! ### The two new open edges, as arcs -/

/-- The first new edge is drawn as an arc from the position of `d.left` to the new point. -/
theorem isArcBetween_newEdge₁ : IsArcBetween (edgeArc (d.realizeDrawing R t) d.newEdge₁)
    (R.pos d.left) (R.drawing d.edge t) := by
  rw [edgeArc_newEdge₁, ← d.drawing_leftParam R]
  exact isArcBetween_subarc_of_injOn_I (d.continuousOn_drawing_edge R) (d.injOn_drawing_edge R)
    (d.leftParam_mem_I R) (Ioo_subset_Icc_self ht) (d.leftParam_ne R ht)

/-- The second new edge is drawn as an arc from the new point to the position of `d.right`. -/
theorem isArcBetween_newEdge₂ : IsArcBetween (edgeArc (d.realizeDrawing R t) d.newEdge₂)
    (R.drawing d.edge t) (R.pos d.right) := by
  rw [edgeArc_newEdge₂, ← d.drawing_rightParam R]
  exact isArcBetween_subarc_of_injOn_I (d.continuousOn_drawing_edge R) (d.injOn_drawing_edge R)
    (Ioo_subset_Icc_self ht) (d.rightParam_mem_I R) (Ne.symm (d.rightParam_ne R ht))

end

/-! ### The realization of the subdivided structure -/

/-- **The realization of an edge subdivision.** The new 0-cell goes to the point of the drawn
edge at parameter `t`, the two new 1-cells are drawn by the two halves of that parametrization,
and every surviving cell is exactly where it was.

There is no geometric side condition: everything the construction needs is already carried by
`R`, and is extracted by the lemmas above rather than assumed. -/
noncomputable def realize (d : S.SubdivData) (R : S.Realization) (t : ℝ)
    (ht : t ∈ Ioo (0 : ℝ) 1) : (S.subdivideEdge d).Realization where
  pos := d.realizePos R t
  drawing := d.realizeDrawing R t
  injOn_pos := injOn_realizePos ht
  isDrawing := isDrawing_realize ht
  cell := d.realizeCell R t
  cell_vertex := cell_vertex_realize
  cell_edge := cell_edge_realize

variable (ht : t ∈ Ioo (0 : ℝ) 1)

@[simp] theorem realize_pos : (d.realize R t ht).pos = d.realizePos R t := rfl

@[simp] theorem realize_drawing : (d.realize R t ht).drawing = d.realizeDrawing R t := rfl

@[simp] theorem realize_cell : (d.realize R t ht).cell = d.realizeCell R t := rfl

include ht

/-! ### The realization refines the old one -/

theorem closure_realizeCell_newEdge₁ :
    closure (d.realizeCell R t d.newEdge₁) = edgeArc (d.realizeDrawing R t) d.newEdge₁ := by
  rw [realizeCell_newEdge₁, ← edgeArc_newEdge₁]
  exact (isArcBetween_newEdge₁ ht).closure_diff_eq

theorem closure_realizeCell_newEdge₂ :
    closure (d.realizeCell R t d.newEdge₂) = edgeArc (d.realizeDrawing R t) d.newEdge₂ := by
  rw [realizeCell_newEdge₂, ← edgeArc_newEdge₂]
  exact (isArcBetween_newEdge₂ ht).closure_diff_eq

/-- **The old open edge is cut into the two new open edges and the new 0-cell.** -/
theorem realizeCell_edge_eq : R.cell d.edge = d.realizeCell R t d.newEdge₁ ∪
    d.realizeCell R t d.newVertex ∪ d.realizeCell R t d.newEdge₂ := by
  rw [R.cell_edge d.isLink, realizeCell_newEdge₁, realizeCell_newVertex, realizeCell_newEdge₂,
    ← edgeArc_newEdge₁, ← edgeArc_newEdge₂, ← edgeArc_new_union ht]
  ext p
  simp only [mem_union, mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]
  constructor
  · rintro ⟨hp | hp, hL, hR⟩
    · by_cases hM : p = R.drawing d.edge t
      · exact Or.inl (Or.inr hM)
      · exact Or.inl (Or.inl ⟨hp, hL, hM⟩)
    · by_cases hM : p = R.drawing d.edge t
      · exact Or.inl (Or.inr hM)
      · exact Or.inr ⟨hp, hM, hR⟩
  · rintro ((⟨hp, hL, hM⟩ | rfl) | ⟨hp, hM, hR⟩)
    · exact ⟨Or.inl hp, hL, fun h => posRight_notMem_edgeArc_newEdge₁ ht (h ▸ hp)⟩
    · exact ⟨Or.inl newPos_mem_edgeArc_newEdge₁, d.newPos_ne_pos R ht d.isLink.left_mem,
        d.newPos_ne_pos R ht d.isLink.right_mem⟩
    · exact ⟨Or.inr hp, fun h => posLeft_notMem_edgeArc_newEdge₂ ht (h ▸ hp), hR⟩

theorem nonempty_realizeCell_newEdge₁ : (d.realizeCell R t d.newEdge₁).Nonempty := by
  rw [realizeCell_newEdge₁, ← edgeArc_newEdge₁]
  exact (isArcBetween_newEdge₁ ht).nonempty_diff

theorem nonempty_realizeCell_newEdge₂ : (d.realizeCell R t d.newEdge₂).Nonempty := by
  rw [realizeCell_newEdge₂, ← edgeArc_newEdge₂]
  exact (isArcBetween_newEdge₂ ht).nonempty_diff

omit ht in
theorem disjoint_newEdge₁_newVertex :
    Disjoint (d.realizeCell R t d.newEdge₁) (d.realizeCell R t d.newVertex) := by
  rw [realizeCell_newEdge₁, realizeCell_newVertex]
  exact disjoint_left.2 fun _ hp hq => hp.2 (Or.inr (mem_singleton_iff.1 hq))

omit ht in
theorem disjoint_newEdge₂_newVertex :
    Disjoint (d.realizeCell R t d.newEdge₂) (d.realizeCell R t d.newVertex) := by
  rw [realizeCell_newEdge₂, realizeCell_newVertex]
  exact disjoint_left.2 fun _ hp hq => hp.2 (Or.inl (mem_singleton_iff.1 hq))

theorem disjoint_newEdge₁_newEdge₂ :
    Disjoint (d.realizeCell R t d.newEdge₁) (d.realizeCell R t d.newEdge₂) := by
  refine disjoint_left.2 fun p hp hq => ?_
  rw [realizeCell_newEdge₁, ← edgeArc_newEdge₁] at hp
  rw [realizeCell_newEdge₂, ← edgeArc_newEdge₂] at hq
  have : p ∈ ({R.drawing d.edge t} : Set Plane) := by
    rw [← edgeArc_new_inter ht]; exact ⟨hp.1, hq.1⟩
  exact hp.2 (Or.inr (mem_singleton_iff.1 this))

/-- **The subdivided realization refines the given one** — every field of
`SubdivData.IsRefinement`. With `IsRefinement.isCellDecomposition_and_isFaceJordan` this hands a
consumer `IsCellDecomposition`, `IsFaceJordan` and `Refines` at the new stage. -/
theorem isRefinement_realize : d.IsRefinement R (d.realize R t ht) where
  cell_eq := fun _ hc _ => realizeCell_of_mem_cells hc
  cell_edge := realizeCell_edge_eq ht
  nonempty := by
    rintro c (rfl | rfl | rfl)
    · rw [realize_cell, realizeCell_newVertex]
      exact ⟨R.drawing d.edge t, rfl⟩
    · exact nonempty_realizeCell_newEdge₁ ht
    · exact nonempty_realizeCell_newEdge₂ ht
  disjoint := by
    rintro c τ (rfl | rfl | rfl) (rfl | rfl | rfl) hne
    · exact absurd rfl hne
    · exact (disjoint_newEdge₁_newVertex (t := t)).symm
    · exact (disjoint_newEdge₂_newVertex (t := t)).symm
    · exact disjoint_newEdge₁_newVertex
    · exact absurd rfl hne
    · exact disjoint_newEdge₁_newEdge₂ ht
    · exact disjoint_newEdge₂_newVertex
    · exact (disjoint_newEdge₁_newEdge₂ ht).symm
    · exact absurd rfl hne
  closure_newVertex := by
    simp only [realize_cell]
    rw [realizeCell_newVertex, closure_singleton]
  closure_newEdge₁ := by
    simp only [realize_cell]
    rw [closure_realizeCell_newEdge₁ ht, realizeCell_newVertex,
      R.cell_vertex d.isLink.left_mem, realizeCell_newEdge₁, ← edgeArc_newEdge₁]
    exact (diff_pair_union_union posLeft_mem_edgeArc_newEdge₁ newPos_mem_edgeArc_newEdge₁).symm
  closure_newEdge₂ := by
    simp only [realize_cell]
    rw [closure_realizeCell_newEdge₂ ht, realizeCell_newVertex,
      R.cell_vertex d.isLink.right_mem, realizeCell_newEdge₂, ← edgeArc_newEdge₂,
      pair_comm (R.drawing d.edge t) (R.pos d.right)]
    exact (diff_pair_union_union posRight_mem_edgeArc_newEdge₂ newPos_mem_edgeArc_newEdge₂).symm

/-- **The whole induction step over the first constructor, constructed.** One edge subdivision of
a realization satisfying (i) and (vii) produces a realization satisfying (i) and (vii) and
refining it, constructing the refined realization in the conclusion. -/
theorem realize_isCellDecomposition_and_isFaceJordan (hS : S.CombInvariants) {D : Set Plane}
    (h : R.IsCellDecomposition D) (hJ : R.IsFaceJordan) :
    (d.realize R t ht).IsCellDecomposition D ∧ (d.realize R t ht).IsFaceJordan ∧
      (d.realize R t ht).Refines R d.parent :=
  (isRefinement_realize ht).isCellDecomposition_and_isFaceJordan hS h hJ

/-! ### The subdivision does not move the skeleton

Cutting an edge in two adds a point that was already on the drawing and replaces one arc by two
whose union is that arc. So the realized 1-skeleton is literally the same set — which is what
lets a skeleton homeomorphism be transported across a subdivision without being rebuilt. -/

theorem pointSet_realize :
    pointSet (d.realizeGraph R t) (d.realizeDrawing R t) = pointSet R.graph R.drawing := by
  have hedge : (⋃ f ∈ E(R.graph), edgeArc R.drawing f) =
      edgeArc R.drawing d.edge ∪ ⋃ f ∈ E(S.skel) \ {d.edge}, edgeArc R.drawing f := by
    rw [← biUnion_insert, insert_sdiff_singleton,
      insert_eq_of_mem (show d.edge ∈ E(S.skel) from d.edge_mem_edgeSet), Realization.edgeSet_graph]
  have hnew : (⋃ f ∈ E(d.realizeGraph R t), edgeArc (d.realizeDrawing R t) f) =
      edgeArc R.drawing d.edge ∪ ⋃ f ∈ E(S.skel) \ {d.edge}, edgeArc R.drawing f := by
    rw [realizeGraph_edgeSet, d.skeleton_edgeSet, biUnion_insert, biUnion_insert,
      iUnion₂_congr (fun f (hf : f ∈ E(S.skel) \ {d.edge}) =>
        edgeArc_of_ne (d := d) (R := R) (t := t)
          (d.ne_newEdge₁_of_mem_cells (S.mem_cells_of_mem_edgeSet hf.1))
          (d.ne_newEdge₂_of_mem_cells (S.mem_cells_of_mem_edgeSet hf.1))),
      ← union_assoc, edgeArc_new_union ht]
  have hM : R.drawing d.edge t ∈ edgeArc R.drawing d.edge := ⟨t, Ioo_subset_Icc_self ht, rfl⟩
  rw [pointSet, pointSet, hnew, hedge, realizeGraph_vertexSet, insert_union,
    insert_eq_of_mem (mem_union_right _ (mem_union_left _ hM))]

/-- **An edge subdivision does not move the realized 1-skeleton.** -/
theorem skeletonSet_realize : (d.realize R t ht).skeletonSet = R.skeletonSet := pointSet_realize ht

end SubdivData

end CellStructure

end Schoenflies

end

