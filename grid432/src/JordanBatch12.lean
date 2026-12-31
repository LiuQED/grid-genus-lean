import JordanBatch01
import JordanBatch02
import JordanBatch03
import JordanBatch05
import JordanBatch06
import JordanBatch07
import JordanBatch11
import Mathlib.Geometry.Euclidean.Inversion.Basic

-- Schoenflies.InitialPair
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/







/-!
# The initial matched pair

The entry point of Part II (`prop:initial-pair`). `def:generated-structure` builds every later
stage from this one by two elementary operations, so the construction is exported as **data** —
one abstract `CellStructure`, two `Realization`s of it, and the `SkeletonHomeo` between them —
and not as an existentially packaged bundle. `Schoenflies.initial_pair` at the end is only a
restatement of the blueprint sentence; nothing should be consumed through it.

## The shape of the construction

The blueprint's `u : C → S` is taken as *data*, not produced inside the proof, because every
later stage uses the same `u`. `Schoenflies.IsSetHomeoOn` is the set-level form of it, and
`Schoenflies.exists_isSetHomeoOn_modelCurve` produces one from `lem:jordan-circle`.

The **target** side is completely explicit: six marked points on `S` (four corners, `u(a)` on
the top side and `u(b)` on the bottom side), seven straight edges. The **source** side is the
pushforward of the target's outer cycle along `w = u⁻¹`, plus the polygonal crosscut. That
asymmetry is deliberate: nothing about the six source arcs has to be proved, because `w` is
injective on `S` and each drawing condition transfers.

The nonadjacency hypothesis of `prop:initial-pair` is used in exactly one place,
`Schoenflies.openSegment_chord_supNorm_lt`: `u(a)` and `u(b)` lie on **opposite** sides, so
every interior point of the straight chord has sup norm `< 1`, hence lies in `Q°`.

## What is assumed

Exactly two hypotheses are carried, and only by the theorems that need them. Neither is a
restatement of anything proved here.

* `harc : ∀ A : Set Plane, IsArc A → IsConnected Aᶜ` — `thm:arc-complement`, the standing
  hypothesis of `thm:jordan` in this library. It is what produces `IsSeparating C`, hence the
  Jordan domain the crosscut runs in, and it is threaded into `thm:general-crosscut` in the
  form that theorem takes.
* `hcollars : Schoenflies.HasArcCollars (inside C) d.crossSet` — blueprint Lemma 1.8 (b) for
  the polygonal crosscut, the standing hypothesis of `lem:crosscut-at-most-two`. It is needed
  on the **source** side only: on the target side the chord is a straight segment, so
  `Schoenflies.hasArcCollars_segment` discharges it outright
  (`InitialData.hasArcCollarsTarget`).

## Blueprint

* `Schoenflies.IsSetHomeoOn`, `Schoenflies.exists_isSetHomeoOn_modelCurve` — `lem:jordan-circle`
  in the set-level form the gluing needs.
* `Schoenflies.InitialCell`, `Schoenflies.initSkel`, `Schoenflies.initOuter`,
  `Schoenflies.faceCells`, `Schoenflies.initBoundary`, `Schoenflies.initSub`,
  `Schoenflies.initialStructure` — the base cell structure the blueprint fixes right after
  `def:generated-structure` (tex 1590–1602): six boundary vertices, six outer edges, the
  crosscut edge, two 2-cells, and the stated base value of `≼_abs`.
* `Schoenflies.outerEdgeUniqueFace_initialStructure` — assertion (vi) of
  `lem:cellulation-invariants` for the base structure.
* `Schoenflies.HexData`, `Schoenflies.HexData.realization` — a realization of that record from
  six points and seven parametrizations, with the geometric side conditions isolated;
  `HexData.arcOf`, `HexData.arcOf_false_isArcBetween`, `HexData.arcOf_inter`,
  `HexData.outerSet_realization`, `HexData.nonboundary_eq`,
  `HexData.isConnected_nonboundary` are the `def:admissible-graph` clauses that follow.
* `Schoenflies.isTwoConnected_initSkel`, `Schoenflies.HexData.isTwoConnected_graph` — the
  2-connectivity clause of `def:admissible-graph`, proved once on the abstract graph and
  transported by `lem:combinatorial-invariance` (a).
* `Schoenflies.targetHex`, `Schoenflies.sourceHex` — the two realizations of
  `prop:initial-pair`.
* `Schoenflies.InitialData` — the data of an initial matched pair, with
  `InitialData.sourceRealization`, `InitialData.targetRealization` and
  `InitialData.skeletonHomeo` (the `g` of `def:matched-pair`: `u` on the outer cycle by
  `InitialData.skeletonHomeo_eq_u`, the parameter-matching homeomorphism `P → [u(a), u(b)]` on
  the crosscut by `InitialData.skeletonHomeo_cross`).
* `Schoenflies.InitialData.isCrosscut`, `.isCutPair`, `.source_cells_cover`,
  `.source_cell_isComponent`, `.source_closure_cell_inter` and their target counterparts —
  `thm:general-crosscut` applied on each side: the two abstract 2-cells are realized by the two
  sides of the crosscut, labelled by which arc of the outer cycle their closure meets.
* `Schoenflies.InitialData.exists_initialData`, `Schoenflies.initial_pair` —
  `prop:initial-pair`.
-/

open Metric Set Topology unitInterval
open scoped Graph

namespace Schoenflies

/-! ### Set-level homeomorphisms

`lem:jordan-circle` is stated in this library with subtype homeomorphisms `↥C ≃ₜ ↥modelCurve`.
Everything below needs `u` as a map of the plane restricted to `C`, because it has to be glued
to a map defined on the crosscut. `IsSetHomeoOn` is that shape, with the inverse supplied as
data — the same convention as `CellStructure.SkeletonHomeo`. -/

/-- `u` maps `X` homeomorphically onto `Y`, with inverse `w`. -/
structure IsSetHomeoOn (u w : Plane → Plane) (X Y : Set Plane) : Prop where
  /-- The map is continuous on its domain. -/
  continuousOn : ContinuousOn u X
  /-- The inverse is continuous on its domain. -/
  continuousOn_inv : ContinuousOn w Y
  /-- The map sends the domain into the codomain. -/
  mapsTo : MapsTo u X Y
  /-- The inverse sends the codomain into the domain. -/
  mapsTo_inv : MapsTo w Y X
  /-- The inverse undoes the map. -/
  leftInvOn : LeftInvOn w u X
  /-- The map undoes the inverse. -/
  rightInvOn : RightInvOn w u Y

namespace IsSetHomeoOn

variable {u w : Plane → Plane} {X Y : Set Plane}

/-- Running the homeomorphism backwards. -/
theorem symm (h : IsSetHomeoOn u w X Y) : IsSetHomeoOn w u Y X :=
  ⟨h.continuousOn_inv, h.continuousOn, h.mapsTo_inv, h.mapsTo, h.rightInvOn, h.leftInvOn⟩

theorem injOn (h : IsSetHomeoOn u w X Y) : InjOn u X := h.leftInvOn.injOn

theorem injOn_inv (h : IsSetHomeoOn u w X Y) : InjOn w Y := h.rightInvOn.injOn

theorem image_eq (h : IsSetHomeoOn u w X Y) : u '' X = Y :=
  Subset.antisymm (image_subset_iff.2 h.mapsTo) fun y hy =>
    ⟨w y, h.mapsTo_inv hy, h.rightInvOn hy⟩

theorem image_inv_eq (h : IsSetHomeoOn u w X Y) : w '' Y = X := h.symm.image_eq

/-- The image of a relatively open subset of the domain is relatively open in the codomain.
This is what makes the two open arcs of `prop:initial-pair` relatively open in `C`, hence able
to meet the countable dense set of strongly accessible points. -/
theorem image_isRelOpen (h : IsSetHomeoOn u w X Y) {U V : Set Plane} (hV : IsOpen V)
    (hU : U = V ∩ X) : ∃ W : Set Plane, IsOpen W ∧ u '' U = W ∩ Y := by
  obtain ⟨W, hWopen, hW⟩ := (_root_.continuousOn_iff'.1 h.continuousOn_inv) V hV
  refine ⟨W, hWopen, ?_⟩
  rw [hU, ← hW]
  ext y
  constructor
  · rintro ⟨x, ⟨hxV, hxX⟩, rfl⟩
    exact ⟨by rwa [mem_preimage, h.leftInvOn hxX], h.mapsTo hxX⟩
  · rintro ⟨hyw, hyY⟩
    exact ⟨w y, ⟨hyw, h.mapsTo_inv hyY⟩, h.rightInvOn hyY⟩

end IsSetHomeoOn

/-- **`lem:jordan-circle`, in set-level form.** A Jordan curve carries a homeomorphism onto the
model curve, presented as a pair of maps of the plane. -/
theorem exists_isSetHomeoOn_modelCurve {C : Set Plane} (hC : IsJordanCurve C) :
    ∃ u w : Plane → Plane, IsSetHomeoOn u w C modelCurve := by
  classical
  obtain ⟨h⟩ := hC.homeomorph_modelCurve
  refine ⟨fun p => if hp : p ∈ C then (h ⟨p, hp⟩ : Plane) else 0,
    fun q => if hq : q ∈ modelCurve then (h.symm ⟨q, hq⟩ : Plane) else 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    have : (C.restrict fun p => if hp : p ∈ C then (h ⟨p, hp⟩ : Plane) else 0) =
        fun p : ↥C => (h p : Plane) := by
      funext p; simp [Set.restrict, p.2]
    rw [this]
    exact continuous_subtype_val.comp h.continuous
  · rw [continuousOn_iff_continuous_restrict]
    have : (modelCurve.restrict fun q => if hq : q ∈ modelCurve then (h.symm ⟨q, hq⟩ : Plane)
        else 0) = fun q : ↥modelCurve => (h.symm q : Plane) := by
      funext q; simp [Set.restrict, q.2]
    rw [this]
    exact continuous_subtype_val.comp h.symm.continuous
  · intro p hp; simp only [dif_pos hp]; exact (h ⟨p, hp⟩).2
  · intro q hq; simp only [dif_pos hq]; exact (h.symm ⟨q, hq⟩).2
  · intro p hp
    have hmem : (h ⟨p, hp⟩ : Plane) ∈ modelCurve := (h ⟨p, hp⟩).2
    simp only [dif_pos hp, dif_pos hmem]
    have : (⟨(h ⟨p, hp⟩ : Plane), hmem⟩ : ↥modelCurve) = h ⟨p, hp⟩ := rfl
    rw [this, h.symm_apply_apply]
  · intro q hq
    have hmem : (h.symm ⟨q, hq⟩ : Plane) ∈ C := (h.symm ⟨q, hq⟩).2
    simp only [dif_pos hq, dif_pos hmem]
    have : (⟨(h.symm ⟨q, hq⟩ : Plane), hmem⟩ : ↥C) = h.symm ⟨q, hq⟩ := rfl
    rw [this, h.apply_symm_apply]

/-! ### The fifteen cells of the initial structure

The blueprint fixes the base value of `≼_abs` immediately after `def:generated-structure`
(tex 1590–1602). Its cells are the six boundary vertices — the four corner preimages together
with `a, b` —, the six open outer edges into which they divide `C`, the crosscut edge `P`, and
the two 2-cells `R₁, R₂`.

The six vertices are indexed **cyclically** by `Fin 6`, in the order they occur along `C`:

    vert 0 = u⁻¹(1,1)   vert 1 = a   vert 2 = u⁻¹(-1,1)
    vert 3 = u⁻¹(-1,-1) vert 4 = b   vert 5 = u⁻¹(1,-1)

so that `a` lies in the corner arc between corners `0` and `1` and `b` in the corner arc
between corners `2` and `3` — the nonadjacency of `prop:initial-pair`, here visible as
`vert 1` and `vert 4` being antipodal in `Fin 6`. `edge i` runs from `vert i` to `vert (i+1)`,
and `chord` from `vert 1` to `vert 4`.

The two boundary edge-paths from `a` to `b` are therefore `B₁ = [edge 1, edge 2, edge 3]`
(through the corners `2, 3`) and `B₂ = [edge 4, edge 5, edge 0]` (through the corners `5, 0`);
both contain corner vertices, as the blueprint observes. `face false` is `R₁` and `face true`
is `R₂`. -/

/-- A cell of the initial matched cell structure. -/
inductive InitialCell
  /-- One of the six boundary vertices, in cyclic order along `C`. -/
  | vert : Fin 6 → InitialCell
  /-- The outer edge from `vert i` to `vert (i + 1)`. -/
  | edge : Fin 6 → InitialCell
  /-- The crosscut edge, from `vert 1` to `vert 4`. -/
  | chord : InitialCell
  /-- One of the two 2-cells: `face false` is `R₁`, `face true` is `R₂`. -/
  | face : Bool → InitialCell
  /-- A spare name, belonging to no cell of the initial structure.

  The initial structure uses fifteen names; this constructor adds countably many more that it
  never uses. It is here for one reason: `thm:finite-transfer` needs `[Infinite γ]`, because an
  ear insertion consumes fresh cell names and on a finite name type the step is false. Without a
  spare supply the base case could not feed the recursion at all. Nothing below ever produces an
  `aux`, and no cell of `initialStructure` is one. -/
  | aux : ℕ → InitialCell
  deriving DecidableEq

namespace InitialCell

/-- The two ends of a cell, when it is an edge. Junk elsewhere; the graph below only ever
consults it on an edge name. -/
def ends : InitialCell → InitialCell × InitialCell
  | .edge i => (.vert i, .vert (i + 1))
  | .chord => (.vert 1, .vert 4)
  | c => (c, c)

/-- The six 0-cells. -/
def vertices : Set InitialCell := Set.range InitialCell.vert

/-- The seven 1-cells: six outer edges and the crosscut. -/
def edges : Set InitialCell := Set.range InitialCell.edge ∪ {InitialCell.chord}

/-- The six outer 1-cells. -/
def outerEdges : Set InitialCell := Set.range InitialCell.edge

/-- The two 2-cells. -/
def faces : Set InitialCell := Set.range InitialCell.face

theorem outerEdges_subset_edges : outerEdges ⊆ edges := Set.subset_union_left

theorem edge_mem_edges (i : Fin 6) : InitialCell.edge i ∈ edges := Or.inl ⟨i, rfl⟩

theorem chord_mem_edges : InitialCell.chord ∈ edges := Or.inr rfl

theorem vert_mem_vertices (i : Fin 6) : InitialCell.vert i ∈ vertices := ⟨i, rfl⟩

/-- Both ends of a 1-cell are 0-cells. -/
theorem ends_mem_vertices {e : InitialCell} (he : e ∈ edges) :
    e.ends.1 ∈ vertices ∧ e.ends.2 ∈ vertices := by
  rcases he with ⟨i, rfl⟩ | rfl
  · exact ⟨⟨i, rfl⟩, ⟨i + 1, rfl⟩⟩
  · exact ⟨⟨1, rfl⟩, ⟨4, rfl⟩⟩

theorem finite_vertices : vertices.Finite := Set.finite_range _

theorem finite_edges : edges.Finite := (Set.finite_range _).union (Set.finite_singleton _)

theorem finite_faces : faces.Finite := Set.finite_range _

theorem disjoint_vertices_edges : Disjoint vertices edges := by
  rw [Set.disjoint_left]
  rintro c ⟨i, rfl⟩ (⟨j, hj⟩ | hj) <;> exact absurd hj (by simp)

theorem disjoint_faces_vertices : Disjoint faces vertices := by
  rw [Set.disjoint_left]
  rintro c ⟨i, rfl⟩ ⟨j, hj⟩
  exact absurd hj (by simp)

theorem disjoint_faces_edges : Disjoint faces edges := by
  rw [Set.disjoint_left]
  rintro c ⟨i, rfl⟩ (⟨j, hj⟩ | hj) <;> exact absurd hj (by simp)

end InitialCell

/-- The abstract 1-skeleton of the initial structure: a hexagon with one long chord. -/
def initSkel : Graph InitialCell InitialCell where
  vertexSet := InitialCell.vertices
  edgeSet := InitialCell.edges
  IsLink e x y := e ∈ InitialCell.edges ∧
    ((x = e.ends.1 ∧ y = e.ends.2) ∨ (x = e.ends.2 ∧ y = e.ends.1))
  isLink_symm := by aesop (add simp symm_def)
  eq_or_eq_of_isLink_of_isLink := by aesop
  edge_mem_iff_exists_isLink := by aesop
  left_mem_of_isLink := by
    rintro e x y ⟨he, hxy | hxy⟩
    exacts [hxy.1 ▸ (InitialCell.ends_mem_vertices he).1,
      hxy.1 ▸ (InitialCell.ends_mem_vertices he).2]

/-- The distinguished outer cycle: the same hexagon without the chord. -/
def initOuter : Graph InitialCell InitialCell where
  vertexSet := InitialCell.vertices
  edgeSet := InitialCell.outerEdges
  IsLink e x y := e ∈ InitialCell.outerEdges ∧
    ((x = e.ends.1 ∧ y = e.ends.2) ∨ (x = e.ends.2 ∧ y = e.ends.1))
  isLink_symm := by aesop (add simp symm_def)
  eq_or_eq_of_isLink_of_isLink := by aesop
  edge_mem_iff_exists_isLink := by aesop
  left_mem_of_isLink := by
    rintro e x y ⟨he, hxy | hxy⟩
    exacts [hxy.1 ▸ (InitialCell.ends_mem_vertices (InitialCell.outerEdges_subset_edges he)).1,
      hxy.1 ▸ (InitialCell.ends_mem_vertices (InitialCell.outerEdges_subset_edges he)).2]

@[simp] theorem vertexSet_initSkel : V(initSkel) = InitialCell.vertices := rfl

@[simp] theorem edgeSet_initSkel : E(initSkel) = InitialCell.edges := rfl

@[simp] theorem vertexSet_initOuter : V(initOuter) = InitialCell.vertices := rfl

@[simp] theorem edgeSet_initOuter : E(initOuter) = InitialCell.outerEdges := rfl

theorem initSkel_isLink {e x y : InitialCell} :
    initSkel.IsLink e x y ↔ e ∈ InitialCell.edges ∧
      ((x = e.ends.1 ∧ y = e.ends.2) ∨ (x = e.ends.2 ∧ y = e.ends.1)) := Iff.rfl

theorem initSkel_isLink_ends {e : InitialCell} (he : e ∈ InitialCell.edges) :
    initSkel.IsLink e e.ends.1 e.ends.2 := ⟨he, Or.inl ⟨rfl, rfl⟩⟩

theorem initOuter_le_initSkel : initOuter ≤ initSkel :=
  ⟨subset_rfl, fun _ _ _ h => ⟨InitialCell.outerEdges_subset_edges h.1, h.2⟩⟩

/-- The cells lying on the closed boundary of a 2-cell: the vertices and edges of `Bᵢ`
together with the crosscut. `face false = R₁` is bounded by `B₁ ∪ P`, `face true = R₂` by
`B₂ ∪ P`. -/
def faceCells : Bool → Set InitialCell
  | false => {.vert 1, .vert 2, .vert 3, .vert 4, .edge 1, .edge 2, .edge 3, .chord}
  | true => {.vert 4, .vert 5, .vert 0, .vert 1, .edge 4, .edge 5, .edge 0, .chord}

/-- The cyclic boundary walk of each 2-cell, as a list of edge names. -/
def initBoundary : InitialCell → List InitialCell
  | .face false => [.edge 1, .edge 2, .edge 3, .chord]
  | .face true => [.edge 4, .edge 5, .edge 0, .chord]
  | _ => []

/-- The names that `initialStructure` declares to be cells: the six 0-cells, the seven 1-cells
and the two 2-cells. This is `initialStructure.cells` unfolded, written out here because
`initSub` is a field of `initialStructure` and cannot refer to it. -/
def cellNames : Set InitialCell :=
  InitialCell.vertices ∪ InitialCell.edges ∪ InitialCell.faces

theorem aux_notMem_cellNames (n : ℕ) : InitialCell.aux n ∉ cellNames := by
  rintro ((⟨i, hi⟩ | ⟨i, hi⟩ | hi) | ⟨k, hk⟩)
  · exact InitialCell.noConfusion hi
  · exact InitialCell.noConfusion hi
  · exact InitialCell.noConfusion hi
  · exact InitialCell.noConfusion hk

/-- **The base value of `≼_abs`** (tex 1590–1602): the reflexive pairs, the incidence of each
vertex with the edges it bounds, and, for `i = 1, 2`, the incidence of every vertex and edge of
`Bᵢ ∪ P` with `Rᵢ`. Nothing else.

The reflexive clause is restricted to `cellNames`. `≼_abs` must relate cells to cells —
`CellStructure.CombInvariants.sub_mem_left` and `.sub_mem_right` say so — and `InitialCell`
carries a spare supply of names beyond the fifteen cells, so unrestricted reflexivity would
relate a spare name to itself and make both false. -/
def initSub (c d : InitialCell) : Prop :=
  (c = d ∧ d ∈ cellNames) ∨ (d ∈ InitialCell.edges ∧ (c = d.ends.1 ∨ c = d.ends.2)) ∨
    (∃ k, d = .face k ∧ c ∈ faceCells k)

theorem initSub_refl {c : InitialCell} (hc : c ∈ cellNames) : initSub c c := Or.inl ⟨rfl, hc⟩

theorem initSub_ends {e : InitialCell} (he : e ∈ InitialCell.edges) :
    initSub e.ends.1 e ∧ initSub e.ends.2 e :=
  ⟨Or.inr (Or.inl ⟨he, Or.inl rfl⟩), Or.inr (Or.inl ⟨he, Or.inr rfl⟩)⟩

theorem initSub_face {k : Bool} {c : InitialCell} (h : c ∈ faceCells k) :
    initSub c (.face k) := Or.inr (Or.inr ⟨k, rfl, h⟩)

/-- **The abstract record of the initial matched cellulation.** -/
def initialStructure : CellStructure InitialCell where
  skel := initSkel
  faces := InitialCell.faces
  outerGraph := initOuter
  outerGraph_le := initOuter_le_initSkel
  boundary := initBoundary
  sub := initSub
  finite_vertexSet := InitialCell.finite_vertices
  finite_edgeSet := InitialCell.finite_edges
  finite_faces := InitialCell.finite_faces
  disjoint_vertexSet_edgeSet := InitialCell.disjoint_vertices_edges
  disjoint_faces_vertexSet := InitialCell.disjoint_faces_vertices
  disjoint_faces_edgeSet := InitialCell.disjoint_faces_edges

@[simp] theorem initialStructure_skel : initialStructure.skel = initSkel := rfl

@[simp] theorem initialStructure_sub : initialStructure.sub = initSub := rfl

@[simp] theorem initialStructure_faces : initialStructure.faces = InitialCell.faces := rfl

@[simp] theorem initialStructure_outerGraph : initialStructure.outerGraph = initOuter := rfl

/-- **Every outer edge is a subcell of exactly one 2-cell** — assertion (vi) of
`lem:cellulation-invariants` for the base structure, and the hypothesis of
`CellStructure.outerEdge_face_corresponds`. The edges of `B₁` bound `R₁` only and those of
`B₂` bound `R₂` only, which is the whole content. -/
theorem outerEdgeUniqueFace_initialStructure :
    CellStructure.OuterEdgeUniqueFace initialStructure := by
  rintro e ⟨i, rfl⟩
  -- an outer edge is a subcell of a 2-cell exactly when it is listed among its cells
  have hsub : ∀ k : Bool, initSub (InitialCell.edge i) (InitialCell.face k) ↔
      InitialCell.edge i ∈ faceCells k := by
    intro k
    refine ⟨?_, fun h => initSub_face h⟩
    rintro (h | ⟨h, -⟩ | ⟨l, hl, hmem⟩)
    · exact absurd h (by simp)
    · exact absurd h (by simp [InitialCell.edges])
    · cases hl; exact hmem
  refine ⟨.face (![true, false, false, false, true, true] i), ⟨⟨_, rfl⟩, ?_⟩, ?_⟩
  · rw [initialStructure_sub, hsub]
    fin_cases i <;> simp [faceCells]
  · rintro T ⟨⟨k, rfl⟩, hT⟩
    rw [initialStructure_sub, hsub] at hT
    have : k = ![true, false, false, false, true, true] i := by
      fin_cases i <;> cases k <;> simp_all [faceCells]
    rw [this]

/-! ### A realization of the initial structure, from six points and seven parametrizations

Both realizations of `prop:initial-pair` have the same shape: six points in cyclic position,
six parametrized arcs joining consecutive ones, and one chord from the second point to the
fifth. `HexData` bundles that shape together with the three geometric side conditions a plane
drawing needs, and `HexData.realization` turns it into a `CellStructure.Realization` of
`initialStructure`. Building it once means the square side and the curve side are checked
against the same list.

The pairwise-meeting conditions are stated in the weakest usable form: two outer arcs meet
only in points that are ends of both, and the chord meets each outer arc only in its own two
ends. Everything `IsDrawing` asks for follows, including "an arc contains no vertex but its
own two ends", which is *derived* rather than assumed (`HexData.mem_outer_iff`). -/

/-- The geometric data of one realization of `initialStructure`. -/
structure HexData where
  /-- Where the six boundary vertices sit, in cyclic order. -/
  pos : Fin 6 → Plane
  /-- The parametrization of the outer edge from `pos i` to `pos (i + 1)`. -/
  outer : Fin 6 → ℝ → Plane
  /-- The parametrization of the crosscut, from `pos 1` to `pos 4`. -/
  chordParam : ℝ → Plane
  /-- The six vertices are distinct. -/
  injective_pos : Function.Injective pos
  /-- Each outer edge is drawn continuously. -/
  continuousOn_outer : ∀ i, ContinuousOn (outer i) I
  /-- Each outer edge is drawn injectively. -/
  injOn_outer : ∀ i, InjOn (outer i) I
  /-- An outer edge starts at its first vertex. -/
  outer_zero : ∀ i, outer i 0 = pos i
  /-- An outer edge ends at the next vertex. -/
  outer_one : ∀ i, outer i 1 = pos (i + 1)
  /-- The crosscut is drawn continuously. -/
  continuousOn_chord : ContinuousOn chordParam I
  /-- The crosscut is drawn injectively. -/
  injOn_chord : InjOn chordParam I
  /-- The crosscut starts at `a`. -/
  chord_zero : chordParam 0 = pos 1
  /-- The crosscut ends at `b`. -/
  chord_one : chordParam 1 = pos 4
  /-- Two distinct outer edges meet only at points that are ends of both. -/
  outer_meet : ∀ i j, i ≠ j → outer i '' I ∩ outer j '' I ⊆
    ({pos i, pos (i + 1)} : Set Plane) ∩ {pos j, pos (j + 1)}
  /-- The crosscut meets each outer edge only at its own two ends. -/
  chord_meet : ∀ i, chordParam '' I ∩ outer i '' I ⊆ ({pos 1, pos 4} : Set Plane)

namespace HexData

variable (H : HexData)

/-- Where each 0-cell sits. Junk on the other cells, which `Realization` never reads. -/
def point : InitialCell → Plane
  | .vert i => H.pos i
  | _ => 0

/-- How each 1-cell is drawn. Junk on the other cells. -/
def draw : InitialCell → ℝ → Plane
  | .edge i => H.outer i
  | .chord => H.chordParam
  | _ => fun _ => 0

/-- The crosscut, as a set. -/
def chordSet : Set Plane := H.chordParam '' I

/-- The two boundary edge-paths from `pos 1` to `pos 4`, as sets: `arcOf false` is `A₁`, the
union of the outer edges `1, 2, 3`, and `arcOf true` is `A₂`, the union of `4, 5, 0`. -/
def arcOf : Bool → Set Plane
  | false => H.outer 1 '' I ∪ (H.outer 2 '' I ∪ H.outer 3 '' I)
  | true => H.outer 4 '' I ∪ (H.outer 5 '' I ∪ H.outer 0 '' I)

/-- The realized outer cycle, as the union of the six outer edges. -/
def outerArcs : Set Plane := ⋃ i : Fin 6, H.outer i '' I

/-- The point set of each open cell.

The 2-cell `face k` is realized by the *side* of the crosscut belonging to `Aₖ`, exactly as the
blueprint prescribes (tex 1590–1602): "the 2-cell `Rᵢ` is realized in the source as the crosscut
side whose closure meets `C` in `Aᵢ`". By `thm:general-crosscut` that side is
`Int(Aᵢ ∪ P)` = `inside (arcOf k ∪ chordSet)`, and taking this as the *definition* makes the
crosscut theorem apply to it with nothing to transport. -/
def cellSet : InitialCell → Set Plane
  | .vert i => {H.pos i}
  | .edge i => H.outer i '' I \ {H.pos i, H.pos (i + 1)}
  | .chord => H.chordParam '' I \ {H.pos 1, H.pos 4}
  | .face k => inside (H.arcOf k ∪ H.chordSet)
  | .aux _ => ∅

@[simp] theorem point_vert (i : Fin 6) : H.point (.vert i) = H.pos i := rfl

@[simp] theorem draw_edge (i : Fin 6) : H.draw (.edge i) = H.outer i := rfl

@[simp] theorem draw_chord : H.draw .chord = H.chordParam := rfl

@[simp] theorem edgeArc_edge (i : Fin 6) :
    Graph.edgeArc H.draw (.edge i) = H.outer i '' I := rfl

@[simp] theorem edgeArc_chord : Graph.edgeArc H.draw .chord = H.chordParam '' I := rfl

theorem pos_mem_outer (i : Fin 6) : H.pos i ∈ H.outer i '' I :=
  ⟨0, zero_mem_I, H.outer_zero i⟩

theorem pos_succ_mem_outer (i : Fin 6) : H.pos (i + 1) ∈ H.outer i '' I :=
  ⟨1, one_mem_I, H.outer_one i⟩

/-- **A vertex lies on an outer edge only if it is one of its two ends.** Not an axiom of
`HexData`: a vertex is an end of *its own* outer edge, so a vertex on a second edge is a point
of two edges, and the meeting condition places it among the ends of both. -/
theorem mem_outer_iff {k i : Fin 6} (h : H.pos k ∈ H.outer i '' I) : k = i ∨ k = i + 1 := by
  by_cases hki : k = i
  · exact Or.inl hki
  have hmeet := H.outer_meet k i hki ⟨H.pos_mem_outer k, h⟩
  rcases hmeet.2 with h' | h'
  · exact Or.inl (H.injective_pos h')
  · exact Or.inr (H.injective_pos h')

/-- **A vertex lies on the crosscut only if it is one of its two ends.** -/
theorem mem_chord_iff {k : Fin 6} (h : H.pos k ∈ H.chordParam '' I) : k = 1 ∨ k = 4 := by
  rcases H.chord_meet k ⟨h, H.pos_mem_outer k⟩ with h' | h'
  · exact Or.inl (H.injective_pos h')
  · exact Or.inr (H.injective_pos h')

theorem injOn_point : InjOn H.point V(initSkel) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
  exact congrArg InitialCell.vert (H.injective_pos hij)

/-- The drawn skeleton: the pushforward of `initSkel` along the six positions. -/
theorem isDrawing : Graph.IsDrawing (initSkel.map H.point) H.draw where
  edge_param := by
    intro e he
    rw [Graph.edgeSet_map, edgeSet_initSkel] at he
    rcases he with ⟨i, rfl⟩ | rfl
    · refine ⟨H.continuousOn_outer i, H.injOn_outer i, ?_⟩
      have : initSkel.IsLink (.edge i) (.vert i) (.vert (i + 1)) :=
        initSkel_isLink_ends (InitialCell.edge_mem_edges i)
      simpa [H.outer_zero i, H.outer_one i] using this.map H.point
    · refine ⟨H.continuousOn_chord, H.injOn_chord, ?_⟩
      have : initSkel.IsLink .chord (.vert 1) (.vert 4) :=
        initSkel_isLink_ends InitialCell.chord_mem_edges
      simpa [H.chord_zero, H.chord_one] using this.map H.point
  vertex_mem_edgeArc := by
    rintro e x y v hl ⟨_, ⟨k, rfl⟩, rfl⟩ hv
    obtain ⟨x', y', hl', rfl, rfl⟩ := hl
    obtain ⟨he, hxy⟩ := hl'
    rcases he with ⟨i, rfl⟩ | rfl
    · rcases H.mem_outer_iff (i := i) (k := k) hv with rfl | rfl <;>
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [InitialCell.ends]
    · rcases H.mem_chord_iff (k := k) hv with rfl | rfl <;>
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [InitialCell.ends]
  edge_inter := by
    intro e f he hf hef p hpe hpf
    rw [Graph.edgeSet_map, edgeSet_initSkel] at he hf
    -- both ends of a 1-cell are among the six positions, so it suffices to name the index
    have key : ∀ (c : InitialCell) (k : Fin 6), c ∈ InitialCell.edges →
        H.pos k = H.point c.ends.1 ∨ H.pos k = H.point c.ends.2 →
        (initSkel.map H.point).Inc c (H.pos k) := by
      intro c k hc hk
      rw [Graph.map_inc]
      rcases hk with hk | hk
      · exact ⟨c.ends.1, ⟨c.ends.2, initSkel_isLink_ends hc⟩, hk⟩
      · exact ⟨c.ends.2, ⟨c.ends.1, (initSkel_isLink_ends hc).symm⟩, hk⟩
    have hmem : ∃ k : Fin 6, p = H.pos k ∧ (e = .chord ∨ ∃ i, e = .edge i ∧ (k = i ∨ k = i + 1))
        ∧ (f = .chord ∨ ∃ j, f = .edge j ∧ (k = j ∨ k = j + 1)) := by
      rcases he with ⟨i, rfl⟩ | rfl
      · rcases hf with ⟨j, rfl⟩ | rfl
        · have hij : i ≠ j := fun h => hef (by rw [h])
          obtain ⟨h1, h2⟩ := H.outer_meet i j hij ⟨hpe, hpf⟩
          rcases h1 with rfl | rfl
          · exact ⟨i, rfl, Or.inr ⟨i, rfl, Or.inl rfl⟩, Or.inr ⟨j, rfl, H.mem_outer_iff hpf⟩⟩
          · exact ⟨i + 1, rfl, Or.inr ⟨i, rfl, Or.inr rfl⟩, Or.inr ⟨j, rfl, H.mem_outer_iff hpf⟩⟩
        · rcases H.chord_meet i ⟨hpf, hpe⟩ with rfl | rfl
          · exact ⟨1, rfl, Or.inr ⟨i, rfl, H.mem_outer_iff hpe⟩, Or.inl rfl⟩
          · exact ⟨4, rfl, Or.inr ⟨i, rfl, H.mem_outer_iff hpe⟩, Or.inl rfl⟩
      · rcases hf with ⟨j, rfl⟩ | rfl
        · rcases H.chord_meet j ⟨hpe, hpf⟩ with rfl | rfl
          · exact ⟨1, rfl, Or.inl rfl, Or.inr ⟨j, rfl, H.mem_outer_iff hpf⟩⟩
          · exact ⟨4, rfl, Or.inl rfl, Or.inr ⟨j, rfl, H.mem_outer_iff hpf⟩⟩
        · exact absurd rfl hef
    obtain ⟨k, rfl, hke, hkf⟩ := hmem
    refine ⟨⟨.vert k, ⟨k, rfl⟩, rfl⟩, ?_, ?_⟩
    · rcases hke with rfl | ⟨i, rfl, hk⟩
      · rcases H.mem_chord_iff (k := k) hpe with rfl | rfl
        exacts [key _ _ InitialCell.chord_mem_edges (Or.inl rfl),
          key _ _ InitialCell.chord_mem_edges (Or.inr rfl)]
      · rcases hk with rfl | rfl
        exacts [key _ k (InitialCell.edge_mem_edges k) (Or.inl rfl),
          key _ (i + 1) (InitialCell.edge_mem_edges i) (Or.inr rfl)]
    · rcases hkf with rfl | ⟨j, rfl, hk⟩
      · rcases H.mem_chord_iff (k := k) hpf with rfl | rfl
        exacts [key _ _ InitialCell.chord_mem_edges (Or.inl rfl),
          key _ _ InitialCell.chord_mem_edges (Or.inr rfl)]
      · rcases hk with rfl | rfl
        exacts [key _ k (InitialCell.edge_mem_edges k) (Or.inl rfl),
          key _ (j + 1) (InitialCell.edge_mem_edges j) (Or.inr rfl)]

/-- **The realization of `initialStructure` determined by a `HexData`.** -/
def realization : initialStructure.Realization where
  pos := H.point
  drawing := H.draw
  injOn_pos := H.injOn_point
  isDrawing := H.isDrawing
  cell := H.cellSet
  cell_vertex := by rintro _ ⟨i, rfl⟩; rfl
  cell_edge := by
    rintro e x y ⟨he, hxy⟩
    rcases he with ⟨i, rfl⟩ | rfl <;>
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [cellSet, InitialCell.ends, Set.pair_comm]

@[simp] theorem realization_pos : H.realization.pos = H.point := rfl

@[simp] theorem realization_drawing : H.realization.drawing = H.draw := rfl

@[simp] theorem realization_cell : H.realization.cell = H.cellSet := rfl

/-! #### The realized skeleton and the two boundary arcs -/

theorem pos_ne {i j : Fin 6} (h : i ≠ j) : H.pos i ≠ H.pos j :=
  fun he => h (H.injective_pos he)

theorem outer_meet_pair {i j : Fin 6} (hij : i ≠ j) {z : Plane} (hi : z ∈ H.outer i '' I)
    (hj : z ∈ H.outer j '' I) :
    (z = H.pos i ∨ z = H.pos (i + 1)) ∧ (z = H.pos j ∨ z = H.pos (j + 1)) :=
  H.outer_meet i j hij ⟨hi, hj⟩

/-- Each outer edge is drawn as an arc between consecutive vertices. -/
theorem isArcBetween_outer (i : Fin 6) :
    IsArcBetween (H.outer i '' I) (H.pos i) (H.pos (i + 1)) :=
  ⟨H.outer i, H.continuousOn_outer i, H.injOn_outer i, rfl, H.outer_zero i, H.outer_one i⟩

/-- The crosscut is drawn as an arc from `a` to `b`. -/
theorem isArcBetween_chordSet : IsArcBetween H.chordSet (H.pos 1) (H.pos 4) :=
  ⟨H.chordParam, H.continuousOn_chord, H.injOn_chord, rfl, H.chord_zero, H.chord_one⟩

theorem outerArcs_eq :
    H.outerArcs = H.outer 0 '' I ∪ (H.outer 1 '' I ∪ (H.outer 2 '' I ∪ (H.outer 3 '' I ∪
      (H.outer 4 '' I ∪ H.outer 5 '' I)))) := by
  ext z
  simp only [outerArcs, Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨i, hi⟩; fin_cases i <;> tauto
  · rintro (h | h | h | h | h | h)
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩, ⟨4, h⟩, ⟨5, h⟩]

theorem arcOf_union : H.arcOf false ∪ H.arcOf true = H.outerArcs := by
  rw [outerArcs_eq]
  simp only [arcOf]
  ext z
  simp only [Set.mem_union]
  constructor <;> (intro h; tauto)

/-- **`A₁` is an arc from `a` to `b`.** Three consecutive outer edges, glued at the two corner
vertices between them. -/
theorem arcOf_false_isArcBetween : IsArcBetween (H.arcOf false) (H.pos 1) (H.pos 4) := by
  have h23 : IsArcBetween (H.outer 2 '' I ∪ H.outer 3 '' I) (H.pos 2) (H.pos 4) := by
    refine (H.isArcBetween_outer 2).concatenate (H.isArcBetween_outer 3) fun z hz hz' => ?_
    obtain ⟨h₁, h₂⟩ := H.outer_meet_pair (i := 2) (j := 3) (by decide) hz hz'
    rcases h₁ with rfl | rfl
    · rcases h₂ with h | h
      exacts [absurd h (H.pos_ne (by decide)), absurd h (H.pos_ne (by decide))]
    · rfl
  refine (H.isArcBetween_outer 1).concatenate h23 fun z hz hz' => ?_
  rcases hz' with hz' | hz'
  · obtain ⟨h₁, h₂⟩ := H.outer_meet_pair (i := 1) (j := 2) (by decide) hz hz'
    rcases h₁ with rfl | rfl
    · rcases h₂ with h | h
      exacts [absurd h (H.pos_ne (by decide)), absurd h (H.pos_ne (by decide))]
    · rfl
  · obtain ⟨h₁, h₂⟩ := H.outer_meet_pair (i := 1) (j := 3) (by decide) hz hz'
    rcases h₁ with rfl | rfl <;> rcases h₂ with h | h <;>
      exact absurd h (H.pos_ne (by decide))

/-- **`A₂` is an arc from `b` to `a`.** -/
theorem arcOf_true_isArcBetween : IsArcBetween (H.arcOf true) (H.pos 4) (H.pos 1) := by
  have h50 : IsArcBetween (H.outer 5 '' I ∪ H.outer 0 '' I) (H.pos 5) (H.pos 1) := by
    refine (H.isArcBetween_outer 5).concatenate (H.isArcBetween_outer 0) fun z hz hz' => ?_
    obtain ⟨h₁, h₂⟩ := H.outer_meet_pair (i := 5) (j := 0) (by decide) hz hz'
    rcases h₁ with rfl | rfl
    · rcases h₂ with h | h
      exacts [absurd h (H.pos_ne (by decide)), absurd h (H.pos_ne (by decide))]
    · rfl
  refine (H.isArcBetween_outer 4).concatenate h50 fun z hz hz' => ?_
  rcases hz' with hz' | hz'
  · obtain ⟨h₁, h₂⟩ := H.outer_meet_pair (i := 4) (j := 5) (by decide) hz hz'
    rcases h₁ with rfl | rfl
    · rcases h₂ with h | h
      exacts [absurd h (H.pos_ne (by decide)), absurd h (H.pos_ne (by decide))]
    · rfl
  · obtain ⟨h₁, h₂⟩ := H.outer_meet_pair (i := 4) (j := 0) (by decide) hz hz'
    rcases h₁ with rfl | rfl <;> rcases h₂ with h | h <;>
      exact absurd h (H.pos_ne (by decide))

/-- **The two boundary arcs meet exactly at `a` and `b`.** Nine pairs of outer edges; six of
them have no vertex in common at all and contribute nothing. -/
theorem arcOf_inter : H.arcOf false ∩ H.arcOf true = ({H.pos 1, H.pos 4} : Set Plane) := by
  refine Subset.antisymm ?_ ?_
  · rintro z ⟨hz, hz'⟩
    simp only [arcOf, Set.mem_union] at hz hz'
    rcases hz with h₁ | h₁ | h₁ <;> rcases hz' with h₂ | h₂ | h₂ <;>
      · obtain ⟨ha, hb⟩ := H.outer_meet_pair (by decide) h₁ h₂
        rcases ha with rfl | rfl <;> rcases hb with h | h <;>
          first
            | exact Or.inl rfl
            | exact Or.inr rfl
            | exact absurd h (H.pos_ne (by decide))
  · rintro z (rfl | rfl)
    · refine ⟨Or.inl (H.pos_mem_outer 1), Or.inr (Or.inr ?_)⟩
      simpa using H.pos_succ_mem_outer 0
    · refine ⟨Or.inr (Or.inr ?_), Or.inl (H.pos_mem_outer 4)⟩
      simpa using H.pos_succ_mem_outer 3

/-- The crosscut meets the outer cycle exactly at its two endpoints. -/
theorem chordSet_inter_outerArcs : H.chordSet ∩ H.outerArcs = ({H.pos 1, H.pos 4} : Set Plane) := by
  refine Subset.antisymm ?_ ?_
  · rintro z ⟨hz, hz'⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hz'
    exact H.chord_meet i ⟨hz, hi⟩
  · rintro z (rfl | rfl)
    · exact ⟨by simpa [chordSet, H.chord_zero] using
        Set.mem_image_of_mem H.chordParam zero_mem_I, Set.mem_iUnion.2 ⟨1, H.pos_mem_outer 1⟩⟩
    · exact ⟨by simpa [chordSet, H.chord_one] using
        Set.mem_image_of_mem H.chordParam one_mem_I, Set.mem_iUnion.2 ⟨4, H.pos_mem_outer 4⟩⟩

theorem outerSet_realization : H.realization.outerSet = H.outerArcs := by
  change V(initOuter.map H.point) ∪ (⋃ e ∈ E(initOuter.map H.point), Graph.edgeArc H.draw e) = _
  refine Subset.antisymm (Set.union_subset ?_ ?_) ?_
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact Set.mem_iUnion.2 ⟨i, H.pos_mem_outer i⟩
  · refine Set.iUnion₂_subset fun e he => ?_
    rw [Graph.edgeSet_map, edgeSet_initOuter] at he
    obtain ⟨i, rfl⟩ := he
    exact Set.subset_iUnion (fun i : Fin 6 => H.outer i '' I) i
  · refine Set.iUnion_subset fun i => ?_
    refine Set.subset_union_of_subset_right ?_ _
    exact Set.subset_biUnion_of_mem (u := fun e => Graph.edgeArc H.draw e)
      (show InitialCell.edge i ∈ E(initOuter.map H.point) from ⟨i, rfl⟩)

theorem skeletonSet_realization : H.realization.skeletonSet = H.outerArcs ∪ H.chordSet := by
  change V(initSkel.map H.point) ∪ (⋃ e ∈ E(initSkel.map H.point), Graph.edgeArc H.draw e) = _
  refine Subset.antisymm (Set.union_subset ?_ ?_) (Set.union_subset ?_ ?_)
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact Or.inl (Set.mem_iUnion.2 ⟨i, H.pos_mem_outer i⟩)
  · refine Set.iUnion₂_subset fun e he => ?_
    rw [Graph.edgeSet_map, edgeSet_initSkel] at he
    rcases he with ⟨i, rfl⟩ | rfl
    · exact fun z hz => Or.inl (Set.mem_iUnion.2 ⟨i, hz⟩)
    · exact fun z hz => Or.inr hz
  · refine Set.iUnion_subset fun i => ?_
    refine Set.subset_union_of_subset_right ?_ _
    exact Set.subset_biUnion_of_mem (u := fun e => Graph.edgeArc H.draw e)
      (show InitialCell.edge i ∈ E(initSkel.map H.point) from Or.inl ⟨i, rfl⟩)
  · refine Set.subset_union_of_subset_right ?_ _
    exact Set.subset_biUnion_of_mem (u := fun e => Graph.edgeArc H.draw e)
      (show InitialCell.chord ∈ E(initSkel.map H.point) from Or.inr rfl)

/-- **The open nonboundary part is the crosscut without its two endpoints.** With
`chord_meet` this is the connectedness clause of `def:admissible-graph` in one line: an arc
minus its endpoints is connected. -/
theorem nonboundary_realization : H.realization.nonboundary = H.chordSet \ H.outerArcs := by
  have h : H.realization.nonboundary = H.realization.skeletonSet \ H.realization.outerSet := rfl
  rw [h, H.skeletonSet_realization, H.outerSet_realization]
  ext z
  constructor
  · rintro ⟨h | h, h'⟩
    exacts [absurd h h', ⟨h, h'⟩]
  · rintro ⟨h, h'⟩
    exact ⟨Or.inr h, h'⟩

/-- The open nonboundary part is the crosscut without its endpoints — the open arc. -/
theorem nonboundary_eq : H.realization.nonboundary = H.chordSet \ {H.pos 1, H.pos 4} := by
  rw [H.nonboundary_realization]
  ext z
  constructor
  · rintro ⟨hz, hz'⟩
    refine ⟨hz, fun hmem => hz' ?_⟩
    have : z ∈ H.chordSet ∩ H.outerArcs := by rw [H.chordSet_inter_outerArcs]; exact hmem
    exact this.2
  · rintro ⟨hz, hz'⟩
    refine ⟨hz, fun hmem => hz' ?_⟩
    have : z ∈ H.chordSet ∩ H.outerArcs := ⟨hz, hmem⟩
    rwa [H.chordSet_inter_outerArcs] at this

/-- **The open nonboundary part is connected** — the last clause of `def:admissible-graph`.
With a single crosscut it is the open arc of the chord, a continuous injective image of
`(0, 1)`. -/
theorem isConnected_nonboundary : IsConnected H.realization.nonboundary := by
  rw [H.nonboundary_eq]
  have hopen : H.chordSet \ ({H.pos 1, H.pos 4} : Set Plane) = H.chordParam '' Set.Ioo 0 1 := by
    rw [chordSet, ← H.chord_zero, ← H.chord_one, ← openArc_eq_diff H.injOn_chord]
    rfl
  rw [hopen]
  refine (isConnected_Ioo (by norm_num : (0:ℝ) < 1)).image _ ?_
  exact H.continuousOn_chord.mono Ioo_subset_I

end HexData


/-! ### The initial skeleton is 2-connected

The first clause of `def:admissible-graph`. It is a fact about the *abstract* graph — a hexagon
with one chord — and `Graph.isTwoConnected_map_iff` carries it to both realizations at once, so
it is proved here and nowhere else. The chord plays no part: the hexagon alone is 2-connected,
because deleting one of its vertices leaves a path. All the cyclic index arithmetic is
`decide`. -/

private theorem fin6_add_sub : ∀ k j : Fin 6, j = k + (j - k) := by decide

private theorem fin6_add_one : ∀ k m : Fin 6, k + m + 1 = k + (m + 1) := by decide

private theorem fin6_add_eq_self : ∀ k n : Fin 6, k + n = k → n = 0 := by decide

private theorem stepFull {m m' : Fin 6} (h : m + 1 = m') :
    initSkel.Reaches (.vert m) (.vert m') := by
  subst h
  exact Graph.Reaches.of_isLink (initSkel_isLink_ends (InitialCell.edge_mem_edges m))

/-- The abstract hexagon-with-chord is connected. -/
theorem connected_initSkel : initSkel.Connected := by
  refine Graph.Connected.of_hub (u := .vert 0) ⟨0, rfl⟩ ?_
  rintro _ ⟨j, rfl⟩
  have s01 : initSkel.Reaches (.vert 0) (.vert 1) := stepFull (by decide)
  have s12 : initSkel.Reaches (.vert 1) (.vert 2) := stepFull (by decide)
  have s23 : initSkel.Reaches (.vert 2) (.vert 3) := stepFull (by decide)
  have s34 : initSkel.Reaches (.vert 3) (.vert 4) := stepFull (by decide)
  have s45 : initSkel.Reaches (.vert 4) (.vert 5) := stepFull (by decide)
  fin_cases j
  · exact Graph.Reaches.refl ⟨0, rfl⟩
  · exact s01
  · exact s01.trans s12
  · exact (s01.trans s12).trans s23
  · exact ((s01.trans s12).trans s23).trans s34
  · exact (((s01.trans s12).trans s23).trans s34).trans s45

private theorem vert_notMem_del {k n : Fin 6} (hn : n ≠ 0) :
    (InitialCell.vert (k + n)) ∉ ({InitialCell.vert k} : Set InitialCell) := by
  simp only [Set.mem_singleton_iff, InitialCell.vert.injEq]
  exact fun h => hn (fin6_add_eq_self k n h)

private theorem stepDel (k : Fin 6) {m m' : Fin 6} (hmm : m + 1 = m') (hm : m ≠ 0)
    (hm' : m' ≠ 0) :
    (initSkel.deleteVerts {InitialCell.vert k}).Reaches (.vert (k + m)) (.vert (k + m')) := by
  have h0 : initSkel.IsLink (InitialCell.edge (k + m)) (.vert (k + m)) (.vert (k + m + 1)) :=
    initSkel_isLink_ends (InitialCell.edge_mem_edges (k + m))
  rw [fin6_add_one k m, hmm] at h0
  refine Graph.Reaches.of_isLink (e := InitialCell.edge (k + m)) ?_
  rw [Graph.deleteVerts_isLink]
  exact ⟨h0, vert_notMem_del hm, vert_notMem_del hm'⟩

/-- Deleting one vertex of the hexagon leaves a path, hence a connected graph. -/
theorem deleteVert_connected_initSkel (k : Fin 6) :
    (initSkel.deleteVerts {InitialCell.vert k}).Connected := by
  have h12 := stepDel k (m := 1) (m' := 2) (by decide) (by decide) (by decide)
  have h23 := stepDel k (m := 2) (m' := 3) (by decide) (by decide) (by decide)
  have h34 := stepDel k (m := 3) (m' := 4) (by decide) (by decide) (by decide)
  have h45 := stepDel k (m := 4) (m' := 5) (by decide) (by decide) (by decide)
  have hhub : (InitialCell.vert (k + 1)) ∈ V(initSkel.deleteVerts {InitialCell.vert k}) :=
    ⟨⟨k + 1, rfl⟩, vert_notMem_del (by decide)⟩
  refine Graph.Connected.of_hub hhub ?_
  rintro _ ⟨⟨j, rfl⟩, hj⟩
  obtain ⟨m, rfl⟩ : ∃ m, j = k + m := ⟨j - k, fin6_add_sub k j⟩
  have hm : m ≠ 0 := by
    rintro rfl
    exact hj (by simp)
  fin_cases m
  · exact absurd rfl hm
  · exact Graph.Reaches.refl hhub
  · exact h12
  · exact h12.trans h23
  · exact (h12.trans h23).trans h34
  · exact ((h12.trans h23).trans h34).trans h45

/-- **The initial skeleton is 2-connected** — the first clause of `def:admissible-graph`. -/
theorem isTwoConnected_initSkel : initSkel.IsTwoConnected where
  hasThreeVertices :=
    ⟨.vert 0, ⟨0, rfl⟩, .vert 1, ⟨1, rfl⟩, .vert 2, ⟨2, rfl⟩, by decide, by decide, by decide⟩
  connected := connected_initSkel
  deleteVerts_connected := by rintro _ ⟨k, rfl⟩; exact deleteVert_connected_initSkel k

/-- **Both drawn skeleta are 2-connected.** By `lem:combinatorial-invariance` (a) there is only
one statement to prove, and it is the abstract one. -/
theorem HexData.isTwoConnected_graph (H : HexData) : (H.realization.graph).IsTwoConnected :=
  (Graph.isTwoConnected_map_iff H.injOn_point).2 isTwoConnected_initSkel

/-! ### The target realization: the square with one straight chord

The target side of `prop:initial-pair` is completely explicit. The six marked points of `S` are
the four corners together with `u(a) = (α, 1)` in the relative interior of the top side and
`u(b) = (β, -1)` in the relative interior of the bottom side, `|α|, |β| < 1`. **This is the one
place the nonadjacency hypothesis is used**: opposite sides, so the straight chord
`[(α,1), (β,-1)]` has every point other than its ends of sup norm `< 1`, hence in the open
square and off `S`.

All seven edges are straight, so each is pinned by one coordinate and swept by the other, and
the fifteen pairwise intersections are interval arithmetic. `hPiece` and `vPiece` are those two
shapes. -/

namespace Plane

/-- Two plane points agree when their coordinates do. -/
theorem eq_mk {p : Plane} {x y : ℝ} (h0 : p 0 = x) (h1 : p 1 = y) : p = Plane.mk x y := by
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1

theorem mk_inj {x y x' y' : ℝ} (h : Plane.mk x y = Plane.mk x' y') : x = x' ∧ y = y' :=
  ⟨congrArg (fun p : Plane => p 0) h, congrArg (fun p : Plane => p 1) h⟩

end Plane

/-- A horizontal piece of the square boundary: second coordinate pinned, first coordinate
sweeping an interval. -/
def hPiece (c lo hi : ℝ) : Set Plane := {p : Plane | p 1 = c ∧ lo ≤ p 0 ∧ p 0 ≤ hi}

/-- A vertical piece of the square boundary. -/
def vPiece (c lo hi : ℝ) : Set Plane := {p : Plane | p 0 = c ∧ lo ≤ p 1 ∧ p 1 ≤ hi}

theorem segment_eq_hPiece (c : ℝ) {lo hi : ℝ} (h : lo ≤ hi) :
    segment ℝ (Plane.mk lo c) (Plane.mk hi c) = hPiece c lo hi := by
  ext p
  rw [mem_segment_horiz, segment_eq_Icc h]
  simp [hPiece, Set.mem_Icc]

theorem segment_eq_vPiece (c : ℝ) {lo hi : ℝ} (h : lo ≤ hi) :
    segment ℝ (Plane.mk c lo) (Plane.mk c hi) = vPiece c lo hi := by
  ext p
  rw [mem_segment_vert, segment_eq_Icc h]
  simp [vPiece, Set.mem_Icc]

theorem hPiece_subset_modelCurve {c lo hi : ℝ} (hc : |c| = 1) (hlo : -1 ≤ lo) (hhi : hi ≤ 1) :
    hPiece c lo hi ⊆ modelCurve := by
  rintro p ⟨h1, h2, h3⟩
  change Plane.supNorm p = 1
  simp only [Plane.supNorm, h1, hc]
  exact max_eq_right (by rw [abs_le]; constructor <;> linarith)

theorem vPiece_subset_modelCurve {c lo hi : ℝ} (hc : |c| = 1) (hlo : -1 ≤ lo) (hhi : hi ≤ 1) :
    vPiece c lo hi ⊆ modelCurve := by
  rintro p ⟨h1, h2, h3⟩
  change Plane.supNorm p = 1
  simp only [Plane.supNorm, h1, hc]
  exact max_eq_left (by rw [abs_le]; constructor <;> linarith)

variable {α β : ℝ}

/-- The six marked points of `S`, in cyclic order: the corner `(1,1)`, `u(a) = (α,1)`, the
corners `(-1,1)` and `(-1,-1)`, `u(b) = (β,-1)`, and the corner `(1,-1)`. -/
def tgtPos (α β : ℝ) : Fin 6 → Plane :=
  ![Plane.mk 1 1, Plane.mk α 1, Plane.mk (-1) 1, Plane.mk (-1) (-1), Plane.mk β (-1),
    Plane.mk 1 (-1)]

/-- The six outer edges of the target, straight. -/
noncomputable def tgtOuter (α β : ℝ) (i : Fin 6) : ℝ → Plane :=
  AffineMap.lineMap (tgtPos α β i) (tgtPos α β (i + 1))

/-- The straight chord `[u(a), u(b)]`. -/
noncomputable def tgtChord (α β : ℝ) : ℝ → Plane :=
  AffineMap.lineMap (tgtPos α β 1) (tgtPos α β 4)

theorem tgtOuter_image (α β : ℝ) (i : Fin 6) :
    tgtOuter α β i '' I = segment ℝ (tgtPos α β i) (tgtPos α β (i + 1)) := by
  rw [segment_eq_image_lineMap]
  rfl

theorem tgtChord_image (α β : ℝ) :
    tgtChord α β '' I = segment ℝ (Plane.mk α 1) (Plane.mk β (-1)) := by
  rw [segment_eq_image_lineMap]
  rfl

/-- The six target arcs, in the pinned-coordinate normal form. -/
theorem segment_tgtPos (hα : |α| < 1) (hβ : |β| < 1) (i : Fin 6) :
    segment ℝ (tgtPos α β i) (tgtPos α β (i + 1)) =
      ![hPiece 1 α 1, hPiece 1 (-1) α, vPiece (-1) (-1) 1, hPiece (-1) (-1) β, hPiece (-1) β 1,
        vPiece 1 (-1) 1] i := by
  obtain ⟨hα1, hα2⟩ := abs_lt.1 hα
  obtain ⟨hβ1, hβ2⟩ := abs_lt.1 hβ
  fin_cases i
  · change segment ℝ (Plane.mk 1 1) (Plane.mk α 1) = hPiece 1 α 1
    rw [segment_symm, segment_eq_hPiece 1 hα2.le]
  · change segment ℝ (Plane.mk α 1) (Plane.mk (-1) 1) = hPiece 1 (-1) α
    rw [segment_symm, segment_eq_hPiece 1 hα1.le]
  · change segment ℝ (Plane.mk (-1) 1) (Plane.mk (-1) (-1)) = vPiece (-1) (-1) 1
    rw [segment_symm, segment_eq_vPiece (-1) (by norm_num : (-1:ℝ) ≤ 1)]
  · change segment ℝ (Plane.mk (-1) (-1)) (Plane.mk β (-1)) = hPiece (-1) (-1) β
    rw [segment_eq_hPiece (-1) hβ1.le]
  · change segment ℝ (Plane.mk β (-1)) (Plane.mk 1 (-1)) = hPiece (-1) β 1
    rw [segment_eq_hPiece (-1) hβ2.le]
  · change segment ℝ (Plane.mk 1 (-1)) (Plane.mk 1 1) = vPiece 1 (-1) 1
    rw [segment_eq_vPiece 1 (by norm_num : (-1:ℝ) ≤ 1)]

theorem injective_tgtPos (hα : |α| < 1) (hβ : |β| < 1) : Function.Injective (tgtPos α β) := by
  obtain ⟨hα1, hα2⟩ := abs_lt.1 hα
  obtain ⟨hβ1, hβ2⟩ := abs_lt.1 hβ
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first
      | rfl
      | (exfalso; obtain ⟨h0, h1⟩ := Plane.mk_inj h; linarith)

theorem tgtOuter_subset_modelCurve (hα : |α| < 1) (hβ : |β| < 1) (i : Fin 6) :
    tgtOuter α β i '' I ⊆ modelCurve := by
  obtain ⟨hα1, hα2⟩ := abs_lt.1 hα
  obtain ⟨hβ1, hβ2⟩ := abs_lt.1 hβ
  rw [tgtOuter_image, segment_tgtPos hα hβ]
  fin_cases i
  exacts [hPiece_subset_modelCurve (by norm_num) hα1.le le_rfl,
    hPiece_subset_modelCurve (by norm_num) le_rfl hα2.le,
    vPiece_subset_modelCurve (by norm_num) le_rfl le_rfl,
    hPiece_subset_modelCurve (by norm_num) le_rfl hβ2.le,
    hPiece_subset_modelCurve (by norm_num) hβ1.le le_rfl,
    vPiece_subset_modelCurve (by norm_num) le_rfl le_rfl]

/-- **The fifteen pairwise intersections of the six target edges.** Two edges on the same side
of the square overlap in at most the marked point between them; two on adjacent sides meet at
most in the corner they share, and the four cases where a corner is not on the piece in
question are empty because `|α|, |β| < 1`; two on opposite sides never meet. Every one of them
is a comparison of two real intervals. -/
theorem tgtOuter_meet (hα : |α| < 1) (hβ : |β| < 1) (i j : Fin 6) (hij : i ≠ j) :
    tgtOuter α β i '' I ∩ tgtOuter α β j '' I ⊆
      ({tgtPos α β i, tgtPos α β (i + 1)} : Set Plane) ∩
        {tgtPos α β j, tgtPos α β (j + 1)} := by
  have hα' := abs_lt.1 hα
  have hβ' := abs_lt.1 hβ
  obtain ⟨hα1, hα2⟩ := hα'
  obtain ⟨hβ1, hβ2⟩ := hβ'
  simp only [tgtOuter_image, segment_tgtPos hα hβ]
  fin_cases i <;> fin_cases j <;>
    first
      | exact absurd rfl hij
      | · rintro p ⟨⟨e1, e2, e3⟩, f1, f2, f3⟩
          first
            | (exfalso; linarith)
            | exact ⟨Or.inl (Plane.eq_mk (by linarith) (by linarith)),
                Or.inl (Plane.eq_mk (by linarith) (by linarith))⟩
            | exact ⟨Or.inl (Plane.eq_mk (by linarith) (by linarith)),
                Or.inr (Plane.eq_mk (by linarith) (by linarith))⟩
            | exact ⟨Or.inr (Plane.eq_mk (by linarith) (by linarith)),
                Or.inl (Plane.eq_mk (by linarith) (by linarith))⟩

/-- **The straight chord between opposite sides has all its other points in the open square.**
This is the single use of the nonadjacency hypothesis of `prop:initial-pair`. -/
theorem openSegment_chord_supNorm_lt (hα : |α| < 1) (hβ : |β| < 1) :
    ∀ p ∈ openSegment ℝ (Plane.mk α 1) (Plane.mk β (-1)), Plane.supNorm p < 1 := by
  obtain ⟨hα1, hα2⟩ := abs_lt.1 hα
  obtain ⟨hβ1, hβ2⟩ := abs_lt.1 hβ
  rintro p ⟨a, b, ha, hb, hab, rfl⟩
  have h0 : (a • Plane.mk α 1 + b • Plane.mk β (-1)) 0 = a * α + b * β := by
    rw [Plane.smul_add_apply]; simp
  have h1 : (a • Plane.mk α 1 + b • Plane.mk β (-1)) 1 = a - b := by
    rw [Plane.smul_add_apply]; simp; ring
  have hb0 : |a * α + b * β| < 1 := by rw [abs_lt]; constructor <;> nlinarith
  have hb1 : |a - b| < 1 := by rw [abs_lt]; constructor <;> linarith
  rw [Plane.supNorm, h0, h1]
  exact max_lt hb0 hb1

theorem openSegment_chord_notMem_modelCurve (hα : |α| < 1) (hβ : |β| < 1) :
    ∀ p ∈ openSegment ℝ (Plane.mk α 1) (Plane.mk β (-1)), p ∉ modelCurve := fun p hp hmem =>
  absurd (show Plane.supNorm p = 1 from hmem)
    (ne_of_lt (openSegment_chord_supNorm_lt hα hβ p hp))

/-- The chord meets each outer edge only at its own two ends. -/
theorem tgtChord_meet (hα : |α| < 1) (hβ : |β| < 1) (i : Fin 6) :
    tgtChord α β '' I ∩ tgtOuter α β i '' I ⊆
      ({tgtPos α β 1, tgtPos α β 4} : Set Plane) := by
  rintro p ⟨hp, hp'⟩
  rw [tgtChord_image, ← insert_endpoints_openSegment] at hp
  rcases hp with rfl | rfl | hp
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd (tgtOuter_subset_modelCurve hα hβ i hp')
      (openSegment_chord_notMem_modelCurve hα hβ _ hp)

theorem tgtOuter_image_eq (hα : |α| < 1) (hβ : |β| < 1) (i : Fin 6) :
    tgtOuter α β i '' I =
      ![hPiece 1 α 1, hPiece 1 (-1) α, vPiece (-1) (-1) 1, hPiece (-1) (-1) β, hPiece (-1) β 1,
        vPiece 1 (-1) 1] i := by
  rw [tgtOuter_image, segment_tgtPos hα hβ]

/-- **The six target edges cover `S`.** Each side of the square is one piece, except the top
and the bottom, which are cut in two at `u(a)` and `u(b)`. -/
theorem iUnion_tgtOuter (hα : |α| < 1) (hβ : |β| < 1) :
    (⋃ i : Fin 6, tgtOuter α β i '' I) = modelCurve := by
  obtain ⟨hα1, hα2⟩ := abs_lt.1 hα
  obtain ⟨hβ1, hβ2⟩ := abs_lt.1 hβ
  refine Subset.antisymm (Set.iUnion_subset (tgtOuter_subset_modelCurve hα hβ)) fun p hp => ?_
  rw [modelCurve_eq_sides] at hp
  rcases hp with (hp | hp) | (hp | hp)
  · rw [mem_sideTop, abs_le] at hp
    obtain ⟨h1, h0⟩ := hp
    rcases le_or_gt α (p 0) with h | h
    · exact Set.mem_iUnion.2 ⟨0, by rw [tgtOuter_image_eq hα hβ 0]; exact ⟨h1, h, h0.2⟩⟩
    · exact Set.mem_iUnion.2 ⟨1, by rw [tgtOuter_image_eq hα hβ 1]; exact ⟨h1, h0.1, h.le⟩⟩
  · rw [mem_sideLeft, abs_le] at hp
    obtain ⟨h0, h1⟩ := hp
    exact Set.mem_iUnion.2 ⟨2, by rw [tgtOuter_image_eq hα hβ 2]; exact ⟨h0, h1.1, h1.2⟩⟩
  · rw [mem_sideBottom, abs_le] at hp
    obtain ⟨h1, h0⟩ := hp
    rcases le_or_gt (p 0) β with h | h
    · exact Set.mem_iUnion.2 ⟨3, by rw [tgtOuter_image_eq hα hβ 3]; exact ⟨h1, h0.1, h⟩⟩
    · exact Set.mem_iUnion.2 ⟨4, by rw [tgtOuter_image_eq hα hβ 4]; exact ⟨h1, h.le, h0.2⟩⟩
  · rw [mem_sideRight, abs_le] at hp
    obtain ⟨h0, h1⟩ := hp
    exact Set.mem_iUnion.2 ⟨5, by rw [tgtOuter_image_eq hα hβ 5]; exact ⟨h0, h1.1, h1.2⟩⟩

theorem tgtPos_mem_modelCurve (hα : |α| < 1) (hβ : |β| < 1) (i : Fin 6) :
    tgtPos α β i ∈ modelCurve := by
  refine tgtOuter_subset_modelCurve hα hβ i ⟨0, zero_mem_I, ?_⟩
  exact AffineMap.lineMap_apply_zero _ _

theorem tgtPos_succ_ne (hα : |α| < 1) (hβ : |β| < 1) (i : Fin 6) :
    tgtPos α β i ≠ tgtPos α β (i + 1) := by
  have hne : i ≠ i + 1 := by revert i; decide
  exact fun h => hne (injective_tgtPos hα hβ h)

/-- **The target realization of `prop:initial-pair`**: the square `S`, subdivided at its four
corners and at `u(a) = (α,1)`, `u(b) = (β,-1)`, together with the straight chord between the
last two. -/
noncomputable def targetHex (hα : |α| < 1) (hβ : |β| < 1) : HexData where
  pos := tgtPos α β
  outer := tgtOuter α β
  chordParam := tgtChord α β
  injective_pos := injective_tgtPos hα hβ
  continuousOn_outer := fun _ => AffineMap.lineMap_continuous.continuousOn
  injOn_outer := fun i => injOn_lineMap (tgtPos_succ_ne hα hβ i)
  outer_zero := fun i => AffineMap.lineMap_apply_zero _ _
  outer_one := fun i => AffineMap.lineMap_apply_one _ _
  continuousOn_chord := AffineMap.lineMap_continuous.continuousOn
  injOn_chord := injOn_lineMap (by
    intro h
    have := injective_tgtPos hα hβ h
    exact absurd this (by decide))
  chord_zero := AffineMap.lineMap_apply_zero _ _
  chord_one := AffineMap.lineMap_apply_one _ _
  outer_meet := tgtOuter_meet hα hβ
  chord_meet := tgtChord_meet hα hβ

@[simp] theorem targetHex_pos (hα : |α| < 1) (hβ : |β| < 1) :
    (targetHex hα hβ).pos = tgtPos α β := rfl

@[simp] theorem targetHex_outer (hα : |α| < 1) (hβ : |β| < 1) :
    (targetHex hα hβ).outer = tgtOuter α β := rfl

@[simp] theorem targetHex_chordParam (hα : |α| < 1) (hβ : |β| < 1) :
    (targetHex hα hβ).chordParam = tgtChord α β := rfl

/-- **The target outer cycle is exactly `S`.** -/
theorem targetHex_outerArcs (hα : |α| < 1) (hβ : |β| < 1) :
    (targetHex hα hβ).outerArcs = modelCurve := iUnion_tgtOuter hα hβ


/-! ### The source realization: the curve with one polygonal crosscut

The source realization is the pushforward of the target's outer cycle along `w = u⁻¹`, together
with the polygonal crosscut `P` as its seventh edge. Nothing about the six outer arcs has to be
proved again: `w` is injective on `S`, so each of the three drawing conditions transfers.

The crosscut arrives as a parametrization together with the one geometric fact `lem:accessible-
endpoints` supplies — that every point of it other than its two ends lies in `D` — from which
`P ∩ C = {a, b}` follows, and with it the last meeting condition. -/

variable {C : Set Plane}

/-- **The source realization of `prop:initial-pair`**: `C`, subdivided at the `u`-preimages of
the four corners and of `u(a), u(b)`, together with the polygonal crosscut `P` from `a` to
`b`. -/
noncomputable def sourceHex {u w : Plane → Plane} {sp : ℝ → Plane}
    (hw : IsSetHomeoOn u w C modelCurve) (hα : |α| < 1) (hβ : |β| < 1)
    (hspc : ContinuousOn sp I) (hspi : InjOn sp I)
    (hsp0 : sp 0 = w (tgtPos α β 1)) (hsp1 : sp 1 = w (tgtPos α β 4))
    (hspin : sp '' I \ {w (tgtPos α β 1), w (tgtPos α β 4)} ⊆ inside C) : HexData where
  pos := fun i => w (tgtPos α β i)
  outer := fun i t => w (tgtOuter α β i t)
  chordParam := sp
  injective_pos := fun i j h =>
    injective_tgtPos hα hβ
      (hw.injOn_inv (tgtPos_mem_modelCurve hα hβ i) (tgtPos_mem_modelCurve hα hβ j) h)
  continuousOn_outer := fun i =>
    hw.continuousOn_inv.comp AffineMap.lineMap_continuous.continuousOn
      fun t ht => tgtOuter_subset_modelCurve hα hβ i ⟨t, ht, rfl⟩
  injOn_outer := fun i =>
    hw.injOn_inv.comp (injOn_lineMap (tgtPos_succ_ne hα hβ i))
      fun t ht => tgtOuter_subset_modelCurve hα hβ i ⟨t, ht, rfl⟩
  outer_zero := fun i => congrArg w (AffineMap.lineMap_apply_zero _ _)
  outer_one := fun i => congrArg w (AffineMap.lineMap_apply_one _ _)
  continuousOn_chord := hspc
  injOn_chord := hspi
  chord_zero := hsp0
  chord_one := hsp1
  outer_meet := by
    rintro i j hij z ⟨⟨s, hs, rfl⟩, t, ht, hzt⟩
    -- the two preimages lie on `S`, where `w` is injective, so they coincide
    have hsm : tgtOuter α β i s ∈ modelCurve := tgtOuter_subset_modelCurve hα hβ i ⟨s, hs, rfl⟩
    have htm : tgtOuter α β j t ∈ modelCurve := tgtOuter_subset_modelCurve hα hβ j ⟨t, ht, rfl⟩
    have heq : tgtOuter α β j t = tgtOuter α β i s := hw.injOn_inv htm hsm hzt
    obtain ⟨h₁, h₂⟩ := tgtOuter_meet hα hβ i j hij ⟨⟨s, hs, rfl⟩, ⟨t, ht, heq⟩⟩
    constructor
    · rcases h₁ with h | h
      exacts [Or.inl (congrArg w h), Or.inr (congrArg w h)]
    · rcases h₂ with h | h
      exacts [Or.inl (congrArg w h), Or.inr (congrArg w h)]
  chord_meet := by
    rintro i z ⟨hz, t, ht, rfl⟩
    by_contra hzc
    have hmem : tgtOuter α β i t ∈ modelCurve := tgtOuter_subset_modelCurve hα hβ i ⟨t, ht, rfl⟩
    exact inside_subset_compl (hspin ⟨hz, hzc⟩) (hw.mapsTo_inv hmem)

@[simp] theorem sourceHex_pos {u w : Plane → Plane} {sp : ℝ → Plane}
    (hw : IsSetHomeoOn u w C modelCurve) (hα : |α| < 1) (hβ : |β| < 1)
    (hspc : ContinuousOn sp I) (hspi : InjOn sp I)
    (hsp0 : sp 0 = w (tgtPos α β 1)) (hsp1 : sp 1 = w (tgtPos α β 4))
    (hspin : sp '' I \ {w (tgtPos α β 1), w (tgtPos α β 4)} ⊆ inside C) :
    (sourceHex hw hα hβ hspc hspi hsp0 hsp1 hspin).pos = fun i => w (tgtPos α β i) := rfl

@[simp] theorem sourceHex_chordParam {u w : Plane → Plane} {sp : ℝ → Plane}
    (hw : IsSetHomeoOn u w C modelCurve) (hα : |α| < 1) (hβ : |β| < 1)
    (hspc : ContinuousOn sp I) (hspi : InjOn sp I)
    (hsp0 : sp 0 = w (tgtPos α β 1)) (hsp1 : sp 1 = w (tgtPos α β 4))
    (hspin : sp '' I \ {w (tgtPos α β 1), w (tgtPos α β 4)} ⊆ inside C) :
    (sourceHex hw hα hβ hspc hspi hsp0 hsp1 hspin).chordParam = sp := rfl

/-- **The source outer cycle is exactly `C`.** -/
theorem sourceHex_outerArcs {u w : Plane → Plane} {sp : ℝ → Plane}
    (hw : IsSetHomeoOn u w C modelCurve) (hα : |α| < 1) (hβ : |β| < 1)
    (hspc : ContinuousOn sp I) (hspi : InjOn sp I)
    (hsp0 : sp 0 = w (tgtPos α β 1)) (hsp1 : sp 1 = w (tgtPos α β 4))
    (hspin : sp '' I \ {w (tgtPos α β 1), w (tgtPos α β 4)} ⊆ inside C) :
    (sourceHex hw hα hβ hspc hspi hsp0 hsp1 hspin).outerArcs = C := by
  have : (sourceHex hw hα hβ hspc hspi hsp0 hsp1 hspin).outerArcs =
      w '' (⋃ i : Fin 6, tgtOuter α β i '' I) := by
    rw [Set.image_iUnion]
    refine Set.iUnion_congr fun i => ?_
    rw [← Set.image_comp]
    rfl
  rw [this, iUnion_tgtOuter hα hβ, hw.image_inv_eq]


/-! ### The skeleton homeomorphism

`g` is `u` on `C` and a chosen homeomorphism `P → [u(a), u(b)]` on the crosscut. The chosen
homeomorphism is the one that matches the parameters: `sp t ↦ [u(a), u(b)](t)`. The two
definitions agree at `a` and `b`, which is where `C` and `P` meet, so the pasting lemma applies
to the two closed pieces of the skeleton. -/

/-- A continuous injection of a compact set has a continuous inverse on its image. Stated for
the set-level `Function.invFunOn`, which is what a parametrized arc has to be inverted with. -/
theorem continuousOn_invFunOn_image {f : ℝ → Plane} {s : Set ℝ} (hs : IsCompact s)
    (hf : ContinuousOn f s) (hinj : InjOn f s) :
    ContinuousOn (Function.invFunOn f s) (f '' s) := by
  rw [continuousOn_iff_isClosed]
  intro F hF
  refine ⟨f '' (F ∩ s), (hs.inter_left hF).image_of_continuousOn (hf.mono inter_subset_right)
    |>.isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, x, hx, rfl⟩
    rw [mem_preimage, hinj.leftInvOn_invFunOn hx] at hy
    exact ⟨⟨x, ⟨hy, hx⟩, rfl⟩, ⟨x, hx, rfl⟩⟩
  · rintro ⟨⟨x, ⟨hxF, hxs⟩, rfl⟩, -⟩
    exact ⟨by rw [mem_preimage, hinj.leftInvOn_invFunOn hxs]; exact hxF, ⟨x, hxs, rfl⟩⟩

/-! ### The initial matched pair, bundled

`InitialData C` is the data `prop:initial-pair` produces before any of its conclusions are
drawn: the boundary homeomorphism `u` with its inverse `w`, the two abscissae `xa, xb` of
`u(a)` and `u(b)` on the two opposite sides, and the polygonal crosscut as a parametrization.
Both realizations, the skeleton homeomorphism, and every conclusion below are functions of
it. -/

/-- The data of an initial matched pair over the Jordan curve `C`. -/
structure InitialData (C : Set Plane) where
  /-- The boundary homeomorphism `u : C → S` of the blueprint. -/
  u : Plane → Plane
  /-- Its inverse. -/
  w : Plane → Plane
  /-- `u` maps `C` homeomorphically onto the model curve. -/
  homeo : IsSetHomeoOn u w C modelCurve
  /-- `C` is a Jordan curve. -/
  curve : IsJordanCurve C
  /-- The abscissa of `u(a)` on the top side. -/
  xa : ℝ
  /-- The abscissa of `u(b)` on the bottom side. -/
  xb : ℝ
  /-- `u(a)` is interior to the top side. -/
  abs_xa : |xa| < 1
  /-- `u(b)` is interior to the bottom side — the *opposite* side. -/
  abs_xb : |xb| < 1
  /-- The crosscut, as a parametrization. -/
  cross : ℝ → Plane
  /-- The crosscut is drawn continuously. -/
  continuousOn_cross : ContinuousOn cross I
  /-- The crosscut is simple. -/
  injOn_cross : InjOn cross I
  /-- The crosscut starts at `a`. -/
  cross_zero : cross 0 = w (tgtPos xa xb 1)
  /-- The crosscut ends at `b`. -/
  cross_one : cross 1 = w (tgtPos xa xb 4)
  /-- Every other point of the crosscut is inside `C` — `lem:accessible-endpoints`. -/
  cross_inside : cross '' I \ {w (tgtPos xa xb 1), w (tgtPos xa xb 4)} ⊆ inside C
  /-- The crosscut is polygonal. -/
  polygonal_cross : IsPolygonal (cross '' I)

namespace InitialData

variable {C : Set Plane} (d : InitialData C)

/-- The first chosen boundary point, `a = u⁻¹(xa, 1)`. -/
def a : Plane := d.w (tgtPos d.xa d.xb 1)

/-- The second chosen boundary point, `b = u⁻¹(xb, -1)`. -/
def b : Plane := d.w (tgtPos d.xa d.xb 4)

/-- The polygonal crosscut `P`, as a set. -/
def crossSet : Set Plane := d.cross '' I

/-- **The source realization data.** -/
noncomputable def src : HexData :=
  sourceHex d.homeo d.abs_xa d.abs_xb d.continuousOn_cross d.injOn_cross d.cross_zero
    d.cross_one d.cross_inside

/-- **The target realization data.** -/
noncomputable def tgt : HexData := targetHex d.abs_xa d.abs_xb

/-- **The source realization of `initialStructure`** — `Γ` of `prop:initial-pair`. -/
noncomputable def sourceRealization : initialStructure.Realization := d.src.realization

/-- **The target realization of `initialStructure`** — `Γ'` of `prop:initial-pair`. -/
noncomputable def targetRealization : initialStructure.Realization := d.tgt.realization

@[simp] theorem src_pos_one : d.src.pos 1 = d.a := rfl

@[simp] theorem src_pos_four : d.src.pos 4 = d.b := rfl

@[simp] theorem src_chordSet : d.src.chordSet = d.crossSet := rfl

@[simp] theorem tgt_pos_one : d.tgt.pos 1 = Plane.mk d.xa 1 := rfl

@[simp] theorem tgt_pos_four : d.tgt.pos 4 = Plane.mk d.xb (-1) := rfl

theorem tgt_chordSet : d.tgt.chordSet = segment ℝ (Plane.mk d.xa 1) (Plane.mk d.xb (-1)) :=
  tgtChord_image d.xa d.xb

theorem src_outerArcs : d.src.outerArcs = C :=
  sourceHex_outerArcs d.homeo d.abs_xa d.abs_xb d.continuousOn_cross d.injOn_cross d.cross_zero
    d.cross_one d.cross_inside

theorem tgt_outerArcs : d.tgt.outerArcs = modelCurve := targetHex_outerArcs d.abs_xa d.abs_xb

theorem a_mem : d.a ∈ C := d.homeo.mapsTo_inv (tgtPos_mem_modelCurve d.abs_xa d.abs_xb 1)

theorem b_mem : d.b ∈ C := d.homeo.mapsTo_inv (tgtPos_mem_modelCurve d.abs_xa d.abs_xb 4)

theorem u_a : d.u (d.w (tgtPos d.xa d.xb 1)) = tgtPos d.xa d.xb 1 :=
  d.homeo.rightInvOn (tgtPos_mem_modelCurve d.abs_xa d.abs_xb 1)

theorem u_b : d.u (d.w (tgtPos d.xa d.xb 4)) = tgtPos d.xa d.xb 4 :=
  d.homeo.rightInvOn (tgtPos_mem_modelCurve d.abs_xa d.abs_xb 4)

@[simp] theorem u_apply_a : d.u d.a = Plane.mk d.xa 1 := d.u_a

@[simp] theorem u_apply_b : d.u d.b = Plane.mk d.xb (-1) := d.u_b

theorem sourceRealization_skeletonSet : d.sourceRealization.skeletonSet = C ∪ d.crossSet := by
  rw [sourceRealization, HexData.skeletonSet_realization, d.src_outerArcs]
  rfl

theorem targetRealization_skeletonSet :
    d.targetRealization.skeletonSet = modelCurve ∪ d.tgt.chordSet := by
  rw [targetRealization, HexData.skeletonSet_realization, d.tgt_outerArcs]

theorem sourceRealization_outerSet : d.sourceRealization.outerSet = C := by
  rw [sourceRealization, HexData.outerSet_realization, d.src_outerArcs]

theorem targetRealization_outerSet : d.targetRealization.outerSet = modelCurve := by
  rw [targetRealization, HexData.outerSet_realization, d.tgt_outerArcs]

theorem isConnected_sourceRealization_nonboundary :
    IsConnected d.sourceRealization.nonboundary := d.src.isConnected_nonboundary

theorem isConnected_targetRealization_nonboundary :
    IsConnected d.targetRealization.nonboundary := d.tgt.isConnected_nonboundary

theorem isTwoConnected_sourceRealization : (d.sourceRealization.graph).IsTwoConnected :=
  d.src.isTwoConnected_graph

theorem isTwoConnected_targetRealization : (d.targetRealization.graph).IsTwoConnected :=
  d.tgt.isTwoConnected_graph

/-! #### `a` and `b` are the only points the crosscut shares with the curve -/

theorem cross_mem_curve_iff {t : ℝ} (ht : t ∈ I) : d.cross t ∈ C ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro hmem
    by_contra hcon
    push Not at hcon
    refine inside_subset_compl (d.cross_inside ⟨⟨t, ht, rfl⟩, ?_⟩) hmem
    rintro (h | h)
    · exact hcon.1 (d.injOn_cross ht zero_mem_I (h.trans d.cross_zero.symm))
    · exact hcon.2 (d.injOn_cross ht one_mem_I (h.trans d.cross_one.symm))
  · rintro (rfl | rfl)
    · rw [d.cross_zero]; exact d.a_mem
    · rw [d.cross_one]; exact d.b_mem

theorem crossSet_inter_curve : d.crossSet ∩ C = ({d.a, d.b} : Set Plane) := by
  refine Subset.antisymm ?_ ?_
  · rintro z ⟨⟨t, ht, rfl⟩, hz⟩
    rcases (d.cross_mem_curve_iff ht).1 hz with rfl | rfl
    exacts [Or.inl d.cross_zero, Or.inr d.cross_one]
  · rintro z (rfl | rfl)
    · exact ⟨⟨0, zero_mem_I, d.cross_zero⟩, d.a_mem⟩
    · exact ⟨⟨1, one_mem_I, d.cross_one⟩, d.b_mem⟩

/-! #### The map -/

open Classical in
/-- The skeleton map: `u` on the curve, and the parameter-matching homeomorphism from the
crosscut onto the straight chord. -/
noncomputable def skelMap (d : InitialData C) : Plane → Plane :=
  fun x => if x ∈ C then d.u x else tgtChord d.xa d.xb (Function.invFunOn d.cross I x)

open Classical in
/-- Its inverse: `w` on the model curve, and the parameter-matching homeomorphism back. -/
noncomputable def skelInv (d : InitialData C) : Plane → Plane :=
  fun y => if y ∈ modelCurve then d.w y else
    d.cross (Function.invFunOn (tgtChord d.xa d.xb) I y)

theorem skelMap_of_mem {x : Plane} (hx : x ∈ C) : d.skelMap x = d.u x := by
  simp only [skelMap, if_pos hx]

theorem skelInv_of_mem {y : Plane} (hy : y ∈ modelCurve) : d.skelInv y = d.w y := by
  simp only [skelInv, if_pos hy]

/-- **The skeleton map matches parameters on the crosscut.** -/
theorem skelMap_cross {t : ℝ} (ht : t ∈ I) :
    d.skelMap (d.cross t) = tgtChord d.xa d.xb t := by
  by_cases hmem : d.cross t ∈ C
  · rcases (d.cross_mem_curve_iff ht).1 hmem with rfl | rfl
    · rw [d.skelMap_of_mem hmem, d.cross_zero, d.u_a]
      simp [tgtChord]
    · rw [d.skelMap_of_mem hmem, d.cross_one, d.u_b]
      simp [tgtChord]
  · simp only [skelMap, if_neg hmem, d.injOn_cross.leftInvOn_invFunOn ht]

theorem tgtChord_mem_modelCurve_iff {t : ℝ} (ht : t ∈ I) :
    tgtChord d.xa d.xb t ∈ modelCurve ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro hmem
    by_contra hcon
    push Not at hcon
    refine openSegment_chord_notMem_modelCurve d.abs_xa d.abs_xb _ ?_ hmem
    rw [openSegment_eq_image_lineMap]
    exact ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm hcon.1), lt_of_le_of_ne ht.2 hcon.2⟩, rfl⟩
  · rintro (rfl | rfl)
    · simp only [tgtChord, AffineMap.lineMap_apply_zero]
      exact tgtPos_mem_modelCurve d.abs_xa d.abs_xb 1
    · simp only [tgtChord, AffineMap.lineMap_apply_one]
      exact tgtPos_mem_modelCurve d.abs_xa d.abs_xb 4

theorem injOn_tgtChord : InjOn (tgtChord d.xa d.xb) I :=
  d.tgt.injOn_chord

theorem skelInv_tgtChord {t : ℝ} (ht : t ∈ I) :
    d.skelInv (tgtChord d.xa d.xb t) = d.cross t := by
  by_cases hmem : tgtChord d.xa d.xb t ∈ modelCurve
  · rcases (d.tgtChord_mem_modelCurve_iff ht).1 hmem with rfl | rfl
    · rw [d.skelInv_of_mem hmem, d.cross_zero]
      simp [tgtChord]
    · rw [d.skelInv_of_mem hmem, d.cross_one]
      simp [tgtChord]
  · simp only [skelInv, if_neg hmem, d.injOn_tgtChord.leftInvOn_invFunOn ht]

/-! #### Continuity and inversion -/

theorem continuousOn_skelMap : ContinuousOn d.skelMap d.sourceRealization.skeletonSet := by
  rw [d.sourceRealization_skeletonSet]
  refine Plane.continuousOn_union_of_isClosed d.curve.isClosed ?_ ?_ ?_
  · exact (isCompact_I.image_of_continuousOn d.continuousOn_cross).isClosed
  · exact d.homeo.continuousOn.congr fun x hx => d.skelMap_of_mem hx
  · refine ContinuousOn.congr (f := fun x => tgtChord d.xa d.xb
      (Function.invFunOn d.cross I x)) ?_ ?_
    · refine AffineMap.lineMap_continuous.continuousOn.comp
        (continuousOn_invFunOn_image isCompact_I d.continuousOn_cross d.injOn_cross)
        fun x hx => Function.invFunOn_mem (by rcases hx with ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩)
    · rintro x ⟨t, ht, rfl⟩
      simp only [d.skelMap_cross ht, d.injOn_cross.leftInvOn_invFunOn ht]

theorem continuousOn_skelInv : ContinuousOn d.skelInv d.targetRealization.skeletonSet := by
  rw [d.targetRealization_skeletonSet]
  refine Plane.continuousOn_union_of_isClosed isCompact_modelCurve.isClosed ?_ ?_ ?_
  · rw [d.tgt_chordSet]
    exact (isCompact_segment _ _).isClosed
  · exact d.homeo.continuousOn_inv.congr fun y hy => d.skelInv_of_mem hy
  · rw [d.tgt_chordSet, ← tgtChord_image]
    refine ContinuousOn.congr (f := fun y => d.cross (Function.invFunOn (tgtChord d.xa d.xb) I y))
      ?_ ?_
    · refine d.continuousOn_cross.comp
        (continuousOn_invFunOn_image isCompact_I AffineMap.lineMap_continuous.continuousOn
          d.injOn_tgtChord)
        fun y hy => Function.invFunOn_mem (by rcases hy with ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩)
    · rintro y ⟨t, ht, rfl⟩
      simp only [d.skelInv_tgtChord ht, d.injOn_tgtChord.leftInvOn_invFunOn ht]

theorem leftInvOn_skel :
    LeftInvOn d.skelInv d.skelMap d.sourceRealization.skeletonSet := by
  rw [d.sourceRealization_skeletonSet]
  rintro x (hx | ⟨t, ht, rfl⟩)
  · rw [d.skelMap_of_mem hx, d.skelInv_of_mem (d.homeo.mapsTo hx), d.homeo.leftInvOn hx]
  · rw [d.skelMap_cross ht, d.skelInv_tgtChord ht]

theorem rightInvOn_skel :
    RightInvOn d.skelInv d.skelMap d.targetRealization.skeletonSet := by
  rw [d.targetRealization_skeletonSet, d.tgt_chordSet, ← tgtChord_image]
  rintro y (hy | ⟨t, ht, rfl⟩)
  · rw [d.skelInv_of_mem hy, d.skelMap_of_mem (d.homeo.mapsTo_inv hy), d.homeo.rightInvOn hy]
  · rw [d.skelInv_tgtChord ht, d.skelMap_cross ht]


/-- **The skeleton homeomorphism `g` of `def:matched-pair`.** It is `u` on the outer cycle
(clause 2), and on the crosscut it is the chosen homeomorphism `P → [u(a), u(b)]` matching
endpoints (clause 3); clause 1 is definitional here, both realizations being realizations of
the one `initialStructure`. -/
noncomputable def skeletonHomeo :
    CellStructure.SkeletonHomeo d.sourceRealization d.targetRealization where
  toFun := d.skelMap
  invFun := d.skelInv
  continuousOn_toFun := d.continuousOn_skelMap
  continuousOn_invFun := d.continuousOn_skelInv
  leftInvOn := d.leftInvOn_skel
  rightInvOn := d.rightInvOn_skel
  pos_apply := by
    rintro _ ⟨i, rfl⟩
    have hm : tgtPos d.xa d.xb i ∈ modelCurve := tgtPos_mem_modelCurve d.abs_xa d.abs_xb i
    change d.skelMap (d.w (tgtPos d.xa d.xb i)) = tgtPos d.xa d.xb i
    rw [d.skelMap_of_mem (d.homeo.mapsTo_inv hm), d.homeo.rightInvOn hm]
  edgeArc_image := by
    intro e he
    replace he : e ∈ InitialCell.edges := he
    rcases he with ⟨i, rfl⟩ | rfl
    · change d.skelMap '' ((fun t => d.w (tgtOuter d.xa d.xb i t)) '' I) =
        tgtOuter d.xa d.xb i '' I
      rw [← Set.image_comp]
      refine Set.image_congr fun t ht => ?_
      have hm : tgtOuter d.xa d.xb i t ∈ modelCurve :=
        tgtOuter_subset_modelCurve d.abs_xa d.abs_xb i ⟨t, ht, rfl⟩
      change d.skelMap (d.w (tgtOuter d.xa d.xb i t)) = tgtOuter d.xa d.xb i t
      rw [d.skelMap_of_mem (d.homeo.mapsTo_inv hm), d.homeo.rightInvOn hm]
    · change d.skelMap '' (d.cross '' I) = tgtChord d.xa d.xb '' I
      rw [← Set.image_comp]
      exact Set.image_congr fun t ht => d.skelMap_cross ht

@[simp] theorem skeletonHomeo_toFun : d.skeletonHomeo.toFun = d.skelMap := rfl

/-- **Clause 2 of `def:matched-pair`: `g = u` on `C`.** -/
theorem skeletonHomeo_eq_u {x : Plane} (hx : x ∈ C) : d.skeletonHomeo.toFun x = d.u x :=
  d.skelMap_of_mem hx

/-- **Clause 3 of `def:matched-pair` for the crosscut**: the chosen homeomorphism
`P → [u(a), u(b)]` matches the two parametrizations, hence the endpoints. -/
theorem skeletonHomeo_cross {t : ℝ} (ht : t ∈ I) :
    d.skeletonHomeo.toFun (d.cross t) = tgtChord d.xa d.xb t := d.skelMap_cross ht


/-! ### The two 2-cells really are the two sides of the crosscut

`thm:general-crosscut` applied on each side. On the source side the collar hypothesis
`HasArcCollars (inside C) P` is carried, since `P` is an arbitrary polygonal crosscut; on the
target side the chord is straight, so `Schoenflies.hasArcCollars_segment` discharges it
outright. -/

/-- **`P` is a crosscut of `D`** — the configuration `thm:general-crosscut` consumes. -/
theorem isCrosscut : IsCrosscut C d.crossSet d.a d.b where
  curve := d.curve
  arc := d.src.isArcBetween_chordSet
  polygonal := d.polygonal_cross
  left_mem := d.a_mem
  right_mem := d.b_mem
  sdiff_subset := d.cross_inside

/-- **`A₁, A₂` are the two arcs of `C` from `a` to `b`.** They are the geometric unions of the
two boundary edge-paths `B₁, B₂` of the abstract structure. -/
theorem isCutPair : IsCutPair C d.a d.b (d.src.arcOf false) (d.src.arcOf true) where
  fst := d.src.arcOf_false_isArcBetween
  snd := d.src.arcOf_true_isArcBetween.reverse
  union_eq := by rw [d.src.arcOf_union, d.src_outerArcs]
  inter_eq := d.src.arcOf_inter

theorem sourceRealization_cell_face (k : Bool) :
    d.sourceRealization.cell (.face k) = inside (d.src.arcOf k ∪ d.crossSet) := rfl

/-- **The two source 2-cells exhaust `D ∖ P`** — `thm:general-crosscut`, first sentence. -/
theorem source_cells_cover (harc : ∀ A : Set Plane, IsArc A → IsConnected Aᶜ)
    (hcollars : HasArcCollars (inside C) d.crossSet) :
    inside C \ d.crossSet =
      d.sourceRealization.cell (.face false) ∪ d.sourceRealization.cell (.face true) :=
  d.isCrosscut.inside_diff_eq (fun _ h => h.isSeparating harc) d.isCutPair hcollars

/-- **Each source 2-cell is a component of `D ∖ P`.** -/
theorem source_cell_isComponent (harc : ∀ A : Set Plane, IsArc A → IsConnected Aᶜ)
    (k : Bool) : ∀ z ∈ d.sourceRealization.cell (.face k),
      connectedComponentIn (inside C \ d.crossSet) z = d.sourceRealization.cell (.face k) := by
  cases k
  · exact d.isCrosscut.side_isComponent (fun _ h => h.isSeparating harc) d.isCutPair
  · exact d.isCrosscut.side_isComponent (fun _ h => h.isSeparating harc) d.isCutPair.symm

/-- **The labelling of the two source 2-cells**: the closure of `Rₖ` meets `C` exactly in
`Aₖ`. This is what makes `k ↦ face k` the correspondence `lem:crosscut-side-correspondence`
asks for. -/
theorem source_closure_cell_inter (harc : ∀ A : Set Plane, IsArc A → IsConnected Aᶜ)
    (k : Bool) : closure (d.sourceRealization.cell (.face k)) ∩ C = d.src.arcOf k := by
  cases k
  · exact d.isCrosscut.closure_side_inter (fun _ h => h.isSeparating harc) d.isCutPair
  · exact d.isCrosscut.closure_side_inter (fun _ h => h.isSeparating harc) d.isCutPair.symm

theorem source_cells_ne (harc : ∀ A : Set Plane, IsArc A → IsConnected Aᶜ) :
    d.sourceRealization.cell (.face false) ≠ d.sourceRealization.cell (.face true) :=
  d.isCrosscut.side_ne (fun _ h => h.isSeparating harc) d.isCutPair

/-! #### The target side -/

/-- The open square is the bounded region of the model curve: it is open, convex and bounded,
and its frontier is contained in `S`. -/
theorem openSquare_subset_inside_modelCurve : Plane.openSquare 0 1 ⊆ inside modelCurve := by
  have hbdd : Bornology.IsBounded (Plane.openSquare 0 1) := by
    refine (Metric.isBounded_closedBall (x := (0 : Plane)) (r := 2)).subset fun x hx => ?_
    have hx1 : Plane.supNorm x < 1 := mem_openSquare_zero_one.1 hx
    have h2 : Real.sqrt 2 ≤ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have := Plane.norm_le_sqrt_two_mul_supNorm x
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [Plane.supNorm_nonneg x]
  have hsub : Plane.openSquare 0 1 ⊆ modelCurveᶜ := fun x hx hxm =>
    absurd (mem_openSquare_zero_one.1 hx) (by rw [show Plane.supNorm x = 1 from hxm]; norm_num)
  have hfr : frontier (Plane.openSquare 0 1) ∩ modelCurveᶜ = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hz, hz'⟩
    refine hz' ?_
    have hzc : z ∈ Plane.closedSquare 0 1 :=
      (Plane.isClosed_closedSquare 0 1).closure_subset
        (closure_mono (fun x hx => mem_closedSquare_zero_one.2
          (mem_openSquare_zero_one.1 hx).le) hz.1)
    have hzo : z ∉ Plane.openSquare 0 1 := by
      rw [(Plane.isOpen_openSquare 0 1).frontier_eq] at hz
      exact hz.2
    exact le_antisymm (mem_closedSquare_zero_one.1 hzc)
      (not_lt.1 fun h => hzo (mem_openSquare_zero_one.2 h))
  intro z hz
  refine ⟨hsub hz, ?_⟩
  rw [Plane.connectedComponentIn_eq_of_frontier_disjoint (Plane.isOpen_openSquare 0 1)
    (Plane.convex_openSquare 0 1).isPreconnected hsub hfr hz]
  exact hbdd

/-- **The straight chord is a crosscut of the open square.** -/
theorem isCrosscutTarget :
    IsCrosscut modelCurve (d.tgt.chordSet) (Plane.mk d.xa 1) (Plane.mk d.xb (-1)) where
  curve := isJordanCurve_modelCurve
  arc := d.tgt.isArcBetween_chordSet
  polygonal := by rw [d.tgt_chordSet]; exact isPolygonal_segment _ _
  left_mem := tgtPos_mem_modelCurve d.abs_xa d.abs_xb 1
  right_mem := tgtPos_mem_modelCurve d.abs_xa d.abs_xb 4
  sdiff_subset := by
    rw [d.tgt_chordSet]
    rintro z ⟨hz, hzne⟩
    rw [← insert_endpoints_openSegment] at hz
    rcases hz with rfl | rfl | hz
    · exact absurd (Or.inl rfl) hzne
    · exact absurd (Or.inr rfl) hzne
    · exact openSquare_subset_inside_modelCurve (mem_openSquare_zero_one.2
        (openSegment_chord_supNorm_lt d.abs_xa d.abs_xb _ hz))

/-- **`u(A₁), u(A₂)` are the two arcs of `S` from `u(a)` to `u(b)`.** -/
theorem isCutPairTarget :
    IsCutPair modelCurve (Plane.mk d.xa 1) (Plane.mk d.xb (-1))
      (d.tgt.arcOf false) (d.tgt.arcOf true) where
  fst := d.tgt.arcOf_false_isArcBetween
  snd := d.tgt.arcOf_true_isArcBetween.reverse
  union_eq := by rw [d.tgt.arcOf_union, d.tgt_outerArcs]
  inter_eq := d.tgt.arcOf_inter

/-- The collar hypothesis is not needed on the target side: the chord is a segment. -/
theorem hasArcCollarsTarget : HasArcCollars (inside modelCurve) d.tgt.chordSet := by
  rw [d.tgt_chordSet]
  refine hasArcCollars_segment ?_ (isOpen_inside isJordanCurve_modelCurve.isClosed) ?_ ?_ ?_
  · intro h
    have := (Plane.mk_inj h).2
    norm_num at this
  · exact fun h => inside_subset_compl h (tgtPos_mem_modelCurve d.abs_xa d.abs_xb 1)
  · exact fun h => inside_subset_compl h (tgtPos_mem_modelCurve d.abs_xa d.abs_xb 4)
  · rw [← d.tgt_chordSet]; exact d.isCrosscutTarget.sdiff_subset

theorem targetRealization_cell_face (k : Bool) :
    d.targetRealization.cell (.face k) = inside (d.tgt.arcOf k ∪ d.tgt.chordSet) := rfl

/-- **The two target 2-cells exhaust `Q° ∖ [u(a), u(b)]`.** -/
theorem target_cells_cover (harc : ∀ A : Set Plane, IsArc A → IsConnected Aᶜ) :
    inside modelCurve \ d.tgt.chordSet =
      d.targetRealization.cell (.face false) ∪ d.targetRealization.cell (.face true) :=
  d.isCrosscutTarget.inside_diff_eq (fun _ h => h.isSeparating harc) d.isCutPairTarget
    d.hasArcCollarsTarget

/-- **The labelling of the two target 2-cells.** -/
theorem target_closure_cell_inter (harc : ∀ A : Set Plane, IsArc A → IsConnected Aᶜ)
    (k : Bool) :
    closure (d.targetRealization.cell (.face k)) ∩ modelCurve = d.tgt.arcOf k := by
  cases k
  · exact d.isCrosscutTarget.closure_side_inter (fun _ h => h.isSeparating harc) d.isCutPairTarget
  · exact d.isCrosscutTarget.closure_side_inter (fun _ h => h.isSeparating harc)
      d.isCutPairTarget.symm


end InitialData

/-! ### `prop:initial-pair`: an initial matched pair exists

The two open corner arcs the blueprint chooses `a` and `b` from are the relative interiors of
two *opposite* sides of the square, pulled back by `u`. They are relatively open in `C` and
nonempty, so the countable dense set of strongly accessible points of
`prop:countable-strong-access` meets both; `lem:tangent-cone` and `lem:accessible-endpoints`
then supply the polygonal crosscut. -/

/-- The relative interior of the top side of the square. -/
def openTop : Set Plane := {p : Plane | |p 0| < 1 ∧ 0 < p 1} ∩ modelCurve

/-- The relative interior of the bottom side — the side *opposite* the top one. -/
def openBottom : Set Plane := {p : Plane | |p 0| < 1 ∧ p 1 < 0} ∩ modelCurve

theorem isOpen_topBand : IsOpen {p : Plane | |p 0| < 1 ∧ 0 < p 1} := by
  have h1 : IsOpen {p : Plane | |p 0| < 1} :=
    isOpen_lt (continuous_abs.comp (Plane.continuous_coord 0)) continuous_const
  have h2 : IsOpen {p : Plane | 0 < p 1} := isOpen_lt continuous_const (Plane.continuous_coord 1)
  exact h1.inter h2

theorem isOpen_bottomBand : IsOpen {p : Plane | |p 0| < 1 ∧ p 1 < 0} := by
  have h1 : IsOpen {p : Plane | |p 0| < 1} :=
    isOpen_lt (continuous_abs.comp (Plane.continuous_coord 0)) continuous_const
  have h2 : IsOpen {p : Plane | p 1 < 0} := isOpen_lt (Plane.continuous_coord 1) continuous_const
  exact h1.inter h2

theorem mem_openTop {p : Plane} : p ∈ openTop ↔ p 1 = 1 ∧ |p 0| < 1 := by
  constructor
  · rintro ⟨⟨h0, hpos⟩, hm⟩
    have hmax : max |p 0| |p 1| = 1 := hm
    refine ⟨?_, h0⟩
    rcases max_choice |p 0| |p 1| with h | h
    · exact absurd (h ▸ hmax) (ne_of_lt h0)
    · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).1 (h ▸ hmax) with h' | h'
      · exact h'
      · linarith
  · rintro ⟨h1, h0⟩
    refine ⟨⟨h0, by rw [h1]; norm_num⟩, ?_⟩
    change max |p 0| |p 1| = 1
    rw [h1, show |(1:ℝ)| = 1 by norm_num]
    exact max_eq_right h0.le

theorem mem_openBottom {p : Plane} : p ∈ openBottom ↔ p 1 = -1 ∧ |p 0| < 1 := by
  constructor
  · rintro ⟨⟨h0, hneg⟩, hm⟩
    have hmax : max |p 0| |p 1| = 1 := hm
    refine ⟨?_, h0⟩
    rcases max_choice |p 0| |p 1| with h | h
    · exact absurd (h ▸ hmax) (ne_of_lt h0)
    · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).1 (h ▸ hmax) with h' | h'
      · linarith
      · exact h'
  · rintro ⟨h1, h0⟩
    refine ⟨⟨h0, by rw [h1]; norm_num⟩, ?_⟩
    change max |p 0| |p 1| = 1
    rw [h1, show |(-1:ℝ)| = 1 by norm_num]
    exact max_eq_right h0.le

theorem openTop_nonempty : (openTop).Nonempty :=
  ⟨Plane.mk 0 1, mem_openTop.2 ⟨rfl, by norm_num⟩⟩

theorem openBottom_nonempty : (openBottom).Nonempty :=
  ⟨Plane.mk 0 (-1), mem_openBottom.2 ⟨rfl, by norm_num⟩⟩

/-- A dense subset of `C` meets every nonempty relatively open subset of `C`. -/
theorem exists_mem_inter_of_dense {C A U W : Set Plane} (hAC : A ⊆ C) (hdense : C ⊆ closure A)
    (hW : IsOpen W) (hU : U = W ∩ C) (hne : U.Nonempty) : (A ∩ U).Nonempty := by
  obtain ⟨z, hz⟩ := hne
  have hzC : z ∈ C := (hU ▸ hz).2
  have hzW : z ∈ W := (hU ▸ hz).1
  obtain ⟨y, hyW, hyA⟩ := _root_.mem_closure_iff.1 (hdense hzC) W hW hzW
  exact ⟨y, hyA, hU ▸ ⟨hyW, hAC hyA⟩⟩

variable {C : Set Plane}

/-- **`prop:initial-pair`.** Every Jordan curve carries an initial matched pair: a common
abstract cell structure with an admissible realization in `C ∪ D` — `C` subdivided at the
`u`-preimages of the four corners and at two strongly accessible points `a, b` of nonadjacent
corner arcs, together with a polygonal crosscut of `D` from `a` to `b` — and an admissible
realization in `Q`, namely `S` correspondingly subdivided together with the straight chord
`[u(a), u(b)]`.

`harc` is `thm:arc-complement`, the standing hypothesis of `thm:jordan` in this library. -/
theorem exists_initialData (harc : ∀ A : Set Plane, IsArc A → IsConnected Aᶜ)
    (hC : IsJordanCurve C) : Nonempty (InitialData C) := by
  have hsep : IsSeparating C := hC.isSeparating harc
  obtain ⟨u, w, hhom⟩ := exists_isSetHomeoOn_modelCurve hC
  -- the countable dense set of strongly accessible points
  have hDmax : ∀ q ∈ inside C, connectedComponentIn Cᶜ q ⊆ inside C := by
    intro q hq z hz
    refine ⟨connectedComponentIn_subset _ _ hz, ?_⟩
    rw [← connectedComponentIn_eq hz]
    exact hq.2
  have hCD : C ⊆ closure (inside C) := by
    intro x hx
    have hxf : x ∈ frontier (inside C) := by rw [hsep.frontier_inside]; exact hx
    exact hxf.1
  obtain ⟨A, hAC, -, hAacc, hCA⟩ := exists_countable_dense_stronglyAccessible hC.isCompact
    hC.nonempty hsep.isOpen_inside inside_subset_compl hDmax hCD
  -- the two open corner arcs, relatively open in `C` and nonempty
  obtain ⟨W₁, hW₁, hW₁eq⟩ := hhom.symm.image_isRelOpen isOpen_topBand (U := openTop) rfl
  obtain ⟨W₂, hW₂, hW₂eq⟩ := hhom.symm.image_isRelOpen isOpen_bottomBand (U := openBottom) rfl
  obtain ⟨a₀, ha₀A, ha₀⟩ := exists_mem_inter_of_dense hAC hCA hW₁ hW₁eq
    (openTop_nonempty.image w)
  obtain ⟨b₀, hb₀A, hb₀⟩ := exists_mem_inter_of_dense hAC hCA hW₂ hW₂eq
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
  -- the two chosen boundary points
  have haC : w q₁ ∈ C := hhom.mapsTo_inv hq₁m
  have hbC : w q₂ ∈ C := hhom.mapsTo_inv hq₂m
  have hab : w q₁ ≠ w q₂ := by
    intro h
    have := hhom.rightInvOn hq₁m
    rw [h, hhom.rightInvOn hq₂m] at this
    rw [← this] at hq₁1
    rw [hq₂1] at hq₁1
    norm_num at hq₁1
  -- the polygonal crosscut
  obtain ⟨ws, -, -, -, hwsin, hwsarc, -⟩ := exists_crosscut_of_polyAccessible
    hsep.isOpen_inside hsep.isConnected_inside.isPreconnected
    (Set.disjoint_left.2 fun x hx => inside_subset_compl hx) hab haC hbC
    (hAacc _ ha₀A).polyAccessible (hAacc _ hb₀A).polyAccessible
  obtain ⟨f, hfc, hfi, hfim, hf0, hf1⟩ := hwsarc
  refine ⟨{ u := u, w := w, homeo := hhom, curve := hC, xa := xa, xb := xb
            abs_xa := hq₁0, abs_xb := hq₂0
            cross := f
            continuousOn_cross := hfc, injOn_cross := hfi
            cross_zero := by rw [hf0, hq₁eq]
            cross_one := by rw [hf1, hq₂eq]
            cross_inside := ?_
            polygonal_cross := ?_ }⟩
  · rw [hfim, ← hq₁eq, ← hq₂eq]
    intro z hz
    exact hwsin ⟨hz.1, by simpa [hf0, hf1] using hz.2⟩
  · rw [hfim]
    exact ⟨ws, rfl⟩


/-- **`prop:initial-pair`, assembled.** There is a matched pair whose source realization is `C`
subdivided at the `u`-preimages of the four corners of `Q` and at two further points `a, b` of
the countable dense strongly accessible set lying in two nonadjacent corner arcs, together with
one polygonal crosscut of `D` from `a` to `b`, and whose target realization is `S`
correspondingly subdivided together with the straight chord `[u(a), u(b)]`.

Both realizations realize the one `Schoenflies.initialStructure`, so clause 1 of
`def:matched-pair` is definitional; clause 2 is the last conjunct; clause 3 is
`InitialData.skeletonHomeo` together with `InitialData.skeletonHomeo_cross`. Admissibility
(`def:admissible-graph`) is the first six conjuncts.

Everything here is available separately, as a function of the `InitialData` produced: this
bundle exists so that the blueprint statement appears once, in one place. `def:generated-
structure` builds every later stage from `InitialData.sourceRealization`,
`InitialData.targetRealization` and `InitialData.skeletonHomeo`, and needs them as data, not as
the content of an existential. -/
theorem initial_pair (harc : ∀ A : Set Plane, IsArc A → IsConnected Aᶜ) (hC : IsJordanCurve C) :
    ∃ d : InitialData C,
      (d.sourceRealization.graph).IsTwoConnected ∧
      (d.targetRealization.graph).IsTwoConnected ∧
      d.sourceRealization.outerSet = C ∧
      d.targetRealization.outerSet = modelCurve ∧
      IsConnected d.sourceRealization.nonboundary ∧
      IsConnected d.targetRealization.nonboundary ∧
      IsPolygonal d.crossSet ∧
      d.tgt.chordSet = segment ℝ (d.u d.a) (d.u d.b) ∧
      (∀ x ∈ C, d.skeletonHomeo.toFun x = d.u x) := by
  obtain ⟨d⟩ := exists_initialData harc hC
  exact ⟨d, d.isTwoConnected_sourceRealization, d.isTwoConnected_targetRealization,
    d.sourceRealization_outerSet, d.targetRealization_outerSet,
    d.isConnected_sourceRealization_nonboundary, d.isConnected_targetRealization_nonboundary,
    d.polygonal_cross, by rw [d.tgt_chordSet, d.u_apply_a, d.u_apply_b],
    fun x hx => d.skeletonHomeo_eq_u hx⟩


end Schoenflies

end

-- Schoenflies.Inversion
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/




/-!
# Inversion in the unit circle, and the density of strongly accessible points

Two consequences of the Jordan curve theorem which have nothing to do with one another beyond
becoming available at the same moment.

## Inversion exchanges the two sides

Inversion about the unit circle centred at `a`,

    I_a(x) = a + (x - a) / ‖x - a‖²,

is the device that turns the *bounded* Schönflies theorem into the unbounded one: it swaps the
two sides of a Jordan curve `C` around any interior point `a`, sending the exterior of `C` onto
the interior of `C^a = I_a(C)` punctured at `a`. So a closed-interior extension for `C^a`,
pushed back through `I_a`, is a closed-*exterior* extension for `C`, which is
`prop:exterior-extension` and the second half of `thm:main`.

The map is Mathlib's `EuclideanGeometry.inversion a 1`, repackaged here as `Schoenflies.invert`
with the three facts the geometry needs: `Schoenflies.dist_invert_center`
(`‖I_a(x) - a‖ = 1/‖x - a‖`), `Schoenflies.invert_involutive`, and continuity away from `a`.
`Schoenflies.invertHomeo` bundles it as a self-homeomorphism of the punctured plane, which is
the form the conjugation `I_b ∘ f ∘ I_a` of `prop:exterior-extension` will want.

The proof of `lem:inversion-sides` is the blueprint's. Put `U = I_a(Ext C) ∪ {a}`. It is

* *open*: away from `a` because `I_a` is a homeomorphism of the punctured plane, and at `a`
  because `C ∪ Int(C)` is bounded, so the complement of a large closed ball `B̄(a, R)` lies in
  `Ext(C)` and inverts onto `B(a, 1/R) ∖ {a}`;
* *bounded*: a ball `B(a, δ)` lies in `Int(C)`, so exterior points stay at distance `≥ δ` from
  `a` and their inverses at distance `≤ 1/δ`;
* *connected*: the continuous image of `Ext(C)`, together with `a`, which is a limit of it
  because `Ext(C)` is unbounded;
* *bounded by `C^a`*: the third region `I_a(Int(C) ∖ {a})` is open, so the frontier of `U` can
  only be `C^a`, and every point of `C^a` is in it because `C = ∂Ext(C)`.

Being open, connected and with frontier disjoint from `(C^a)ᶜ`, `U` is a component of `(C^a)ᶜ`
(`Schoenflies.Plane.connectedComponentIn_eq_of_frontier_disjoint`); being bounded, it is
`Int(C^a)`.

## The closed-exterior extension

`prop:exterior-extension` is the short assembly that sits on top of it, stated parametrically
over `prop:pointed-extension`. `Schoenflies.PointedInteriorExtension` is that interface, written
out: the bounded theorem with a prescribed interior point. `Schoenflies/Endgame.lean` derives
it from the closed-interior extension together with `lem:square-point-mover`, and
`Schoenflies/JordanSchoenflies.lean` supplies the square-extension input.

The assembly needs a name for "restricts to a homeomorphism onto", since it composes four of
them; `Schoenflies.IsHomeoOn` is that, in the unbundled `Schoenflies.Plane.IsSquareMover`
style.

## Density of strongly accessible points

`lem:tangent-dense` is three lines on top of `thm:jordan` and `lem:nearest-strong`: a point of
`C` is a limit of points of the region because `C` is the region's frontier, and the nearest
point of `C` to such a point is strongly accessible and no further from `p` than twice the
distance we started with. It is stated here for either region, since nothing in the argument
distinguishes them.

Everything below inherits the standing hypothesis of `thm:jordan` on `main`,

    harc : ∀ A : Set Plane, IsArc A → IsConnected Aᶜ

threaded verbatim through every statement that consumes
`Schoenflies.IsJordanCurve.isSeparating`. The two density statements, which are about an
abstract `IsSeparating` curve, do not need it.

## Blueprint

* `Schoenflies.invert` and its algebra — the map `I_a` of §"The closed exteriors".
* `Schoenflies.invertHomeo` — "`I_a` is an involutive homeomorphism of `ℝ² ∖ {a}`".
* `Schoenflies.IsJordanCurve.invert_image` — "`C^a` is a Jordan curve", the first sentence of
  the proof of `lem:inversion-sides`.
* `Schoenflies.invert_image_outside`, `Schoenflies.invert_image_outside_union_singleton`,
  `Schoenflies.invert_image_inside_diff`, `Schoenflies.invert_image_union_outside`,
  `Schoenflies.inversion_sides` — `lem:inversion-sides`.
* `Schoenflies.exists_stronglyAccessible_dist_lt`, `Schoenflies.tangent_dense`,
  `Schoenflies.tangent_dense_inside` — `lem:tangent-dense`.
* `Schoenflies.PointedInteriorExtension` — the `prop:pointed-extension` interface, discharged
  by `Schoenflies.pointed_extension` in `Schoenflies/Endgame.lean`.
* `Schoenflies.exterior_extension` — `prop:exterior-extension`, parametrically on that interface.
* `Schoenflies.IsHomeoOn` — no blueprint statement; the language "restricts to a homeomorphism
  of `S` onto `T`" that `prop:exterior-extension` is phrased in.
-/

open Bornology Metric Set

namespace Schoenflies

variable {C Ω : Set Plane} {a p x y : Plane} {ε : ℝ}

/-! ### Inversion about the unit circle centred at a point

`Schoenflies.invert a` is `EuclideanGeometry.inversion a 1`, which Mathlib defines for every
point including the centre, sending `a` to itself. That convention is what makes
`Schoenflies.invert_involutive` hypothesis-free, and it costs nothing: every statement below
that cares about the centre says so. -/

/-- Inversion about the unit circle centred at `a`: `I_a(x) = a + (x - a)/‖x - a‖²`, extended
by `I_a(a) = a` so that it is an involution of the whole plane. -/
noncomputable def invert (a x : Plane) : Plane := EuclideanGeometry.inversion a 1 x

theorem invert_apply (a x : Plane) : invert a x = a + (‖x - a‖ ^ 2)⁻¹ • (x - a) := by
  unfold invert EuclideanGeometry.inversion
  rw [dist_eq_norm]
  simp [add_comm]

@[simp] theorem invert_center (a : Plane) : invert a a = a :=
  EuclideanGeometry.inversion_self a 1

/-- The defining metric identity: inversion inverts the distance to the centre. -/
theorem dist_invert_center (a x : Plane) : dist (invert a x) a = (dist x a)⁻¹ := by
  rw [invert, EuclideanGeometry.dist_inversion_center]
  simp

theorem invert_invert (a x : Plane) : invert a (invert a x) = x :=
  EuclideanGeometry.inversion_inversion a one_ne_zero x

theorem invert_involutive (a : Plane) : Function.Involutive (invert a) := invert_invert a

theorem invert_injective (a : Plane) : Function.Injective (invert a) :=
  (invert_involutive a).injective

/-- Being an involution, inversion has image and preimage the same operation. This is what
makes openness of an image as cheap as openness of a preimage. -/
theorem invert_image_eq_preimage (a : Plane) (S : Set Plane) :
    invert a '' S = invert a ⁻¹' S :=
  congrFun (invert_involutive a).image_eq_preimage_symm S

@[simp] theorem invert_image_invert_image (a : Plane) (S : Set Plane) :
    invert a '' (invert a '' S) = S := by
  simp [← Set.image_comp, invert_invert]

theorem invert_eq_center_iff : invert a x = a ↔ x = a :=
  EuclideanGeometry.inversion_eq_center one_ne_zero

theorem invert_ne_center (h : x ≠ a) : invert a x ≠ a := fun hc => h (invert_eq_center_iff.1 hc)

theorem continuousAt_invert (h : x ≠ a) : ContinuousAt (invert a) x :=
  ContinuousAt.inversion continuousAt_const continuousAt_const continuousAt_id h

theorem continuousOn_invert (a : Plane) : ContinuousOn (invert a) ({a}ᶜ : Set Plane) :=
  fun _ hx => (continuousAt_invert (by simpa using hx)).continuousWithinAt

/-- An open set missing the centre has open image: on the punctured plane, which is itself
open, inversion is a continuous involution, so the image is a preimage. -/
theorem isOpen_invert_image {S : Set Plane} (hS : IsOpen S) (ha : a ∉ S) :
    IsOpen (invert a '' S) := by
  rw [invert_image_eq_preimage]
  refine (continuousOn_invert a).isOpen_preimage isOpen_compl_singleton ?_ hS
  intro z hz
  simp only [mem_compl_iff, mem_singleton_iff]
  rintro rfl
  exact ha (by simpa using hz)

/-- "`I_a` is an involutive homeomorphism of `ℝ² ∖ {a}`", bundled. Its inverse is itself. -/
@[simps! -isSimp apply]
noncomputable def invertHomeo (a : Plane) : ({a}ᶜ : Set Plane) ≃ₜ ({a}ᶜ : Set Plane) where
  toFun z := ⟨invert a z, fun h =>
    z.2 (mem_singleton_iff.2 (invert_eq_center_iff.1 (mem_singleton_iff.1 h)))⟩
  invFun z := ⟨invert a z, fun h =>
    z.2 (mem_singleton_iff.2 (invert_eq_center_iff.1 (mem_singleton_iff.1 h)))⟩
  left_inv z := Subtype.ext (invert_invert a z)
  right_inv z := Subtype.ext (invert_invert a z)
  continuous_toFun := ((continuousOn_invert a).restrict).subtype_mk _
  continuous_invFun := ((continuousOn_invert a).restrict).subtype_mk _

/-! ### The image of a Jordan curve

Inversion is a homeomorphism on a neighbourhood of a curve avoiding the centre, so it carries
loops to loops. -/

/-- The first sentence of the proof of `lem:inversion-sides`: `C^a = I_a(C)` is a Jordan
curve. -/
theorem IsJordanCurve.invert_image (hC : IsJordanCurve C) (ha : a ∉ C) :
    IsJordanCurve (invert a '' C) := by
  obtain ⟨f, hf, rfl⟩ := hC
  have hmaps : MapsTo f unitInterval ({a}ᶜ : Set Plane) := by
    intro t ht
    simp only [mem_compl_iff, mem_singleton_iff]
    rintro rfl
    exact ha ⟨t, ht, rfl⟩
  refine ⟨invert a ∘ f, ⟨(continuousOn_invert a).comp hf.continuousOn hmaps, ?_, ?_⟩, ?_⟩
  · simp only [Function.comp_apply, hf.closes]
  · exact ((invert_injective a).injOn).comp hf.injOn (mapsTo_univ _ _)
  · rw [Set.image_comp]

/-! ### Inversion exchanges the two sides

The whole of `lem:inversion-sides`. The proof is carried in one theorem, because every step
speaks about the same set `U = I_a(Ext C) ∪ {a}`; the consequences that consumers want are
peeled off afterwards. -/

/-- Everything beyond a large enough closed ball about any point is exterior to a separating
curve: the curve and its interior together are bounded. -/
theorem exists_radius_compl_closedBall_subset_outside (hC : IsSeparating C) (a : Plane) :
    ∃ R > 0, (closedBall a R)ᶜ ⊆ outside C := by
  obtain ⟨r, hr⟩ := (isBounded_iff_subset_closedBall a).1
    (hC.isJordanCurve.isCompact.isBounded.union hC.isBounded_inside)
  refine ⟨max r 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun z hz => ?_⟩
  have hz' : z ∉ C ∪ inside C := fun h =>
    hz (closedBall_subset_closedBall (le_max_left _ _) (hr h))
  have hzc : z ∈ inside C ∪ outside C := by
    rw [inside_union_outside]
    exact fun h => hz' (Or.inl h)
  exact hzc.resolve_left fun h => hz' (Or.inr h)

/-- **`lem:inversion-sides`.** For `a` interior to the Jordan curve `C`, the image of the
exterior of `C` under inversion about `a`, *together with the centre*, is exactly the interior
of `C^a = I_a(C)`.

This is the form the proof produces; `Schoenflies.invert_image_outside` is the blueprint's
statement, obtained by removing `a` from both sides. -/
theorem invert_image_outside_union_singleton
    (harc : ∀ A : Set Plane, IsArc A → IsConnected Aᶜ)
    (hC : IsJordanCurve C) (ha : a ∈ inside C) :
    invert a '' outside C ∪ {a} = inside (invert a '' C) := by
  have hsep : IsSeparating C := hC.isSeparating harc
  have haC : a ∉ C := ha.1
  have haout : a ∉ outside C := Set.disjoint_left.1 disjoint_inside_outside ha
  have houtc : outside C ⊆ ({a}ᶜ : Set Plane) := by
    intro z hz
    simp only [mem_compl_iff, mem_singleton_iff]
    rintro rfl
    exact haout hz
  -- The three ingredients: a big radius `R`, a small radius `δ`, and the openness of the image.
  obtain ⟨R, hR, hRout⟩ := exists_radius_compl_closedBall_subset_outside hsep a
  obtain ⟨δ, hδ, hδin⟩ := Metric.isOpen_iff.1 hsep.isOpen_inside a ha
  have hTopen : IsOpen (invert a '' outside C) :=
    isOpen_invert_image hsep.isOpen_outside haout
  -- Exterior points keep their distance from `a`, since a whole ball about `a` is interior.
  have hfar : ∀ z ∈ outside C, δ ≤ dist z a := by
    intro z hz
    by_contra h
    push Not at h
    exact Set.disjoint_left.1 disjoint_inside_outside (hδin (mem_ball.2 h)) hz
  -- (1) `U` is bounded, by `1/δ`.
  have hUbdd : IsBounded (invert a '' outside C ∪ {a}) := by
    refine (isBounded_iff_subset_closedBall a).2 ⟨δ⁻¹, ?_⟩
    rintro z (⟨w, hw, rfl⟩ | rfl)
    · rw [mem_closedBall, dist_invert_center]
      exact inv_anti₀ hδ (hfar w hw)
    · simpa using inv_nonneg.2 hδ.le
  -- (2) `U` is open: it contains the ball `B(a, 1/R)`, whose inverse image is beyond `B̄(a,R)`.
  have hUball : ball a R⁻¹ ⊆ invert a '' outside C ∪ {a} := by
    intro z hz
    rcases eq_or_ne z a with rfl | hza
    · exact Or.inr rfl
    · refine Or.inl ⟨invert a z, hRout ?_, invert_invert a z⟩
      have hpos : 0 < dist z a := dist_pos.2 hza
      rw [mem_compl_iff, mem_closedBall, dist_invert_center]
      exact not_le.2 (lt_inv_of_lt_inv₀ hpos (mem_ball.1 hz))
  have hUopen : IsOpen (invert a '' outside C ∪ {a}) := by
    have hrw : invert a '' outside C ∪ {a} = invert a '' outside C ∪ ball a R⁻¹ := by
      refine Subset.antisymm (union_subset subset_union_left ?_)
        (union_subset subset_union_left hUball)
      rintro z rfl
      exact Or.inr (mem_ball_self (by positivity))
    rw [hrw]
    exact hTopen.union isOpen_ball
  -- (3) `U` is connected: `a` is a limit of the image of the (unbounded) exterior.
  have hacl : a ∈ closure (invert a '' outside C) := by
    rw [Metric.mem_closure_iff]
    intro e he
    obtain ⟨z, hzout, hzfar⟩ : ∃ z ∈ outside C, e⁻¹ < dist z a := by
      by_contra hcon
      push Not at hcon
      exact hsep.not_isBounded_outside
        ((isBounded_iff_subset_closedBall a).2 ⟨e⁻¹, fun z hz => hcon z hz⟩)
    refine ⟨invert a z, ⟨z, hzout, rfl⟩, ?_⟩
    rw [dist_comm, dist_invert_center]
    exact inv_lt_of_inv_lt₀ he hzfar
  have hUconn : IsPreconnected (invert a '' outside C ∪ {a}) :=
    (hsep.isConnected_outside.image _
      ((continuousOn_invert a).mono houtc)).isPreconnected.subset_closure subset_union_left
      (union_subset subset_closure (by rintro z rfl; exact hacl))
  -- (4) `U` misses `C^a`, since inversion is injective and `a` is not on `C`.
  have hUD : invert a '' outside C ∪ {a} ⊆ (invert a '' C)ᶜ := by
    rintro z (⟨w, hw, rfl⟩ | rfl)
    · rintro ⟨u, hu, huw⟩
      exact hw.1 (invert_injective a huw ▸ hu)
    · rintro ⟨u, hu, hua⟩
      exact haC (invert_eq_center_iff.1 hua ▸ hu)
  -- (5) The third region: the image of the punctured interior is open, and misses `U`.
  have hAopen : IsOpen (invert a '' (inside C \ {a})) :=
    isOpen_invert_image (hsep.isOpen_inside.sdiff isClosed_singleton) (fun h => h.2 rfl)
  have hAU : Disjoint (invert a '' (inside C \ {a})) (invert a '' outside C ∪ {a}) := by
    rw [Set.disjoint_left]
    rintro z ⟨w, ⟨hwin, hwne⟩, rfl⟩ (⟨u, hu, huw⟩ | hza)
    · exact Set.disjoint_left.1 disjoint_inside_outside hwin (invert_injective a huw ▸ hu)
    · exact hwne (mem_singleton_iff.2
        (invert_eq_center_iff.1 (mem_singleton_iff.1 hza)))
  -- The complement of `U` is covered by `C^a` and that third region.
  have hcompl : (invert a '' outside C ∪ {a})ᶜ ⊆
      invert a '' C ∪ invert a '' (inside C \ {a}) := by
    intro z hz
    by_cases hzC : invert a z ∈ C
    · exact Or.inl ⟨invert a z, hzC, invert_invert a z⟩
    · have hmem : invert a z ∈ inside C ∪ outside C := by
        rw [inside_union_outside]; exact hzC
      rcases hmem with hin | hout
      · refine Or.inr ⟨invert a z, ⟨hin, ?_⟩, invert_invert a z⟩
        intro hsing
        have hza : z = a := by
          rw [← invert_invert a z, mem_singleton_iff.1 hsing, invert_center]
        exact hz (Set.mem_union_right _ (mem_singleton_iff.2 hza))
      · exact absurd (show z ∈ invert a '' outside C ∪ {a} from
          Or.inl ⟨invert a z, hout, invert_invert a z⟩) hz
  -- (6) Hence the frontier of `U` is exactly `C^a`.
  have hfrontier : frontier (invert a '' outside C ∪ {a}) = invert a '' C := by
    refine Subset.antisymm (fun z hz => ?_) ?_
    · have hzU : z ∉ invert a '' outside C ∪ {a} := by
        rw [hUopen.frontier_eq] at hz; exact hz.2
      refine (hcompl hzU).resolve_right fun hA => ?_
      exact Set.disjoint_left.1 (hAU.closure_right hAopen) hA (frontier_subset_closure hz)
    · rintro z ⟨w, hwC, rfl⟩
      have hwne : w ≠ a := fun h => haC (h ▸ hwC)
      rw [hUopen.frontier_eq]
      refine ⟨closure_mono subset_union_left
        (mem_closure_image (continuousAt_invert hwne) ?_), fun hmem => hUD hmem ⟨w, hwC, rfl⟩⟩
      rw [← hsep.frontier_outside] at hwC
      exact frontier_subset_closure hwC
  -- (7) `U` is a component of the complement of `C^a`, and it is bounded, so it is the inside.
  have hsepa : IsSeparating (invert a '' C) := (hC.invert_image haC).isSeparating harc
  have haU : a ∈ invert a '' outside C ∪ {a} := Or.inr rfl
  have hcomp : connectedComponentIn (invert a '' C)ᶜ a = invert a '' outside C ∪ {a} :=
    Plane.connectedComponentIn_eq_of_frontier_disjoint hUopen hUconn hUD
      (by rw [hfrontier]; exact Set.inter_compl_self _) haU
  have hain : a ∈ inside (invert a '' C) := ⟨hUD haU, by rw [hcomp]; exact hUbdd⟩
  exact hcomp.symm.trans (hsepa.connectedComponentIn_eq_inside hain)

/-- The centre is never on `C^a`, since it is not on `C`. -/
theorem notMem_invert_image (ha : a ∉ C) : a ∉ invert a '' C := by
  rintro ⟨w, hw, hwa⟩
  exact ha (invert_eq_center_iff.1 hwa ▸ hw)

/-- **`lem:inversion-sides`**, the blueprint's statement:
`I_a(Ext(C)) = Int(C^a) ∖ {a}`. -/
theorem invert_image_outside (harc : ∀ A : Set Plane, IsArc A → IsConnected Aᶜ)
    (hC : IsJordanCurve C) (ha : a ∈ inside C) :
    invert a '' outside C = inside (invert a '' C) \ {a} := by
  rw [← invert_image_outside_union_singleton harc hC ha]
  refine (Set.union_sdiff_cancel_right ?_).symm
  rintro z ⟨⟨w, hw, rfl⟩, hza⟩
  exact Set.disjoint_left.1 disjoint_inside_outside ha
    (invert_eq_center_iff.1 (mem_singleton_iff.1 hza) ▸ hw)

/-- The other half of the exchange: the punctured *interior* of `C` inverts onto the *exterior*
of `C^a`. Not used by `prop:exterior-extension`, but it is what makes the name of the lemma
true. -/
theorem invert_image_inside_diff (harc : ∀ A : Set Plane, IsArc A → IsConnected Aᶜ)
    (hC : IsJordanCurve C) (ha : a ∈ inside C) :
    invert a '' (inside C \ {a}) = outside (invert a '' C) := by
  have haC : a ∉ C := ha.1
  have haout : a ∉ outside C := Set.disjoint_left.1 disjoint_inside_outside ha
  have hins := invert_image_outside_union_singleton harc hC ha
  -- Membership in the outside of `C^a` is "off the curve and off the inside".
  have hout : ∀ z : Plane, z ∈ outside (invert a '' C) ↔
      z ∉ invert a '' C ∧ z ∉ inside (invert a '' C) := by
    intro z
    constructor
    · intro hz
      exact ⟨hz.1, Set.disjoint_left.1 disjoint_inside_outside.symm hz⟩
    · rintro ⟨h1, h2⟩
      have hmem : z ∈ inside (invert a '' C) ∪ outside (invert a '' C) := by
        rw [inside_union_outside]; exact h1
      exact hmem.resolve_left h2
  ext z
  rw [hout z]
  constructor
  · rintro ⟨w, ⟨hwin, hwne⟩, rfl⟩
    refine ⟨fun hmem => ?_, fun hmem => ?_⟩
    · obtain ⟨u, hu, huw⟩ := hmem
      exact hwin.1 (invert_injective a huw ▸ hu)
    · rw [← hins] at hmem
      rcases hmem with ⟨u, hu, huw⟩ | hza
      · exact Set.disjoint_left.1 disjoint_inside_outside hwin (invert_injective a huw ▸ hu)
      · exact hwne (mem_singleton_iff.2 (invert_eq_center_iff.1 (mem_singleton_iff.1 hza)))
  · rintro ⟨h1, h2⟩
    refine ⟨invert a z, ⟨?_, ?_⟩, invert_invert a z⟩
    · -- `I_a z` is not on `C`, else `z` would be on `C^a`; not exterior, else `z` in `Int(C^a)`.
      have hzC : invert a z ∉ C := fun h => h1 ⟨invert a z, h, invert_invert a z⟩
      have hzout : invert a z ∉ outside C := fun h => h2 (by
        rw [← hins]; exact Set.mem_union_left _ ⟨invert a z, h, invert_invert a z⟩)
      have : invert a z ∈ inside C ∪ outside C := by rw [inside_union_outside]; exact hzC
      exact this.resolve_right hzout
    · intro hsing
      exact h2 (by
        rw [← hins]
        refine Set.mem_union_right _ (mem_singleton_iff.2 ?_)
        rw [← invert_invert a z, mem_singleton_iff.1 hsing, invert_center])

/-- The closed-exterior form of `lem:inversion-sides`: inversion carries `C ∪ Ext(C)` onto
`(C^a ∪ Int(C^a)) ∖ {a}`. -/
theorem invert_image_union_outside (harc : ∀ A : Set Plane, IsArc A → IsConnected Aᶜ)
    (hC : IsJordanCurve C) (ha : a ∈ inside C) :
    invert a '' (C ∪ outside C) =
      (invert a '' C ∪ inside (invert a '' C)) \ {a} := by
  rw [Set.image_union, invert_image_outside harc hC ha, Set.union_sdiff_distrib,
    Set.sdiff_singleton_eq_self (notMem_invert_image ha.1)]

/-- **`lem:inversion-sides`, bundled.** `C^a` is a Jordan curve, inversion carries the exterior
of `C` onto the punctured interior of `C^a`, and it *restricts to a homeomorphism* from
`C ∪ Ext(C)` onto `(C^a ∪ Int(C^a)) ∖ {a}`: it is injective and continuous on the source, its
image is the target, and — being an involution — it is its own inverse there, continuous as
well. -/
theorem inversion_sides (harc : ∀ A : Set Plane, IsArc A → IsConnected Aᶜ)
    (hC : IsJordanCurve C) (ha : a ∈ inside C) :
    IsJordanCurve (invert a '' C) ∧
      invert a '' outside C = inside (invert a '' C) \ {a} ∧
      invert a '' (C ∪ outside C) = (invert a '' C ∪ inside (invert a '' C)) \ {a} ∧
      invert a '' ((invert a '' C ∪ inside (invert a '' C)) \ {a}) = C ∪ outside C ∧
      InjOn (invert a) (C ∪ outside C) ∧
      ContinuousOn (invert a) (C ∪ outside C) ∧
      ContinuousOn (invert a) ((invert a '' C ∪ inside (invert a '' C)) \ {a}) := by
  have haC : a ∉ C := ha.1
  have haout : a ∉ outside C := Set.disjoint_left.1 disjoint_inside_outside ha
  have himg := invert_image_union_outside harc hC ha
  have hsrc : C ∪ outside C ⊆ ({a}ᶜ : Set Plane) := by
    rintro z (hz | hz) <;> · simp only [mem_compl_iff, mem_singleton_iff]
                             rintro rfl
                             exact absurd hz (by assumption)
  refine ⟨hC.invert_image haC, invert_image_outside harc hC ha, himg, ?_,
    (invert_injective a).injOn, (continuousOn_invert a).mono hsrc,
    (continuousOn_invert a).mono ?_⟩
  · rw [← himg, invert_image_invert_image]
  · intro z hz
    simp only [mem_compl_iff, mem_singleton_iff]
    rintro rfl
    exact hz.2 rfl

/-- The centre of the inversion is interior to the inverted curve. -/
theorem mem_inside_invert_image (harc : ∀ A : Set Plane, IsArc A → IsConnected Aᶜ)
    (hC : IsJordanCurve C) (ha : a ∈ inside C) : a ∈ inside (invert a '' C) := by
  rw [← invert_image_outside_union_singleton harc hC ha]
  exact Or.inr rfl

/-! ### Homeomorphisms between subsets of the plane

`prop:exterior-extension` is a composition of four restricted homeomorphisms, so it needs a
name for "`f` restricts to a homeomorphism of `S` onto `T`". `Schoenflies.IsHomeoOn` is that
name, written the way `Schoenflies.Plane.IsSquareMover` writes the same thing: unbundled, with
the inverse named, so that composing two of them composes two honest functions `Plane → Plane`
instead of producing a subtype-valued `Homeomorph` that must be unwrapped at every use.

**This notion is general and belongs in a lower module.** It is here because
`prop:exterior-extension` is the first statement that needs it; the integrator should hoist it
(and check that no concurrent branch introduced a twin). -/

/-- `IsHomeoOn f g S T`: the maps `f` and `g` restrict to mutually inverse continuous
bijections between `S` and `T`. -/
structure IsHomeoOn (f g : Plane → Plane) (S T : Set Plane) : Prop where
  /-- `f` carries `S` into `T` -/
  mapsTo : MapsTo f S T
  /-- `g` carries `T` into `S` -/
  mapsTo_inv : MapsTo g T S
  /-- `f` is continuous on `S` -/
  continuousOn : ContinuousOn f S
  /-- `g` is continuous on `T` -/
  continuousOn_inv : ContinuousOn g T
  /-- the two are mutually inverse there -/
  invOn : InvOn g f S T

namespace IsHomeoOn

variable {f g f' g' : Plane → Plane} {S T U S' T' : Set Plane}

theorem symm (h : IsHomeoOn f g S T) : IsHomeoOn g f T S where
  mapsTo := h.mapsTo_inv
  mapsTo_inv := h.mapsTo
  continuousOn := h.continuousOn_inv
  continuousOn_inv := h.continuousOn
  invOn := h.invOn.symm

theorem bijOn (h : IsHomeoOn f g S T) : BijOn f S T :=
  h.invOn.bijOn h.mapsTo h.mapsTo_inv

theorem injOn (h : IsHomeoOn f g S T) : InjOn f S := h.bijOn.injOn

theorem image_eq (h : IsHomeoOn f g S T) : f '' S = T := h.bijOn.image_eq

/-- Composing two restricted homeomorphisms. -/
theorem comp (h : IsHomeoOn f g S T) (h' : IsHomeoOn f' g' T U) :
    IsHomeoOn (f' ∘ f) (g ∘ g') S U where
  mapsTo := h'.mapsTo.comp h.mapsTo
  mapsTo_inv := h.mapsTo_inv.comp h'.mapsTo_inv
  continuousOn := h'.continuousOn.comp h.continuousOn h.mapsTo
  continuousOn_inv := h.continuousOn_inv.comp h'.continuousOn_inv h'.mapsTo_inv
  invOn := h.invOn.comp h'.invOn h.mapsTo h'.mapsTo_inv

/-- Restricting to a smaller pair of sets, once the two `MapsTo` clauses are known there. -/
theorem mono (h : IsHomeoOn f g S T) (hS : S' ⊆ S) (hT : T' ⊆ T) (hf : MapsTo f S' T')
    (hg : MapsTo g T' S') : IsHomeoOn f g S' T' where
  mapsTo := hf
  mapsTo_inv := hg
  continuousOn := h.continuousOn.mono hS
  continuousOn_inv := h.continuousOn_inv.mono hT
  invOn := h.invOn.mono hS hT

/-- Deleting a matched pair of points. This is the step "`Φ*` restricts to a homeomorphism
after the two points `a, b` are removed" of `prop:exterior-extension`. -/
theorem sdiff_singleton (h : IsHomeoOn f g S T) {u v : Plane} (hu : u ∈ S) (huv : f u = v) :
    IsHomeoOn f g (S \ {u}) (T \ {v}) := by
  refine h.mono Set.sdiff_subset Set.sdiff_subset (fun z hz => ⟨h.mapsTo hz.1, ?_⟩)
    (fun w hw => ⟨h.mapsTo_inv hw.1, ?_⟩)
  · -- `f z = v = f u` would force `z = u` by injectivity.
    intro hmem
    exact hz.2 (mem_singleton_iff.2
      (h.injOn hz.1 hu ((mem_singleton_iff.1 hmem).trans huv.symm)))
  · -- `g w = u` would force `w = f u = v`.
    intro hmem
    refine hw.2 (mem_singleton_iff.2 ?_)
    rw [← huv, ← mem_singleton_iff.1 hmem, h.invOn.2 hw.1]

end IsHomeoOn

/-- Inversion restricts to a homeomorphism of any set missing the centre onto its image. -/
theorem isHomeoOn_invert {S : Set Plane} (ha : a ∉ S) :
    IsHomeoOn (invert a) (invert a) S (invert a '' S) where
  mapsTo := Set.mapsTo_image _ _
  mapsTo_inv := by
    rintro z ⟨w, hw, rfl⟩
    rwa [invert_invert]
  continuousOn := (continuousOn_invert a).mono (Set.subset_compl_singleton_iff.2 ha)
  continuousOn_inv := (continuousOn_invert a).mono
    (Set.subset_compl_singleton_iff.2 (notMem_invert_image ha))
  invOn := ⟨fun z _ => invert_invert a z, fun z _ => invert_invert a z⟩

/-! ### The closed-exterior extension

`prop:exterior-extension`, assuming `prop:pointed-extension`. That is the blueprint's own
citation, and it is the one statement of the endgame that is not yet available: it rests on
`thm:closed-interior-extension` (open) together with `lem:square-point-mover`
(`Schoenflies.Plane.exists_squareMover`, on `main`) and `lem:jordan-circle`
(`Schoenflies.IsJordanCurve.homeomorph`, on `main`).

Everything that inversion contributes is here; discharging
`Schoenflies.PointedInteriorExtension` finishes the exterior half of `thm:main`. -/

/-- **`prop:pointed-extension`**, as a hypothesis: a boundary homeomorphism between two Jordan
curves extends to a homeomorphism of the closed interiors carrying one prescribed interior
point to another.

This is *not* a restatement of `prop:exterior-extension`: it is about the two **interiors**,
which is the bounded theorem, and it is what the blueprint proves from
`thm:closed-interior-extension` and `lem:square-point-mover`. -/
def PointedInteriorExtension : Prop :=
  ∀ (C C' : Set Plane) (f g : Plane → Plane) (a b : Plane),
    IsJordanCurve C → IsJordanCurve C' → IsHomeoOn f g C C' → a ∈ inside C → b ∈ inside C' →
      ∃ F G : Plane → Plane,
        IsHomeoOn F G (C ∪ inside C) (C' ∪ inside C') ∧ EqOn F f C ∧ F a = b

/-- **`prop:exterior-extension` (closed-exterior extension).** Every homeomorphism between two
Jordan curves extends to a homeomorphism of their closed exteriors.

Assumes `prop:pointed-extension` (`Schoenflies.PointedInteriorExtension`) and the standing
hypothesis `harc` of `thm:jordan`. The proof is the blueprint's: choose `a ∈ Int(C)` and
`b ∈ Int(C')`, invert about each, extend the conjugated boundary map `I_b ∘ f ∘ I_a` over the
interior of `C^a` so that `a ↦ b`, delete the two centres, and conjugate back — the deleted
punctured closed interiors being exactly the closed exteriors, by `lem:inversion-sides`. -/
theorem exterior_extension (harc : ∀ A : Set Plane, IsArc A → IsConnected Aᶜ)
    (hpt : PointedInteriorExtension) {C C' : Set Plane} {f g : Plane → Plane}
    (hC : IsJordanCurve C) (hC' : IsJordanCurve C') (hfg : IsHomeoOn f g C C') :
    ∃ F G : Plane → Plane, IsHomeoOn F G (C ∪ outside C) (C' ∪ outside C') ∧ EqOn F f C := by
  -- Two interior points, from `thm:jordan`.
  obtain ⟨a, ha⟩ := (hC.isSeparating harc).isConnected_inside.nonempty
  obtain ⟨b, hb⟩ := (hC'.isSeparating harc).isConnected_inside.nonempty
  have haC : a ∉ C := ha.1
  have hbC' : b ∉ C' := hb.1
  -- Inversion, on the curves alone …
  have hIa : IsHomeoOn (invert a) (invert a) C (invert a '' C) := isHomeoOn_invert haC
  have hIb : IsHomeoOn (invert b) (invert b) C' (invert b '' C') := isHomeoOn_invert hbC'
  -- … and on the closed exteriors, which is `lem:inversion-sides`.
  have haout : a ∉ C ∪ outside C := by
    rintro (h | h)
    · exact haC h
    · exact Set.disjoint_left.1 disjoint_inside_outside ha h
  have hbout : b ∉ C' ∪ outside C' := by
    rintro (h | h)
    · exact hbC' h
    · exact Set.disjoint_left.1 disjoint_inside_outside hb h
  have hEa : IsHomeoOn (invert a) (invert a) (C ∪ outside C)
      ((invert a '' C ∪ inside (invert a '' C)) \ {a}) := by
    rw [← invert_image_union_outside harc hC ha]
    exact isHomeoOn_invert haout
  have hEb : IsHomeoOn (invert b) (invert b) (C' ∪ outside C')
      ((invert b '' C' ∪ inside (invert b '' C')) \ {b}) := by
    rw [← invert_image_union_outside harc hC' hb]
    exact isHomeoOn_invert hbout
  -- The conjugated boundary homeomorphism `f* = I_b ∘ f ∘ I_a : C^a → (C')^b`.
  have hstar : IsHomeoOn (invert b ∘ f ∘ invert a) (invert a ∘ g ∘ invert b)
      (invert a '' C) (invert b '' C') := by
    have := (hIa.symm.comp hfg).comp hIb
    simpa [Function.comp_assoc] using this
  -- Extend it over the interior of `C^a`, sending `a` to `b`.
  obtain ⟨Φ, Ψ, hΦ, hΦeq, hΦa⟩ := hpt (invert a '' C) (invert b '' C') _ _ a b
    (hC.invert_image haC) (hC'.invert_image hbC') hstar
    (mem_inside_invert_image harc hC ha) (mem_inside_invert_image harc hC' hb)
  -- Delete the two centres, then conjugate back.
  have hΦ' := hΦ.sdiff_singleton
    (Set.mem_union_right _ (mem_inside_invert_image harc hC ha)) hΦa
  refine ⟨invert b ∘ Φ ∘ invert a, invert a ∘ Ψ ∘ invert b, ?_, ?_⟩
  · have := (hEa.comp hΦ').comp hEb.symm
    simpa [Function.comp_assoc] using this
  · -- On `C` the conjugate is `f`, because `I_a` and `I_b` are involutions.
    intro z hz
    have h1 : invert a z ∈ invert a '' C := ⟨z, hz, rfl⟩
    simp only [Function.comp_apply, hΦeq h1, invert_invert]

/-! ### Density of strongly accessible points

`lem:tangent-dense`. Nothing here distinguishes the two regions, so the lemma is proved for
either. The hypotheses are those of `Schoenflies.stronglyAccessible_of_isMinOn`: the region
swallows the component of each of its points, and the curve is in its closure — which for a
separating curve is `C = ∂Ω`. -/

/-- The core estimate. If `C` is compact and every point of `C` is a limit of points of `Ω`,
and `Ω` swallows the component in `Cᶜ` of each of its points, then near any `p ∈ C` there is a
strongly accessible point of `C`: pick `q ∈ Ω` within `ε/2` of `p`, and take the point of `C`
nearest to `q`; it is strongly accessible by `lem:nearest-strong` and within `2‖q - p‖` of
`p`. -/
theorem exists_stronglyAccessible_dist_lt (hCcpt : IsCompact C) (hCne : C.Nonempty)
    (hΩC : Ω ⊆ Cᶜ) (hΩmax : ∀ q ∈ Ω, connectedComponentIn Cᶜ q ⊆ Ω) (hCΩ : C ⊆ closure Ω)
    (hp : p ∈ C) (hε : 0 < ε) :
    ∃ b ∈ C, StronglyAccessible Ω b ∧ dist b p < ε := by
  obtain ⟨q, hqΩ, hqp⟩ := Metric.mem_closure_iff.1 (hCΩ hp) (ε / 2) (by linarith)
  -- A nearest point of `C` to `q`; `C` is compact and nonempty.
  obtain ⟨b, hbC, hbmin⟩ :=
    hCcpt.exists_isMinOn hCne (Continuous.continuousOn (continuous_const.dist continuous_id))
  have hmin : ∀ c ∈ C, dist q b ≤ dist q c := fun c hc => isMinOn_iff.1 hbmin c hc
  refine ⟨b, hbC, stronglyAccessible_of_isMinOn (hΩC hqΩ) hbC hmin (hΩmax q hqΩ), ?_⟩
  -- `‖b - p‖ ≤ ‖b - q‖ + ‖q - p‖ ≤ 2‖q - p‖ < ε`.
  have h1 : dist q b ≤ dist q p := hmin p hp
  have h2 : dist b p ≤ dist b q + dist q p := dist_triangle _ _ _
  rw [dist_comm q b] at h1
  rw [dist_comm p q] at hqp
  linarith

/-- **`lem:tangent-dense` (density of strongly accessible points)**, for either region of a
separating Jordan curve: the points of `C` strongly accessible from `Ω` are dense in `C`. -/
theorem tangent_dense (hC : IsSeparating C) (hΩ : IsRegionOf C Ω) :
    C ⊆ closure {b ∈ C | StronglyAccessible Ω b} := by
  intro p hp
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨b, hbC, hbacc, hbp⟩ := exists_stronglyAccessible_dist_lt
    hC.isJordanCurve.isCompact hC.isJordanCurve.nonempty hΩ.subset_compl
    (fun q hq => (hΩ.connectedComponentIn_eq hC hq).le) (hΩ.subset_closure hC) hp hε
  exact ⟨b, ⟨hbC, hbacc⟩, by rwa [dist_comm]⟩

/-- `lem:tangent-dense` in the blueprint's own setting, `D = Int(C)`. -/
theorem tangent_dense_inside (hC : IsSeparating C) :
    C ⊆ closure {b ∈ C | StronglyAccessible (inside C) b} :=
  tangent_dense hC (IsRegionOf.inside C)

/-- `lem:tangent-dense` for a Jordan curve, threading the standing hypothesis of
`thm:jordan`. -/
theorem IsJordanCurve.tangent_dense (harc : ∀ A : Set Plane, IsArc A → IsConnected Aᶜ)
    (hC : IsJordanCurve C) :
    C ⊆ closure {b ∈ C | StronglyAccessible (inside C) b} :=
  tangent_dense_inside (hC.isSeparating harc)

end Schoenflies

end

-- Schoenflies.ArcComplement
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/






/-!
# A simple arc does not separate the plane

`thm:arc-complement`.  Two points off a simple arc `A` are covered by a chain of small
axis-parallel squares strung along `A`; the two points lie in the outer face of every
consecutive pair of links, hence — by `lem:outer-chain` — in the outer face of the whole chain,
which is an open connected set missing `A`.  `lem:polygonal-connected` then joins them there.

## The single-ambient-graph obligation, and how it is met

`Graph.IsPlaneChain` requires every link `Γ i` to be a subgraph of **one** ambient plane graph
with **one** drawing.  A link built as the polygonal overlay of its own squares would *not*
qualify: the total overlay cuts those same segments at the crossings with the squares of other
links as well, so a sub-overlay has edges the total overlay has subdivided further.

The construction is therefore inverted.  `familyPieces c N r` is **one** list holding the four
sides of every small square; `familyOverlay c N r` is the one overlay of that list; and a link
is carved out of it by restricting the *edge set*:

* `segGraph S` — the plane graph spanned by a set `S` of straight edges, with the ends of those
  edges as vertices.  `overlayGraph pieces points = segGraph {Q | Q ∈ overlayPieces pieces
  points}` holds by `rfl`, so `segGraph_mono` turns a subset of the overlay's edges into a
  subgraph of the overlay with nothing to prove.
* `squareGraph pieces points c r` — the edges of the overlay lying on the boundary of the square
  of radius `r` about `c`, spanned.  It occupies exactly that boundary
  (`pointSet_squareGraph`), and every cut point on the boundary is one of its vertices
  (`mem_vertexSet_squareGraph`), which is what `Graph.IsTwoConnected.union` needs.
* `familyChain c N m r i` — the `i`-th link: `Graph.chainUnion` of the `m + 1` square graphs of
  the `i`-th coarse subarc.  Consecutive links share the square at the sample they have in
  common; nonconsecutive links are disjoint.

`isPlaneChain_familyChain` is the theorem that this family is a `Graph.IsPlaneChain`, stated for
an arbitrary family of centres `c : ℕ → Plane` with two geometric hypotheses — consecutive
centres closer than one radius, nonconsecutive-block centres further apart than two radii.  The
arc enters only in `exists_face_of_notMem_arc`, where `c j = α(j/N)`.

## What is assumed

Three hypotheses, all named in the statements that carry them.

* `SquaresTwoConnected` — **the part of a polygonal overlay lying on the boundary of one of its
  squares is 2-connected.**  That part is the subdivided boundary cycle of an axis-parallel
  square: four sides, cut at finitely many interior points, every cut point a vertex, the four
  corners among the vertices.  It is a cycle, so `Graph.IsLongCycle.isTwoConnected` finishes;
  what a discharger must build is the cyclic order of the cut points along the four sides, for
  which `Schoenflies/SegmentOrder.lean` is the tool.  Nothing about the arc, the chain or the
  outer face enters the statement.
* `Graph.CrosscutExists` and `Graph.CrosscutEncloses` — the two halves of the descent step of
  `lem:outer-chain`, quoted from `Schoenflies/OuterChain.lean` unchanged.  Because the chain is
  built from choices made inside the proof of `exists_face_of_notMem_arc`, they appear there in
  ∀-form: `CrosscutExists` conditioned on `Graph.IsPlaneChain` (which is how a discharger will
  state it) and `CrosscutEncloses` for every point.

## Blueprint

* `segGraph`, `squareGraph`, `familyPieces`, `familyOverlay`, `familySquare`, `familyChain` —
  the construction of the proof of `thm:arc-complement`: "around every sample draw the boundary
  of the axis-parallel square of `ℓ^∞`-radius `δ/4`, and let `Γ_i` be the polygonal overlay
  (`lem:polygonal-overlay`) of the square boundaries associated with `A_i`".
* `familyChain_isTwoConnected` — "it follows inductively from `lem:union-two-connected` that
  `Γ_i` is 2-connected".
* `isPlaneChain_familyChain` — "consecutive graphs `Γ_i, Γ_{i+1}` share the square at their
  common sample.  If `|i-j| ≥ 2`, then `Γ_i` and `Γ_j` are disjoint".
* `outer_of_notMem_closedSquare`, `outerOnPairs_familyChain` — "the graph `Γ_i ∪ Γ_{i+1}` is
  contained in the `ℓ^∞`-square of radius `3d` centered at `a_i` … both `p` and `q` lie outside
  this containing square and hence in the outer face of the pair".
* `notMem_face_of_mem_openSquare` — "if it lies inside, the boundary cycle of that square
  separates it from the outer face of `G`".
* `exists_face_of_notMem_arc` — the whole proof of `thm:arc-complement` up to the last sentence.
* `isConnected_compl_arc`, `exists_simple_poly_compl_arc` — **`thm:arc-complement`**: the
  complement of a simple arc is connected, and any two of its points are joined in it by a
  simple polygonal arc.
-/

open Metric Set unitInterval
open scoped Graph

namespace Schoenflies

/-! ## Part 1: the subgraph of the plane spanned by a set of straight edges -/

/-- **The plane graph spanned by a set of straight edges.**  Its vertices are the ends of
those edges and an edge links its two ends in either order — the shape of
`Schoenflies.overlayGraph`, with the edge list replaced by an arbitrary set.

This exists so that a *part* of one overlay can be spoken about as a graph in its own right
while remaining a subgraph of the whole overlay (`segGraph_mono`).  Building the part as an
overlay of its own source segments would not do: the total overlay cuts those segments at more
points, so a sub-overlay is not a subgraph of it. -/
def segGraph (S : Set Piece) : Graph Plane Piece where
  vertexSet := {v | ∃ P ∈ S, v = P.1 ∨ v = P.2}
  IsLink P x y := P ∈ S ∧ ((x = P.1 ∧ y = P.2) ∨ (x = P.2 ∧ y = P.1))
  edgeSet := S
  isLink_symm := fun _ _ => ⟨fun _ _ h => ⟨h.1, by tauto⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro P x y v w ⟨-, hxy⟩ ⟨-, hvw⟩
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink := by
    intro P
    exact ⟨fun hP => ⟨P.1, P.2, hP, Or.inl ⟨rfl, rfl⟩⟩, fun ⟨_, _, hP, _⟩ => hP⟩
  left_mem_of_isLink := by
    rintro P x y ⟨hP, h⟩
    exact ⟨P, hP, by tauto⟩

variable {S T : Set Piece} {P : Piece} {x y v : Plane}

@[simp] theorem segGraph_vertexSet (S : Set Piece) :
    V(segGraph S) = {v | ∃ P ∈ S, v = P.1 ∨ v = P.2} := rfl

@[simp] theorem segGraph_edgeSet (S : Set Piece) : E(segGraph S) = S := rfl

@[simp] theorem segGraph_isLink :
    (segGraph S).IsLink P x y ↔ P ∈ S ∧ ((x = P.1 ∧ y = P.2) ∨ (x = P.2 ∧ y = P.1)) := Iff.rfl

theorem mem_vertexSet_segGraph : v ∈ V(segGraph S) ↔ ∃ P ∈ S, v = P.1 ∨ v = P.2 := Iff.rfl

/-- An end of an edge is a vertex. -/
theorem mem_vertexSet_segGraph_of_end (hP : P ∈ S) (h : v = P.1 ∨ v = P.2) :
    v ∈ V(segGraph S) := ⟨P, hP, h⟩

/-- **More edges, larger graph.**  This is the whole point of `segGraph`: the pieces of the
chain are subgraphs of one ambient overlay by construction. -/
theorem segGraph_mono (h : S ⊆ T) : segGraph S ≤ segGraph T where
  vertexSet_mono := by rintro v ⟨P, hP, hv⟩; exact ⟨P, h hP, hv⟩
  isLink_mono := by rintro P a b ⟨hP, hab⟩; exact ⟨h hP, hab⟩

theorem segGraph_finite (hS : S.Finite) : Graph.Finite (segGraph S) where
  finite_vertexSet := by
    refine Set.Finite.subset ((hS.image (fun P : Piece => P.1)).union
      (hS.image (fun P : Piece => P.2))) ?_
    rintro v ⟨P, hP, rfl | rfl⟩
    exacts [Or.inl ⟨P, hP, rfl⟩, Or.inr ⟨P, hP, rfl⟩]
  finite_edgeSet := hS

/-- **The overlay graph is the graph spanned by its own edge list.**  Definitional, so that a
subset of the overlay pieces spans a subgraph of the overlay with nothing to prove. -/
theorem overlayGraph_eq_segGraph (pieces : List Piece) (points : List Plane) :
    overlayGraph pieces points = segGraph {Q | Q ∈ overlayPieces pieces points} := rfl

/-- What a spanned graph occupies is the union of its segments: every vertex is an end of an
edge, so the vertices add nothing. -/
theorem pointSet_segGraph (S : Set Piece) :
    Graph.pointSet (segGraph S) segmentDrawing = ⋃ P ∈ S, P.seg := by
  ext z
  simp only [Graph.pointSet, mem_union, mem_iUnion, exists_prop, segGraph_vertexSet,
    mem_setOf_eq, segGraph_edgeSet, edgeArc_segmentDrawing]
  constructor
  · rintro (⟨P, hP, hzP⟩ | ⟨P, hP, hzP⟩)
    · refine ⟨P, hP, ?_⟩
      rcases hzP with rfl | rfl
      exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
    · exact ⟨P, hP, hzP⟩
  · rintro ⟨P, hP, hzP⟩
    exact Or.inr ⟨P, hP, hzP⟩

/-! ## Part 2: the part of an overlay lying on one square

The chain graphs are assembled out of these.  Each is the set of overlay edges whose segment
lies on one small square boundary, spanned by `segGraph` — so it is a subgraph of the *total*
overlay, not an overlay of the four sides of that square alone. -/

/-- **Every point of a source segment lies on an overlay edge inside that source segment.**
`Schoenflies.exists_overlayPiece_end_subset` is the same statement for a *cut* point, with the
edge pinned so as to have that point among its ends; this is the plain covering form, and it is
what makes the part of the overlay on a square occupy the whole of that square's boundary. -/
theorem exists_overlayPiece_mem_subset {pieces : List Piece} {points : List Plane}
    {x : Plane} {P₀ : Piece} (hP₀ : P₀ ∈ pieces) (hx : x ∈ P₀.seg) :
    ∃ Q ∈ overlayPieces pieces points, x ∈ Q.seg ∧ Q.seg ⊆ P₀.seg := by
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
  exact ⟨orientPiece Q, mem_overlayPieces.2 ⟨Q, hQpieces, rfl⟩, by rwa [orientPiece_seg],
    by rw [orientPiece_seg]; exact hQsub⟩

variable {pieces : List Piece} {points : List Plane} {c c₁ c₂ : Plane} {r : ℝ}

/-- The edges of an overlay whose segment lies on the boundary of the square of `ℓ^∞`-radius
`r` about `c`. -/
def squareEdges (pieces : List Piece) (points : List Plane) (c : Plane) (r : ℝ) : Set Piece :=
  {Q | Q ∈ overlayPieces pieces points ∧ Q.seg ⊆ frontier (Plane.closedSquare c r)}

/-- **The part of one overlay lying on one square boundary.**  A subgraph of that overlay by
construction (`squareGraph_le`), which is the single-ambient-graph obligation of
`Graph.IsPlaneChain` discharged at the bottom of the tower. -/
def squareGraph (pieces : List Piece) (points : List Plane) (c : Plane) (r : ℝ) :
    Graph Plane Piece :=
  segGraph (squareEdges pieces points c r)

theorem squareEdges_finite : (squareEdges pieces points c r).Finite :=
  (overlayPieces pieces points).finite_toSet.subset fun _ hQ => hQ.1

theorem squareGraph_le : squareGraph pieces points c r ≤ overlayGraph pieces points :=
  segGraph_mono fun _ hQ => hQ.1

instance squareGraph_finite : Graph.Finite (squareGraph pieces points c r) :=
  segGraph_finite squareEdges_finite

theorem pointSet_squareGraph_subset :
    Graph.pointSet (squareGraph pieces points c r) segmentDrawing ⊆
      frontier (Plane.closedSquare c r) := by
  rw [squareGraph, pointSet_segGraph]
  exact iUnion₂_subset fun _ hQ => hQ.2

/-- **The part of the overlay on a square occupies the whole square boundary.**  Every point of
the boundary lies on one of the four sides, and the overlay subdivides that side into pieces
that stay inside it. -/
theorem pointSet_squareGraph (hr : 0 ≤ r) (hsub : ∀ P ∈ squarePieces c r, P ∈ pieces) :
    Graph.pointSet (squareGraph pieces points c r) segmentDrawing =
      frontier (Plane.closedSquare c r) := by
  refine subset_antisymm pointSet_squareGraph_subset fun z hz => ?_
  rw [← cover_squarePieces c hr] at hz
  simp only [cover, mem_iUnion, exists_prop] at hz
  obtain ⟨P₀, hP₀, hzP₀⟩ := hz
  obtain ⟨Q, hQ, hzQ, hQsub⟩ := exists_overlayPiece_mem_subset (points := points) (hsub P₀ hP₀) hzP₀
  have hQfr : Q.seg ⊆ frontier (Plane.closedSquare c r) := by
    rw [← cover_squarePieces c hr]
    exact hQsub.trans fun w hw => mem_iUnion₂.2 ⟨P₀, hP₀, hw⟩
  rw [squareGraph, pointSet_segGraph]
  exact mem_iUnion₂.2 ⟨Q, ⟨hQ, hQfr⟩, hzQ⟩

/-- A cut point on a square boundary is a **vertex** of the part of the overlay on that
square.  This is what turns "two nearby squares meet in two points" into the two common
*vertices* that `Graph.IsTwoConnected.union` consumes. -/
theorem mem_vertexSet_squareGraph (hnd : ∀ P ∈ pieces, P.Nondeg) (hr : 0 ≤ r)
    (hsub : ∀ P ∈ squarePieces c r, P ∈ pieces) {z : Plane} (hz : z ∈ points)
    (hzf : z ∈ frontier (Plane.closedSquare c r)) :
    z ∈ V(squareGraph pieces points c r) := by
  rw [← cover_squarePieces c hr] at hzf
  simp only [cover, mem_iUnion, exists_prop] at hzf
  obtain ⟨P₀, hP₀, hzP₀⟩ := hzf
  obtain ⟨Q, hQ, hend, hQsub⟩ :=
    exists_overlayPiece_end_subset (points := points) hnd hz (hsub P₀ hP₀) hzP₀
  have hQfr : Q.seg ⊆ frontier (Plane.closedSquare c r) := by
    rw [← cover_squarePieces c hr]
    exact hQsub.trans fun w hw => mem_iUnion₂.2 ⟨P₀, hP₀, hw⟩
  exact mem_vertexSet_segGraph_of_end ⟨hQ, hQfr⟩ hend

/-- **Two nearby congruent squares contribute two common vertices**, each a vertex of the part
of the overlay lying on its own square.  With equal centres this produces two vertices of one
square, which is how consecutive links of the chain are shown to meet. -/
theorem exists_two_vertices_squareGraph (hnd : ∀ P ∈ pieces, P.Nondeg)
    (hMeets : MeetsAreCut pieces points) (hr : 0 < r) (hd : Plane.supDist c₁ c₂ < r)
    (h₁ : ∀ P ∈ squarePieces c₁ r, P ∈ pieces) (h₂ : ∀ P ∈ squarePieces c₂ r, P ∈ pieces) :
    ∃ a b : Plane, a ≠ b ∧
      a ∈ V(squareGraph pieces points c₁ r) ∧ a ∈ V(squareGraph pieces points c₂ r) ∧
      b ∈ V(squareGraph pieces points c₁ r) ∧ b ∈ V(squareGraph pieces points c₂ r) := by
  obtain ⟨a, b, hab, ha, hb, haf, hbf⟩ :=
    exists_two_cut_points (points := points) hnd hMeets hr hd h₁ h₂
  exact ⟨a, b, hab,
    mem_vertexSet_squareGraph hnd hr.le h₁ ha haf.1,
    mem_vertexSet_squareGraph hnd hr.le h₂ ha haf.2,
    mem_vertexSet_squareGraph hnd hr.le h₁ hb hbf.1,
    mem_vertexSet_squareGraph hnd hr.le h₂ hb hbf.2⟩

/-! ## Part 3: the chain of square boundaries

Everything here is about a family of centres `c : ℕ → Plane` and one radius `r`; the arc enters
only in Part 5, where `c j = α (j / N)`.  Separating the two keeps the single-ambient-graph
bookkeeping free of parametrisation arithmetic. -/

/-- **The one list of source segments**: the four sides of the square of `ℓ^∞`-radius `r`
about each of the centres `c 0, …, c N`.

The whole proof rests on this being *one* list.  A chain link built as the overlay of its own
squares would not be a subgraph of the total overlay, because the total overlay cuts those
segments at the crossings with squares of other links as well. -/
noncomputable def familyPieces (c : ℕ → Plane) (N : ℕ) (r : ℝ) : List Piece :=
  (List.range (N + 1)).flatMap fun j => squarePieces (c j) r

variable {c : ℕ → Plane} {N m i j : ℕ}

theorem mem_familyPieces {P : Piece} :
    P ∈ familyPieces c N r ↔ ∃ j ≤ N, P ∈ squarePieces (c j) r := by
  simp only [familyPieces, List.mem_flatMap, List.mem_range]
  exact ⟨fun ⟨j, hj, hP⟩ => ⟨j, by omega, hP⟩, fun ⟨j, hj, hP⟩ => ⟨j, by omega, hP⟩⟩

theorem squarePieces_subset_familyPieces (hj : j ≤ N) :
    ∀ P ∈ squarePieces (c j) r, P ∈ familyPieces c N r :=
  fun _ hP => mem_familyPieces.2 ⟨j, hj, hP⟩

theorem familyPieces_nondeg (hr : 0 < r) : ∀ P ∈ familyPieces c N r, P.Nondeg := by
  intro P hP
  obtain ⟨j, -, hPj⟩ := mem_familyPieces.1 hP
  exact squarePieces_nondeg (c j) hr P hPj

/-- The cut points of that list, chosen once and for all.  `Schoenflies.exists_cut_points`
produces them existentially; naming them here is what lets every chain link be a subgraph of
*the same* overlay. -/
noncomputable def familyPoints (c : ℕ → Plane) (N : ℕ) (r : ℝ) : List Plane :=
  (exists_cut_points (familyPieces c N r)).choose

theorem familyPoints_endsAreCut : EndsAreCut (familyPieces c N r) (familyPoints c N r) :=
  (exists_cut_points (familyPieces c N r)).choose_spec.1

theorem familyPoints_meetsAreCut : MeetsAreCut (familyPieces c N r) (familyPoints c N r) :=
  (exists_cut_points (familyPieces c N r)).choose_spec.2

/-- **The single ambient plane graph of the whole proof**: the polygonal overlay of every small
square at once (`lem:polygonal-overlay`). -/
noncomputable def familyOverlay (c : ℕ → Plane) (N : ℕ) (r : ℝ) : Graph Plane Piece :=
  overlayGraph (familyPieces c N r) (familyPoints c N r)

/-- The part of the ambient overlay lying on the `j`-th small square. -/
noncomputable def familySquare (c : ℕ → Plane) (N : ℕ) (r : ℝ) (j : ℕ) : Graph Plane Piece :=
  squareGraph (familyPieces c N r) (familyPoints c N r) (c j) r

/-- **The `i`-th link of the chain, `Γ_i`**: the squares at the `m + 1` fine samples
`i·m, …, i·m + m` of the `i`-th coarse subarc.  Consecutive links share the square at the
sample they have in common. -/
noncomputable def familyChain (c : ℕ → Plane) (N m : ℕ) (r : ℝ) (i : ℕ) : Graph Plane Piece :=
  Graph.chainUnion (familySquare c N r) (i * m) m

theorem familySquare_le : familySquare c N r j ≤ familyOverlay c N r := squareGraph_le

instance familySquare_finite : Graph.Finite (familySquare c N r j) := squareGraph_finite

theorem familyChain_le : familyChain c N m r i ≤ familyOverlay c N r :=
  Graph.chainUnion_le fun _ _ _ => familySquare_le

theorem familyChain_finite : (familyChain c N m r i).Finite :=
  Graph.chainUnion_finite fun _ _ _ => familySquare_finite

/-- The drawing of the ambient overlay: every edge is a straight segment. -/
theorem familyOverlay_isDrawing (hr : 0 < r) :
    Graph.IsDrawing (familyOverlay c N r) segmentDrawing :=
  overlayGraph_isDrawing _ _ (familyPieces_nondeg hr) familyPoints_endsAreCut
    familyPoints_meetsAreCut

theorem pointSet_familySquare (hr : 0 < r) (hj : j ≤ N) :
    Graph.pointSet (familySquare c N r j) segmentDrawing =
      frontier (Plane.closedSquare (c j) r) :=
  pointSet_squareGraph hr.le (squarePieces_subset_familyPieces hj)

/-- A point of a chain link lies on one of that link's squares. -/
theorem exists_mem_frontier_of_mem_pointSet_familyChain {z : Plane}
    (hz : z ∈ Graph.pointSet (familyChain c N m r i) segmentDrawing) :
    ∃ j, i * m ≤ j ∧ j ≤ i * m + m ∧ z ∈ frontier (Plane.closedSquare (c j) r) := by
  obtain ⟨p, hp, hp', hzp⟩ := Graph.IsPlaneChain.mem_pointSet_block hz
  exact ⟨p, hp, hp', pointSet_squareGraph_subset hzp⟩

/-- **Assumed**: the part of a polygonal overlay lying on the boundary of one of its squares is
2-connected.

It is the subdivided boundary of an axis-parallel square — four sides, cut at finitely many
points, each cut point a vertex — so it is a cycle, and `Graph.IsLongCycle.isTwoConnected`
finishes.  What a discharging module must build is the cyclic order of the cut points along the
four sides; `Schoenflies/SegmentOrder.lean` is the tool.  Nothing about the arc, the chain or
the outer face enters the statement. -/
def SquaresTwoConnected : Prop :=
  ∀ (pieces : List Piece) (points : List Plane), (∀ P ∈ pieces, P.Nondeg) →
    EndsAreCut pieces points → MeetsAreCut pieces points →
    ∀ (c : Plane) (r : ℝ), 0 < r → (∀ P ∈ squarePieces c r, P ∈ pieces) →
      (squareGraph pieces points c r).IsTwoConnected

theorem familySquare_isTwoConnected (h2c : SquaresTwoConnected) (hr : 0 < r) (hj : j ≤ N) :
    (familySquare c N r j).IsTwoConnected :=
  h2c _ _ (familyPieces_nondeg hr) familyPoints_endsAreCut familyPoints_meetsAreCut _ r hr
    (squarePieces_subset_familyPieces hj)

/-- Two squares whose centres are within one radius contribute two common vertices to the two
parts of the overlay lying on them.  With equal centres this gives two vertices of one square,
which is how consecutive links of the chain are shown to meet. -/
theorem exists_two_vertices_familySquare (hr : 0 < r) {j j' : ℕ} (hj : j ≤ N) (hj' : j' ≤ N)
    (hd : Plane.supDist (c j) (c j') < r) :
    ∃ a b : Plane, a ≠ b ∧ a ∈ V(familySquare c N r j) ∧ a ∈ V(familySquare c N r j') ∧
      b ∈ V(familySquare c N r j) ∧ b ∈ V(familySquare c N r j') :=
  exists_two_vertices_squareGraph (familyPieces_nondeg hr) familyPoints_meetsAreCut hr hd
    (squarePieces_subset_familyPieces hj) (squarePieces_subset_familyPieces hj')

/-- Each link of the chain is 2-connected: consecutive squares in it share two vertices, so
`lem:union-two-connected` applies all the way along. -/
theorem familyChain_isTwoConnected (h2c : SquaresTwoConnected) (hr : 0 < r)
    (hi : i * m + m ≤ N) (hstep : ∀ q < N, Plane.supDist (c q) (c (q + 1)) < r) :
    (familyChain c N m r i).IsTwoConnected :=
  Graph.chainUnion_isTwoConnected (G := familyOverlay c N r)
    (fun _ _ _ => familySquare_le)
    (fun q _ hq' => familySquare_isTwoConnected h2c hr (by omega))
    fun q _ hq' => exists_two_vertices_familySquare hr (by omega) (by omega)
      (hstep q (by omega))

/-! ## Part 4: the chain satisfies `Graph.IsPlaneChain`

This is the obligation `Schoenflies/OuterChain.lean` flagged: every link must be a subgraph of
**one** ambient plane graph with **one** drawing.  It is discharged by construction — every link
is a `Graph.chainUnion` of `familySquare`s, and every `familySquare` is a `segGraph` on a subset
of the edges of the one overlay `familyOverlay c N r`. -/

/-- **The chain of square boundaries is a plane chain.**

The two geometric hypotheses are the blueprint's: consecutive centres are closer than one square
radius (`hstep`), and centres belonging to nonconsecutive links are more than two radii apart
(`hfar`).  Everything else — one ambient graph, one drawing, finiteness, polygonality — is
discharged by the construction. -/
theorem isPlaneChain_familyChain {n : ℕ} (h2c : SquaresTwoConnected) (hr : 0 < r)
    (hn : 2 ≤ n) (hN : n * m + m ≤ N)
    (hstep : ∀ q < N, Plane.supDist (c q) (c (q + 1)) < r)
    (hfar : ∀ p q, p ≤ n → q ≤ n → p + 1 < q →
      ∀ j, p * m ≤ j → j ≤ p * m + m → ∀ j', q * m ≤ j' → j' ≤ q * m + m →
        2 * r < Plane.supDist (c j) (c j')) :
    Graph.IsPlaneChain (familyChain c N m r) segmentDrawing (familyOverlay c N r) n := by
  -- Every index the chain uses is one of the `N + 1` centres.
  have hblock : ∀ p ≤ n, p * m + m ≤ N := by
    intro p hp
    have : p * m ≤ n * m := Nat.mul_le_mul_right _ hp
    omega
  refine ⟨hn, fun _ _ => familyChain_le, familyOverlay_isDrawing hr, ?_,
    fun _ _ => familyChain_finite, ?_, ?_, ?_⟩
  · -- Every edge of the overlay is drawn as a straight segment.
    intro g _
    rw [edgeArc_segmentDrawing]
    exact isPolygonal_segment g.1 g.2
  · exact fun p hp => familyChain_isTwoConnected h2c hr (hblock p hp) hstep
  · -- Consecutive links share the square at the sample they have in common.
    intro p hp
    have hpm : (p + 1) * m = p * m + m := by ring
    have hjN : p * m + m ≤ N := hblock p (by omega)
    obtain ⟨a, b, hab, ha, -, hb, -⟩ :=
      exists_two_vertices_familySquare (c := c) hr hjN hjN
        (by rw [Plane.supDist_self]; exact hr)
    -- The shared square is a member of both blocks.
    have hle₁ : familySquare c N r (p * m + m) ≤ familyChain c N m r p :=
      Graph.le_chainUnion (G := familyOverlay c N r) (fun _ _ _ => familySquare_le)
        (by omega) (by omega)
    have hle₂ : familySquare c N r (p * m + m) ≤ familyChain c N m r (p + 1) :=
      Graph.le_chainUnion (G := familyOverlay c N r) (fun _ _ _ => familySquare_le)
        (by omega) (by omega)
    exact ⟨a, b, hab, hle₁.vertexSet_mono ha, hle₂.vertexSet_mono ha,
      hle₁.vertexSet_mono hb, hle₂.vertexSet_mono hb⟩
  · -- Nonconsecutive links are disjoint: a common point would put two far-apart centres within
    -- two radii of each other.
    intro p q hp hq hpq
    rw [Set.disjoint_left]
    intro z hz hz'
    obtain ⟨j, hj, hj', hzj⟩ := exists_mem_frontier_of_mem_pointSet_familyChain hz
    obtain ⟨k, hk, hk', hzk⟩ := exists_mem_frontier_of_mem_pointSet_familyChain hz'
    rw [Plane.frontier_closedSquare, mem_setOf_eq] at hzj hzk
    have htri := Plane.supDist_triangle (c j) z (c k)
    rw [Plane.supDist_comm (c j) z] at htri
    exact absurd (hfar p q hp hq hpq j hj hj' k hk hk') (by rw [hzj, hzk] at htri; linarith)

/-! ## Part 5: the outer face of the chain

Two plane facts, both general, and then the hypothesis of `lem:outer-chain` on consecutive
pairs. -/

/-- **The outside of a square containing the whole drawing lies in one unbounded face.**
`Graph.beyondSquare_subset_face` is this statement for a square centred at the origin; the
chain argument needs it about a square centred at a sample of the arc, and the connectedness of
the outside of an arbitrary square is `Plane.isConnected_compl_closedSquare`. -/
theorem outer_of_notMem_closedSquare {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane}
    {c₀ : Plane} {R : ℝ} (hsub : Graph.pointSet G drawing ⊆ Plane.closedSquare c₀ R)
    {base : Plane} (hbase : base ∉ Plane.closedSquare c₀ R) :
    base ∈ Graph.exterior G drawing ∧ ¬ Bornology.IsBounded (Graph.face G drawing base) := by
  refine ⟨fun h => hbase (hsub h), fun hb => ?_⟩
  have hsub' : (Plane.closedSquare c₀ R)ᶜ ⊆ Graph.face G drawing base :=
    (Plane.isConnected_compl_closedSquare c₀ R).isPreconnected.subset_connectedComponentIn
      hbase (compl_subset_compl.2 hsub)
  exact Plane.not_isBounded_compl_closedSquare c₀ R (hb.subset hsub')

/-- The complement of a square's boundary has the open square as one whole component. -/
theorem connectedComponentIn_compl_frontier_closedSquare {c₀ : Plane} {R : ℝ} {z : Plane}
    (hz : z ∈ Plane.openSquare c₀ R) :
    connectedComponentIn (frontier (Plane.closedSquare c₀ R))ᶜ z = Plane.openSquare c₀ R :=
  Plane.connectedComponentIn_eq_of_frontier_disjoint (Plane.isOpen_openSquare c₀ R)
    (Plane.convex_openSquare c₀ R).isPreconnected
    (by rw [Plane.compl_frontier_closedSquare]; exact subset_union_left)
    (by
      rw [eq_empty_iff_forall_notMem]
      exact fun w hw => hw.2 (Plane.frontier_openSquare_subset c₀ R hw.1))
    hz

/-- **"If it lies inside, the boundary cycle of that square separates it from the outer
face."**  A point strictly inside a square whose boundary the drawing carries is not in any
unbounded face: the face would be a connected subset of the complement of that boundary meeting
the inside, hence inside, hence bounded. -/
theorem notMem_face_of_mem_openSquare {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane}
    {c₀ : Plane} {R : ℝ} (hfr : frontier (Plane.closedSquare c₀ R) ⊆ Graph.pointSet G drawing)
    {base z : Plane} (hb : ¬ Bornology.IsBounded (Graph.face G drawing base))
    (hz : z ∈ Plane.openSquare c₀ R) : z ∉ Graph.face G drawing base := by
  intro hmem
  have hsub : Graph.face G drawing base ⊆ (frontier (Plane.closedSquare c₀ R))ᶜ :=
    fun w hw hw' => Graph.face_subset_exterior _ _ _ hw (hfr hw')
  have hcomp : Graph.face G drawing base ⊆
      connectedComponentIn (frontier (Plane.closedSquare c₀ R))ᶜ z :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn hmem hsub
  rw [connectedComponentIn_compl_frontier_closedSquare hz] at hcomp
  exact hb ((Plane.isBounded_closedSquare c₀ R).subset
    (hcomp.trans fun w hw => show Plane.supDist w c₀ ≤ R from le_of_lt hw))

/-- **The hypothesis of `lem:outer-chain` on consecutive pairs.**  Every consecutive pair of
links is contained in one square of radius `R` about the pair's first centre, and `x` is outside
that square. -/
theorem outerOnPairs_familyChain {n : ℕ} {R : ℝ} {x : Plane}
    (hcontain : ∀ p, p + 1 ≤ n → ∀ j, p * m ≤ j → j ≤ p * m + m + m →
      Plane.supDist (c j) (c (p * m)) + r ≤ R)
    (hx : ∀ p, p + 1 ≤ n → R < Plane.supDist x (c (p * m))) :
    Graph.OuterOnPairs (familyChain c N m r) segmentDrawing n x := by
  intro p hp
  refine outer_of_notMem_closedSquare (c₀ := c (p * m)) (R := R) ?_ ?_
  · -- Every point of either link is within `r` of one of the centres of the pair.
    intro z hz
    rw [Graph.chainUnion_one, Graph.pointSet_union] at hz
    have key : ∀ i, p ≤ i → i ≤ p + 1 →
        z ∈ Graph.pointSet (familyChain c N m r i) segmentDrawing →
        z ∈ Plane.closedSquare (c (p * m)) R := by
      intro i hi hi' hzi
      obtain ⟨j, hj, hj', hzj⟩ := exists_mem_frontier_of_mem_pointSet_familyChain hzi
      rw [Plane.frontier_closedSquare, mem_setOf_eq] at hzj
      have hjlo : p * m ≤ j := le_trans (Nat.mul_le_mul_right _ hi) hj
      have hjhi : j ≤ p * m + m + m := by
        have : i * m ≤ (p + 1) * m := Nat.mul_le_mul_right _ hi'
        have hpm : (p + 1) * m = p * m + m := by ring
        omega
      have htri := Plane.supDist_triangle z (c j) (c (p * m))
      have := hcontain p hp j hjlo hjhi
      exact show Plane.supDist z (c (p * m)) ≤ R by rw [hzj] at htri; linarith
    rcases hz with hz | hz
    · exact key p le_rfl (by omega) hz
    · exact key (p + 1) (by omega) le_rfl hz
  · exact fun hmem => absurd (hx p hp) (not_lt.2 hmem)

/-- **`lem:outer-chain`, applied to the chain of squares.**  Stated with the two halves of the
descent step exactly as `Schoenflies/OuterChain.lean` defines them and for *this* chain, so that
a discharger's terms substitute here with nothing to adapt. -/
theorem outer_face_familyChain {n : ℕ} {x : Plane}
    (hchain : Graph.IsPlaneChain (familyChain c N m r) segmentDrawing (familyOverlay c N r) n)
    (hout : Graph.OuterOnPairs (familyChain c N m r) segmentDrawing n x) :
    x ∈ Graph.exterior (Graph.chainUnion (familyChain c N m r) 0 n) segmentDrawing ∧
      ¬ Bornology.IsBounded
        (Graph.face (Graph.chainUnion (familyChain c N m r) 0 n) segmentDrawing x) :=
  hchain.outer_chain' hout

/-! ## Part 6: from the Euclidean distance to the sup distance

The only place the two metrics have to be compared. `‖·‖ ≤ √2‖·‖∞` and `√2 < 2`, so half the
Euclidean distance is a *strict* lower bound for the sup distance — which is what turns the
blueprint's separation constants into square radii. -/

theorem lt_supDist_of_le_dist {x y : Plane} {t : ℝ} (ht : 0 < t) (h : t ≤ dist x y) :
    t / 2 < Plane.supDist x y := by
  have h2 : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hs0 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hle : dist x y ≤ Real.sqrt 2 * Plane.supDist x y := by
    rw [dist_eq_norm]
    exact Plane.norm_le_sqrt_two_mul_supNorm _
  have hsd : 0 < Plane.supDist x y := by nlinarith
  nlinarith

/-- The block of fine samples belonging to one coarse cell lies in that coarse cell. -/
theorem sample_mem_Icc_of_block {K m j p : ℕ} (hm : 0 < m) (h₁ : p * m ≤ j)
    (h₂ : j ≤ (p + 1) * m) : sample (K * m) j ∈ Icc (sample K p) (sample K (p + 1)) := by
  refine ⟨?_, ?_⟩
  · rw [← sample_mul (k := K) (i := p) hm]; exact sample_mono h₁
  · rw [← sample_mul (k := K) (i := p + 1) hm]; exact sample_mono h₂

/-- Every index below `(n+1)·m` belongs to one of the `n + 1` blocks of length `m`. -/
theorem exists_block_index {j m n : ℕ} (hj : j ≤ (n + 1) * m) :
    ∃ i ≤ n, i * m ≤ j ∧ j ≤ i * m + m := by
  induction n with
  | zero => exact ⟨0, le_rfl, by simp, by simpa using hj⟩
  | succ n ih =>
    by_cases h : j ≤ (n + 1) * m
    · obtain ⟨i, hi, h₁, h₂⟩ := ih h
      exact ⟨i, Nat.le_succ_of_le hi, h₁, h₂⟩
    · exact ⟨n + 1, le_rfl, (not_le.1 h).le,
        le_trans hj (le_of_eq (by ring))⟩

/-! ## Part 7: `thm:arc-complement`

The blueprint's proof, in its own order.  The two hypotheses `hce` and `hcen` are the two halves
of the descent step of `lem:outer-chain`, quoted verbatim from `Schoenflies/OuterChain.lean`;
`h2c` is the 2-connectivity of one subdivided square, discussed at `SquaresTwoConnected`. -/

/-- **The heart of `thm:arc-complement`**: two points off a simple arc lie in a common open
connected set missing the arc — the outer face of the chain of small squares along the arc. -/
theorem exists_face_of_notMem_arc {A : Set Plane} (hA : IsArc A) (h2c : SquaresTwoConnected)
    {u w : Plane} (hu : u ∉ A) (hw : w ∉ A) :
    ∃ F : Set Plane, IsOpen F ∧ IsConnected F ∧ u ∈ F ∧ w ∈ F ∧ Disjoint F A := by
  obtain ⟨α, hα, hinj, rfl⟩ := hA
  have hAc : IsCompact (α '' I) := isCompact_image_of_subset_I hα subset_rfl isCompact_I.isClosed
  -- **Step 1.** `d > 0` with both points at sup-distance more than `4d` from the arc.
  have hpair : IsCompact ({u, w} : Set Plane) :=
    ((Set.finite_singleton w).insert u).isCompact
  have hdisj : Disjoint ({u, w} : Set Plane) (α '' I) := by
    rw [Set.disjoint_left]
    intro z hz hzA
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    exacts [hu hzA, hw hzA]
  obtain ⟨ρ, hρ, hbound⟩ := Plane.exists_dist_pos hpair hAc hdisj
  set d : ℝ := ρ / 8 with hd_def
  have hd : 0 < d := by rw [hd_def]; linarith
  have hfar4 : ∀ z ∈ ({u, w} : Set Plane), ∀ y ∈ α '' I, 4 * d < Plane.supDist z y := by
    intro z hz y hy
    have hlt := lt_supDist_of_le_dist hρ (hbound z hz y hy)
    rw [hd_def]; linarith
  -- **Step 2.** The coarse partition, into `K = 3·m₁ ≥ 3` cells of diameter less than `d`.
  obtain ⟨m₁, hm₁, hmesh₁⟩ := exists_mesh hα hd 3 (by norm_num)
  obtain ⟨n, hK⟩ : ∃ n, 3 * m₁ = n + 1 := ⟨3 * m₁ - 1, by omega⟩
  have hn : 2 ≤ n := by omega
  rw [hK] at hmesh₁
  -- **Step 3.** `δ = min(d, d')`, the second the separation of nonadjacent coarse subarcs.
  obtain ⟨ρ', hρ', hsep⟩ := exists_pos_dist_nonadjacent hα hinj (n := n + 1)
  set δ : ℝ := min d ρ' with hδ_def
  have hδ : 0 < δ := lt_min hd hρ'
  have hδd : δ ≤ d := min_le_left _ _
  have hδρ : δ ≤ ρ' := min_le_right _ _
  -- **Step 4.** The fine partition, refining the coarse one, of mesh less than `δ/4`.
  obtain ⟨m, hm, hmesh₂⟩ := exists_mesh hα (by linarith : (0 : ℝ) < δ / 4) (n + 1) (by omega)
  -- **Step 5.** The squares of radius `δ/4` about the fine samples, overlaid all at once.
  obtain ⟨c, hc⟩ : ∃ c : ℕ → Plane, ∀ j, c j = α (sample ((n + 1) * m) j) := ⟨_, fun _ => rfl⟩
  set r : ℝ := δ / 4 with hr_def
  have hr : 0 < r := by rw [hr_def]; linarith
  -- Consecutive centres are closer than one radius.
  have hstep : ∀ q < (n + 1) * m, Plane.supDist (c q) (c (q + 1)) < r := by
    intro q hq
    have hmem : sample ((n + 1) * m) (q + 1) ∈
        Icc (sample ((n + 1) * m) q) (sample ((n + 1) * m) (q + 1)) :=
      ⟨sample_mono (Nat.le_succ q), le_rfl⟩
    have hlt := hmesh₂ q hq _ hmem
    rw [Plane.supDist_comm, hc, hc]
    exact lt_of_le_of_lt (Plane.supDist_eq_dist_le _ _) hlt
  -- A fine sample of the `p`-th block lies on the `p`-th coarse subarc.
  have hcell : ∀ p j, p * m ≤ j → j ≤ p * m + m → c j ∈ subarcCell α (n + 1) p := by
    intro p j h₁ h₂
    refine ⟨sample ((n + 1) * m) j, sample_mem_Icc_of_block hm h₁ ?_, (hc j).symm⟩
    calc j ≤ p * m + m := h₂
      _ = (p + 1) * m := by ring
  -- Centres of nonconsecutive links are more than two radii apart.
  have hfarblock : ∀ p q, p ≤ n → q ≤ n → p + 1 < q →
      ∀ j, p * m ≤ j → j ≤ p * m + m → ∀ j', q * m ≤ j' → j' ≤ q * m + m →
        2 * r < Plane.supDist (c j) (c j') := by
    intro p q hp hq hpq j hj hj' k hk hk'
    have hdist := hsep p (by omega) q (by omega) (by omega) _ (hcell p j hj hj')
      _ (hcell q k hk hk')
    have hlt := lt_supDist_of_le_dist hρ' hdist
    rw [hr_def]; linarith
  -- **Step 6.** The chain is a plane chain.
  have hchain := isPlaneChain_familyChain (c := c) (N := (n + 1) * m) (m := m) (r := r) (n := n)
    h2c hr hn (le_of_eq (by ring)) hstep hfarblock
  -- **Step 7.** Each consecutive pair sits in the square of radius `3d` about its first centre.
  have hcpm : ∀ p, c (p * m) = α (sample (n + 1) p) := fun p => by
    rw [hc, sample_mul (k := n + 1) hm]
  have hnear : ∀ p, p + 1 ≤ n → ∀ j, p * m ≤ j → j ≤ p * m + m + m →
      Plane.supDist (c j) (c (p * m)) < 2 * d := by
    intro p hp j h₁ h₂
    -- Membership of a fine sample in a coarse cell, as a distance bound from its base point.
    have base : ∀ q, q < n + 1 → ∀ k, q * m ≤ k → k ≤ q * m + m →
        Plane.supDist (c k) (α (sample (n + 1) q)) < d := by
      intro q hq k hk hk'
      have hmem : sample ((n + 1) * m) k ∈ Icc (sample (n + 1) q) (sample (n + 1) (q + 1)) :=
        sample_mem_Icc_of_block hm hk (by calc k ≤ q * m + m := hk'
          _ = (q + 1) * m := by ring)
      have hlt := hmesh₁ q hq _ hmem
      rw [hc]
      exact lt_of_le_of_lt (Plane.supDist_eq_dist_le _ _) hlt
    by_cases hcase : j ≤ p * m + m
    · have := base p (by omega) j h₁ hcase
      rw [hcpm]; linarith
    · -- `j` is in the next block: go through the shared sample `α(t_{p+1})`.
      have h₁' : (p + 1) * m ≤ j := by
        have : (p + 1) * m = p * m + m := by ring
        omega
      have h₂' : j ≤ (p + 1) * m + m := by
        have : (p + 1) * m = p * m + m := by ring
        omega
      have hA' := base (p + 1) (by omega) j h₁' h₂'
      -- The two consecutive coarse samples are themselves within `d`.
      have hB' : Plane.supDist (α (sample (n + 1) (p + 1))) (α (sample (n + 1) p)) < d := by
        have hmem : sample (n + 1) (p + 1) ∈
            Icc (sample (n + 1) p) (sample (n + 1) (p + 1)) :=
          ⟨sample_mono (Nat.le_succ p), le_rfl⟩
        exact lt_of_le_of_lt (Plane.supDist_eq_dist_le _ _) (hmesh₁ p (by omega) _ hmem)
      have htri := Plane.supDist_triangle (c j) (α (sample (n + 1) (p + 1))) (c (p * m))
      rw [hcpm] at htri ⊢
      linarith
  have hcontain : ∀ p, p + 1 ≤ n → ∀ j, p * m ≤ j → j ≤ p * m + m + m →
      Plane.supDist (c j) (c (p * m)) + r ≤ 3 * d := by
    intro p hp j h₁ h₂
    have := hnear p hp j h₁ h₂
    rw [hr_def]; linarith
  have hxfar : ∀ z ∈ ({u, w} : Set Plane), ∀ p, p + 1 ≤ n →
      3 * d < Plane.supDist z (c (p * m)) := by
    intro z hz p hp
    have hmemA : c (p * m) ∈ α '' I :=
      ⟨sample (n + 1) p, sample_mem_I (by omega), (hcpm p).symm⟩
    have := hfar4 z hz _ hmemA
    linarith
  -- **Step 8.** `lem:outer-chain`.
  have hmemu : u ∈ ({u, w} : Set Plane) := Or.inl rfl
  have hmemw : w ∈ ({u, w} : Set Plane) := Or.inr rfl
  have houtu := outer_face_familyChain hchain
    (outerOnPairs_familyChain hcontain (hxfar u hmemu))
  have houtw := outer_face_familyChain hchain
    (outerOnPairs_familyChain hcontain (hxfar w hmemw))
  haveI : (Graph.chainUnion (familyChain c ((n + 1) * m) m r) 0 n).Finite :=
    hchain.block_finite (i := 0) (m := n) (by omega)
  have hdraw : Graph.IsDrawing (Graph.chainUnion (familyChain c ((n + 1) * m) m r) 0 n)
      segmentDrawing := hchain.block_isDrawing (by omega)
  have hface := Graph.unbounded_face_unique hdraw houtw.2 houtu.2
  -- **Step 9.** The outer face misses the arc.
  have hmiss : Disjoint (Graph.face (Graph.chainUnion (familyChain c ((n + 1) * m) m r) 0 n)
      segmentDrawing u) (α '' I) := by
    rw [Set.disjoint_right]
    intro z hz hzF
    obtain ⟨j, hjr, hzj⟩ := Set.mem_iUnion₂.1
      (image_subset_iUnion_closedSquare (α := α) (n := (n + 1) * m) (by positivity) hmesh₂ hz)
    rw [Finset.mem_range] at hjr
    -- The `j`-th square belongs to one link of the chain, hence to the whole chain.
    obtain ⟨i, hi, h₁, h₂⟩ := exists_block_index (j := j) (n := n) (m := m) (by omega)
    have hle₁ : familySquare c ((n + 1) * m) r j ≤ familyChain c ((n + 1) * m) m r i :=
      Graph.le_chainUnion (G := familyOverlay c ((n + 1) * m) r)
        (fun _ _ _ => familySquare_le) h₁ h₂
    have hle₂ : familyChain c ((n + 1) * m) m r i ≤
        Graph.chainUnion (familyChain c ((n + 1) * m) m r) 0 n :=
      Graph.le_chainUnion (G := familyOverlay c ((n + 1) * m) r)
        (fun _ _ _ => familyChain_le) (Nat.zero_le _) (by omega)
    have hfrsub : frontier (Plane.closedSquare (c j) r) ⊆
        Graph.pointSet (Graph.chainUnion (familyChain c ((n + 1) * m) m r) 0 n) segmentDrawing := by
      rw [← pointSet_familySquare (c := c) hr (le_of_lt hjr)]
      exact Graph.pointSet_mono (hle₁.trans hle₂)
    have hzj' : Plane.supDist z (c j) ≤ r := by rw [hc]; exact hzj
    rcases lt_or_eq_of_le hzj' with hlt | heq
    · exact notMem_face_of_mem_openSquare hfrsub houtu.2 hlt hzF
    · exact (Graph.face_subset_exterior _ _ _ hzF)
        (hfrsub (by rw [Plane.frontier_closedSquare]; exact heq))
  exact ⟨_, hdraw.isOpen_face u, Graph.isConnected_face houtu.1, Graph.mem_face houtu.1,
    hface ▸ Graph.mem_face houtw.1, hmiss⟩

/-- **`thm:arc-complement`, the polygonal half.**  Two distinct points off a simple arc are
joined, off the arc, by a *simple polygonal* arc.  This is the form `lem:accessible-dense`
consumes; the joining is `lem:polygonal-connected` inside the outer face. -/
theorem exists_simple_poly_compl_arc {A : Set Plane} (hA : IsArc A) (h2c : SquaresTwoConnected)
    {u w : Plane} (huw : u ≠ w) (hu : u ∉ A) (hw : w ∉ A) :
    ∃ P : Set Plane, IsPolygonal P ∧ IsArcBetween P u w ∧ P ⊆ Aᶜ := by
  obtain ⟨F, hFopen, hFconn, huF, hwF, hFA⟩ := exists_face_of_notMem_arc hA h2c hu hw
  obtain ⟨P, hPpoly, hParc, hPsub⟩ :=
    exists_simple_arc_of_polyAccessible hFopen hFconn.isPreconnected huw
      (polyAccessible_of_mem huF) (polyAccessible_of_mem hwF)
  refine ⟨P, hPpoly, hParc, fun z hz => ?_⟩
  by_cases hzuw : z = u ∨ z = w
  · rcases hzuw with rfl | rfl
    exacts [hu, hw]
  · exact Set.disjoint_left.1 hFA (hPsub ⟨hz, by simpa using hzuw⟩)

/-- **`thm:arc-complement`.**  The complement of a simple arc in the plane is connected. -/
theorem isConnected_compl_arc {A : Set Plane} (hA : IsArc A) (h2c : SquaresTwoConnected) :
    IsConnected Aᶜ := by
  refine ⟨?_, isPreconnected_of_forall_pair fun z hz y hy => ?_⟩
  · -- An arc is compact, so it misses the outside of a large square.
    obtain ⟨s, -, hs⟩ := Plane.exists_closedSquare_of_isBounded hA.isCompact.isBounded
    obtain ⟨t, ht⟩ := (Plane.isConnected_beyondSquare s).nonempty
    rw [Plane.beyondSquare_eq_compl] at ht
    exact ⟨t, fun htA => ht (hs htA)⟩
  · obtain ⟨F, -, hFconn, hzF, hyF, hFA⟩ := exists_face_of_notMem_arc hA h2c hz hy
    exact ⟨F, fun v hv => Set.disjoint_left.1 hFA hv, hzF, hyF, hFconn.isPreconnected⟩

end Schoenflies

end

-- Schoenflies.LimitMap
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/



/-!
# The limit homeomorphism of the interiors

The blueprint opens this section with a sentence that is an instruction to the formalizer: "We
now forget how the decompositions were constructed and use only their nesting, matching, and
shrinking properties." This module takes it literally. `LimitTower` is a structure recording
exactly those properties — a sequence of matched cell structures with two realizations each, a
`Realization.Refines` instance between consecutive stages on each side sharing one parent map,
nested skeleton homeomorphisms, and the two shrinking hypotheses of `prop:shrinking-stars` — and
everything from the definition of `F` to `prop:interior-homeomorphism` is proved against it.
Nothing below mentions a mesh, a grid, or a constructor. The still-open construction has to
produce one `LimitTower`; none of the analysis waits for it.

## What is *not* a field

Three things the task list expected to appear as hypotheses turned out to be derivable and are
therefore proved here rather than assumed.

* **`lem:outer-incidence`.** `docs/ROADMAP.md` records it as done in `CombinatorialInvariance.lean`
  under `outerEdge_face_corresponds`; that is a different statement (assertion (vi) of
  `lem:cellulation-invariants`, transported). The real `lem:outer-incidence` — `closure σ` meets
  `C` iff some outer cell is a subcell of `σ` iff `closure σ'` meets `S` — is proved below as
  `Realization.IsCellDecomposition.closure_cell_meets_outer_iff` and, for stars,
  `LimitTower.star_meets_bdry_iff`. The one geometric input it needs is
  `Realization.outerSet_eq_iUnion_cell`: the realized outer cycle is exactly the union of the
  open cells of the outer cells, which is a consequence of the two `Realization` clauses
  `cell_vertex` and `cell_edge` and holds for any subcomplex.
* **Assertion (vii) of `lem:cellulation-invariants`** (every 2-cell boundary a Jordan curve with
  the open cell its bounded region). The limit argument was expected to need it, through
  assertion (viii). It does not: the only use is "a 2-cell is not a proper subcell of a 2-cell",
  and that is `CombInvariants.face_maximal`, which is already an inductive invariant on `main`.
  There is therefore no field for (vii) and no dependency on it.
* **`prop:target-skeleton-dense`.** The blueprint's surjectivity proof goes through the density
  of the target skeleton and a compactness argument in `C ∪ D`. That is not needed: the sets
  `⋂ₙ St_{Γₙ}(car_{Γ'ₙ}(y))` — the *source* stars of the *target* carriers of `y` — are a nested
  sequence of nonempty compacts, and any point of their intersection is already a preimage of
  `y`. `prop:target-skeleton-dense` is proved anyway, because the boundary-continuity module
  cites it, but it is not on the critical path to `prop:F-surjective`.

## The two shrinking hypotheses are not symmetric

`prop:shrinking-stars` gives *pointwise* convergence of the source star diameters and *uniform*
convergence of the target ones. The asymmetry is real and is used: `F` is defined, and continuous,
on the whole closed domain (only the uniform bound enters), whereas injectivity and the continuity
of the inverse hold on the open region (they need the pointwise bound at a point of `D`).

One hypothesis that the blueprint does not state is carried throughout: the closed domains are
bounded. It is not optional — `Metric.diam` is `0` on an unbounded set, so without it the star
diameter bounds are false rather than weak — and it is trivially true for a closed Jordan domain.

## Blueprint

All of the following live in `Schoenflies.CellStructure`.

* `LimitTower` — the abstraction of the head of the section: "we now forget how the
  decompositions were constructed and use only their nesting, matching, and shrinking
  properties".
* The definition of `F` (tex "The limit homeomorphism of the interiors") —
  `LimitTower.F`, with `LimitTower.iInter_tgtStar_eq` its characterisation
  (`lem:nested-compact` applied to the nested stars `LimitTower.tgtStar`),
  `LimitTower.F_mem_tgtStar` and `LimitTower.eq_F_of_mem_iInter`.
* `lem:outer-incidence` — `Realization.IsCellDecomposition.closure_cell_meets_outer_iff` and
  `Realization.IsCellDecomposition.star_meets_outer_iff`, with the matched form the limit
  argument cites, `LimitTower.star_meets_bdry_iff`. Their geometric input is
  `Realization.outerSet_eq_iUnion_cell`.
* `prop:skeleton-agreement` — `LimitTower.F_eq_skelHomeo`.
* `prop:F-continuous` — `LimitTower.continuousOn_F`, on the *closed* domain.
* `prop:image-interior` — `LimitTower.F_mem_region'`.
* `prop:F-injective` — `LimitTower.injOn_F`.
* `prop:target-skeleton-dense` — `LimitTower.exists_mem_tgt_skeletonSet`.
* `prop:F-surjective` — `LimitTower.exists_mem_region_F_eq`, through `LimitTower.preStar` and
  `LimitTower.F_eq_of_mem_iInter_preStar`.
* `lem:exact-cell-correspondence` — `LimitTower.image_cell`, with the corollary the inverse
  argument actually uses, `LimitTower.tgt_carrier_F`.
* `prop:inverse-continuous` — `LimitTower.continuousOn_inv`, on the explicit inverse
  `LimitTower.inv`.
* `prop:interior-homeomorphism` — `LimitTower.isHomeoOn_F` and, with the skeleton clause,
  `LimitTower.interior_homeomorphism`; in the `Schoenflies.IsHomeoOn` shape that `Endgame.lean`
  and the boundary-continuity module consume.
* `lem:cell-neighborhood` is used, not restated: it is
  `Realization.IsCellDecomposition.sub_carrier_of_mem_cellNbhd` in `RefinementStars.lean`, and
  the cross-realization form the limit map needs is
  `LimitTower.tgtStar_subset_of_mem_cellNbhd`.
-/

open Set Metric Bornology Filter
open scoped Graph

namespace Schoenflies

namespace CellStructure

variable {γ : Type*} {S : CellStructure γ}

/-! ### The realized skeleton and outer cycle, cell by cell

`Realization.skeletonSet` and `Realization.outerSet` are defined as point sets of drawn graphs.
The limit argument needs them as unions of *open cells*, because that is the form in which they
interact with `IsCellDecomposition`: "the carrier of any point of `C` is an outer cell" is the
first sentence of the blueprint's proof of `lem:outer-incidence`, and it is exactly this
rewriting. -/

/-- Every outer cell is a cell. -/
theorem outerCells_subset_cells : S.outerCells ⊆ S.cells := by
  rintro κ (hv | he)
  · exact S.mem_cells_of_mem_vertexSet (S.outerGraph_le.vertexSet_mono hv)
  · exact S.mem_cells_of_mem_edgeSet (S.outerGraph_le.edgeSet_mono he)

/-- A cell that is neither a 0-cell nor a 1-cell of the skeleton is a 2-cell — the three
collections exhaust `cells`. -/
theorem mem_faces_of_notMem_skel {σ : γ} (hσ : σ ∈ S.cells) (h : σ ∉ V(S.skel) ∪ E(S.skel)) :
    σ ∈ S.faces := by
  rcases hσ with hσ | hσ
  · exact absurd hσ h
  · exact hσ

/-- A proper subcell of a 2-cell is a 0- or 1-cell: nothing but the 2-cell itself is a 2-cell
below it. -/
theorem mem_skel_of_sub_face (hS : S.CombInvariants) {σ F : γ}
    (hσ : σ ∈ S.cells) (hsub : S.sub σ F) (hne : σ ≠ F) : σ ∈ V(S.skel) ∪ E(S.skel) := by
  rcases hσ with hσ | hσ
  · exact hσ
  · exact absurd (hS.face_maximal hσ hsub).symm hne

/-- A 2-cell is never an outer cell: outer cells are 0- and 1-cells of the skeleton. -/
theorem notMem_outerCells_of_mem_faces {F : γ} (hF : F ∈ S.faces) : F ∉ S.outerCells := by
  rintro (hv | he)
  · exact S.faces_ne_vertexSet hF (S.outerGraph_le.vertexSet_mono hv) rfl
  · exact S.faces_ne_edgeSet hF (S.outerGraph_le.edgeSet_mono he) rfl

/-- A **nonboundary edge** — assertion (iii) of `lem:cellulation-invariants` produces one on every
2-cell boundary — is not an outer cell. -/
theorem notMem_outerCells_of_nonboundary_edge {f : γ} (hf : f ∈ E(S.skel))
    (h : f ∉ E(S.outerGraph)) : f ∉ S.outerCells := by
  rintro (hv | he)
  · exact S.vertexSet_ne_edgeSet (S.outerGraph_le.vertexSet_mono hv) hf rfl
  · exact h he

namespace Realization

variable (R : S.Realization)

/-- The realized point set of a subcomplex of the skeleton is the union of the open cells of its
0- and 1-cells. A drawn edge is its open cell together with the two 0-cells at its ends, and
those ends belong to the subcomplex whenever the edge does. -/
theorem pointSet_map_eq_iUnion_cell {H : Graph γ γ} (hH : H ≤ S.skel) :
    Graph.pointSet (H.map R.pos) R.drawing = ⋃ κ ∈ V(H) ∪ E(H), R.cell κ := by
  refine Set.Subset.antisymm (fun z hz => ?_) (Set.iUnion₂_subset fun κ hκ => ?_)
  · rcases hz with hz | hz
    · -- a drawn 0-cell
      rw [Graph.vertexSet_map] at hz
      obtain ⟨v, hv, rfl⟩ := hz
      exact Set.mem_biUnion (Or.inl hv)
        (by rw [R.cell_vertex (hH.vertexSet_mono hv)]; rfl)
    · -- a point of a drawn 1-cell: either interior to it, or one of its two ends
      rw [Graph.edgeSet_map] at hz
      obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.1 hz
      obtain ⟨a, b, hl⟩ := Graph.exists_isLink_of_mem_edgeSet he
      by_cases hend : z ∈ ({R.pos a, R.pos b} : Set Plane)
      · rcases hend with rfl | rfl
        · exact Set.mem_biUnion (Or.inl hl.left_mem)
            (by rw [R.cell_vertex (hH.vertexSet_mono hl.left_mem)]; rfl)
        · exact Set.mem_biUnion (Or.inl hl.right_mem)
            (by rw [R.cell_vertex (hH.vertexSet_mono hl.right_mem)]; rfl)
      · exact Set.mem_biUnion (Or.inr he) (by rw [R.cell_edge (hl.mono hH)]; exact ⟨hze, hend⟩)
  · rcases hκ with hv | he
    · rw [R.cell_vertex (hH.vertexSet_mono hv)]
      exact Set.singleton_subset_iff.2 (Graph.vertexSet_subset_pointSet
        (by rw [Graph.vertexSet_map]; exact ⟨κ, hv, rfl⟩))
    · obtain ⟨a, b, hl⟩ := Graph.exists_isLink_of_mem_edgeSet he
      rw [R.cell_edge (hl.mono hH)]
      exact Set.Subset.trans Set.sdiff_subset
        (Graph.edgeArc_subset_pointSet (by rw [Graph.edgeSet_map]; exact he))

/-- **The realized 1-skeleton is the union of the open 0- and 1-cells.** -/
theorem skeletonSet_eq_iUnion_cell :
    R.skeletonSet = ⋃ κ ∈ V(S.skel) ∪ E(S.skel), R.cell κ :=
  R.pointSet_map_eq_iUnion_cell le_rfl

/-- **The realized outer cycle is the union of the open outer cells.** This is the sentence "`C`
is exactly the union of the outer vertices and the open outer edges" at the head of the
blueprint's proof of `lem:outer-incidence`. -/
theorem outerSet_eq_iUnion_cell : R.outerSet = ⋃ κ ∈ S.outerCells, R.cell κ :=
  R.pointSet_map_eq_iUnion_cell S.outerGraph_le

variable {R}

theorem cell_subset_outerSet {κ : γ} (hκ : κ ∈ S.outerCells) : R.cell κ ⊆ R.outerSet := by
  rw [R.outerSet_eq_iUnion_cell]; exact Set.subset_biUnion_of_mem hκ

namespace IsCellDecomposition

variable {R : S.Realization} {D : Set Plane} {σ τ : γ} {x : Plane}

/-- Off the outer cycle, the open cell of a cell that is not an outer cell. Open cells are
disjoint and the outer cycle is the union of the outer ones, so a cell's open part misses the
outer cycle exactly when the cell is not outer. -/
theorem cell_disjoint_outerSet (h : R.IsCellDecomposition D) (hσ : σ ∈ S.cells)
    (hout : σ ∉ S.outerCells) : Disjoint (R.cell σ) R.outerSet := by
  rw [R.outerSet_eq_iUnion_cell, Set.disjoint_iUnion₂_right]
  intro κ hκ
  exact h.disjoint hσ (outerCells_subset_cells hκ) (fun hcon => hout (hcon ▸ hκ))

/-- An open cell is disjoint from the union of the open cells of any collection of cells not
containing it. This is how `IsCellDecomposition` sees the realized skeleton and the realized
outer cycle, once those have been rewritten as unions of open cells. -/
theorem cell_disjoint_biUnion (h : R.IsCellDecomposition D) (hσ : σ ∈ S.cells) {K : Set γ}
    (hK : K ⊆ S.cells) (hnot : σ ∉ K) : Disjoint (R.cell σ) (⋃ κ ∈ K, R.cell κ) := by
  rw [Set.disjoint_iUnion₂_right]
  exact fun κ hκ => h.disjoint hσ (hK hκ) fun hcon => hnot (hcon ▸ hκ)

/-- **An open 2-cell never meets the realized skeleton.** -/
theorem cell_disjoint_skeletonSet (h : R.IsCellDecomposition D) {F : γ} (hF : F ∈ S.faces) :
    Disjoint (R.cell F) R.skeletonSet := by
  rw [R.skeletonSet_eq_iUnion_cell]
  refine h.cell_disjoint_biUnion (S.mem_cells_of_mem_faces hF) (fun κ hκ => ?_) ?_
  · rcases hκ with hv | he
    exacts [S.mem_cells_of_mem_vertexSet hv, S.mem_cells_of_mem_edgeSet he]
  · rintro (hv | he)
    exacts [S.faces_ne_vertexSet hF hv rfl, S.faces_ne_edgeSet hF he rfl]

/-- The realized skeleton lies in the closed domain. -/
theorem skeletonSet_subset_domain (h : R.IsCellDecomposition D) : R.skeletonSet ⊆ D := by
  rw [R.skeletonSet_eq_iUnion_cell]
  refine Set.iUnion₂_subset fun κ hκ => h.cell_subset_domain ?_
  rcases hκ with hv | he
  exacts [S.mem_cells_of_mem_vertexSet hv, S.mem_cells_of_mem_edgeSet he]

/-- **The closed star of a 2-cell is its own closed cell.** By `lem:star-face-mesh` a closed star
is the union of the closed 2-cells above the cell, and `CombInvariants.face_maximal` says the
only 2-cell above a 2-cell is itself. This is the step the blueprint attributes to assertion
(viii) of `lem:cellulation-invariants`, and it needs neither (vii) nor openness of the open
2-cell. -/
theorem star_face_eq_closure (h : R.IsCellDecomposition D) (hS : S.CombInvariants) {F : γ}
    (hF : F ∈ S.faces) : R.star F = closure (R.cell F) := by
  rw [h.star_eq_faces hS (S.mem_cells_of_mem_faces hF)]
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun T hT => ?_)
    (Set.subset_biUnion_of_mem (u := fun T => closure (R.cell T))
      (show F ∈ {T | T ∈ S.faces ∧ S.sub F T} from
        ⟨hF, h.sub_refl (S.mem_cells_of_mem_faces hF)⟩))
  exact (congrArg (fun c => closure (R.cell c)) (hS.face_maximal hF hT.2)).le

/-- The carrier of a point of the realized outer cycle is an outer cell. -/
theorem carrier_mem_outerCells [Nonempty γ] (h : R.IsCellDecomposition D)
    (hx : x ∈ R.outerSet) : R.carrier x ∈ S.outerCells := by
  rw [R.outerSet_eq_iUnion_cell] at hx
  obtain ⟨κ, hκ, hxκ⟩ := Set.mem_iUnion₂.1 hx
  rwa [h.carrier_eq (outerCells_subset_cells hκ) hxκ]

/-- **`lem:outer-incidence`**, the closed-cell form: a closed cell meets the realized outer cycle
exactly when some outer cell is one of its subcells. The middle condition is a statement of the
abstract structure alone, which is what makes the equivalence transfer between the two
realizations with nothing to transport. -/
theorem closure_cell_meets_outer_iff (h : R.IsCellDecomposition D) (hτ : τ ∈ S.cells) :
    (closure (R.cell τ) ∩ R.outerSet).Nonempty ↔ ∃ κ ∈ S.outerCells, S.sub κ τ := by
  constructor
  · rintro ⟨p, hpτ, hpout⟩
    rw [R.outerSet_eq_iUnion_cell] at hpout
    obtain ⟨κ, hκ, hpκ⟩ := Set.mem_iUnion₂.1 hpout
    exact ⟨κ, hκ, h.sub_of_mem (outerCells_subset_cells hκ) hτ hpκ hpτ⟩
  · rintro ⟨κ, hκ, hsub⟩
    obtain ⟨z, hz⟩ := h.nonempty (outerCells_subset_cells hκ)
    exact ⟨z, h.subset_closure (outerCells_subset_cells hκ) hτ hsub hz, cell_subset_outerSet hκ hz⟩

/-- **`lem:outer-incidence`**, the star form: a closed star meets the realized outer cycle
exactly when some supercell of the cell has an outer subcell. -/
theorem star_meets_outer_iff (h : R.IsCellDecomposition D)
    (hS : S.CombInvariants) (σ : γ) :
    (R.star σ ∩ R.outerSet).Nonempty ↔ ∃ τ, S.sub σ τ ∧ ∃ κ ∈ S.outerCells, S.sub κ τ := by
  constructor
  · rintro ⟨p, hpstar, hpout⟩
    obtain ⟨τ, hτ, hpτ⟩ := mem_star_iff.1 hpstar
    exact ⟨τ, hτ, (h.closure_cell_meets_outer_iff (hS.sub_mem_right hτ)).1 ⟨p, hpτ, hpout⟩⟩
  · rintro ⟨τ, hτ, hex⟩
    obtain ⟨p, hpτ, hpout⟩ := (h.closure_cell_meets_outer_iff (hS.sub_mem_right hτ)).2 hex
    exact ⟨p, closure_cell_subset_star hτ hpτ, hpout⟩

end IsCellDecomposition

end Realization

/-! ### The tower of matched cellulations

Every field below is an obligation on whoever eventually constructs the sequence of
decompositions, and there is nothing here that the limit argument does not use. -/

/-- **The nesting, matching and shrinking properties of a sequence of matched cellulations**, and
nothing else. The blueprint's "we now forget how the decompositions were constructed" is this
structure.

`str n` is the stage-`n` abstract matched cell structure; `src n` and `tgt n` are its two
realizations, in the closed Jordan domain `dom` and in the closed square `dom'`; `skelHomeo n` is
the stage-`n` skeleton homeomorphism `g_n`. Consecutive stages are related by a pair of
`Realization.Refines` instances **sharing one parent map** `par n` — that sharing is
`lem:refinement-compatibility`(c), "corresponding cells have corresponding parents", under the
representation of `CombinatorialInvariance.lean`, where cells are abstract names.

The shrinking clauses are `prop:shrinking-stars`, and they are deliberately asymmetric, exactly
as the blueprint states them: the *target* star diameters are bounded uniformly by a null
sequence `eps`, while the *source* star diameters are only assumed to tend to zero pointwise, and
only at points of the open region. -/
structure LimitTower (γ : Type*) [Nonempty γ] where
  /-- The stage-`n` abstract matched cell structure. -/
  str : ℕ → CellStructure γ
  /-- The source realization, in the closed Jordan domain. -/
  src : ∀ n, (str n).Realization
  /-- The target realization, in the closed square. -/
  tgt : ∀ n, (str n).Realization
  /-- The stage-`n` skeleton homeomorphism `g_n`. -/
  skelHomeo : ∀ n, SkeletonHomeo (src n) (tgt n)
  /-- The composite parent map from stage `n + 1` to stage `n`, shared by the two sides. -/
  par : ℕ → γ → γ
  /-- The closed source domain `C ∪ D`. -/
  dom : Set Plane
  /-- The source outer curve `C`. -/
  bdry : Set Plane
  /-- The closed target domain `Q`. -/
  dom' : Set Plane
  /-- The target outer curve `S`. -/
  bdry' : Set Plane
  /-- The uniform target mesh: `2 ε_n` of the blueprint. -/
  eps : ℕ → ℝ
  /-- **Assertions (i) and (ii)** on the source side. -/
  srcDecomp : ∀ n, (src n).IsCellDecomposition dom
  /-- **Assertions (i) and (ii)** on the target side. -/
  tgtDecomp : ∀ n, (tgt n).IsCellDecomposition dom'
  /-- **Assertions (iii), (v), (vi)** and the rest of the combinatorial invariants. -/
  comb : ∀ n, (str n).CombInvariants
  /-- Consecutive source stages refine, along `par n`. -/
  srcRefines : ∀ n, (src (n + 1)).Refines (src n) (par n)
  /-- Consecutive target stages refine, along the *same* `par n`. -/
  tgtRefines : ∀ n, (tgt (n + 1)).Refines (tgt n) (par n)
  /-- The realized source outer cycle is `C`, at every stage. -/
  srcOuterSet : ∀ n, (src n).outerSet = bdry
  /-- The realized target outer cycle is `S`, at every stage. -/
  tgtOuterSet : ∀ n, (tgt n).outerSet = bdry'
  /-- `C ∪ D` is closed. -/
  isClosed_dom : IsClosed dom
  /-- `Q` is closed. -/
  isClosed_dom' : IsClosed dom'
  /-- `C ∪ D` is bounded. Not in the blueprint, and not optional: `Metric.diam` is `0` on an
  unbounded set. -/
  isBounded_dom : IsBounded dom
  /-- `Q` is bounded, for the same reason. -/
  isBounded_dom' : IsBounded dom'
  /-- `D = Int(C)` is open. -/
  isOpen_int : IsOpen (dom \ bdry)
  /-- `Q°` is open. -/
  isOpen_int' : IsOpen (dom' \ bdry')
  /-- The realized source skeletons grow. -/
  skeletonSet_mono : ∀ n, (src n).skeletonSet ⊆ (src (n + 1)).skeletonSet
  /-- **The skeleton maps are nested**: "an edge subdivision leaves the skeleton map unchanged as
  a point map, and a 2-cell split extends it by the chosen homeomorphism on the new ear". -/
  skelHomeo_succ : ∀ n,
    Set.EqOn (skelHomeo (n + 1)).toFun (skelHomeo n).toFun (src n).skeletonSet
  /-- **`prop:shrinking-stars`, the uniform half**: every stage-`n` target star has diameter at
  most `eps n`. -/
  diam_tgtStar_le : ∀ n, ∀ ⦃σ⦄, σ ∈ (str n).cells → diam ((tgt n).star σ) ≤ eps n
  /-- …and `eps` is a null sequence. -/
  tendsto_eps : Tendsto eps atTop (nhds 0)
  /-- **`prop:shrinking-stars`, the pointwise half**: at every point of the open region the
  source star diameters tend to zero. -/
  tendsto_diam_srcStar : ∀ ⦃x⦄, x ∈ dom \ bdry →
    Tendsto (fun n => diam ((src n).star ((src n).carrier x))) atTop (nhds 0)

namespace LimitTower

variable [Nonempty γ] (L : LimitTower γ) {x y z : Plane} {m n : ℕ} {σ : γ}

/-- The open source region `D = Int(C)`. -/
def region : Set Plane := L.dom \ L.bdry

/-- The open target region `Q°`. -/
def region' : Set Plane := L.dom' \ L.bdry'

/-- `St_{Γ'_n}(σ'_n(x))`, written `T_n(x)` in the blueprint: the closed target star of the cell
corresponding to the source carrier of `x`. -/
def tgtStar (n : ℕ) (x : Plane) : Set Plane := (L.tgt n).star ((L.src n).carrier x)

/-- `St_{Γ_n}(x)`, the closed source star of the source carrier of `x`. -/
def srcStar (n : ℕ) (x : Plane) : Set Plane := (L.src n).star ((L.src n).carrier x)

variable {L}

theorem mem_region_iff : x ∈ L.region ↔ x ∈ L.dom ∧ x ∉ L.bdry := Iff.rfl

theorem mem_region'_iff : x ∈ L.region' ↔ x ∈ L.dom' ∧ x ∉ L.bdry' := Iff.rfl

theorem region_subset_dom : L.region ⊆ L.dom := Set.sdiff_subset

theorem region'_subset_dom' : L.region' ⊆ L.dom' := Set.sdiff_subset

theorem isOpen_region (L : LimitTower γ) : IsOpen L.region := L.isOpen_int

theorem isOpen_region' (L : LimitTower γ) : IsOpen L.region' := L.isOpen_int'

theorem tgtStar_eq (n : ℕ) (x : Plane) :
    L.tgtStar n x = (L.tgt n).star ((L.src n).carrier x) := rfl

theorem srcStar_eq (n : ℕ) (x : Plane) :
    L.srcStar n x = (L.src n).star ((L.src n).carrier x) := rfl

/-- A null real sequence is eventually below any positive bound. Used with `eps` and with the
pointwise source-star diameters. -/
theorem exists_lt_of_tendsto_zero {f : ℕ → ℝ} (h : Tendsto f atTop (nhds 0)) {r : ℝ}
    (hr : 0 < r) : ∃ n, f n < r :=
  (h.eventually (Iio_mem_nhds hr)).exists

/-! #### Stars of the tower -/

theorem srcStar_subset_dom (n : ℕ) (σ : γ) : (L.src n).star σ ⊆ L.dom :=
  ((L.srcDecomp n).star_subset_closure_domain (L.comb n)).trans L.isClosed_dom.closure_subset

theorem tgtStar_subset_dom' (n : ℕ) (σ : γ) : (L.tgt n).star σ ⊆ L.dom' :=
  ((L.tgtDecomp n).star_subset_closure_domain (L.comb n)).trans L.isClosed_dom'.closure_subset

theorem isBounded_tgt_star (n : ℕ) (σ : γ) : IsBounded ((L.tgt n).star σ) :=
  (L.tgtDecomp n).isBounded_star (L.comb n) L.isBounded_dom'

theorem isBounded_src_star (n : ℕ) (σ : γ) : IsBounded ((L.src n).star σ) :=
  (L.srcDecomp n).isBounded_star (L.comb n) L.isBounded_dom

theorem isBounded_srcStar (n : ℕ) (x : Plane) : IsBounded (L.srcStar n x) :=
  isBounded_src_star n _

theorem isBounded_tgtStar (n : ℕ) (x : Plane) : IsBounded (L.tgtStar n x) :=
  isBounded_tgt_star n _

theorem mem_srcStar_self (hx : x ∈ L.dom) (n : ℕ) : x ∈ L.srcStar n x :=
  (L.srcDecomp n).mem_star_carrier hx

theorem tendsto_diam_srcStar_point (hx : x ∈ L.region) :
    Tendsto (fun n => diam (L.srcStar n x)) atTop (nhds 0) :=
  L.tendsto_diam_srcStar hx

/-- **`lem:refinement-compatibility`(b)** at a point: `T_{n+1}(x) ⊆ T_n(x)`. -/
theorem tgtStar_succ_subset (hx : x ∈ L.dom) (n : ℕ) : L.tgtStar (n + 1) x ⊆ L.tgtStar n x :=
  (L.srcRefines n).target_star_subset (L.tgtRefines n) (L.comb (n + 1)) (L.srcDecomp n)
    (L.srcDecomp (n + 1)) hx

theorem tgtStar_antitone (hx : x ∈ L.dom) : Antitone (fun n => L.tgtStar n x) :=
  antitone_nat_of_succ_le (L.tgtStar_succ_subset hx)

theorem tgtStar_nonempty (hx : x ∈ L.dom) (n : ℕ) : (L.tgtStar n x).Nonempty :=
  (L.tgtDecomp n).star_nonempty ((L.srcDecomp n).mem_cells_carrier hx)

theorem isCompact_tgtStar (n : ℕ) (x : Plane) : IsCompact (L.tgtStar n x) :=
  (L.tgtDecomp n).isCompact_star (L.comb n) L.isBounded_dom'

theorem diam_tgtStar (hx : x ∈ L.dom) (n : ℕ) : diam (L.tgtStar n x) ≤ L.eps n :=
  L.diam_tgtStar_le n ((L.srcDecomp n).mem_cells_carrier hx)

theorem tendsto_diam_tgtStar (hx : x ∈ L.dom) :
    Tendsto (fun n => diam (L.tgtStar n x)) atTop (nhds 0) :=
  squeeze_zero (fun _ => diam_nonneg) (L.diam_tgtStar hx) L.tendsto_eps

/-! #### The limit map -/

theorem exists_eq_singleton_iInter_tgtStar (hx : x ∈ L.dom) :
    ∃ p, ⋂ n, L.tgtStar n x = {p} :=
  Plane.eq_singleton_iInter_of_diam_tendsto_zero (L.tgtStar_nonempty hx)
    (fun n => L.isCompact_tgtStar n x) (L.tgtStar_antitone hx) (L.tendsto_diam_tgtStar hx)

open scoped Classical in
/-- **The limit map `F`**: the unique point of `⋂ₙ T_n(x)`. Junk off the closed domain; every
lemma about it carries `x ∈ L.dom`. -/
noncomputable def F (L : LimitTower γ) (x : Plane) : Plane :=
  if h : ∃ p, ⋂ n, L.tgtStar n x = {p} then h.choose else 0

/-- **The characterising property of `F`.** -/
theorem iInter_tgtStar_eq (hx : x ∈ L.dom) : ⋂ n, L.tgtStar n x = {L.F x} := by
  rw [F, dif_pos (L.exists_eq_singleton_iInter_tgtStar hx)]
  exact (L.exists_eq_singleton_iInter_tgtStar hx).choose_spec

theorem F_mem_iInter (hx : x ∈ L.dom) : L.F x ∈ ⋂ n, L.tgtStar n x := by
  rw [L.iInter_tgtStar_eq hx]
  exact rfl

theorem F_mem_tgtStar (hx : x ∈ L.dom) (n : ℕ) : L.F x ∈ L.tgtStar n x :=
  Set.mem_iInter.1 (L.F_mem_iInter hx) n

/-- Uniqueness: anything in every `T_n(x)` is `F x`. -/
theorem eq_F_of_mem_iInter (hx : x ∈ L.dom) (hz : ∀ n, z ∈ L.tgtStar n x) : z = L.F x := by
  have : z ∈ ⋂ n, L.tgtStar n x := Set.mem_iInter.2 hz
  rwa [L.iInter_tgtStar_eq hx, Set.mem_singleton_iff] at this

theorem F_mem_dom' (hx : x ∈ L.dom) : L.F x ∈ L.dom' :=
  tgtStar_subset_dom' 0 _ (L.F_mem_tgtStar hx 0)

/-- `F x` is within `eps n` of anything in the stage-`n` target star of `x`. -/
theorem dist_F_le_of_mem_tgtStar (hx : x ∈ L.dom) (hz : z ∈ L.tgtStar n x) :
    dist (L.F x) z ≤ L.eps n :=
  le_trans (dist_le_diam_of_mem (isBounded_tgt_star n _) (L.F_mem_tgtStar hx n) hz)
    (L.diam_tgtStar hx n)

/-! #### Agreement with the finite skeleton maps

The skeleton maps are nested, so `g_n = g_N` on `G_N` for every `n ≥ N`; at each such stage the
skeleton map carries the carrier of `x` onto the corresponding target cell, which sits inside
`T_n(x)`. The intersection of the `T_n(x)` is the single point `F x`. -/

theorem skeletonSet_mono_le (hmn : m ≤ n) : (L.src m).skeletonSet ⊆ (L.src n).skeletonSet := by
  induction n, hmn using Nat.le_induction with
  | base => exact subset_rfl
  | succ n _ ih => exact ih.trans (L.skeletonSet_mono n)

/-- **The skeleton maps are nested**: `g_n = g_m` on `G_m` whenever `m ≤ n`. -/
theorem skelHomeo_eqOn (hmn : m ≤ n) :
    Set.EqOn (L.skelHomeo n).toFun (L.skelHomeo m).toFun (L.src m).skeletonSet := by
  induction n, hmn using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ n hmn ih =>
    intro w hw
    rw [L.skelHomeo_succ n (skeletonSet_mono_le hmn hw), ih hw]

/-- At a stage-`n` skeleton point the skeleton map lands in the stage-`n` target star: the
carrier of `x` is a 0- or 1-cell, and `g_n` carries its open cell onto the target open cell of
the same abstract name. -/
theorem skelHomeo_mem_tgtStar (hx : x ∈ (L.src n).skeletonSet) :
    (L.skelHomeo n).toFun x ∈ L.tgtStar n x := by
  rw [(L.src n).skeletonSet_eq_iUnion_cell] at hx
  obtain ⟨κ, hκ, hxκ⟩ := Set.mem_iUnion₂.1 hx
  have hcells : κ ∈ (L.str n).cells := by
    rcases hκ with hv | he
    exacts [(L.str n).mem_cells_of_mem_vertexSet hv, (L.str n).mem_cells_of_mem_edgeSet he]
  have hgx : (L.skelHomeo n).toFun x ∈ (L.tgt n).cell κ := by
    rw [← (L.skelHomeo n).image_cell hκ]
    exact Set.mem_image_of_mem _ hxκ
  rw [tgtStar_eq, (L.srcDecomp n).carrier_eq hcells hxκ]
  exact Realization.closure_cell_subset_star ((L.tgtDecomp n).sub_refl hcells)
    (_root_.subset_closure hgx)

/-- **`prop:skeleton-agreement`**: `F` agrees with the stage-`N` skeleton map on `G_N ∩ (C ∪ D)`.
Since the skeleton maps are nested, this is the blueprint's `F = g_∞` on `⋃ₙ Gₙ ∩ D` as well. -/
theorem F_eq_skelHomeo (hx : x ∈ (L.src n).skeletonSet) (hxD : x ∈ L.dom) :
    L.F x = (L.skelHomeo n).toFun x := by
  refine (eq_F_of_mem_iInter hxD fun m => ?_).symm
  rcases le_or_gt n m with hnm | hmn
  · rw [← skelHomeo_eqOn hnm hx]
    exact skelHomeo_mem_tgtStar (skeletonSet_mono_le hnm hx)
  · exact tgtStar_antitone hxD hmn.le (skelHomeo_mem_tgtStar hx)

/-! #### Continuity -/

/-- The cross-realization form of `lem:cell-neighborhood` the limit map needs: for `z` in the
stage-`n` source cell neighbourhood of `x`, `T_n(z) ⊆ T_n(x)`. The subcell relation is read in
the source realization and used in the target one; it is a relation of the common abstract
structure, so nothing is transported. -/
theorem tgtStar_subset_of_mem_cellNbhd (hx : x ∈ L.dom) (hzD : z ∈ L.dom)
    (hz : z ∈ (L.src n).cellNbhd x) : L.tgtStar n z ⊆ L.tgtStar n x :=
  (L.tgtDecomp n).star_anti_of_sub (L.comb n) ((L.srcDecomp n).mem_cells_carrier hx)
    ((L.srcDecomp n).mem_cells_carrier hzD)
    ((L.srcDecomp n).sub_carrier_of_mem_cellNbhd hx hz hzD)

/-- **`prop:F-continuous`**, on the whole *closed* domain. Only the uniform half of
`prop:shrinking-stars` enters, so nothing here restricts `x` to the open region. -/
theorem continuousOn_F (L : LimitTower γ) : ContinuousOn L.F L.dom := by
  rw [Metric.continuousOn_iff]
  intro x hx η hη
  obtain ⟨n, hn⟩ := exists_lt_of_tendsto_zero L.tendsto_eps hη
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.isOpen_iff.1 ((L.src n).isOpen_cellNbhd x) x ((L.src n).mem_cellNbhd_self x)
  refine ⟨δ, hδ, fun a ha hadist => ?_⟩
  rw [dist_comm]
  exact lt_of_le_of_lt (dist_F_le_of_mem_tgtStar hx
    (tgtStar_subset_of_mem_cellNbhd hx ha (hball (Metric.mem_ball.2 hadist))
      (L.F_mem_tgtStar ha n))) hn

/-! #### The image lies in the interior -/

/-- **`lem:outer-incidence`, matched form**: a stage-`n` source star meets `C` exactly when the
target star of the *same abstract cell* meets `S`. Both sides reduce to the middle condition of
the blueprint's statement, which mentions only the abstract structure and its outer cycle. -/
theorem star_meets_bdry_iff (L : LimitTower γ) (n : ℕ) (σ : γ) :
    ((L.src n).star σ ∩ L.bdry).Nonempty ↔ ((L.tgt n).star σ ∩ L.bdry').Nonempty := by
  rw [← L.srcOuterSet n, ← L.tgtOuterSet n, (L.srcDecomp n).star_meets_outer_iff (L.comb n) σ,
    (L.tgtDecomp n).star_meets_outer_iff (L.comb n) σ]

/-- At a point of the open region the source star is eventually contained in the region: the
point lies in its own star, and the star diameters tend to zero. -/
theorem exists_srcStar_subset_region (hx : x ∈ L.region) : ∃ n, L.srcStar n x ⊆ L.region := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 L.isOpen_region x hx
  obtain ⟨n, hn⟩ := exists_lt_of_tendsto_zero (L.tendsto_diam_srcStar hx) hr
  refine ⟨n, fun w hw => hball (Metric.mem_ball.2 (lt_of_le_of_lt ?_ hn))⟩
  exact dist_le_diam_of_mem (isBounded_srcStar n x) hw
    (mem_srcStar_self (region_subset_dom hx) n)

/-- **`prop:image-interior`**: `F(D) ⊆ Q°`. -/
theorem F_mem_region' (hx : x ∈ L.region) : L.F x ∈ L.region' := by
  obtain ⟨n, hn⟩ := exists_srcStar_subset_region hx
  refine ⟨F_mem_dom' (region_subset_dom hx), fun hcon => ?_⟩
  obtain ⟨w, hw, hwb⟩ := (L.star_meets_bdry_iff n ((L.src n).carrier x)).2
    ⟨L.F x, L.F_mem_tgtStar (region_subset_dom hx) n, hcon⟩
  exact (hn hw).2 hwb

/-! #### Injectivity -/

/-- **`prop:F-injective`**. This is where the pointwise half of `prop:shrinking-stars` is needed,
and it is why injectivity is asserted on the open region rather than on the closed domain. -/
theorem injOn_F (L : LimitTower γ) : Set.InjOn L.F L.region := by
  intro x hx y hy hxy
  -- the target stars meet at every stage, so `lem:star-intersection` makes the source stars meet
  have hmeet : ∀ n, (L.srcStar n x ∩ L.srcStar n y).Nonempty := fun n =>
    (Realization.star_inter_nonempty_congr (L.tgtDecomp n) (L.srcDecomp n) (L.comb n)).1
      ⟨L.F x, L.F_mem_tgtStar (region_subset_dom hx) n,
        hxy ▸ L.F_mem_tgtStar (region_subset_dom hy) n⟩
  have hbound : ∀ n, dist x y ≤ diam (L.srcStar n x) + diam (L.srcStar n y) := by
    intro n
    obtain ⟨w, hwx, hwy⟩ := hmeet n
    refine le_trans (dist_triangle x w y) (add_le_add ?_ ?_)
    · exact dist_le_diam_of_mem (isBounded_srcStar n x)
        (mem_srcStar_self (region_subset_dom hx) n) hwx
    · exact dist_le_diam_of_mem (isBounded_srcStar n y) hwy
        (mem_srcStar_self (region_subset_dom hy) n)
  have hzero : dist x y ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds
      (by simpa using (tendsto_diam_srcStar_point hx).add (tendsto_diam_srcStar_point hy)) hbound
  exact dist_le_zero.1 hzero

/-! #### Density of the target skeleton -/

/-- An open cell that is not an outer cell lies in the open region: open cells are disjoint and
`S` is the union of the open outer ones. -/
theorem tgt_cell_subset_region' (n : ℕ) {σ : γ} (hσ : σ ∈ (L.str n).cells)
    (hout : σ ∉ (L.str n).outerCells) : (L.tgt n).cell σ ⊆ L.region' := by
  intro w hw
  refine ⟨(L.tgtDecomp n).cell_subset_domain hσ hw, fun hb => ?_⟩
  rw [← L.tgtOuterSet n] at hb
  exact Set.disjoint_left.1 ((L.tgtDecomp n).cell_disjoint_outerSet hσ hout) hw hb

/-- **`prop:target-skeleton-dense`**: every point of `Q°` is approximated by target skeleton
points of `Q°`. If `y` is not already on the stage-`n` skeleton its carrier is a 2-cell, and
assertion (iii) of `lem:cellulation-invariants` puts a nonboundary edge on its boundary; that
edge's open cell lies in the star of the carrier, of diameter at most `eps n`. -/
theorem exists_mem_tgt_skeletonSet (hy : y ∈ L.region') {δ : ℝ} (hδ : 0 < δ) :
    ∃ n w, w ∈ (L.tgt n).skeletonSet ∧ w ∈ L.region' ∧ dist y w < δ := by
  obtain ⟨n, hn⟩ := exists_lt_of_tendsto_zero L.tendsto_eps hδ
  by_cases hys : y ∈ (L.tgt n).skeletonSet
  · exact ⟨n, y, hys, hy, by simpa using hδ⟩
  have hyD : y ∈ L.dom' := region'_subset_dom' hy
  have hcar : (L.tgt n).carrier y ∈ (L.str n).cells := (L.tgtDecomp n).mem_cells_carrier hyD
  -- the carrier of `y` is a 2-cell: otherwise its open cell would sit on the skeleton
  have hface : (L.tgt n).carrier y ∈ (L.str n).faces := by
    refine mem_faces_of_notMem_skel hcar fun hmem => hys ?_
    exact Realization.cell_subset_skeletonSet hmem ((L.tgtDecomp n).mem_cell_carrier hyD)
  obtain ⟨f, hf, hfout, hfsub⟩ := (L.comb n).nonboundary_edge hface
  have hfc : f ∈ (L.str n).cells := (L.str n).mem_cells_of_mem_edgeSet hf
  obtain ⟨w, hw⟩ := (L.tgtDecomp n).nonempty hfc
  have hwstar : w ∈ (L.tgt n).star ((L.tgt n).carrier y) :=
    Realization.closure_cell_subset_star ((L.tgtDecomp n).sub_refl hcar)
      ((L.tgtDecomp n).subset_closure hfc hcar hfsub hw)
  refine ⟨n, w, Realization.cell_subset_skeletonSet (Or.inr hf) hw,
    tgt_cell_subset_region' n hfc (notMem_outerCells_of_nonboundary_edge hf hfout) hw,
    lt_of_le_of_lt (le_trans (dist_le_diam_of_mem (isBounded_tgt_star n _)
      ((L.tgtDecomp n).mem_star_carrier hyD) hwstar) (L.diam_tgtStar_le n hcar)) hn⟩

/-! #### Surjectivity

The blueprint reaches `y` through the density of the target skeleton and a compactness argument
in `C ∪ D`. The route taken here is shorter and needs neither: the *source* stars of the
*target* carriers of `y` are themselves a nested sequence of nonempty compacts, and every point
of their intersection is already a preimage of `y`. -/

/-- `St_{Γ_n}(car_{Γ'_n}(y))`: the source star of the target carrier of `y`. This is the set the
blueprint calls `K`, read at every stage instead of at one. -/
def preStar (L : LimitTower γ) (n : ℕ) (y : Plane) : Set Plane :=
  (L.src n).star ((L.tgt n).carrier y)

theorem preStar_succ_subset (hy : y ∈ L.dom') (n : ℕ) :
    L.preStar (n + 1) y ⊆ L.preStar n y :=
  (L.tgtRefines n).target_star_subset (L.srcRefines n) (L.comb (n + 1)) (L.tgtDecomp n)
    (L.tgtDecomp (n + 1)) hy

theorem preStar_nonempty (hy : y ∈ L.dom') (n : ℕ) : (L.preStar n y).Nonempty :=
  (L.srcDecomp n).star_nonempty ((L.tgtDecomp n).mem_cells_carrier hy)

theorem isCompact_preStar (n : ℕ) (y : Plane) : IsCompact (L.preStar n y) :=
  (L.srcDecomp n).isCompact_star (L.comb n) L.isBounded_dom

theorem nonempty_iInter_preStar (hy : y ∈ L.dom') : (⋂ n, L.preStar n y).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
    (fun n => preStar_succ_subset hy n) (preStar_nonempty hy) (isCompact_preStar 0 y)
    fun n => (isCompact_preStar n y).isClosed

/-- **The heart of surjectivity**: a point lying in every `preStar n y` is carried to `y`. At
each stage the source carrier of `x` and the target carrier of `y` share a supercell `τ`, so the
two target stars meet, and both have diameter at most `eps n`. -/
theorem F_eq_of_mem_iInter_preStar (hy : y ∈ L.dom') (hxD : x ∈ L.dom)
    (hx : ∀ n, x ∈ L.preStar n y) : L.F x = y := by
  have hbound : ∀ n, dist (L.F x) y ≤ 2 * L.eps n := by
    intro n
    obtain ⟨τ, hτ, hxτ⟩ := Realization.mem_star_iff.1 (hx n)
    have hτc : τ ∈ (L.str n).cells := (L.comb n).sub_mem_right hτ
    -- `τ` is a supercell of the source carrier of `x` as well
    have hsub : (L.str n).sub ((L.src n).carrier x) τ :=
      (L.srcDecomp n).sub_of_mem ((L.srcDecomp n).mem_cells_carrier hxD) hτc
        ((L.srcDecomp n).mem_cell_carrier hxD) hxτ
    obtain ⟨w, hw⟩ := (L.tgtDecomp n).nonempty hτc
    have hwx : w ∈ L.tgtStar n x :=
      Realization.closure_cell_subset_star hsub (_root_.subset_closure hw)
    have hwy : w ∈ (L.tgt n).star ((L.tgt n).carrier y) :=
      Realization.closure_cell_subset_star hτ (_root_.subset_closure hw)
    have h₁ : dist (L.F x) w ≤ L.eps n := dist_F_le_of_mem_tgtStar hxD hwx
    have h₂ : dist w y ≤ L.eps n :=
      le_trans (dist_le_diam_of_mem (isBounded_tgt_star n _) hwy
        ((L.tgtDecomp n).mem_star_carrier hy))
        (L.diam_tgtStar_le n ((L.tgtDecomp n).mem_cells_carrier hy))
    calc dist (L.F x) y ≤ dist (L.F x) w + dist w y := dist_triangle _ _ _
      _ ≤ 2 * L.eps n := by linarith
  have hzero : dist (L.F x) y ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds
      (by simpa using L.tendsto_eps.const_mul 2) hbound
  exact dist_le_zero.1 hzero

/-- At a point of `Q°` the target star is eventually inside `Q°`. Here the *uniform* half of
`prop:shrinking-stars` is what is available, and it suffices. -/
theorem exists_tgt_star_subset_region' (hy : y ∈ L.region') :
    ∃ n, (L.tgt n).star ((L.tgt n).carrier y) ⊆ L.region' := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 L.isOpen_region' y hy
  obtain ⟨n, hn⟩ := exists_lt_of_tendsto_zero L.tendsto_eps hr
  refine ⟨n, fun w hw => hball (Metric.mem_ball.2 ?_)⟩
  have h₁ : dist w y ≤ diam ((L.tgt n).star ((L.tgt n).carrier y)) :=
    dist_le_diam_of_mem (isBounded_tgt_star n _) hw
      ((L.tgtDecomp n).mem_star_carrier (region'_subset_dom' hy))
  have h₂ := L.diam_tgtStar_le n ((L.tgtDecomp n).mem_cells_carrier (region'_subset_dom' hy))
  linarith

/-- **`prop:F-surjective`**: every point of `Q°` is `F` of a point of `D`. -/
theorem exists_mem_region_F_eq (hy : y ∈ L.region') : ∃ x, x ∈ L.region ∧ L.F x = y := by
  obtain ⟨n, hn⟩ := exists_tgt_star_subset_region' hy
  obtain ⟨x, hx⟩ := nonempty_iInter_preStar (region'_subset_dom' hy)
  have hmem : ∀ m, x ∈ L.preStar m y := Set.mem_iInter.1 hx
  have hxD : x ∈ L.dom := srcStar_subset_dom 0 _ (hmem 0)
  refine ⟨x, ⟨hxD, fun hb => ?_⟩, F_eq_of_mem_iInter_preStar (region'_subset_dom' hy) hxD hmem⟩
  -- the stage-`n` source star of the target carrier of `y` misses `C`, by `lem:outer-incidence`
  obtain ⟨w, hw, hwb⟩ := (L.star_meets_bdry_iff n ((L.tgt n).carrier y)).1 ⟨x, hmem n, hb⟩
  exact (hn hw).2 hwb

/-! #### Exact cell correspondence -/

/-- The source counterpart of `tgt_cell_subset_region'`. -/
theorem src_cell_subset_region (n : ℕ) {σ : γ} (hσ : σ ∈ (L.str n).cells)
    (hout : σ ∉ (L.str n).outerCells) : (L.src n).cell σ ⊆ L.region := by
  intro w hw
  refine ⟨(L.srcDecomp n).cell_subset_domain hσ hw, fun hb => ?_⟩
  rw [← L.srcOuterSet n] at hb
  exact Set.disjoint_left.1 ((L.srcDecomp n).cell_disjoint_outerSet hσ hout) hw hb

/-- A point of the open region has a nonboundary carrier: an outer cell's open cell lies on the
outer cycle. -/
theorem src_carrier_notMem_outerCells (hx : x ∈ L.region) (n : ℕ) :
    (L.src n).carrier x ∉ (L.str n).outerCells := fun hc =>
  hx.2 (by
    rw [← L.srcOuterSet n]
    exact Realization.cell_subset_outerSet hc ((L.srcDecomp n).mem_cell_carrier hx.1))

theorem tgt_carrier_notMem_outerCells (hy : y ∈ L.region') (n : ℕ) :
    (L.tgt n).carrier y ∉ (L.str n).outerCells := fun hc =>
  hy.2 (by
    rw [← L.tgtOuterSet n]
    exact Realization.cell_subset_outerSet hc ((L.tgtDecomp n).mem_cell_carrier hy.1))

/-- The half of `lem:exact-cell-correspondence` that carries the argument: an open source 2-cell
is mapped **into** the corresponding open target 2-cell.

The closed star of a 2-cell is its own closed cell, so `F x` lies in `closure σ'`; if it lay on
the frontier it would be a stage-`n` target skeleton point, and its skeleton preimage `w` would
be a second point of `D` with `F w = F x`, contradicting injectivity — while `x` itself, lying in
an open 2-cell, is not a skeleton point. -/
theorem F_mem_cell_of_mem_cell_face (n : ℕ) {σ : γ} (hσ : σ ∈ (L.str n).faces)
    (hx : x ∈ (L.src n).cell σ) : L.F x ∈ (L.tgt n).cell σ := by
  have hσc : σ ∈ (L.str n).cells := (L.str n).mem_cells_of_mem_faces hσ
  have hxr : x ∈ L.region :=
    src_cell_subset_region n hσc (notMem_outerCells_of_mem_faces hσ) hx
  have hcar : (L.src n).carrier x = σ := (L.srcDecomp n).carrier_eq hσc hx
  -- `T_n(x)` is exactly the closed target 2-cell
  have hclos : L.F x ∈ closure ((L.tgt n).cell σ) := by
    have := L.F_mem_tgtStar hxr.1 n
    rwa [tgtStar_eq, hcar, (L.tgtDecomp n).star_face_eq_closure (L.comb n) hσ] at this
  rw [(L.tgtDecomp n).closure_eq hσc] at hclos
  obtain ⟨ρ, ⟨hρ, hρsub⟩, hFρ⟩ := Set.mem_iUnion₂.1 hclos
  by_cases hρσ : ρ = σ
  · exact hρσ ▸ hFρ
  -- otherwise `F x` is a stage-`n` target skeleton point; its preimage contradicts injectivity
  exfalso
  have hFskel : L.F x ∈ (L.tgt n).skeletonSet :=
    Realization.cell_subset_skeletonSet (mem_skel_of_sub_face (L.comb n) hρ hρsub hρσ) hFρ
  obtain ⟨w, hwskel, hwF⟩ : ∃ w ∈ (L.src n).skeletonSet, (L.skelHomeo n).toFun w = L.F x := by
    rw [← (L.skelHomeo n).image_skeletonSet] at hFskel
    exact hFskel
  have hFr : L.F x ∈ L.region' := F_mem_region' hxr
  have hwr : w ∈ L.region := by
    refine ⟨(L.srcDecomp n).skeletonSet_subset_domain hwskel, fun hb => hFr.2 ?_⟩
    rw [← L.tgtOuterSet n, ← hwF, ← (L.skelHomeo n).image_outerSet]
    exact Set.mem_image_of_mem _ (by rwa [L.srcOuterSet n])
  have hwx : w = x := L.injOn_F hwr hxr (by
    rw [F_eq_skelHomeo hwskel hwr.1, hwF])
  exact Set.disjoint_left.1 ((L.srcDecomp n).cell_disjoint_skeletonSet hσ) hx (hwx ▸ hwskel)

/-- **`lem:exact-cell-correspondence`**: `F` carries each nonboundary open cell of the stage-`n`
source decomposition **onto** the corresponding open cell of the target decomposition. For a 0- or
1-cell this is `prop:skeleton-agreement` together with the skeleton homeomorphism; for a 2-cell it
is the previous lemma plus surjectivity. -/
theorem image_cell (n : ℕ) {σ : γ} (hσ : σ ∈ (L.str n).cells)
    (hout : σ ∉ (L.str n).outerCells) : L.F '' ((L.src n).cell σ) = (L.tgt n).cell σ := by
  by_cases hskel : σ ∈ V((L.str n).skel) ∪ E((L.str n).skel)
  · -- on the skeleton `F` *is* `g_n`
    rw [Set.image_congr (fun w hw => F_eq_skelHomeo
      (Realization.cell_subset_skeletonSet hskel hw)
      ((L.srcDecomp n).cell_subset_domain hσ hw))]
    exact (L.skelHomeo n).image_cell hskel
  have hface : σ ∈ (L.str n).faces := mem_faces_of_notMem_skel hσ hskel
  refine Set.Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨w, hw, rfl⟩
    exact F_mem_cell_of_mem_cell_face n hface hw
  -- surjectivity produces a preimage; its carrier is a 2-cell, and open 2-cells are disjoint
  obtain ⟨w, hwr, rfl⟩ := exists_mem_region_F_eq (tgt_cell_subset_region' n hσ hout hy)
  refine Set.mem_image_of_mem _ ?_
  set ρ := (L.src n).carrier w with hρdef
  have hρc : ρ ∈ (L.str n).cells := (L.srcDecomp n).mem_cells_carrier hwr.1
  have hρface : ρ ∈ (L.str n).faces := by
    refine mem_faces_of_notMem_skel hρc fun hmem => ?_
    -- a skeleton carrier would put `F w` on the target skeleton, which misses the open 2-cell
    refine Set.disjoint_left.1 ((L.tgtDecomp n).cell_disjoint_skeletonSet hface) hy ?_
    rw [F_eq_skelHomeo (Realization.cell_subset_skeletonSet hmem
      ((L.srcDecomp n).mem_cell_carrier hwr.1)) hwr.1]
    refine Realization.cell_subset_skeletonSet hmem ?_
    rw [← (L.skelHomeo n).image_cell hmem]
    exact Set.mem_image_of_mem _ ((L.srcDecomp n).mem_cell_carrier hwr.1)
  have hin : L.F w ∈ (L.tgt n).cell ρ :=
    F_mem_cell_of_mem_cell_face n hρface ((L.srcDecomp n).mem_cell_carrier hwr.1)
  have : ρ = σ := by
    by_contra hne
    exact Set.disjoint_left.1 ((L.tgtDecomp n).disjoint hρc hσ hne) hin hy
  rw [← this]
  exact (L.srcDecomp n).mem_cell_carrier hwr.1

/-- **The corollary the inverse argument runs on**: `F` matches carriers. -/
theorem tgt_carrier_F (hx : x ∈ L.region) (n : ℕ) :
    (L.tgt n).carrier (L.F x) = (L.src n).carrier x := by
  refine (L.tgtDecomp n).carrier_eq ((L.srcDecomp n).mem_cells_carrier hx.1) ?_
  rw [← image_cell n ((L.srcDecomp n).mem_cells_carrier hx.1)
    (src_carrier_notMem_outerCells hx n)]
  exact Set.mem_image_of_mem _ ((L.srcDecomp n).mem_cell_carrier hx.1)

/-! #### The inverse, and the interior homeomorphism -/

open scoped Classical in
/-- **The inverse of `F`**, as an explicit function `Plane → Plane` rather than a bundled
`Homeomorph`: a chosen preimage in `D`. Surjectivity makes the choice possible and injectivity
makes it irrelevant. `Endgame.lean` consumes the pair `(F, inv)` in the `IsHomeoOn` shape, which
needs the inverse named. -/
noncomputable def inv (L : LimitTower γ) (y : Plane) : Plane :=
  if h : ∃ x, x ∈ L.region ∧ L.F x = y then h.choose else 0

theorem inv_spec (h : ∃ x, x ∈ L.region ∧ L.F x = y) :
    L.inv y ∈ L.region ∧ L.F (L.inv y) = y := by
  rw [inv, dif_pos h]
  exact h.choose_spec

theorem inv_mem_region (hy : y ∈ L.region') : L.inv y ∈ L.region :=
  (inv_spec (exists_mem_region_F_eq hy)).1

theorem F_inv (hy : y ∈ L.region') : L.F (L.inv y) = y :=
  (inv_spec (exists_mem_region_F_eq hy)).2

theorem inv_F (hx : x ∈ L.region) : L.inv (L.F x) = x :=
  L.injOn_F (inv_spec ⟨x, hx, rfl⟩).1 hx (inv_spec ⟨x, hx, rfl⟩).2

/-- `tgt_carrier_F` read at `inv y`. -/
theorem src_carrier_inv (hy : y ∈ L.region') (n : ℕ) :
    (L.src n).carrier (L.inv y) = (L.tgt n).carrier y := by
  have h := tgt_carrier_F (inv_mem_region hy) n
  rw [F_inv hy] at h
  exact h.symm

/-- **`prop:inverse-continuous`**: `F⁻¹ : Q° → D` is continuous. `lem:cell-neighborhood` is
applied on the *target* side; `lem:exact-cell-correspondence`, in the form `src_carrier_inv`,
transports the resulting subcell relation to the source, where the source star of `x` is small. -/
theorem continuousOn_inv (L : LimitTower γ) : ContinuousOn L.inv L.region' := by
  rw [Metric.continuousOn_iff]
  intro y hy η hη
  have hxr : L.inv y ∈ L.region := inv_mem_region hy
  obtain ⟨n, hn⟩ := exists_lt_of_tendsto_zero (tendsto_diam_srcStar_point hxr) hη
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.isOpen_iff.1 ((L.tgt n).isOpen_cellNbhd y) y ((L.tgt n).mem_cellNbhd_self y)
  refine ⟨δ, hδ, fun z hz hzdist => ?_⟩
  have hsub : (L.str n).sub ((L.tgt n).carrier y) ((L.tgt n).carrier z) :=
    (L.tgtDecomp n).sub_carrier_of_mem_cellNbhd (region'_subset_dom' hy)
      (hball (Metric.mem_ball.2 hzdist)) (region'_subset_dom' hz)
  rw [← src_carrier_inv hy n, ← src_carrier_inv hz n] at hsub
  have hmem : L.inv z ∈ L.srcStar n (L.inv y) :=
    (L.srcDecomp n).star_anti_of_sub (L.comb n) ((L.srcDecomp n).mem_cells_carrier hxr.1)
      ((L.srcDecomp n).mem_cells_carrier (inv_mem_region hz).1) hsub
      ((L.srcDecomp n).mem_star_carrier (inv_mem_region hz).1)
  exact lt_of_le_of_lt
    (dist_le_diam_of_mem (isBounded_srcStar n _) hmem (mem_srcStar_self hxr.1 n)) hn

/-- **`prop:interior-homeomorphism`**: `F : Int(C) → Q°` is a homeomorphism, in the
`Schoenflies.IsHomeoOn` shape — the map, its explicit inverse, and the four laws on the two
sets — that `Endgame.lean` and the boundary-continuity module consume. -/
theorem isHomeoOn_F (L : LimitTower γ) : IsHomeoOn L.F L.inv L.region L.region' where
  mapsTo := fun _ hx => F_mem_region' hx
  mapsTo_inv := fun _ hy => inv_mem_region hy
  continuousOn := L.continuousOn_F.mono region_subset_dom
  continuousOn_inv := L.continuousOn_inv
  invOn := ⟨fun _ hx => inv_F hx, fun _ hy => F_inv hy⟩

theorem image_region (L : LimitTower γ) : L.F '' L.region = L.region' :=
  L.isHomeoOn_F.image_eq

/-- **`prop:interior-homeomorphism`** as the blueprint states it: a homeomorphism of `Int(C)` onto
`Q°` that agrees with the stage-`N` skeleton map on `G_N ∩ (C ∪ D)` for every `N`. -/
theorem interior_homeomorphism (L : LimitTower γ) :
    IsHomeoOn L.F L.inv L.region L.region' ∧
      ∀ n, ∀ x ∈ (L.src n).skeletonSet, x ∈ L.dom → L.F x = (L.skelHomeo n).toFun x :=
  ⟨L.isHomeoOn_F, fun _ _ hx hxD => F_eq_skelHomeo hx hxD⟩

end LimitTower

end CellStructure

end Schoenflies

end

