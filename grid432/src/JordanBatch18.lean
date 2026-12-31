import JordanBatch14
import JordanBatch15
import JordanBatch16
import JordanBatch17

-- Schoenflies.SourceAttachment
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/


/-!
# Auxiliary-crosscut source overlays

A local window can miss the current skeleton, so the raw source/grid overlay need not have the
two common vertices required for 2-connectivity.  The degenerate cases of
`prop:local-grid-attachment` add one polygonal crosscut of the containing face.  This module
builds the corresponding finite straight-line inner overlay while keeping the original wild
outer curve separate.

## Blueprint

* `Schoenflies.SourceNonboundarySegmentCover.crosscutOverlay` — the old compact nonboundary
  carrier, one auxiliary crosscut, and the local grid in a single exact segment overlay.
* `crosscutOverlay_pointSet` — its exact carrier.
* `crosscutOverlay_isDrawing`, `crosscutOverlay_pointSet_subset`, and
  `crosscutOverlay_edge_dichotomy` — the local plane and domain geometry needed by finite
  transfer.
-/

open Set
open scoped Graph

namespace Schoenflies

open Graph

variable {γ : Type*} {S₀ : CellStructure γ}
  {srcOuter srcDom tgtOuter tgtDom : Set Plane}
  {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}

/-- Every source face of a generated pair lies in the prescribed open source domain. -/
theorem GeneratedPair.src_face_subset_interior {F : γ} (hF : F ∈ P.str.faces) :
    P.src.cell F ⊆ srcDom \ srcOuter := by
  intro x hx
  refine ⟨P.src_isCellDecomposition.cell_subset_domain
    (P.str.mem_cells_of_mem_faces hF) hx, ?_⟩
  intro hxOuter
  have hxSkel : x ∈ P.src.skeletonSet := by
    rw [← P.src_isWeaklyAdmissible.outerSet_eq] at hxOuter
    exact P.src.outerSet_subset_skeletonSet hxOuter
  exact Set.disjoint_left.1
    (P.src.disjoint_cell_skeletonSet P.src_isCellDecomposition hF) hx hxSkel

/-- The geometric output of cutting a bounded source face along the line carrying a selected
grid edge.  The closed crosscut swallows that edge; its open part lies in the face and both ends
lie on the old source skeleton. -/
structure SourceFaceCrosscutData (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (F : γ) (A : Piece) where
  face_mem : F ∈ P.str.faces
  crosscut : Piece
  nondeg : crosscut.Nondeg
  left_mem_frontier : crosscut.1 ∈ frontier (P.src.cell F)
  right_mem_frontier : crosscut.2 ∈ frontier (P.src.cell F)
  left_mem_skeleton : crosscut.1 ∈ P.src.skeletonSet
  right_mem_skeleton : crosscut.2 ∈ P.src.skeletonSet
  interior_subset_face : crosscut.interior ⊆ P.src.cell F
  grid_subset : A.seg ⊆ crosscut.seg

namespace SourceFaceCrosscutData

variable {F : γ} {A : Piece}

/-- If the selected face has no wild-boundary points on its frontier, the entire closed
crosscut lies in the open source domain. -/
theorem seg_subset_interior (d : SourceFaceCrosscutData P F A)
    (hfrontier : frontier (P.src.cell F) ⊆ srcDom \ srcOuter) :
    d.crosscut.seg ⊆ srcDom \ srcOuter := by
  intro x hx
  by_cases hxLeft : x = d.crosscut.1
  · exact hfrontier (hxLeft ▸ d.left_mem_frontier)
  by_cases hxRight : x = d.crosscut.2
  · exact hfrontier (hxRight ▸ d.right_mem_frontier)
  exact P.src_face_subset_interior d.face_mem (d.interior_subset_face
      (mem_openSegment_of_ne_left_right (Ne.symm hxLeft) (Ne.symm hxRight) hx))

end SourceFaceCrosscutData

/-- A line through the relative interior of a selected grid edge in a bounded source face
produces the exact auxiliary-crosscut data used by the mixed source overlay. -/
theorem GeneratedPair.exists_sourceFaceCrosscutData {F : γ} {A : Piece}
    (hF : F ∈ P.str.faces) (hFbdd : Bornology.IsBounded (P.src.cell F))
    {a b y : Plane} (hab : a ≠ b)
    (hAline : A.interior ⊆ Plane.line a b ∩ P.src.cell F)
    (hy : y ∈ A.interior) :
    Nonempty (SourceFaceCrosscutData P F A) := by
  obtain ⟨q₀, q₁, hne, hq₀, hq₁, hinterior, -, hswallow⟩ :=
    exists_crosscut hab (P.src_isFaceJordan.isOpen hF) hFbdd (hAline hy)
  have hfrontier :=
    P.src_isCellDecomposition.frontier_cell_subset_skeletonSet P.src_isFaceJordan hF
  exact ⟨{
    face_mem := hF
    crosscut := (q₀, q₁)
    nondeg := hne
    left_mem_frontier := hq₀
    right_mem_frontier := hq₁
    left_mem_skeleton := hfrontier hq₀
    right_mem_skeleton := hfrontier hq₁
    interior_subset_face := hinterior
    grid_subset := seg_subset_crosscut hswallow hAline hy
  }⟩

/-- The exact geometry needed to adjoin a straight crosscut to a source drawing.  Its interior
is disjoint from the wild boundary; an endpoint is allowed on that boundary precisely when it
is already a source vertex (as happens after subdividing the endpoint into the old skeleton). -/
structure SourceCrosscutGeometry
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (J : Piece) : Prop where
  seg_subset_domain : J.seg ⊆ srcDom
  interior_subset : J.interior ⊆ srcDom \ srcOuter
  left_vertex_of_mem_outer : J.1 ∈ srcOuter → J.1 ∈ V(P.src.graph)
  right_vertex_of_mem_outer : J.2 ∈ srcOuter → J.2 ∈ V(P.src.graph)

namespace SourceCrosscutGeometry

/-- A crosscut whose complete closed segment lies in the open domain automatically satisfies
the boundary-endpoint condition. -/
theorem of_seg_subset_interior {J : Piece} (hJopen : J.seg ⊆ srcDom \ srcOuter) :
    SourceCrosscutGeometry P J where
  seg_subset_domain := hJopen.trans sdiff_subset
  interior_subset := (openSegment_subset_segment ℝ _ _).trans hJopen
  left_vertex_of_mem_outer h :=
    ((hJopen (left_mem_segment ℝ _ _)).2 h).elim
  right_vertex_of_mem_outer h :=
    ((hJopen (right_mem_segment ℝ _ _)).2 h).elim

end SourceCrosscutGeometry

/-- A source vertex lying on the realized outer set is already a vertex of the mapped outer
graph. -/
theorem GeneratedPair.sourceVertex_mem_outerGraph {x : Plane}
    (hxV : x ∈ V(P.src.graph)) (hxOuter : x ∈ srcOuter) :
    x ∈ V(P.str.outerGraph.map P.src.pos) := by
  rw [← P.src_isWeaklyAdmissible.outerSet_eq] at hxOuter
  rcases hxOuter with hxOuterV | hxOuterE
  · exact hxOuterV
  · obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.1 hxOuterE
    obtain ⟨a, b, hab⟩ :=
      (P.str.outerGraph.map P.src.pos).exists_isLink_of_mem_edgeSet he
    have habSrc := (P.str.outerGraph_le.map P.src.pos).isLink_mono hab
    rcases P.src.isDrawing.vertex_mem_edgeArc habSrc hxV hxe with rfl | rfl
    · exact hab.left_mem
    · exact hab.right_mem

/-- A face crosscut together with the preliminary matched subdivision that makes both of its
endpoints old source vertices.  This is the representation needed when either endpoint lands
in the interior of a wild outer edge. -/
structure RefinedSourceFaceCrosscutData
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (F : γ) (A : Piece) where
  crosscutData : SourceFaceCrosscutData P F A
  subdivision : GeneratedPair.SubdivideSetData P
    ({crosscutData.crosscut.1, crosscutData.crosscut.2} : Set Plane)
  geometry : SourceCrosscutGeometry subdivision.pair crosscutData.crosscut

/-- Every source-face crosscut admits a matched preliminary subdivision at its two endpoints.
The construction is harmless when an endpoint was already a vertex and essential when it lies
inside a wild outer edge. -/
theorem SourceFaceCrosscutData.exists_refinement [Infinite γ]
    {F : γ} {A : Piece} (d : SourceFaceCrosscutData P F A) :
    Nonempty (RefinedSourceFaceCrosscutData P F A) := by
  have hendsFinite : ({d.crosscut.1, d.crosscut.2} : Set Plane).Finite :=
    Set.toFinite _
  have hendsSource : ({d.crosscut.1, d.crosscut.2} : Set Plane) ⊆
      P.src.skeletonSet := by
    intro x hx
    rcases hx with rfl | hx
    · exact d.left_mem_skeleton
    · simpa only [Set.mem_singleton_iff] using hx ▸ d.right_mem_skeleton
  obtain ⟨r⟩ := P.exists_subdivideSetData hendsFinite hendsSource
  have hgeom : SourceCrosscutGeometry r.pair d.crosscut := by
    refine {
      seg_subset_domain := ?_
      interior_subset := ?_
      left_vertex_of_mem_outer := fun _ => r.vertexSet_subset
        (Set.mem_insert d.crosscut.1 {d.crosscut.2})
      right_vertex_of_mem_outer := fun _ => r.vertexSet_subset
        (Set.mem_insert_of_mem d.crosscut.1 (Set.mem_singleton d.crosscut.2))
    }
    · intro x hx
      by_cases hxLeft : x = d.crosscut.1
      · exact P.src_isWeaklyAdmissible.skeletonSet_subset
          (hxLeft ▸ d.left_mem_skeleton)
      by_cases hxRight : x = d.crosscut.2
      · exact P.src_isWeaklyAdmissible.skeletonSet_subset
          (hxRight ▸ d.right_mem_skeleton)
      exact (P.src_face_subset_interior d.face_mem
        (d.interior_subset_face
          (mem_openSegment_of_ne_left_right (Ne.symm hxLeft) (Ne.symm hxRight) hx))).1
    · exact d.interior_subset_face |>.trans (P.src_face_subset_interior d.face_mem)
  exact ⟨{
    crosscutData := d
    subdivision := r
    geometry := hgeom
  }⟩

namespace SourceNonboundarySegmentCover

variable (Q : SourceNonboundarySegmentCover P)

/-- The source pieces after adjoining one auxiliary crosscut and one local grid. -/
noncomputable def crosscutPieces (J : Piece) (p : Plane) (s epsilon : ℝ) : List Piece :=
  (Q.pieces ++ [J]) ++ localGridEdges p s (localGridCount s epsilon)

/-- The finite straight-line overlay of the old compact source core, an auxiliary crosscut,
and the local grid.  Old nonboundary vertices and prescribed points are retained. -/
noncomputable def crosscutOverlay (J : Piece) (p : Plane) (s epsilon : ℝ)
    (extra : List Plane) : Graph Plane Piece :=
  attachGraph (Q.crosscutPieces J p s epsilon)
    (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList)

instance crosscutOverlay_finite (J : Piece) (p : Plane) (s epsilon : ℝ)
    (extra : List Plane) : (Q.crosscutOverlay J p s epsilon extra).Finite :=
  attachGraph_finite _ _

/-- Every source piece in the crosscut overlay is nondegenerate. -/
theorem crosscutPieces_nondeg {J : Piece} {p : Plane} {s epsilon : ℝ}
    (hs : 0 < s) (hJ : J.Nondeg) :
    ∀ R ∈ Q.crosscutPieces J p s epsilon, R.Nondeg := by
  intro R hR
  rcases List.mem_append.1 hR with hR | hR
  · rcases List.mem_append.1 hR with hR | hR
    · exact Q.nondeg R hR
    · rw [List.mem_singleton] at hR
      subst R
      exact hJ
  · exact localGridEdges_nondeg hs (one_le_localGridCount s epsilon) R hR

/-- The auxiliary-crosscut overlay is a finite straight-line plane graph. -/
theorem crosscutOverlay_isDrawing {J : Piece} {p : Plane} {s epsilon : ℝ}
    (hs : 0 < s) (hJ : J.Nondeg) (extra : List Plane) :
    Graph.IsDrawing (Q.crosscutOverlay J p s epsilon extra) segmentDrawing :=
  attachGraph_isDrawing (Q.crosscutPieces_nondeg hs hJ) _

/-- The crosscut overlay occupies exactly the old compact source carrier, the auxiliary
segment, and the local grid. -/
theorem crosscutOverlay_pointSet (J : Piece) (p : Plane) (s epsilon : ℝ)
    (extra : List Plane) :
    Graph.pointSet (Q.crosscutOverlay J p s epsilon extra) segmentDrawing =
      (Graph.pointSet P.sourceNonboundaryGraph P.src.drawing ∪ J.seg) ∪
        cover (localGridEdges p s (localGridCount s epsilon)) := by
  rw [crosscutOverlay, attachGraph_pointSet, crosscutPieces, cover_append,
    cover_append, Q.cover_eq]
  simp only [cover_cons, cover_nil, Set.union_empty]

/-- The old compact source core survives in the auxiliary-crosscut overlay. -/
theorem sourceCore_subset_crosscutOverlay (J : Piece) (p : Plane) (s epsilon : ℝ)
    (extra : List Plane) :
    Graph.pointSet P.sourceNonboundaryGraph P.src.drawing ⊆
      Graph.pointSet (Q.crosscutOverlay J p s epsilon extra) segmentDrawing := by
  rw [Q.crosscutOverlay_pointSet]
  exact subset_union_left.trans subset_union_left

/-- The entire auxiliary segment survives in the overlay. -/
theorem crosscut_subset_crosscutOverlay (J : Piece) (p : Plane) (s epsilon : ℝ)
    (extra : List Plane) :
    J.seg ⊆ Graph.pointSet (Q.crosscutOverlay J p s epsilon extra) segmentDrawing := by
  rw [Q.crosscutOverlay_pointSet]
  exact subset_union_right.trans subset_union_left

/-- The entire local grid survives in the auxiliary-crosscut overlay. -/
theorem localGrid_subset_crosscutOverlay (J : Piece) (p : Plane) (s epsilon : ℝ)
    (extra : List Plane) :
    cover (localGridEdges p s (localGridCount s epsilon)) ⊆
      Graph.pointSet (Q.crosscutOverlay J p s epsilon extra) segmentDrawing := by
  rw [Q.crosscutOverlay_pointSet]
  exact subset_union_right

/-- Every old compact-core vertex is retained by the auxiliary-crosscut overlay. -/
theorem sourceCoreVertices_subset_crosscutOverlay {J : Piece} {p : Plane}
    {s epsilon : ℝ} (hs : 0 < s) (hJ : J.Nondeg) (extra : List Plane) :
    V(P.sourceNonboundaryGraph) ⊆ V(Q.crosscutOverlay J p s epsilon extra) := by
  intro x hx
  change x ∈ V(overlayGraph (Q.crosscutPieces J p s epsilon)
    (attachPoints (Q.crosscutPieces J p s epsilon)
      (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList)))
  apply overlayGraph_mem_vertexSet_of_mem_cover (Q.crosscutPieces_nondeg hs hJ)
  · apply mem_attachPoints_of_mem
    exact List.mem_append_right extra (by
      rw [Finset.mem_toList, Graph.mem_vertexFinset]
      exact hx)
  · rw [crosscutPieces, cover_append, cover_append, Q.cover_eq]
    exact Or.inl (Or.inl (Graph.vertexSet_subset_pointSet hx))

/-- Both endpoints of the auxiliary crosscut are overlay vertices. -/
theorem crosscutEnds_subset_crosscutOverlay {J : Piece} {p : Plane}
    {s epsilon : ℝ} (hs : 0 < s) (hJ : J.Nondeg) (extra : List Plane) :
    ({J.1, J.2} : Set Plane) ⊆ V(Q.crosscutOverlay J p s epsilon extra) := by
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  change x ∈ V(overlayGraph (Q.crosscutPieces J p s epsilon)
    (attachPoints (Q.crosscutPieces J p s epsilon)
      (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList)))
  apply overlayGraph_mem_vertexSet_of_mem_cover (Q.crosscutPieces_nondeg hs hJ)
  · exact attachPoints_endsAreCut _ _ J
      (List.mem_append_left _ (List.mem_append_right Q.pieces (List.mem_singleton_self J)))
      x hx
  · exact mem_cover_iff.2 ⟨J,
      List.mem_append_left _ (List.mem_append_right Q.pieces (List.mem_singleton_self J)), by
        rcases hx with rfl | rfl
        · exact left_mem_segment ℝ _ _
        · exact right_mem_segment ℝ _ _⟩

/-- Every raw local-grid vertex is retained by the auxiliary-crosscut overlay. -/
theorem localGridVertices_subset_crosscutOverlay {J : Piece} {p : Plane}
    {s epsilon : ℝ} (hs : 0 < s) (hJ : J.Nondeg) (extra : List Plane) :
    V(localGrid p s (localGridCount s epsilon)) ⊆
      V(Q.crosscutOverlay J p s epsilon extra) := by
  intro x hx
  rw [localGrid_eq, pieceListGraph_vertexSet] at hx
  simp only [endSet, Set.mem_setOf_eq] at hx
  obtain ⟨R, hR, hxR⟩ := hx
  change x ∈ V(overlayGraph (Q.crosscutPieces J p s epsilon)
    (attachPoints (Q.crosscutPieces J p s epsilon)
      (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList)))
  apply overlayGraph_mem_vertexSet_of_mem_cover (Q.crosscutPieces_nondeg hs hJ)
  · exact attachPoints_endsAreCut _ _ R
      (List.mem_append_right (Q.pieces ++ [J]) hR) x hxR
  · exact mem_cover_iff.2 ⟨R, List.mem_append_right (Q.pieces ++ [J]) hR, by
      rcases hxR with rfl | rfl
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _⟩

/-- Every overlay edge is cut from the old compact cover, the auxiliary crosscut, or the local
grid. -/
theorem crosscutOverlay_edge_source {J : Piece} {p : Plane} {s epsilon : ℝ}
    {extra : List Plane} {R : Piece} (hR : R ∈ E(Q.crosscutOverlay J p s epsilon extra)) :
    (∃ A ∈ Q.pieces, R.seg ⊆ A.seg) ∨
      R.seg ⊆ J.seg ∨
        ∃ A ∈ localGridEdges p s (localGridCount s epsilon), R.seg ⊆ A.seg := by
  change R ∈ overlayPieces (Q.crosscutPieces J p s epsilon)
    (attachPoints (Q.crosscutPieces J p s epsilon)
      (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList)) at hR
  obtain ⟨R₀, hR₀, rfl⟩ := mem_overlayPieces.1 hR
  obtain ⟨A, hA, hsub, -⟩ := subdivide_subset _ _ R₀ hR₀
  rw [orientPiece_seg]
  rcases List.mem_append.1 hA with hA | hGrid
  · rcases List.mem_append.1 hA with hOld | hCrosscut
    · exact Or.inl ⟨A, hOld, hsub⟩
    · rw [List.mem_singleton] at hCrosscut
      exact Or.inr (Or.inl (hCrosscut ▸ hsub))
  · exact Or.inr (Or.inr ⟨A, hGrid, hsub⟩)

/-- If both the crosscut and the window lie in the open source domain, the entire auxiliary
overlay lies in the closed source domain. -/
theorem crosscutOverlay_pointSet_subset {J : Piece} {p : Plane} {s epsilon : ℝ}
    (hs : 0 < s) (hJdom : J.seg ⊆ srcDom)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) (extra : List Plane) :
    Graph.pointSet (Q.crosscutOverlay J p s epsilon extra) segmentDrawing ⊆ srcDom := by
  rw [Q.crosscutOverlay_pointSet]
  apply Set.union_subset
  · apply Set.union_subset
    · exact (Graph.pointSet_mono P.sourceNonboundaryGraph_le).trans
        P.src_isWeaklyAdmissible.skeletonSet_subset
    · exact hJdom
  · exact (cover_localGridEdges_subset_closedSquare hs
      (one_le_localGridCount s epsilon)).trans (hwindow.trans sdiff_subset)

/-- Every auxiliary-overlay edge is polygonal and has all nonvertex points in the open source
domain. -/
theorem crosscutOverlay_edge_dichotomy {J : Piece} {p : Plane} {s epsilon : ℝ}
    (hs : 0 < s) (hJ : J.Nondeg) (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) (extra : List Plane) :
    ∀ {R : Piece}, R ∈ E(Q.crosscutOverlay J p s epsilon extra) →
      IsPolygonal (_root_.Graph.edgeArc segmentDrawing R) ∧
        _root_.Graph.edgeArc segmentDrawing R \ V(Q.crosscutOverlay J p s epsilon extra) ⊆
          srcDom \ srcOuter := by
  intro R hR
  refine ⟨by rw [edgeArc_segmentDrawing]; exact isPolygonal_segment _ _, ?_⟩
  intro x hx
  have hxSeg : x ∈ R.seg := by
    rw [← edgeArc_segmentDrawing]
    exact hx.1
  rcases Q.crosscutOverlay_edge_source hR with hOld | hCrosscut | hGrid
  · obtain ⟨A, hA, hRA⟩ := hOld
    obtain ⟨e, he, heNotOuter, hAe⟩ := Q.source A hA
    obtain ⟨a, b, hab⟩ := P.str.skel.exists_isLink_of_mem_edgeSet he
    have hxe : x ∈ _root_.Graph.edgeArc P.src.drawing e := hAe (hRA hxSeg)
    have hxCell : x ∈ P.src.cell e := by
      rw [P.src.cell_edge hab]
      refine ⟨hxe, ?_⟩
      intro hxEnds
      have habSrc := hab.map P.src.pos
      rcases hxEnds with hxa | hxb
      · apply hx.2
        rw [hxa]
        apply Q.sourceCoreVertices_subset_crosscutOverlay hs hJ extra
        exact ⟨e, by rwa [P.src.edgeSet_graph], heNotOuter, habSrc.inc_left⟩
      · apply hx.2
        rw [hxb]
        apply Q.sourceCoreVertices_subset_crosscutOverlay hs hJ extra
        exact ⟨e, by rwa [P.src.edgeSet_graph], heNotOuter, habSrc.inc_right⟩
    exact P.src_isWeaklyAdmissible.cell_subset he heNotOuter hxCell
  · have hxLeft : x ≠ J.1 := by
      intro h
      apply hx.2
      rw [h]
      exact Q.crosscutEnds_subset_crosscutOverlay hs hJ extra
        (Set.mem_insert J.1 {J.2})
    have hxRight : x ≠ J.2 := by
      intro h
      apply hx.2
      rw [h]
      exact Q.crosscutEnds_subset_crosscutOverlay hs hJ extra
        (Set.mem_insert_of_mem J.1 (Set.mem_singleton J.2))
    exact hJgeom.interior_subset
      (mem_openSegment_of_ne_left_right (Ne.symm hxLeft) (Ne.symm hxRight)
        (hCrosscut hxSeg))
  · obtain ⟨A, hA, hRA⟩ := hGrid
    exact hwindow (cover_localGridEdges_subset_closedSquare hs
      (one_le_localGridCount s epsilon)
      (mem_cover_iff.2 ⟨A, hA, hRA hxSeg⟩))

/-- Away from overlay vertices, an auxiliary-overlay edge meeting an old open nonboundary edge
is one of that edge's subdivision pieces. -/
theorem crosscutOverlay_edge_subset {J : Piece} {p : Plane} {s epsilon : ℝ}
    (hs : 0 < s) (hJ : J.Nondeg) (extra : List Plane) :
    ∀ {e : γ}, e ∈ E(P.str.skel) → e ∉ E(P.str.outerGraph) → ∀ {R : Piece},
      R ∈ E(Q.crosscutOverlay J p s epsilon extra) →
      (_root_.Graph.edgeArc segmentDrawing R ∩
        (P.src.cell e \ V(Q.crosscutOverlay J p s epsilon extra))).Nonempty →
      _root_.Graph.edgeArc segmentDrawing R ⊆
        _root_.Graph.edgeArc P.src.drawing e := by
  intro e he heOuter R hR hmeet
  obtain ⟨z, hzR, hzCell, hznotOverlay⟩ := hmeet
  obtain ⟨a, b, hab⟩ := P.str.skel.exists_isLink_of_mem_edgeSet he
  have hzOldArc : z ∈ _root_.Graph.edgeArc P.src.drawing e := by
    rw [P.src.cell_edge hab] at hzCell
    exact hzCell.1
  have hzCore : z ∈ Graph.pointSet P.sourceNonboundaryGraph P.src.drawing :=
    Graph.edgeArc_subset_pointSet
      (sourceNonboundaryGraph_edge_mem (P := P) he heOuter) hzOldArc
  have hzCover : z ∈ cover Q.pieces := by rwa [Q.cover_eq]
  obtain ⟨A, hA, hzA⟩ := ClosedPolygon.exists_of_mem_cover hzCover
  obtain ⟨g, hg, -, hAg⟩ := Q.source A hA
  have hzg : z ∈ _root_.Graph.edgeArc P.src.drawing g := hAg hzA
  have hznotOldVertex : z ∉ V(P.src.graph) := by
    intro hzV
    rcases P.src.isDrawing.vertex_mem_edgeArc (hab.map P.src.pos) hzV hzOldArc with
      hza | hzb
    · rw [P.src.cell_edge hab] at hzCell
      exact hzCell.2 (by simp [hza])
    · rw [P.src.cell_edge hab] at hzCell
      exact hzCell.2 (by simp [hzb])
  have heg : e = g := P.src.isDrawing.unique_edge_at
    (by change e ∈ E(P.str.skel); exact he)
    (by change g ∈ E(P.str.skel); exact hg)
    hznotOldVertex hzOldArc hzg
  have hAold : A.seg ⊆ _root_.Graph.edgeArc P.src.drawing e := by rwa [heg]
  obtain ⟨R', hR', hzR', hR'A⟩ :=
    exists_overlayPiece_mem_subset
      (points := attachPoints (Q.crosscutPieces J p s epsilon)
        (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList))
      (P₀ := A)
      (List.mem_append_left _ (List.mem_append_left [J] hA)) hzA
  have hzR'Arc : z ∈ _root_.Graph.edgeArc segmentDrawing R' := by
    rwa [edgeArc_segmentDrawing]
  have hRR' : R = R' :=
    (Q.crosscutOverlay_isDrawing hs hJ extra).unique_edge_at
      hR hR' hznotOverlay hzR hzR'Arc
  rw [hRR', edgeArc_segmentDrawing]
  exact hR'A.trans hAold

/-- Away from overlay vertices, an auxiliary-overlay edge meeting a raw local-grid edge is one
of that edge's subdivision pieces. -/
theorem crosscutOverlay_grid_edge_subset {J : Piece} {p : Plane} {s epsilon : ℝ}
    (hs : 0 < s) (hJ : J.Nondeg) (extra : List Plane) :
    ∀ {A : Piece}, A ∈ E(localGrid p s (localGridCount s epsilon)) → ∀ {R : Piece},
      R ∈ E(Q.crosscutOverlay J p s epsilon extra) →
      (_root_.Graph.edgeArc segmentDrawing R ∩
        (_root_.Graph.edgeArc segmentDrawing A \
          V(Q.crosscutOverlay J p s epsilon extra))).Nonempty →
      _root_.Graph.edgeArc segmentDrawing R ⊆
        _root_.Graph.edgeArc segmentDrawing A := by
  intro A hA R hR hmeet
  have hAList : A ∈ localGridEdges p s (localGridCount s epsilon) := by
    simpa only [localGrid_eq, pieceListGraph_mem_edgeSet] using hA
  obtain ⟨z, hzR, hzA, hznotOverlay⟩ := hmeet
  obtain ⟨R', hR', hzR', hR'A⟩ :=
    exists_overlayPiece_mem_subset
      (points := attachPoints (Q.crosscutPieces J p s epsilon)
        (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList))
      (P₀ := A) (List.mem_append_right (Q.pieces ++ [J]) hAList)
      (by rwa [edgeArc_segmentDrawing] at hzA)
  have hzR'Arc : z ∈ _root_.Graph.edgeArc segmentDrawing R' := by
    rwa [edgeArc_segmentDrawing]
  have hRR' : R = R' :=
    (Q.crosscutOverlay_isDrawing hs hJ extra).unique_edge_at
      hR hR' hznotOverlay hzR hzR'Arc
  rw [hRR', edgeArc_segmentDrawing, edgeArc_segmentDrawing]
  exact hR'A

/-- Away from overlay vertices, an edge meeting the auxiliary crosscut is one of the
crosscut's subdivision pieces. -/
theorem crosscutOverlay_crosscut_edge_subset {J : Piece} {p : Plane} {s epsilon : ℝ}
    (hs : 0 < s) (hJ : J.Nondeg) (extra : List Plane) :
    ∀ {R : Piece}, R ∈ E(Q.crosscutOverlay J p s epsilon extra) →
      (_root_.Graph.edgeArc segmentDrawing R ∩
        (_root_.Graph.edgeArc segmentDrawing J \
          V(Q.crosscutOverlay J p s epsilon extra))).Nonempty →
      _root_.Graph.edgeArc segmentDrawing R ⊆
        _root_.Graph.edgeArc segmentDrawing J := by
  intro R hR hmeet
  obtain ⟨z, hzR, hzJ, hznotOverlay⟩ := hmeet
  obtain ⟨R', hR', hzR', hR'J⟩ :=
    exists_overlayPiece_mem_subset
      (points := attachPoints (Q.crosscutPieces J p s epsilon)
        (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList))
      (P₀ := J)
      (List.mem_append_left _
        (List.mem_append_right Q.pieces (List.mem_singleton_self J)))
      (by rwa [edgeArc_segmentDrawing] at hzJ)
  have hzR'Arc : z ∈ _root_.Graph.edgeArc segmentDrawing R' := by
    rwa [edgeArc_segmentDrawing]
  have hRR' : R = R' :=
    (Q.crosscutOverlay_isDrawing hs hJ extra).unique_edge_at
      hR hR' hznotOverlay hzR hzR'Arc
  rw [hRR', edgeArc_segmentDrawing, edgeArc_segmentDrawing]
  exact hR'J

/-- The auxiliary straight-line overlay contains a plane subdivision of the raw local grid. -/
theorem crosscutOverlay_localGrid_isPlaneSubdivisionExtension
    {J : Piece} {p : Plane} {s epsilon : ℝ} (hs : 0 < s) (hJ : J.Nondeg)
    (extra : List Plane) :
    IsPlaneSubdivisionExtension
      (localGrid p s (localGridCount s epsilon)) segmentDrawing
      (Q.crosscutOverlay J p s epsilon extra) segmentDrawing where
  finite := inferInstance
  oldIsDrawing := localGrid_isDrawing hs (one_le_localGridCount s epsilon)
  isDrawing := Q.crosscutOverlay_isDrawing hs hJ extra
  vertexSet_subset := Q.localGridVertices_subset_crosscutOverlay hs hJ extra
  pointSet_subset := by
    rw [localGrid_eq, pieceListGraph_pointSet]
    exact Q.localGrid_subset_crosscutOverlay J p s epsilon extra
  edge_subset := by
    intro A hA R hR hmeet
    exact Q.crosscutOverlay_grid_edge_subset hs hJ extra hA hR hmeet

/-- A single nondegenerate straight segment, with its two ends as vertices, is a plane
drawing. -/
theorem pieceListGraph_single_isDrawing {J : Piece} (hJ : J.Nondeg) :
    _root_.Graph.IsDrawing (pieceListGraph [J]) segmentDrawing where
  edge_param := by
    intro R hR
    rw [pieceListGraph_mem_edgeSet, List.mem_singleton] at hR
    subst R
    refine ⟨AffineMap.lineMap_continuous.continuousOn, injOn_lineMap hJ, ?_⟩
    simp [segmentDrawing]
  vertex_mem_edgeArc := by
    intro R x y v hR hv _
    rw [pieceListGraph_isLink] at hR
    obtain ⟨hRJ, hxy⟩ := hR
    rw [List.mem_singleton] at hRJ
    subst R
    rw [pieceListGraph_vertexSet] at hv
    obtain ⟨A, hAJ, hvA⟩ := hv
    rw [List.mem_singleton] at hAJ
    subst A
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hvA
    · exact hvA.symm
  edge_inter := by
    intro R A hR hA hne
    rw [pieceListGraph_mem_edgeSet, List.mem_singleton] at hR hA
    exact (hne (hR.trans hA.symm)).elim

/-! ### Fresh relabelling and the wild outer graph -/

/-- Fresh abstract edge names for an auxiliary-crosscut inner overlay. -/
structure CrosscutOverlayRelabeling (J : Piece) (p : Plane) (s epsilon : ℝ)
    (extra : List Plane) where
  name : Piece → γ
  name_inj : InjOn name E(Q.crosscutOverlay J p s epsilon extra)
  name_fresh : ∀ R ∈ E(Q.crosscutOverlay J p s epsilon extra), name R ∉ P.str.cells

/-- An infinite cell-name type supplies fresh names for the auxiliary-crosscut overlay. -/
theorem exists_crosscutOverlayRelabeling [Infinite γ]
    (J : Piece) (p : Plane) (s epsilon : ℝ) (extra : List Plane) :
    Nonempty (Q.CrosscutOverlayRelabeling J p s epsilon extra) := by
  obtain ⟨name, hname, hfresh⟩ := exists_finiteGraph_edgeRelabeling_avoiding γ
    (Q.crosscutOverlay J p s epsilon extra) P.str.cells P.str.finite_cells
  exact ⟨⟨name, hname, hfresh⟩⟩

namespace CrosscutOverlayRelabeling

variable {Q : SourceNonboundarySegmentCover P} {J : Piece} {p : Plane}
  {s epsilon : ℝ} {extra : List Plane}
  (w : Q.CrosscutOverlayRelabeling J p s epsilon extra)

/-- The old outer graph, still drawn on the wild source curve. -/
abbrev outerGraph (_w : Q.CrosscutOverlayRelabeling J p s epsilon extra) :
    _root_.Graph Plane γ := P.str.outerGraph.map P.src.pos

/-- The freshly relabelled auxiliary-crosscut inner overlay. -/
noncomputable abbrev innerGraph : _root_.Graph Plane γ :=
  (Q.crosscutOverlay J p s epsilon extra).relabelEdges w.name w.name_inj

/-- The mixed crosscut source graph. -/
noncomputable def graph : _root_.Graph Plane γ := w.outerGraph.union w.innerGraph

/-- The mixed drawing keeps the wild outer parametrizations and uses straight segments on all
fresh inner edges. -/
noncomputable def drawing : γ → ℝ → Plane := by
  classical
  exact fun e =>
    if e ∈ E(P.str.outerGraph) then P.src.drawing e
    else (Q.crosscutOverlay J p s epsilon extra).relabelDrawing
      w.name segmentDrawing e

/-- Old outer names and freshly allocated inner names are disjoint. -/
theorem compatible : w.outerGraph.Compatible w.innerGraph := by
  apply _root_.Graph.Compatible.of_disjoint_edgeSet
  rw [Set.disjoint_left, _root_.Graph.edgeSet_map, _root_.Graph.edgeSet_relabelEdges]
  intro e heOuter heInner
  obtain ⟨R, hR, hname⟩ := heInner
  rw [← hname] at heOuter
  exact w.name_fresh R hR
    (P.str.mem_cells_of_mem_edgeSet (P.str.outerGraph_le.edgeSet_mono heOuter))

/-- On an old outer edge the mixed drawing is the old source drawing. -/
theorem drawing_of_outer {e : γ} (he : e ∈ E(P.str.outerGraph)) :
    w.drawing e = P.src.drawing e := by simp [drawing, he]

/-- On a fresh inner edge the mixed drawing is its relabelled segment drawing. -/
theorem drawing_of_inner {e : γ} (he : e ∈ E(w.innerGraph)) :
    w.drawing e =
      (Q.crosscutOverlay J p s epsilon extra).relabelDrawing
        w.name segmentDrawing e := by
  rw [drawing, if_neg]
  obtain ⟨R, hR, rfl⟩ := he
  exact fun heOuter => w.name_fresh R hR
    (P.str.mem_cells_of_mem_edgeSet (P.str.outerGraph_le.edgeSet_mono heOuter))

/-- The mixed drawing restricts to a drawing of the old wild outer graph. -/
theorem outer_isDrawing : w.outerGraph.IsDrawing w.drawing := by
  apply Schoenflies.Graph.isDrawing_congr_of_eqOn
    (P.src.isDrawing.mono (P.str.outerGraph_le.map P.src.pos))
  intro e he
  apply w.drawing_of_outer
  rwa [_root_.Graph.edgeSet_map] at he

/-- The mixed drawing restricts to the relabelled auxiliary-crosscut inner overlay. -/
theorem inner_isDrawing (hs : 0 < s) (hJ : J.Nondeg) :
    w.innerGraph.IsDrawing w.drawing := by
  apply Schoenflies.Graph.isDrawing_congr_of_eqOn
    ((Q.crosscutOverlay_isDrawing hs hJ extra).relabelEdges w.name_inj)
  intro e he
  exact w.drawing_of_inner he

/-- The outer part occupies exactly the wild source curve. -/
theorem outer_pointSet :
    _root_.Graph.pointSet w.outerGraph w.drawing = srcOuter := by
  calc
    _root_.Graph.pointSet w.outerGraph w.drawing =
        _root_.Graph.pointSet w.outerGraph P.src.drawing := by
      apply _root_.Graph.pointSet_congr
      intro e he
      simpa only [_root_.Graph.edgeArc] using congrArg
        (fun f : ℝ → Plane => f '' unitInterval)
        (w.drawing_of_outer (by rwa [_root_.Graph.edgeSet_map] at he))
    _ = P.src.outerSet := rfl
    _ = srcOuter := P.src_isWeaklyAdmissible.outerSet_eq

/-- The inner part occupies exactly the straight-line auxiliary-crosscut overlay. -/
theorem inner_pointSet :
    _root_.Graph.pointSet w.innerGraph w.drawing =
      _root_.Graph.pointSet (Q.crosscutOverlay J p s epsilon extra)
        segmentDrawing := by
  calc
    _root_.Graph.pointSet w.innerGraph w.drawing =
        _root_.Graph.pointSet w.innerGraph
          ((Q.crosscutOverlay J p s epsilon extra).relabelDrawing
            w.name segmentDrawing) := by
      apply _root_.Graph.pointSet_congr
      intro e he
      simpa only [_root_.Graph.edgeArc] using congrArg
        (fun f : ℝ → Plane => f '' unitInterval) (w.drawing_of_inner he)
    _ = _root_.Graph.pointSet (Q.crosscutOverlay J p s epsilon extra)
        segmentDrawing :=
      _root_.Graph.pointSet_relabelEdges w.name_inj

/-- The wild outer graph and the auxiliary-crosscut inner overlay form a plane drawing. -/
theorem graph_isDrawing (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    w.graph.IsDrawing w.drawing := by
  apply Schoenflies.Graph.isDrawing_union_of_common_vertices
    w.outer_isDrawing (w.inner_isDrawing hs hJ) w.compatible
  intro x hxOuter hxInner
  rw [w.outer_pointSet] at hxOuter
  rw [w.inner_pointSet, Q.crosscutOverlay_pointSet] at hxInner
  rcases hxInner with (hxCore | hxCrosscut) | hxGrid
  · obtain ⟨hxCoreV, hxOuterV⟩ :=
      sourceCore_inter_outer_vertices (P := P) hxCore hxOuter
    refine ⟨hxOuterV, ?_⟩
    rw [_root_.Graph.vertexSet_relabelEdges]
    exact Q.sourceCoreVertices_subset_crosscutOverlay hs hJ extra hxCoreV
  · by_cases hxLeft : x = J.1
    · subst x
      refine ⟨P.sourceVertex_mem_outerGraph
          (hJgeom.left_vertex_of_mem_outer hxOuter) hxOuter, ?_⟩
      rw [_root_.Graph.vertexSet_relabelEdges]
      exact Q.crosscutEnds_subset_crosscutOverlay hs hJ extra
        (Set.mem_insert J.1 {J.2})
    by_cases hxRight : x = J.2
    · subst x
      refine ⟨P.sourceVertex_mem_outerGraph
          (hJgeom.right_vertex_of_mem_outer hxOuter) hxOuter, ?_⟩
      rw [_root_.Graph.vertexSet_relabelEdges]
      exact Q.crosscutEnds_subset_crosscutOverlay hs hJ extra
        (Set.mem_insert_of_mem J.1 (Set.mem_singleton J.2))
    exact ((hJgeom.interior_subset
      (mem_openSegment_of_ne_left_right (Ne.symm hxLeft) (Ne.symm hxRight) hxCrosscut)).2
        hxOuter).elim
  · have hxWindow := cover_localGridEdges_subset_closedSquare hs
      (one_le_localGridCount s epsilon) hxGrid
    exact ((hwindow hxWindow).2 hxOuter).elim

/-- The mixed crosscut source graph is finite. -/
theorem graph_finite : w.graph.Finite where
  finite_vertexSet := by
    rw [graph, _root_.Graph.vertexSet_union, outerGraph, _root_.Graph.vertexSet_map,
      _root_.Graph.vertexSet_relabelEdges]
    exact ((P.str.finite_vertexSet.subset P.str.outerGraph_le.vertexSet_mono).image
      P.src.pos).union
      (_root_.Graph.finite_vertexSet (Q.crosscutOverlay J p s epsilon extra))
  finite_edgeSet := by
    rw [graph, _root_.Graph.edgeSet_union, outerGraph, _root_.Graph.edgeSet_map,
      _root_.Graph.edgeSet_relabelEdges]
    exact (P.str.finite_edgeSet.subset P.str.outerGraph_le.edgeSet_mono).union
      ((_root_.Graph.finite_edgeSet
        (Q.crosscutOverlay J p s epsilon extra)).image w.name)

/-- The mixed graph occupies the wild outer curve, old compact core, auxiliary crosscut, and
local grid. -/
theorem graph_pointSet :
    _root_.Graph.pointSet w.graph w.drawing =
      srcOuter ∪ ((
        _root_.Graph.pointSet P.sourceNonboundaryGraph P.src.drawing ∪ J.seg) ∪
          cover (localGridEdges p s (localGridCount s epsilon))) := by
  rw [graph, _root_.Graph.pointSet_union, w.outer_pointSet, w.inner_pointSet,
    Q.crosscutOverlay_pointSet]

/-- The complete old source skeleton is retained by the mixed crosscut graph. -/
theorem sourceSkeleton_subset_graph :
    P.src.skeletonSet ⊆ _root_.Graph.pointSet w.graph w.drawing := by
  rw [P.skeletonSet_eq_sourceNonboundaryGraph_union, w.graph_pointSet]
  intro x hx
  rcases hx with hxCore | hxOuter
  · exact Or.inr (Or.inl (Or.inl hxCore))
  · exact Or.inl hxOuter

/-- Every old source vertex is retained by the mixed crosscut graph. -/
theorem sourceVertices_subset_graph (hs : 0 < s) (hJ : J.Nondeg) :
    V(P.src.graph) ⊆ V(w.graph) := by
  intro x hx
  obtain ⟨z, hz, hzx, -⟩ :=
    P.src_isWeaklyAdmissible.isTwoConnected.hasThreeVertices.exists_ne_ne x x
  obtain ⟨D, hD⟩ :=
    P.src_isWeaklyAdmissible.isTwoConnected.connected.exists_isPath hx hz
  obtain ⟨e, heD, hinc⟩ :=
    hD.isWalk.exists_inc_source (hD.ne_nil (Ne.symm hzx))
  have heSrc : e ∈ E(P.src.graph) := hD.edge_mem heD
  by_cases heOuter : e ∈ E(P.str.outerGraph)
  · rw [graph, _root_.Graph.vertexSet_union]
    exact Or.inl
      (((P.str.outerGraph_le.map P.src.pos).inc_congr
        (by rwa [_root_.Graph.edgeSet_map])).2 hinc).vertex_mem
  · have hxCore : x ∈ V(P.sourceNonboundaryGraph) := by
      change x ∈ P.sourceNonboundaryVertices
      exact ⟨e, heSrc, heOuter, hinc⟩
    rw [graph, _root_.Graph.vertexSet_union]
    exact Or.inr (by
      rw [_root_.Graph.vertexSet_relabelEdges]
      exact Q.sourceCoreVertices_subset_crosscutOverlay hs hJ extra hxCore)

/-- Both ends of the auxiliary crosscut are vertices of the mixed graph. -/
theorem crosscutEnds_subset_graph (hs : 0 < s) (hJ : J.Nondeg) :
    ({J.1, J.2} : Set Plane) ⊆ V(w.graph) := by
  intro x hx
  rw [graph, _root_.Graph.vertexSet_union]
  exact Or.inr (by
    rw [_root_.Graph.vertexSet_relabelEdges]
    exact Q.crosscutEnds_subset_crosscutOverlay hs hJ extra hx)

/-- The mixed crosscut graph stays in the closed source domain. -/
theorem graph_pointSet_subset (hs : 0 < s)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    _root_.Graph.pointSet w.graph w.drawing ⊆ srcDom := by
  rw [graph, _root_.Graph.pointSet_union]
  apply Set.union_subset
  · rw [w.outer_pointSet, ← P.src_isWeaklyAdmissible.outerSet_eq]
    exact (_root_.Graph.pointSet_mono (P.str.outerGraph_le.map P.src.pos)).trans
      P.src_isWeaklyAdmissible.skeletonSet_subset
  · rw [w.inner_pointSet]
    exact Q.crosscutOverlay_pointSet_subset hs hJgeom.seg_subset_domain hwindow extra

/-- Every mixed edge is either on the wild outer curve or is a polygonal inner edge whose
nonvertex points lie in the open source domain. -/
theorem graph_edge_dichotomy (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    ∀ {e : γ}, e ∈ E(w.graph) → _root_.Graph.edgeArc w.drawing e ⊆ srcOuter ∨
      (IsPolygonal (_root_.Graph.edgeArc w.drawing e) ∧
        _root_.Graph.edgeArc w.drawing e \ V(w.graph) ⊆ srcDom \ srcOuter) := by
  intro e he
  rcases he with heOuter | heInner
  · exact Or.inl (by
      intro x hx
      rw [← w.outer_pointSet]
      exact _root_.Graph.edgeArc_subset_pointSet heOuter hx)
  · obtain ⟨R, hR, rfl⟩ := heInner
    have hname : w.name R ∈ E(w.innerGraph) := ⟨R, hR, rfl⟩
    have hdrawing := w.drawing_of_inner hname
    have harc : _root_.Graph.edgeArc w.drawing (w.name R) =
        _root_.Graph.edgeArc segmentDrawing R := by
      calc
        _root_.Graph.edgeArc w.drawing (w.name R) =
            _root_.Graph.edgeArc
              ((Q.crosscutOverlay J p s epsilon extra).relabelDrawing
                w.name segmentDrawing) (w.name R) := by
          simpa only [_root_.Graph.edgeArc] using congrArg
            (fun f : ℝ → Plane => f '' unitInterval) hdrawing
        _ = _root_.Graph.edgeArc segmentDrawing R :=
          _root_.Graph.edgeArc_relabelDrawing w.name_inj hR
    rw [harc]
    obtain ⟨hpoly, hinterior⟩ :=
      Q.crosscutOverlay_edge_dichotomy hs hJ hJgeom hwindow extra hR
    refine Or.inr ⟨hpoly, ?_⟩
    intro x hx
    apply hinterior
    refine ⟨hx.1, ?_⟩
    intro hxVertex
    apply hx.2
    rw [graph, _root_.Graph.vertexSet_union]
    exact Or.inr (by rwa [_root_.Graph.vertexSet_relabelEdges])

/-- An edge of the mixed crosscut graph meeting an old open source edge away from mixed
vertices is one of that edge's subdivision pieces. -/
theorem graph_edge_subset (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    ∀ {e : γ}, e ∈ E(P.str.skel) → ∀ {f : γ}, f ∈ E(w.graph) →
      (_root_.Graph.edgeArc w.drawing f ∩ (P.src.cell e \ V(w.graph))).Nonempty →
      _root_.Graph.edgeArc w.drawing f ⊆ _root_.Graph.edgeArc P.src.drawing e := by
  intro e he f hf hmeet
  obtain ⟨z, hzf, hzCell, hznotGraph⟩ := hmeet
  obtain ⟨a, b, hab⟩ := P.str.skel.exists_isLink_of_mem_edgeSet he
  have hze : z ∈ _root_.Graph.edgeArc P.src.drawing e := by
    rw [P.src.cell_edge hab] at hzCell
    exact hzCell.1
  rcases hf with hfOuter | hfInner
  · have hfAbstract : f ∈ E(P.str.outerGraph) := by
      rwa [_root_.Graph.edgeSet_map] at hfOuter
    have hzfSrc : z ∈ _root_.Graph.edgeArc P.src.drawing f := by
      have hdraw := w.drawing_of_outer hfAbstract
      simpa only [_root_.Graph.edgeArc] using
        (congrArg (fun g : ℝ → Plane => g '' unitInterval) hdraw ▸ hzf)
    have hznotOld : z ∉ V(P.src.graph) := fun hzOld =>
      hznotGraph (w.sourceVertices_subset_graph hs hJ hzOld)
    have hef : e = f := P.src.isDrawing.unique_edge_at
      (by rw [_root_.Graph.edgeSet_map]; exact he)
      (by
        rw [_root_.Graph.edgeSet_map]
        exact P.str.outerGraph_le.edgeSet_mono hfAbstract)
      hznotOld hze hzfSrc
    subst f
    have hdraw := w.drawing_of_outer hfAbstract
    rw [_root_.Graph.edgeArc, hdraw]
    intro y hy
    exact hy
  · obtain ⟨R, hR, rfl⟩ := hfInner
    have hname : w.name R ∈ E(w.innerGraph) := ⟨R, hR, rfl⟩
    have hdrawing := w.drawing_of_inner hname
    have harc : _root_.Graph.edgeArc w.drawing (w.name R) =
        _root_.Graph.edgeArc segmentDrawing R := by
      calc
        _root_.Graph.edgeArc w.drawing (w.name R) =
            _root_.Graph.edgeArc
              ((Q.crosscutOverlay J p s epsilon extra).relabelDrawing
                w.name segmentDrawing) (w.name R) := by
          simpa only [_root_.Graph.edgeArc] using congrArg
            (fun g : ℝ → Plane => g '' unitInterval) hdrawing
        _ = _root_.Graph.edgeArc segmentDrawing R :=
          _root_.Graph.edgeArc_relabelDrawing w.name_inj hR
    by_cases heOuter : e ∈ E(P.str.outerGraph)
    · exfalso
      have heMixed : e ∈ E(w.graph) := Or.inl (by
        rw [_root_.Graph.edgeSet_map]
        exact heOuter)
      have hne : e ≠ w.name R := fun heq =>
        w.name_fresh R hR (heq ▸ P.str.mem_cells_of_mem_edgeSet he)
      have hzeMixed : z ∈ _root_.Graph.edgeArc w.drawing e := by
        have hdraw := w.drawing_of_outer heOuter
        simpa only [_root_.Graph.edgeArc] using
          (congrArg (fun g : ℝ → Plane => g '' unitInterval) hdraw ▸ hze)
      have hzVertex :=
        (w.graph_isDrawing hs hJ hJgeom hwindow).edge_inter
          heMixed (Or.inr hname) hne hzeMixed hzf |>.1
      exact hznotGraph hzVertex
    · rw [harc]
      apply Q.crosscutOverlay_edge_subset hs hJ extra he heOuter hR
      refine ⟨z, harc ▸ hzf, hzCell, ?_⟩
      intro hzLocal
      apply hznotGraph
      rw [graph, _root_.Graph.vertexSet_union]
      exact Or.inr (by rwa [_root_.Graph.vertexSet_relabelEdges])

/-- The mixed crosscut graph contains a plane subdivision of the complete old source drawing. -/
theorem source_isPlaneSubdivisionExtension (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    IsPlaneSubdivisionExtension P.src.graph P.src.drawing w.graph w.drawing where
  finite := w.graph_finite
  oldIsDrawing := P.src.isDrawing
  isDrawing := w.graph_isDrawing hs hJ hJgeom hwindow
  vertexSet_subset := w.sourceVertices_subset_graph hs hJ
  pointSet_subset := w.sourceSkeleton_subset_graph
  edge_subset := by
    intro e he f hf hmeet
    have heAbstract : e ∈ E(P.str.skel) := by
      simpa only [P.src.edgeSet_graph] using he
    obtain ⟨z, hzf, hze, hznot⟩ := hmeet
    obtain ⟨a, b, hab⟩ := P.str.skel.exists_isLink_of_mem_edgeSet heAbstract
    apply w.graph_edge_subset hs hJ hJgeom hwindow heAbstract hf
    refine ⟨z, hzf, ?_, hznot⟩
    rw [P.src.cell_edge hab]
    refine ⟨hze, ?_⟩
    rintro (rfl | rfl)
    · exact hznot (w.sourceVertices_subset_graph hs hJ (hab.map P.src.pos).left_mem)
    · exact hznot (w.sourceVertices_subset_graph hs hJ (hab.map P.src.pos).right_mem)

/-- The old-source trace inside the mixed crosscut graph remains 2-connected. -/
theorem sourceTrace_isTwoConnected (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    (_root_.Graph.traceGraph w.graph w.drawing P.src.skeletonSet).IsTwoConnected :=
  (w.source_isPlaneSubdivisionExtension hs hJ hJgeom hwindow).trace_isTwoConnected
    P.src_isWeaklyAdmissible.isTwoConnected

/-- Every raw local-grid vertex is retained by the mixed crosscut graph. -/
theorem localGridVertices_subset_graph (hs : 0 < s) (hJ : J.Nondeg) :
    V(localGrid p s (localGridCount s epsilon)) ⊆ V(w.graph) := by
  intro x hx
  rw [graph, _root_.Graph.vertexSet_union]
  exact Or.inr (by
    rw [_root_.Graph.vertexSet_relabelEdges]
    exact Q.localGridVertices_subset_crosscutOverlay hs hJ extra hx)

/-- The complete raw local-grid carrier is retained by the mixed crosscut graph. -/
theorem localGrid_subset_graph :
    _root_.Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing ⊆
      _root_.Graph.pointSet w.graph w.drawing := by
  rw [localGrid_eq, pieceListGraph_pointSet, w.graph_pointSet]
  intro x hx
  exact Or.inr (Or.inr hx)

/-- A mixed edge meeting a raw grid edge away from mixed vertices is a subdivision piece of
that grid edge. -/
theorem graph_grid_edge_subset (hs : 0 < s) (hJ : J.Nondeg)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    ∀ {A : Piece}, A ∈ E(localGrid p s (localGridCount s epsilon)) → ∀ {f : γ},
      f ∈ E(w.graph) →
      (_root_.Graph.edgeArc w.drawing f ∩
        (_root_.Graph.edgeArc segmentDrawing A \ V(w.graph))).Nonempty →
      _root_.Graph.edgeArc w.drawing f ⊆
        _root_.Graph.edgeArc segmentDrawing A := by
  intro A hA f hf hmeet
  obtain ⟨z, hzf, hzA, hznotGraph⟩ := hmeet
  have hAList : A ∈ localGridEdges p s (localGridCount s epsilon) := by
    simpa only [localGrid_eq, pieceListGraph_mem_edgeSet] using hA
  have hzWindow : z ∈ Plane.closedSquare p s :=
    cover_localGridEdges_subset_closedSquare hs
      (one_le_localGridCount s epsilon)
      (mem_cover_iff.2 ⟨A, hAList, by rwa [edgeArc_segmentDrawing] at hzA⟩)
  rcases hf with hfOuter | hfInner
  · exfalso
    have hzOuter : z ∈ srcOuter := by
      rw [← w.outer_pointSet]
      exact _root_.Graph.edgeArc_subset_pointSet hfOuter hzf
    exact (hwindow hzWindow).2 hzOuter
  · obtain ⟨R, hR, rfl⟩ := hfInner
    have hname : w.name R ∈ E(w.innerGraph) := ⟨R, hR, rfl⟩
    have hdrawing := w.drawing_of_inner hname
    have harc : _root_.Graph.edgeArc w.drawing (w.name R) =
        _root_.Graph.edgeArc segmentDrawing R := by
      calc
        _root_.Graph.edgeArc w.drawing (w.name R) =
            _root_.Graph.edgeArc
              ((Q.crosscutOverlay J p s epsilon extra).relabelDrawing
                w.name segmentDrawing) (w.name R) := by
          simpa only [_root_.Graph.edgeArc] using congrArg
            (fun g : ℝ → Plane => g '' unitInterval) hdrawing
        _ = _root_.Graph.edgeArc segmentDrawing R :=
          _root_.Graph.edgeArc_relabelDrawing w.name_inj hR
    rw [harc]
    apply Q.crosscutOverlay_grid_edge_subset hs hJ extra hA hR
    refine ⟨z, harc ▸ hzf, hzA, ?_⟩
    intro hzLocal
    apply hznotGraph
    rw [graph, _root_.Graph.vertexSet_union]
    exact Or.inr (by rwa [_root_.Graph.vertexSet_relabelEdges])

/-- A mixed edge meeting the auxiliary crosscut away from mixed vertices is one of the
crosscut's subdivision pieces. -/
theorem graph_crosscut_edge_subset (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J) :
    ∀ {f : γ}, f ∈ E(w.graph) →
      (_root_.Graph.edgeArc w.drawing f ∩
        (_root_.Graph.edgeArc segmentDrawing J \ V(w.graph))).Nonempty →
      _root_.Graph.edgeArc w.drawing f ⊆
        _root_.Graph.edgeArc segmentDrawing J := by
  intro f hf hmeet
  obtain ⟨z, hzf, hzJ, hznotGraph⟩ := hmeet
  rcases hf with hfOuter | hfInner
  · exfalso
    have hzOuter : z ∈ srcOuter := by
      rw [← w.outer_pointSet]
      exact _root_.Graph.edgeArc_subset_pointSet hfOuter hzf
    have hzSeg : z ∈ J.seg := by rwa [edgeArc_segmentDrawing] at hzJ
    have hzLeft : z ≠ J.1 := by
      intro h
      apply hznotGraph
      rw [h]
      exact w.crosscutEnds_subset_graph hs hJ (Set.mem_insert J.1 {J.2})
    have hzRight : z ≠ J.2 := by
      intro h
      apply hznotGraph
      rw [h]
      exact w.crosscutEnds_subset_graph hs hJ
        (Set.mem_insert_of_mem J.1 (Set.mem_singleton J.2))
    exact ((hJgeom.interior_subset
      (mem_openSegment_of_ne_left_right (Ne.symm hzLeft) (Ne.symm hzRight) hzSeg)).2
        hzOuter).elim
  · obtain ⟨R, hR, rfl⟩ := hfInner
    have hname : w.name R ∈ E(w.innerGraph) := ⟨R, hR, rfl⟩
    have hdrawing := w.drawing_of_inner hname
    have harc : _root_.Graph.edgeArc w.drawing (w.name R) =
        _root_.Graph.edgeArc segmentDrawing R := by
      calc
        _root_.Graph.edgeArc w.drawing (w.name R) =
            _root_.Graph.edgeArc
              ((Q.crosscutOverlay J p s epsilon extra).relabelDrawing
                w.name segmentDrawing) (w.name R) := by
          simpa only [_root_.Graph.edgeArc] using congrArg
            (fun g : ℝ → Plane => g '' unitInterval) hdrawing
        _ = _root_.Graph.edgeArc segmentDrawing R :=
          _root_.Graph.edgeArc_relabelDrawing w.name_inj hR
    rw [harc]
    apply Q.crosscutOverlay_crosscut_edge_subset hs hJ extra hR
    refine ⟨z, harc ▸ hzf, hzJ, ?_⟩
    intro hzLocal
    apply hznotGraph
    rw [graph, _root_.Graph.vertexSet_union]
    exact Or.inr (by rwa [_root_.Graph.vertexSet_relabelEdges])

/-- The mixed graph contains a plane subdivision of the one-edge auxiliary crosscut. -/
theorem crosscut_isPlaneSubdivisionExtension (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    IsPlaneSubdivisionExtension (pieceListGraph [J]) segmentDrawing
      w.graph w.drawing where
  finite := w.graph_finite
  oldIsDrawing := pieceListGraph_single_isDrawing hJ
  isDrawing := w.graph_isDrawing hs hJ hJgeom hwindow
  vertexSet_subset := by
    intro x hx
    rw [pieceListGraph_vertexSet] at hx
    simp only [endSet, Set.mem_setOf_eq] at hx
    obtain ⟨R, hR, hxR⟩ := hx
    simp only [List.mem_singleton] at hR
    subst R
    exact w.crosscutEnds_subset_graph hs hJ hxR
  pointSet_subset := by
    rw [pieceListGraph_pointSet]
    intro x hx
    rw [w.graph_pointSet]
    exact Or.inr (Or.inl (Or.inr (by simpa using hx)))
  edge_subset := by
    intro R hR f hf hmeet
    simp only [pieceListGraph_mem_edgeSet, List.mem_singleton] at hR
    subst R
    exact w.graph_crosscut_edge_subset hs hJ hJgeom hf hmeet

/-- The mixed crosscut graph contains a plane subdivision of the raw local grid. -/
theorem localGrid_isPlaneSubdivisionExtension (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    IsPlaneSubdivisionExtension
      (localGrid p s (localGridCount s epsilon)) segmentDrawing
      w.graph w.drawing where
  finite := w.graph_finite
  oldIsDrawing := localGrid_isDrawing hs (one_le_localGridCount s epsilon)
  isDrawing := w.graph_isDrawing hs hJ hJgeom hwindow
  vertexSet_subset := w.localGridVertices_subset_graph hs hJ
  pointSet_subset := w.localGrid_subset_graph
  edge_subset := by
    intro A hA f hf hmeet
    exact w.graph_grid_edge_subset hs hJ hwindow hA hf hmeet

/-- The local-grid trace inside the mixed crosscut graph remains 2-connected. -/
theorem localGridTrace_isTwoConnected (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    (_root_.Graph.traceGraph w.graph w.drawing
      (_root_.Graph.pointSet (localGrid p s (localGridCount s epsilon))
        segmentDrawing)).IsTwoConnected :=
  (w.localGrid_isPlaneSubdivisionExtension hs hJ hJgeom hwindow).trace_isTwoConnected
    (localGrid_isTwoConnected hs (one_le_localGridCount s epsilon))

/-- The subdivided auxiliary segment is the exact carrier of a path in the mixed graph. -/
theorem exists_crosscut_trace (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    ∃ D : List γ, w.graph.IsPath J.1 D J.2 ∧
      _root_.Graph.edgesCover w.drawing D = J.seg := by
  obtain ⟨D, hD, hcover⟩ :=
    (w.crosscut_isPlaneSubdivisionExtension hs hJ hJgeom hwindow).exists_edge_trace
      (pieceListGraph_isLink_self (List.mem_singleton_self J))
  exact ⟨D, hD, by simpa only [edgeArc_segmentDrawing] using hcover⟩

/-- If a nondegenerate raw grid edge lies on the auxiliary segment and both crosscut ends lie
on the old source skeleton, the old trace, crosscut ear, and grid trace span a 2-connected
subgraph.  Consequently the complete mixed graph is 2-connected. -/
theorem graph_isTwoConnected_of_crosscut_grid_edge (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hJsource : J.1 ∈ P.src.skeletonSet ∧ J.2 ∈ P.src.skeletonSet)
    {A : Piece} (hA : A ∈ E(localGrid p s (localGridCount s epsilon)))
    (hAJ : A.seg ⊆ J.seg) :
    w.graph.IsTwoConnected := by
  obtain ⟨D, hD, hcover⟩ := w.exists_crosscut_trace hs hJ hJgeom hwindow
  let T := _root_.Graph.traceGraph w.graph w.drawing P.src.skeletonSet
  let C := w.graph.pathGraphOf J.1 D
  let K := _root_.Graph.traceGraph w.graph w.drawing
    (_root_.Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing)
  have hT2 : T.IsTwoConnected :=
    w.sourceTrace_isTwoConnected hs hJ hJgeom hwindow
  have hJ1Graph : J.1 ∈ V(w.graph) :=
    w.crosscutEnds_subset_graph hs hJ (Set.mem_insert J.1 {J.2})
  have hJ2Graph : J.2 ∈ V(w.graph) :=
    w.crosscutEnds_subset_graph hs hJ (Set.mem_insert_of_mem J.1 (Set.mem_singleton J.2))
  have hJ1T : J.1 ∈ V(T) := by
    rw [_root_.Graph.traceGraph_vertexSet]
    exact ⟨hJ1Graph, hJsource.1⟩
  have hJ2T : J.2 ∈ V(T) := by
    rw [_root_.Graph.traceGraph_vertexSet]
    exact ⟨hJ2Graph, hJsource.2⟩
  have hTC : T.Compatible C :=
    _root_.Graph.Compatible.of_le_le (_root_.Graph.traceGraph_le _)
      (_root_.Graph.pathGraphOf_le hD.isWalk)
  have hU2 : (T.union C).IsTwoConnected :=
    hT2.ear hTC hD.isPathGraph_pathGraphOf hJ hJ1T hJ2T
  have hK2 : K.IsTwoConnected :=
    w.localGridTrace_isTwoConnected hs hJ hJgeom hwindow
  have hAList : A ∈ localGridEdges p s (localGridCount s epsilon) := by
    simpa only [localGrid_eq, pieceListGraph_mem_edgeSet] using hA
  have hAlink :
      (localGrid p s (localGridCount s epsilon)).IsLink A A.1 A.2 := by
    rw [localGrid_eq]
    exact pieceListGraph_isLink_self hAList
  have hA1Graph : A.1 ∈ V(w.graph) :=
    w.localGridVertices_subset_graph hs hJ hAlink.left_mem
  have hA2Graph : A.2 ∈ V(w.graph) :=
    w.localGridVertices_subset_graph hs hJ hAlink.right_mem
  have hA1J : A.1 ∈ J.seg := hAJ (left_mem_segment ℝ _ _)
  have hA2J : A.2 ∈ J.seg := hAJ (right_mem_segment ℝ _ _)
  have hA1C : A.1 ∈ V(C) := by
    rw [_root_.Graph.pathGraphOf_vertexSet]
    apply (w.graph_isDrawing hs hJ hJgeom hwindow).mem_walkVertices_of_mem_edgesCover_walk
      hD.isWalk hA1Graph
    rw [hcover]
    exact hA1J
  have hA2C : A.2 ∈ V(C) := by
    rw [_root_.Graph.pathGraphOf_vertexSet]
    apply (w.graph_isDrawing hs hJ hJgeom hwindow).mem_walkVertices_of_mem_edgesCover_walk
      hD.isWalk hA2Graph
    rw [hcover]
    exact hA2J
  have hA1U : A.1 ∈ V(T.union C) := by
    rw [_root_.Graph.vertexSet_union]
    exact Or.inr hA1C
  have hA2U : A.2 ∈ V(T.union C) := by
    rw [_root_.Graph.vertexSet_union]
    exact Or.inr hA2C
  have hA1K : A.1 ∈ V(K) := by
    rw [_root_.Graph.traceGraph_vertexSet]
    exact ⟨hA1Graph,
      (_root_.Graph.edgeArc_subset_pointSet hA) (by
        rw [edgeArc_segmentDrawing]
        exact left_mem_segment ℝ _ _)⟩
  have hA2K : A.2 ∈ V(K) := by
    rw [_root_.Graph.traceGraph_vertexSet]
    exact ⟨hA2Graph,
      (_root_.Graph.edgeArc_subset_pointSet hA) (by
        rw [edgeArc_segmentDrawing]
        exact right_mem_segment ℝ _ _)⟩
  have hUKcompat : (T.union C).Compatible K :=
    _root_.Graph.Compatible.of_le_le
      (_root_.Graph.union_le (_root_.Graph.traceGraph_le _)
        (_root_.Graph.pathGraphOf_le hD.isWalk))
      (_root_.Graph.traceGraph_le _)
  have hAne : A.1 ≠ A.2 :=
    localGridEdges_nondeg hs (one_le_localGridCount s epsilon) A hAList
  have hAll2 : ((T.union C).union K).IsTwoConnected :=
    hU2.union hUKcompat hK2 hAne hA1U hA1K hA2U hA2K
  apply hAll2.of_le_of_vertexSet_subset
    (_root_.Graph.union_le
      (_root_.Graph.union_le (_root_.Graph.traceGraph_le _)
        (_root_.Graph.pathGraphOf_le hD.isWalk))
      (_root_.Graph.traceGraph_le _))
  intro x hx
  rw [_root_.Graph.vertexSet_union]
  have hxPoint : x ∈ _root_.Graph.pointSet w.graph w.drawing :=
    _root_.Graph.vertexSet_subset_pointSet hx
  rw [w.graph_pointSet] at hxPoint
  rcases hxPoint with hxOuter | hxRest
  · exact Or.inl (Or.inl (by
      rw [_root_.Graph.traceGraph_vertexSet]
      exact ⟨hx, by
        rw [P.skeletonSet_eq_sourceNonboundaryGraph_union]
        exact Or.inr hxOuter⟩))
  · rcases hxRest with hxCoreJ | hxGrid
    · rcases hxCoreJ with hxCore | hxJ
      · exact Or.inl (Or.inl (by
          rw [_root_.Graph.traceGraph_vertexSet]
          exact ⟨hx, by
            rw [P.skeletonSet_eq_sourceNonboundaryGraph_union]
            exact Or.inl hxCore⟩))
      · exact Or.inl (Or.inr (by
          rw [_root_.Graph.pathGraphOf_vertexSet]
          apply
            (w.graph_isDrawing hs hJ hJgeom hwindow).mem_walkVertices_of_mem_edgesCover_walk
              hD.isWalk hx
          rw [hcover]
          exact hxJ))
    · exact Or.inr (by
        rw [_root_.Graph.traceGraph_vertexSet]
        exact ⟨hx, by rwa [localGrid_eq, pieceListGraph_pointSet]⟩)

/-- If the old nonouter source carrier is connected, adjoining a crosscut whose first endpoint
lies on it and a grid edge carried by that crosscut preserves connectedness after removing the
wild outer curve. -/
theorem graph_isConnected_diff_of_crosscut_grid_edge (hs : 0 < s)
    (hJopen : J.seg ⊆ srcDom \ srcOuter)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hsource : IsConnected (P.src.skeletonSet \ srcOuter))
    (hJsource : J.1 ∈ P.src.skeletonSet)
    {A : Piece} (hA : A ∈ E(localGrid p s (localGridCount s epsilon)))
    (hAJ : A.seg ⊆ J.seg) :
    IsConnected (_root_.Graph.pointSet w.graph w.drawing \ srcOuter) := by
  let Kset := _root_.Graph.pointSet
    (localGrid p s (localGridCount s epsilon)) segmentDrawing
  have hJconn : IsConnected J.seg :=
    (convex_segment J.1 J.2).isConnected ⟨J.1, left_mem_segment ℝ _ _⟩
  have hKconn : IsConnected Kset :=
    Schoenflies.Graph.IsDrawing.isConnected_pointSet
      (localGrid_isDrawing hs (one_le_localGridCount s epsilon))
      (localGrid_isTwoConnected hs (one_le_localGridCount s epsilon)).connected
  have hJmiss : J.seg ⊆ srcOuterᶜ := fun x hxJ hxOuter => (hJopen hxJ).2 hxOuter
  have hKmiss : Kset ⊆ srcOuterᶜ := by
    intro x hxK hxOuter
    have hxCover : x ∈ cover (localGridEdges p s (localGridCount s epsilon)) := by
      simpa only [Kset, localGrid_eq, pieceListGraph_pointSet] using hxK
    have hxWindow := cover_localGridEdges_subset_closedSquare hs
      (one_le_localGridCount s epsilon) hxCover
    exact (hwindow hxWindow).2 hxOuter
  have hcarrier : _root_.Graph.pointSet w.graph w.drawing \ srcOuter =
      ((P.src.skeletonSet \ srcOuter) ∪ J.seg) ∪ Kset := by
    ext x
    rw [Set.mem_sdiff, Set.mem_union, Set.mem_union, Set.mem_sdiff]
    constructor
    · rintro ⟨hxGraph, hxNotOuter⟩
      rw [w.graph_pointSet] at hxGraph
      rcases hxGraph with hxOuter | hxRest
      · exact (hxNotOuter hxOuter).elim
      · rcases hxRest with hxCoreJ | hxGrid
        · rcases hxCoreJ with hxCore | hxJ
          · exact Or.inl (Or.inl ⟨by
              rw [P.skeletonSet_eq_sourceNonboundaryGraph_union]
              exact Or.inl hxCore, hxNotOuter⟩)
          · exact Or.inl (Or.inr hxJ)
        · exact Or.inr (by
            simpa only [Kset, localGrid_eq, pieceListGraph_pointSet] using hxGrid)
    · rintro (⟨⟨hxSource, hxNotOuter⟩ | hxJ⟩ | hxK)
      · refine ⟨?_, hxNotOuter⟩
        rw [P.skeletonSet_eq_sourceNonboundaryGraph_union] at hxSource
        rw [w.graph_pointSet]
        rcases hxSource with hxCore | hxOuter
        · exact Or.inr (Or.inl (Or.inl hxCore))
        · exact Or.inl hxOuter
      · exact ⟨by
          rw [w.graph_pointSet]
          exact Or.inr (Or.inl (Or.inr hxJ)), hJmiss hxJ⟩
      · exact ⟨by
          rw [w.graph_pointSet]
          exact Or.inr (Or.inr (by
            simpa only [Kset, localGrid_eq, pieceListGraph_pointSet] using hxK)), hKmiss hxK⟩
  have hsourceJmeet : ((P.src.skeletonSet \ srcOuter) ∩ J.seg).Nonempty :=
    ⟨J.1, ⟨hJsource, (hJopen (left_mem_segment ℝ _ _)).2⟩,
      left_mem_segment ℝ _ _⟩
  have hsourceJconn : IsConnected ((P.src.skeletonSet \ srcOuter) ∪ J.seg) :=
    IsConnected.union hsourceJmeet hsource hJconn
  have hA1J : A.1 ∈ J.seg := hAJ (left_mem_segment ℝ _ _)
  have hA1K : A.1 ∈ Kset := by
    apply _root_.Graph.edgeArc_subset_pointSet hA
    rw [edgeArc_segmentDrawing]
    exact left_mem_segment ℝ _ _
  rw [hcarrier]
  exact IsConnected.union ⟨A.1, Or.inr hA1J, hA1K⟩ hsourceJconn hKconn

/-- The boundary-tolerant connectedness argument.  The crosscut with its wild-boundary
endpoints removed is still connected because it lies between its connected open segment and
that segment's closure.  Hence one surviving source endpoint joins it to the old nonboundary
carrier, while the swallowed grid edge joins it to the grid. -/
theorem graph_isConnected_diff_of_crosscut_grid_edge_of_end_not_outer (hs : 0 < s)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hsource : IsConnected (P.src.skeletonSet \ srcOuter))
    (hJsource : J.1 ∈ P.src.skeletonSet ∧ J.2 ∈ P.src.skeletonSet)
    (hJattach : J.1 ∉ srcOuter ∨ J.2 ∉ srcOuter)
    {A : Piece} (hA : A ∈ E(localGrid p s (localGridCount s epsilon)))
    (hAJ : A.seg ⊆ J.seg) :
    IsConnected (_root_.Graph.pointSet w.graph w.drawing \ srcOuter) := by
  let Jset := J.seg \ srcOuter
  let Kset := _root_.Graph.pointSet
    (localGrid p s (localGridCount s epsilon)) segmentDrawing
  have hJinteriorConn : IsConnected J.interior :=
    (convex_openSegment J.1 J.2).isConnected
      ⟨midpoint ℝ J.1 J.2, midpoint_mem_openSegment J.1 J.2⟩
  have hJconn : IsConnected Jset := by
    apply hJinteriorConn.subset_closure
    · intro x hx
      exact ⟨openSegment_subset_segment ℝ _ _ hx, (hJgeom.interior_subset hx).2⟩
    · change J.seg \ srcOuter ⊆ closure (openSegment ℝ J.1 J.2)
      rw [closure_openSegment]
      exact sdiff_subset
  have hKconn : IsConnected Kset :=
    Schoenflies.Graph.IsDrawing.isConnected_pointSet
      (localGrid_isDrawing hs (one_le_localGridCount s epsilon))
      (localGrid_isTwoConnected hs (one_le_localGridCount s epsilon)).connected
  have hKmiss : Kset ⊆ srcOuterᶜ := by
    intro x hxK hxOuter
    have hxCover : x ∈ cover (localGridEdges p s (localGridCount s epsilon)) := by
      simpa only [Kset, localGrid_eq, pieceListGraph_pointSet] using hxK
    have hxWindow := cover_localGridEdges_subset_closedSquare hs
      (one_le_localGridCount s epsilon) hxCover
    exact (hwindow hxWindow).2 hxOuter
  have hcarrier : _root_.Graph.pointSet w.graph w.drawing \ srcOuter =
      ((P.src.skeletonSet \ srcOuter) ∪ Jset) ∪ Kset := by
    ext x
    rw [Set.mem_sdiff, Set.mem_union, Set.mem_union, Set.mem_sdiff, Set.mem_sdiff]
    constructor
    · rintro ⟨hxGraph, hxNotOuter⟩
      rw [w.graph_pointSet] at hxGraph
      rcases hxGraph with hxOuter | hxRest
      · exact (hxNotOuter hxOuter).elim
      · rcases hxRest with hxCoreJ | hxGrid
        · rcases hxCoreJ with hxCore | hxJ
          · exact Or.inl (Or.inl ⟨by
              rw [P.skeletonSet_eq_sourceNonboundaryGraph_union]
              exact Or.inl hxCore, hxNotOuter⟩)
          · exact Or.inl (Or.inr ⟨hxJ, hxNotOuter⟩)
        · exact Or.inr (by
            simpa only [Kset, localGrid_eq, pieceListGraph_pointSet] using hxGrid)
    · rintro (⟨⟨hxSource, hxNotOuter⟩ | ⟨hxJ, hxNotOuter⟩⟩ | hxK)
      · refine ⟨?_, hxNotOuter⟩
        rw [P.skeletonSet_eq_sourceNonboundaryGraph_union] at hxSource
        rw [w.graph_pointSet]
        rcases hxSource with hxCore | hxOuter
        · exact Or.inr (Or.inl (Or.inl hxCore))
        · exact Or.inl hxOuter
      · exact ⟨by
          rw [w.graph_pointSet]
          exact Or.inr (Or.inl (Or.inr hxJ)), hxNotOuter⟩
      · exact ⟨by
          rw [w.graph_pointSet]
          exact Or.inr (Or.inr (by
            simpa only [Kset, localGrid_eq, pieceListGraph_pointSet] using hxK)), hKmiss hxK⟩
  have hsourceJmeet : ((P.src.skeletonSet \ srcOuter) ∩ Jset).Nonempty := by
    rcases hJattach with hleft | hright
    · exact ⟨J.1, ⟨hJsource.1, hleft⟩, ⟨left_mem_segment ℝ _ _, hleft⟩⟩
    · exact ⟨J.2, ⟨hJsource.2, hright⟩, ⟨right_mem_segment ℝ _ _, hright⟩⟩
  have hsourceJconn : IsConnected ((P.src.skeletonSet \ srcOuter) ∪ Jset) :=
    IsConnected.union hsourceJmeet hsource hJconn
  have hA1J : A.1 ∈ J.seg := hAJ (left_mem_segment ℝ _ _)
  have hA1K : A.1 ∈ Kset := by
    apply _root_.Graph.edgeArc_subset_pointSet hA
    rw [edgeArc_segmentDrawing]
    exact left_mem_segment ℝ _ _
  have hA1NotOuter : A.1 ∉ srcOuter := hKmiss hA1K
  rw [hcarrier]
  exact IsConnected.union
    ⟨A.1, Or.inr ⟨hA1J, hA1NotOuter⟩, hA1K⟩ hsourceJconn hKconn

/-- Once its two global attachment properties are known, the mixed crosscut graph is a complete
source extension. -/
theorem isSourceExtension (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (htwo : w.graph.IsTwoConnected)
    (hconnected : IsConnected
      (_root_.Graph.pointSet w.graph w.drawing \ srcOuter)) :
    IsSourceExtension P.src srcOuter srcDom w.graph w.drawing where
  finite := w.graph_finite
  isDrawing := w.graph_isDrawing hs hJ hJgeom hwindow
  isTwoConnected := htwo
  vertexSet_subset := w.sourceVertices_subset_graph hs hJ
  skeletonSet_subset := w.sourceSkeleton_subset_graph
  edge_subset := by
    intro e he f hf hmeet
    exact w.graph_edge_subset hs hJ hJgeom hwindow he hf hmeet
  pointSet_subset := w.graph_pointSet_subset hs hJgeom hwindow
  edge_dichotomy := by
    intro f hf
    exact w.graph_edge_dichotomy hs hJ hJgeom hwindow hf
  isConnected := hconnected

/-- The crosscut construction is a source extension once its concrete geometric attachment
data are supplied; no separate graph-theoretic 2-connectivity or carrier-connectedness
hypotheses remain. -/
theorem isSourceExtension_of_crosscut_grid_edge (hs : 0 < s) (hJ : J.Nondeg)
    (hJopen : J.seg ⊆ srcDom \ srcOuter)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hsource : IsConnected (P.src.skeletonSet \ srcOuter))
    (hJsource : J.1 ∈ P.src.skeletonSet ∧ J.2 ∈ P.src.skeletonSet)
    {A : Piece} (hA : A ∈ E(localGrid p s (localGridCount s epsilon)))
    (hAJ : A.seg ⊆ J.seg) :
    IsSourceExtension P.src srcOuter srcDom w.graph w.drawing := by
  let hJgeom : SourceCrosscutGeometry P J :=
    SourceCrosscutGeometry.of_seg_subset_interior hJopen
  exact w.isSourceExtension hs hJ hJgeom hwindow
    (w.graph_isTwoConnected_of_crosscut_grid_edge hs hJ hJgeom hwindow
      hJsource hA hAJ)
    (w.graph_isConnected_diff_of_crosscut_grid_edge hs hJopen hwindow
      hsource hJsource.1 hA hAJ)

/-- Boundary-tolerant packaging: once one crosscut endpoint survives deletion of the wild outer
curve, the generalized crosscut geometry gives the complete source extension. -/
theorem isSourceExtension_of_crosscut_grid_edge_of_end_not_outer
    (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hsource : IsConnected (P.src.skeletonSet \ srcOuter))
    (hJsource : J.1 ∈ P.src.skeletonSet ∧ J.2 ∈ P.src.skeletonSet)
    (hJattach : J.1 ∉ srcOuter ∨ J.2 ∉ srcOuter)
    {A : Piece} (hA : A ∈ E(localGrid p s (localGridCount s epsilon)))
    (hAJ : A.seg ⊆ J.seg) :
    IsSourceExtension P.src srcOuter srcDom w.graph w.drawing :=
  w.isSourceExtension hs hJ hJgeom hwindow
    (w.graph_isTwoConnected_of_crosscut_grid_edge hs hJ hJgeom hwindow
      hJsource hA hAJ)
    (w.graph_isConnected_diff_of_crosscut_grid_edge_of_end_not_outer hs hJgeom hwindow
      hsource hJsource hJattach hA hAJ)

end CrosscutOverlayRelabeling

end SourceNonboundarySegmentCover

/-- The concrete output required from a local-grid source attachment: a finite source extension
whose carrier contains the complete raw local grid. -/
structure LocalGridSourceExtensionData
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (p : Plane) (s epsilon : ℝ) where
  graph : _root_.Graph Plane γ
  drawing : γ → ℝ → Plane
  isSourceExtension : IsSourceExtension P.src srcOuter srcDom graph drawing
  localGrid_subset :
    _root_.Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing ⊆
      _root_.Graph.pointSet graph drawing

/-- The boundary-touching crosscut construction after its two endpoint subdivisions.  This
packages every global graph property except connectedness after deleting the wild outer curve;
that last property is exactly what the blueprint's finite component-joining loop supplies. -/
structure RefinedCrosscutOverlayData
    {F : γ} {A : Piece} (r : RefinedSourceFaceCrosscutData P F A)
    (p : Plane) (s epsilon : ℝ) where
  cover : SourceNonboundarySegmentCover r.subdivision.pair
  relabeling : cover.CrosscutOverlayRelabeling r.crosscutData.crosscut p s epsilon []
  isDrawing : relabeling.graph.IsDrawing relabeling.drawing
  isTwoConnected : relabeling.graph.IsTwoConnected
  sourceSkeleton_subset :
    r.subdivision.pair.src.skeletonSet ⊆
      _root_.Graph.pointSet relabeling.graph relabeling.drawing
  pointSet_subset :
    _root_.Graph.pointSet relabeling.graph relabeling.drawing ⊆ srcDom
  localGrid_subset :
    _root_.Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing ⊆
      _root_.Graph.pointSet relabeling.graph relabeling.drawing

namespace RefinedCrosscutOverlayData

/-- A refined crosscut overlay is already a complete local-grid source extension whenever at
least one crosscut endpoint is not on the wild outer curve. -/
noncomputable def toLocalGridSourceExtensionData
    {F : γ} {A : Piece} {p : Plane} {s epsilon : ℝ}
    {r : RefinedSourceFaceCrosscutData P F A}
    (o : RefinedCrosscutOverlayData r p s epsilon)
    (hs : 0 < s) (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hsource : IsConnected r.subdivision.pair.src.nonboundary)
    (hattach : r.crosscutData.crosscut.1 ∉ srcOuter ∨
      r.crosscutData.crosscut.2 ∉ srcOuter)
    (hA : A ∈ E(localGrid p s (localGridCount s epsilon))) :
    LocalGridSourceExtensionData r.subdivision.pair p s epsilon := by
  have hsource' : IsConnected
      (r.subdivision.pair.src.skeletonSet \ srcOuter) := by
    rwa [r.subdivision.pair.src_nonboundary_eq] at hsource
  have hJsource :
      r.crosscutData.crosscut.1 ∈ r.subdivision.pair.src.skeletonSet ∧
        r.crosscutData.crosscut.2 ∈ r.subdivision.pair.src.skeletonSet := by
    rw [r.subdivision.skeletonSet_eq]
    exact ⟨r.crosscutData.left_mem_skeleton, r.crosscutData.right_mem_skeleton⟩
  exact {
    graph := o.relabeling.graph
    drawing := o.relabeling.drawing
    isSourceExtension :=
      o.relabeling.isSourceExtension_of_crosscut_grid_edge_of_end_not_outer
        hs r.crosscutData.nondeg r.geometry hwindow hsource' hJsource hattach
        hA r.crosscutData.grid_subset
    localGrid_subset := o.localGrid_subset
  }

end RefinedCrosscutOverlayData

/-- The boundary-touching branch now constructs a plane, 2-connected, domain-contained mixed
overlay after a matched subdivision at the two crosscut endpoints.  The construction also
retains the entire refined source skeleton and the raw local grid. -/
theorem GeneratedPair.exists_refinedCrosscutOverlayData
    [Infinite γ] {F : γ} {A : Piece} {p : Plane} {s epsilon : ℝ}
    (hF : F ∈ P.str.faces) (hFbdd : Bornology.IsBounded (P.src.cell F))
    {a b y : Plane} (hab : a ≠ b)
    (hAline : A.interior ⊆ Plane.line a b ∩ P.src.cell F)
    (hy : y ∈ A.interior)
    (hs : 0 < s) (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hA : A ∈ E(localGrid p s (localGridCount s epsilon))) :
    Nonempty (Σ r : RefinedSourceFaceCrosscutData P F A,
      RefinedCrosscutOverlayData r p s epsilon) := by
  obtain ⟨d⟩ := P.exists_sourceFaceCrosscutData hF hFbdd hab hAline hy
  obtain ⟨r⟩ := d.exists_refinement
  obtain ⟨Q⟩ := r.subdivision.pair.exists_sourceNonboundarySegmentCover
  obtain ⟨w⟩ := Q.exists_crosscutOverlayRelabeling
    r.crosscutData.crosscut p s epsilon []
  have hJsource :
      r.crosscutData.crosscut.1 ∈ r.subdivision.pair.src.skeletonSet ∧
        r.crosscutData.crosscut.2 ∈ r.subdivision.pair.src.skeletonSet := by
    rw [r.subdivision.skeletonSet_eq]
    exact ⟨r.crosscutData.left_mem_skeleton, r.crosscutData.right_mem_skeleton⟩
  exact ⟨⟨r, {
    cover := Q
    relabeling := w
    isDrawing := w.graph_isDrawing hs r.crosscutData.nondeg r.geometry hwindow
    isTwoConnected := w.graph_isTwoConnected_of_crosscut_grid_edge
      hs r.crosscutData.nondeg r.geometry hwindow hJsource hA r.crosscutData.grid_subset
    sourceSkeleton_subset := w.sourceSkeleton_subset_graph
    pointSet_subset := w.graph_pointSet_subset hs r.geometry hwindow
    localGrid_subset := w.localGrid_subset_graph
  }⟩⟩

/-- Complete local-grid source attachment for the crosscut case in which the selected source
face has no wild-boundary points on its frontier.  The face crosscut swallows the chosen raw
grid edge, its traced subdivision is attached as an ear, and the grid trace is then glued along
the two distinct ends of that edge. -/
theorem GeneratedPair.exists_localGridSourceExtension_of_face_frontier
    [Infinite γ] {F : γ} {A : Piece} {p : Plane} {s epsilon : ℝ}
    (hF : F ∈ P.str.faces) (hFbdd : Bornology.IsBounded (P.src.cell F))
    {a b y : Plane} (hab : a ≠ b)
    (hAline : A.interior ⊆ Plane.line a b ∩ P.src.cell F)
    (hy : y ∈ A.interior)
    (hfrontier : frontier (P.src.cell F) ⊆ srcDom \ srcOuter)
    (hs : 0 < s) (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hsource : IsConnected P.src.nonboundary)
    (hA : A ∈ E(localGrid p s (localGridCount s epsilon))) :
    Nonempty (LocalGridSourceExtensionData P p s epsilon) := by
  obtain ⟨d⟩ := P.exists_sourceFaceCrosscutData hF hFbdd hab hAline hy
  obtain ⟨Q⟩ := P.exists_sourceNonboundarySegmentCover
  obtain ⟨w⟩ := Q.exists_crosscutOverlayRelabeling d.crosscut p s epsilon []
  have hsource' : IsConnected (P.src.skeletonSet \ srcOuter) := by
    rwa [P.src_nonboundary_eq] at hsource
  exact ⟨{
    graph := w.graph
    drawing := w.drawing
    isSourceExtension :=
      w.isSourceExtension_of_crosscut_grid_edge hs d.nondeg
        (d.seg_subset_interior hfrontier) hwindow hsource'
        ⟨d.left_mem_skeleton, d.right_mem_skeleton⟩ hA d.grid_subset
    localGrid_subset := w.localGrid_subset_graph
  }⟩

end Schoenflies

end

-- Schoenflies.OverlayExtension
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/


/-!
# Extending an existing straight overlay

The final component-joining step of the local-grid construction starts from an already
subdivided straight inner overlay and appends one polygonal joining arc.  Reusing the original
source pieces would lose the old cut points.  Instead, this module lists the *current overlay
edges* as the new source pieces and retains every current vertex as a prescribed cut point.

The resulting overlay is automatically a plane subdivision of the old overlay.  This is the
finite straight-line engine needed before the wild outer graph and the joining ear are glued.
-/

open Set
open scoped Graph

namespace Schoenflies

open Graph

namespace IsPlaneSubdivisionExtension

variable {β δ κ : Type*}
  {G : Graph Plane β} {Gdraw : β → ℝ → Plane}
  {H : Graph Plane δ} {Hdraw : δ → ℝ → Plane}
  {K : Graph Plane κ} {Kdraw : κ → ℝ → Plane}

/-- Plane subdivision extensions compose.  At a point of an old edge away from final vertices,
the intermediate carrier supplies an intermediate edge; both absorption clauses then apply. -/
theorem trans (hGH : IsPlaneSubdivisionExtension G Gdraw H Hdraw)
    (hHK : IsPlaneSubdivisionExtension H Hdraw K Kdraw) :
    IsPlaneSubdivisionExtension G Gdraw K Kdraw where
  finite := hHK.finite
  oldIsDrawing := hGH.oldIsDrawing
  isDrawing := hHK.isDrawing
  vertexSet_subset := hGH.vertexSet_subset.trans hHK.vertexSet_subset
  pointSet_subset := hGH.pointSet_subset.trans hHK.pointSet_subset
  edge_subset := by
    intro e he f hf hmeet
    obtain ⟨z, hzf, hze, hznotK⟩ := hmeet
    have hzH : z ∈ Graph.pointSet H Hdraw :=
      hGH.pointSet_subset (Graph.edgeArc_subset_pointSet he hze)
    rcases hzH with hzHV | hzHE
    · exact (hznotK (hHK.vertexSet_subset hzHV)).elim
    · obtain ⟨g, hg, hzg⟩ := Set.mem_iUnion₂.1 hzHE
      have hznotH : z ∉ V(H) := fun hzV => hznotK (hHK.vertexSet_subset hzV)
      exact (hHK.edge_subset hg hf ⟨z, hzf, hzg, hznotK⟩).trans
        (hGH.edge_subset he hg ⟨z, hzg, hze, hznotH⟩)

end IsPlaneSubdivisionExtension

/-- The already-subdivided edges of a finite straight overlay, listed as pieces. -/
noncomputable def currentOverlayPieces (pieces : List Piece) (extra : List Plane) : List Piece :=
  (attachGraph pieces extra).edgeFinset.toList

@[simp] theorem mem_currentOverlayPieces {pieces : List Piece} {extra : List Plane} {R : Piece} :
    R ∈ currentOverlayPieces pieces extra ↔ R ∈ E(attachGraph pieces extra) := by
  rw [currentOverlayPieces, Finset.mem_toList, Graph.mem_edgeFinset]

/-- Append further straight pieces to the current overlay edge list. -/
noncomputable def extendedOverlayPieces
    (pieces : List Piece) (extra : List Plane) (joins : List Piece) : List Piece :=
  currentOverlayPieces pieces extra ++ joins

/-- Re-overlay the current straight graph together with the joining pieces, retaining every
old vertex as a cut point. -/
noncomputable def extendOverlay
    (pieces : List Piece) (extra : List Plane) (joins : List Piece) : Graph Plane Piece :=
  attachGraph (extendedOverlayPieces pieces extra joins)
    (attachGraph pieces extra).vertexFinset.toList

instance extendOverlay_finite (pieces : List Piece) (extra : List Plane) (joins : List Piece) :
    (extendOverlay pieces extra joins).Finite := attachGraph_finite _ _

/-- Every current overlay edge is nondegenerate. -/
theorem currentOverlayPieces_nondeg {pieces : List Piece} {extra : List Plane}
    (hpieces : ∀ R ∈ pieces, R.Nondeg) :
    ∀ R ∈ currentOverlayPieces pieces extra, R.Nondeg := by
  intro R hR
  have hRedge : R ∈ E(attachGraph pieces extra) := mem_currentOverlayPieces.1 hR
  change R ∈ overlayPieces pieces (attachPoints pieces extra) at hRedge
  exact overlayPieces_nondeg _ hpieces R hRedge

/-- The edge list of the current overlay has exactly the current overlay's carrier. -/
theorem cover_currentOverlayPieces (pieces : List Piece) (extra : List Plane) :
    cover (currentOverlayPieces pieces extra) =
      Graph.pointSet (attachGraph pieces extra) segmentDrawing := by
  ext x
  constructor
  · intro hx
    obtain ⟨R, hR, hxR⟩ := mem_cover_iff.1 hx
    exact Graph.edgeArc_subset_pointSet (mem_currentOverlayPieces.1 hR) (by
      rwa [edgeArc_segmentDrawing])
  · intro hx
    rcases hx with hxV | hxE
    · change x ∈ V(overlayGraph pieces (attachPoints pieces extra)) at hxV
      obtain ⟨R, hR, hxR⟩ := hxV
      apply mem_cover_iff.2
      refine ⟨R, mem_currentOverlayPieces.2 hR, ?_⟩
      rcases hxR with rfl | rfl
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _
    · obtain ⟨R, hR, hxR⟩ := Set.mem_iUnion₂.1 hxE
      exact mem_cover_iff.2 ⟨R, mem_currentOverlayPieces.2 hR, by
        rwa [edgeArc_segmentDrawing] at hxR⟩

/-- The extended overlay occupies exactly the old carrier together with the joining carrier. -/
theorem extendOverlay_pointSet
    (pieces : List Piece) (extra : List Plane) (joins : List Piece) :
    Graph.pointSet (extendOverlay pieces extra joins) segmentDrawing =
      Graph.pointSet (attachGraph pieces extra) segmentDrawing ∪ cover joins := by
  rw [extendOverlay, attachGraph_pointSet, extendedOverlayPieces, cover_append,
    cover_currentOverlayPieces]

/-- The extended overlay is a finite straight-line plane graph. -/
theorem extendOverlay_isDrawing
    {pieces : List Piece} {extra : List Plane} {joins : List Piece}
    (hpieces : ∀ R ∈ pieces, R.Nondeg) (hjoins : ∀ R ∈ joins, R.Nondeg) :
    Graph.IsDrawing (extendOverlay pieces extra joins) segmentDrawing := by
  apply attachGraph_isDrawing
  intro R hR
  rcases List.mem_append.1 hR with hR | hR
  · exact currentOverlayPieces_nondeg hpieces R hR
  · exact hjoins R hR

/-- Every old overlay vertex is retained by the extended overlay. -/
theorem attachGraphVertices_subset_extendOverlay
    {pieces : List Piece} {extra : List Plane} {joins : List Piece}
    (hpieces : ∀ R ∈ pieces, R.Nondeg) (hjoins : ∀ R ∈ joins, R.Nondeg) :
    V(attachGraph pieces extra) ⊆ V(extendOverlay pieces extra joins) := by
  intro x hx
  change x ∈ V(overlayGraph (extendedOverlayPieces pieces extra joins)
    (attachPoints (extendedOverlayPieces pieces extra joins)
      (attachGraph pieces extra).vertexFinset.toList))
  apply overlayGraph_mem_vertexSet_of_mem_cover
  · intro R hR
    rcases List.mem_append.1 hR with hR | hR
    · exact currentOverlayPieces_nondeg hpieces R hR
    · exact hjoins R hR
  · apply mem_attachPoints_of_mem
    rw [Finset.mem_toList, Graph.mem_vertexFinset]
    exact hx
  · rw [extendedOverlayPieces, cover_append, cover_currentOverlayPieces]
    exact Or.inl (Graph.vertexSet_subset_pointSet hx)

/-- A new overlay edge meeting an old straight edge away from new vertices is one of its
subdivision pieces. -/
theorem extendOverlay_edge_subset
    {pieces : List Piece} {extra : List Plane} {joins : List Piece}
    (hpieces : ∀ R ∈ pieces, R.Nondeg) (hjoins : ∀ R ∈ joins, R.Nondeg) :
    ∀ {A : Piece}, A ∈ E(attachGraph pieces extra) → ∀ {R : Piece},
      R ∈ E(extendOverlay pieces extra joins) →
      (Graph.edgeArc segmentDrawing R ∩
        (Graph.edgeArc segmentDrawing A \ V(extendOverlay pieces extra joins))).Nonempty →
      Graph.edgeArc segmentDrawing R ⊆ Graph.edgeArc segmentDrawing A := by
  intro A hA R hR hmeet
  obtain ⟨z, hzR, hzA, hznot⟩ := hmeet
  obtain ⟨R', hR', hzR', hR'A⟩ :=
    exists_overlayPiece_mem_subset
      (points := attachPoints (extendedOverlayPieces pieces extra joins)
        (attachGraph pieces extra).vertexFinset.toList)
      (P₀ := A)
      (List.mem_append_left joins (mem_currentOverlayPieces.2 hA))
      (by rwa [edgeArc_segmentDrawing] at hzA)
  have hzR'Arc : z ∈ Graph.edgeArc segmentDrawing R' := by
    rwa [edgeArc_segmentDrawing]
  have hRR' : R = R' :=
    (extendOverlay_isDrawing hpieces hjoins).unique_edge_at
      hR hR' hznot hzR hzR'Arc
  rw [hRR', edgeArc_segmentDrawing, edgeArc_segmentDrawing]
  exact hR'A

/-- Every edge of the extended overlay is cut either from a current overlay edge or from one
of the newly appended pieces. -/
theorem extendOverlay_edge_source
    {pieces : List Piece} {extra : List Plane} {joins : List Piece}
    {R : Piece} (hR : R ∈ E(extendOverlay pieces extra joins)) :
    (∃ A ∈ E(attachGraph pieces extra), R.seg ⊆ A.seg) ∨
      ∃ A ∈ joins, R.seg ⊆ A.seg := by
  change R ∈ overlayPieces (extendedOverlayPieces pieces extra joins)
    (attachPoints (extendedOverlayPieces pieces extra joins)
      (attachGraph pieces extra).vertexFinset.toList) at hR
  obtain ⟨R₀, hR₀, rfl⟩ := mem_overlayPieces.1 hR
  obtain ⟨A, hA, hsub, -⟩ := subdivide_subset _ _ R₀ hR₀
  rw [orientPiece_seg]
  rcases List.mem_append.1 hA with hA | hA
  · exact Or.inl ⟨A, mem_currentOverlayPieces.1 hA, hsub⟩
  · exact Or.inr ⟨A, hA, hsub⟩

/-- Re-overlaying after adjoining joining pieces is a plane subdivision extension of the
current straight overlay. -/
theorem attachGraph_isPlaneSubdivisionExtension_extendOverlay
    {pieces : List Piece} {extra : List Plane} {joins : List Piece}
    (hpieces : ∀ R ∈ pieces, R.Nondeg) (hjoins : ∀ R ∈ joins, R.Nondeg) :
    IsPlaneSubdivisionExtension (attachGraph pieces extra) segmentDrawing
      (extendOverlay pieces extra joins) segmentDrawing where
  finite := inferInstance
  oldIsDrawing := attachGraph_isDrawing hpieces extra
  isDrawing := extendOverlay_isDrawing hpieces hjoins
  vertexSet_subset := attachGraphVertices_subset_extendOverlay hpieces hjoins
  pointSet_subset := by
    rw [extendOverlay_pointSet]
    exact subset_union_left
  edge_subset := by
    intro A hA R hR hmeet
    exact extendOverlay_edge_subset hpieces hjoins hA hR hmeet

/-- In particular, a 2-connected current overlay remains 2-connected on its exact traced
carrier after adjoining and subdividing the joining pieces. -/
theorem attachGraphTrace_isTwoConnected_extendOverlay
    {pieces : List Piece} {extra : List Plane} {joins : List Piece}
    (hpieces : ∀ R ∈ pieces, R.Nondeg) (hjoins : ∀ R ∈ joins, R.Nondeg)
    (htwo : (attachGraph pieces extra).IsTwoConnected) :
    (Graph.traceGraph (extendOverlay pieces extra joins) segmentDrawing
      (Graph.pointSet (attachGraph pieces extra) segmentDrawing)).IsTwoConnected :=
  (attachGraph_isPlaneSubdivisionExtension_extendOverlay hpieces hjoins).trace_isTwoConnected
    htwo

end Schoenflies

end

-- Schoenflies.SourceJoining
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/



/-!
# Polygonal joining ears for boundary-touching source crosscuts

When both ends of the auxiliary face crosscut lie on the wild outer curve, deleting that curve
separates the crosscut/grid carrier from the old nonboundary source carrier.  The last step of
`prop:local-grid-attachment` joins those two carriers by a simple polygonal arc in the open
source domain.

This module begins with the finite inner construction: re-overlay the already-subdivided source
core, crosscut, and grid together with the joining segments, retaining every old inner vertex.
`OverlayExtension` then supplies the plane-subdivision certificate automatically.
-/

open Set
open scoped Graph

namespace Schoenflies

open Graph

variable {γ : Type*} {S₀ : CellStructure γ}
  {srcOuter srcDom tgtOuter tgtDom : Set Plane}
  {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}

namespace Graph

variable {β : Type*} {G A B : _root_.Graph Plane β} {drawing : β → ℝ → Plane}

/-- Two edge-disjoint subgraphs of one plane drawing can meet only at vertices common to both.
This is the converse interface used when an already-plane union is re-subdivided on one side. -/
theorem IsDrawing.common_vertices_of_disjoint_subgraphs (h : G.IsDrawing drawing)
    (hA : A ≤ G) (hB : B ≤ G) (hdisj : Disjoint E(A) E(B))
    {x : Plane} (hxA : x ∈ _root_.Graph.pointSet A drawing)
    (hxB : x ∈ _root_.Graph.pointSet B drawing) :
    x ∈ V(A) ∩ V(B) := by
  rcases hxA with hxAV | hxAE
  · refine ⟨hxAV, ?_⟩
    rcases hxB with hxBV | hxBE
    · exact hxBV
    · obtain ⟨e, heB, hxe⟩ := Set.mem_iUnion₂.1 hxBE
      obtain ⟨u, v, huv⟩ := B.exists_isLink_of_mem_edgeSet heB
      rcases h.vertex_mem_edgeArc (hB.isLink_mono huv) (hA.vertexSet_mono hxAV) hxe with
        rfl | rfl
      · exact huv.left_mem
      · exact huv.right_mem
  · rcases hxB with hxBV | hxBE
    · refine ⟨?_, hxBV⟩
      obtain ⟨e, heA, hxe⟩ := Set.mem_iUnion₂.1 hxAE
      obtain ⟨u, v, huv⟩ := A.exists_isLink_of_mem_edgeSet heA
      rcases h.vertex_mem_edgeArc (hA.isLink_mono huv) (hB.vertexSet_mono hxBV) hxe with
        rfl | rfl
      · exact huv.left_mem
      · exact huv.right_mem
    · obtain ⟨e, heA, hxe⟩ := Set.mem_iUnion₂.1 hxAE
      obtain ⟨f, hfB, hxf⟩ := Set.mem_iUnion₂.1 hxBE
      have hef : e ≠ f := fun hef => Set.disjoint_left.1 hdisj heA (hef ▸ hfB)
      have hinter := h.edge_inter
        (hA.edgeSet_mono heA) (hB.edgeSet_mono hfB) hef hxe hxf
      obtain ⟨a, b, hab⟩ := A.exists_isLink_of_mem_edgeSet heA
      obtain ⟨c, d, hcd⟩ := B.exists_isLink_of_mem_edgeSet hfB
      have hxAV : x ∈ V(A) := by
        rcases h.vertex_mem_edgeArc (hA.isLink_mono hab) hinter.1 hxe with rfl | rfl
        · exact hab.left_mem
        · exact hab.right_mem
      have hxBV : x ∈ V(B) := by
        rcases h.vertex_mem_edgeArc (hB.isLink_mono hcd) hinter.1 hxf with rfl | rfl
        · exact hcd.left_mem
        · exact hcd.right_mem
      exact ⟨hxAV, hxBV⟩

end Graph

/-- The distinct head and last vertices of a polygonal chain are endpoints of segments retained
by `segsOf`, even when the input list contains repeated consecutive vertices. -/
theorem head_getLast_mem_endSet_segsOf {vs : List Plane} (hvs : vs ≠ [])
    (hne : vs.head hvs ≠ vs.getLast hvs) :
    vs.head hvs ∈ endSet (segsOf vs) ∧ vs.getLast hvs ∈ endSet (segsOf vs) := by
  classical
  induction vs with
  | nil => exact (hvs rfl).elim
  | cons u tl ih =>
      match tl with
      | [] => exact (hne rfl).elim
      | v :: rest =>
          rw [segsOf_cons_cons]
          by_cases huv : u = v
          · rw [if_pos huv]
            subst u
            exact ih (List.cons_ne_nil v rest) hne
          · rw [if_neg huv]
            constructor
            · exact ⟨(u, v), List.mem_cons_self, Or.inl rfl⟩
            · by_cases hvlast : v = (v :: rest).getLast (List.cons_ne_nil v rest)
              · exact ⟨(u, v), List.mem_cons_self, Or.inr (by
                  rw [List.getLast_cons (a := u) (List.cons_ne_nil v rest)]
                  exact hvlast.symm)⟩
              · obtain ⟨-, hlast⟩ := ih (List.cons_ne_nil v rest) hvlast
                obtain ⟨A, hA, hxA⟩ := hlast
                exact ⟨A, List.mem_cons_of_mem _ hA, by
                  rw [List.getLast_cons (a := u) (List.cons_ne_nil v rest)]
                  exact hxA⟩

namespace SourceNonboundarySegmentCover

variable {Q : SourceNonboundarySegmentCover P} {J : Piece} {p : Plane}
  {s epsilon : ℝ} {extra : List Plane}

/-- Re-overlay the complete auxiliary-crosscut inner graph together with a list of polygonal
joining segments. -/
noncomputable def joinedCrosscutOverlay
    (Q : SourceNonboundarySegmentCover P) (J : Piece) (p : Plane) (s epsilon : ℝ)
    (extra : List Plane) (joins : List Piece) : Graph Plane Piece :=
  extendOverlay (Q.crosscutPieces J p s epsilon)
    (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList) joins

instance joinedCrosscutOverlay_finite
    (Q : SourceNonboundarySegmentCover P) (J : Piece) (p : Plane) (s epsilon : ℝ)
    (extra : List Plane) (joins : List Piece) :
    (Q.joinedCrosscutOverlay J p s epsilon extra joins).Finite :=
  extendOverlay_finite _ _ _

/-- The joined inner overlay occupies exactly the old core/crosscut/grid carrier together with
the polygonal joining carrier. -/
theorem joinedCrosscutOverlay_pointSet (Q : SourceNonboundarySegmentCover P)
    (J : Piece) (p : Plane) (s epsilon : ℝ) (extra : List Plane) (joins : List Piece) :
    Graph.pointSet (Q.joinedCrosscutOverlay J p s epsilon extra joins) segmentDrawing =
      Graph.pointSet (Q.crosscutOverlay J p s epsilon extra) segmentDrawing ∪ cover joins := by
  exact extendOverlay_pointSet _ _ _

/-- The joined inner overlay is a finite straight-line plane graph. -/
theorem joinedCrosscutOverlay_isDrawing
    (hs : 0 < s) (hJ : J.Nondeg) {joins : List Piece}
    (hjoins : ∀ R ∈ joins, R.Nondeg) :
    Graph.IsDrawing (Q.joinedCrosscutOverlay J p s epsilon extra joins) segmentDrawing :=
  extendOverlay_isDrawing (Q.crosscutPieces_nondeg hs hJ) hjoins

/-- Every vertex of the core/crosscut/grid overlay survives the joining re-overlay. -/
theorem crosscutOverlayVertices_subset_joinedCrosscutOverlay
    (hs : 0 < s) (hJ : J.Nondeg) {joins : List Piece}
    (hjoins : ∀ R ∈ joins, R.Nondeg) :
    V(Q.crosscutOverlay J p s epsilon extra) ⊆
      V(Q.joinedCrosscutOverlay J p s epsilon extra joins) :=
  attachGraphVertices_subset_extendOverlay (Q.crosscutPieces_nondeg hs hJ) hjoins

/-- The joined inner overlay is a plane subdivision extension of the complete old inner
crosscut overlay. -/
theorem crosscutOverlay_isPlaneSubdivisionExtension_joined
    (hs : 0 < s) (hJ : J.Nondeg) {joins : List Piece}
    (hjoins : ∀ R ∈ joins, R.Nondeg) :
    IsPlaneSubdivisionExtension
      (Q.crosscutOverlay J p s epsilon extra) segmentDrawing
      (Q.joinedCrosscutOverlay J p s epsilon extra joins) segmentDrawing :=
  attachGraph_isPlaneSubdivisionExtension_extendOverlay
    (Q.crosscutPieces_nondeg hs hJ) hjoins

/-- Every old inner edge is absorbed by its subdivision in the joined overlay. -/
theorem joinedCrosscutOverlay_old_edge_subset
    (hs : 0 < s) (hJ : J.Nondeg) {joins : List Piece}
    (hjoins : ∀ R ∈ joins, R.Nondeg) :
    ∀ {A : Piece}, A ∈ E(Q.crosscutOverlay J p s epsilon extra) → ∀ {R : Piece},
      R ∈ E(Q.joinedCrosscutOverlay J p s epsilon extra joins) →
      (Graph.edgeArc segmentDrawing R ∩
        (Graph.edgeArc segmentDrawing A \
          V(Q.joinedCrosscutOverlay J p s epsilon extra joins))).Nonempty →
      Graph.edgeArc segmentDrawing R ⊆ Graph.edgeArc segmentDrawing A := by
  intro A hA R hR hmeet
  exact extendOverlay_edge_subset (Q.crosscutPieces_nondeg hs hJ) hjoins hA hR hmeet

/-- A joined-overlay edge meeting the joining carrier away from overlay vertices is absorbed by
that carrier. -/
theorem joinedCrosscutOverlay_join_subset
    (hs : 0 < s) (hJ : J.Nondeg) {joins : List Piece}
    (hjoins : ∀ R ∈ joins, R.Nondeg) :
    ∀ {R : Piece}, R ∈ E(Q.joinedCrosscutOverlay J p s epsilon extra joins) →
      (Graph.edgeArc segmentDrawing R ∩
        (cover joins \ V(Q.joinedCrosscutOverlay J p s epsilon extra joins))).Nonempty →
      Graph.edgeArc segmentDrawing R ⊆ cover joins := by
  intro R hR hmeet
  obtain ⟨z, hzR, hzJoin, hznot⟩ := hmeet
  obtain ⟨A, hA, hzA⟩ := mem_cover_iff.1 hzJoin
  obtain ⟨R', hR', hzR', hR'A⟩ :=
    exists_overlayPiece_mem_subset
      (points := attachPoints
        (extendedOverlayPieces (Q.crosscutPieces J p s epsilon)
          (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList) joins)
        (Q.crosscutOverlay J p s epsilon extra).vertexFinset.toList)
      (P₀ := A)
      (List.mem_append_right
        (currentOverlayPieces (Q.crosscutPieces J p s epsilon)
          (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList)) hA)
      hzA
  have hzR'Arc : z ∈ Graph.edgeArc segmentDrawing R' := by
    rwa [edgeArc_segmentDrawing]
  have hRR' : R = R' :=
    (Q.joinedCrosscutOverlay_isDrawing hs hJ hjoins).unique_edge_at
      hR hR' hznot hzR hzR'Arc
  rw [hRR', edgeArc_segmentDrawing]
  exact fun x hx => mem_cover_iff.2 ⟨A, hA, hR'A hx⟩

/-- Every endpoint of a joining segment is a vertex of the joined inner overlay. -/
theorem joinEnds_subset_joinedCrosscutOverlay
    (hs : 0 < s) (hJ : J.Nondeg) {joins : List Piece}
    (hjoins : ∀ R ∈ joins, R.Nondeg) :
    endSet joins ⊆ V(Q.joinedCrosscutOverlay J p s epsilon extra joins) := by
  intro x hx
  obtain ⟨A, hA, hxA⟩ := hx
  change x ∈ V(overlayGraph
    (extendedOverlayPieces (Q.crosscutPieces J p s epsilon)
      (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList) joins)
    (attachPoints
      (extendedOverlayPieces (Q.crosscutPieces J p s epsilon)
        (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList) joins)
      (Q.crosscutOverlay J p s epsilon extra).vertexFinset.toList))
  apply overlayGraph_mem_vertexSet_of_mem_cover
  · intro R hR
    rcases List.mem_append.1 hR with hR | hR
    · exact currentOverlayPieces_nondeg (Q.crosscutPieces_nondeg hs hJ) R hR
    · exact hjoins R hR
  · exact attachPoints_endsAreCut _ _ A
      (List.mem_append_right _ hA) x hxA
  · exact mem_cover_iff.2 ⟨A, List.mem_append_right _ hA, by
      rcases hxA with rfl | rfl
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _⟩

/-! ### Fresh relabelling and the wild outer graph -/

/-- Fresh abstract edge names for the joined inner overlay. -/
structure JoinedCrosscutOverlayRelabeling
    (w : Q.CrosscutOverlayRelabeling J p s epsilon extra) (joins : List Piece) where
  name : Piece → γ
  name_inj : InjOn name E(Q.joinedCrosscutOverlay J p s epsilon extra joins)
  name_fresh : ∀ R ∈ E(Q.joinedCrosscutOverlay J p s epsilon extra joins),
    name R ∉ P.str.cells

/-- An infinite cell-name type supplies fresh names for the joined overlay. -/
theorem CrosscutOverlayRelabeling.exists_joinedRelabeling [Infinite γ]
    (w : Q.CrosscutOverlayRelabeling J p s epsilon extra) (joins : List Piece) :
    Nonempty (JoinedCrosscutOverlayRelabeling w joins) := by
  obtain ⟨name, hname, hfresh⟩ := exists_finiteGraph_edgeRelabeling_avoiding γ
    (Q.joinedCrosscutOverlay J p s epsilon extra joins) P.str.cells P.str.finite_cells
  exact ⟨⟨name, hname, hfresh⟩⟩

namespace JoinedCrosscutOverlayRelabeling

variable {joins : List Piece}
  {w : Q.CrosscutOverlayRelabeling J p s epsilon extra}
  (u : JoinedCrosscutOverlayRelabeling w joins)

/-- The unchanged mapped wild outer graph. -/
abbrev outerGraph (_u : JoinedCrosscutOverlayRelabeling w joins) :
    _root_.Graph Plane γ := P.str.outerGraph.map P.src.pos

/-- The freshly relabelled joined inner overlay. -/
noncomputable abbrev innerGraph : _root_.Graph Plane γ :=
  (Q.joinedCrosscutOverlay J p s epsilon extra joins).relabelEdges u.name u.name_inj

/-- The mixed graph after adjoining the polygonal join. -/
noncomputable def graph : _root_.Graph Plane γ := u.outerGraph.union u.innerGraph

/-- The joined drawing keeps the wild outer parametrizations and draws every inner edge as a
straight segment. -/
noncomputable def drawing : γ → ℝ → Plane := by
  classical
  exact fun e =>
    if e ∈ E(P.str.outerGraph) then P.src.drawing e
    else (Q.joinedCrosscutOverlay J p s epsilon extra joins).relabelDrawing
      u.name segmentDrawing e

theorem compatible : u.outerGraph.Compatible u.innerGraph := by
  apply _root_.Graph.Compatible.of_disjoint_edgeSet
  rw [Set.disjoint_left, _root_.Graph.edgeSet_map, _root_.Graph.edgeSet_relabelEdges]
  intro e heOuter heInner
  obtain ⟨R, hR, hname⟩ := heInner
  rw [← hname] at heOuter
  exact u.name_fresh R hR
    (P.str.mem_cells_of_mem_edgeSet (P.str.outerGraph_le.edgeSet_mono heOuter))

theorem disjoint_edgeSet : Disjoint E(u.outerGraph) E(u.innerGraph) := by
  rw [Set.disjoint_left, _root_.Graph.edgeSet_map, _root_.Graph.edgeSet_relabelEdges]
  intro e heOuter heInner
  obtain ⟨R, hR, hname⟩ := heInner
  rw [← hname] at heOuter
  exact u.name_fresh R hR
    (P.str.mem_cells_of_mem_edgeSet (P.str.outerGraph_le.edgeSet_mono heOuter))

theorem drawing_of_outer {e : γ} (he : e ∈ E(P.str.outerGraph)) :
    u.drawing e = P.src.drawing e := by simp [drawing, he]

theorem drawing_of_inner {e : γ} (he : e ∈ E(u.innerGraph)) :
    u.drawing e =
      (Q.joinedCrosscutOverlay J p s epsilon extra joins).relabelDrawing
        u.name segmentDrawing e := by
  rw [drawing, if_neg]
  obtain ⟨R, hR, rfl⟩ := he
  exact fun heOuter => u.name_fresh R hR
    (P.str.mem_cells_of_mem_edgeSet (P.str.outerGraph_le.edgeSet_mono heOuter))

theorem outer_isDrawing : u.outerGraph.IsDrawing u.drawing := by
  apply Schoenflies.Graph.isDrawing_congr_of_eqOn
    (P.src.isDrawing.mono (P.str.outerGraph_le.map P.src.pos))
  intro e he
  apply u.drawing_of_outer
  rwa [_root_.Graph.edgeSet_map] at he

theorem inner_isDrawing (hs : 0 < s) (hJ : J.Nondeg)
    (hjoins : ∀ R ∈ joins, R.Nondeg) :
    u.innerGraph.IsDrawing u.drawing := by
  apply Schoenflies.Graph.isDrawing_congr_of_eqOn
    ((Q.joinedCrosscutOverlay_isDrawing hs hJ hjoins).relabelEdges u.name_inj)
  intro e he
  exact u.drawing_of_inner he

theorem outer_pointSet :
    _root_.Graph.pointSet u.outerGraph u.drawing = srcOuter := by
  calc
    _root_.Graph.pointSet u.outerGraph u.drawing =
        _root_.Graph.pointSet u.outerGraph P.src.drawing := by
      apply _root_.Graph.pointSet_congr
      intro e he
      simpa only [_root_.Graph.edgeArc] using congrArg
        (fun f : ℝ → Plane => f '' unitInterval)
        (u.drawing_of_outer (by rwa [_root_.Graph.edgeSet_map] at he))
    _ = P.src.outerSet := rfl
    _ = srcOuter := P.src_isWeaklyAdmissible.outerSet_eq

theorem inner_pointSet :
    _root_.Graph.pointSet u.innerGraph u.drawing =
      _root_.Graph.pointSet (Q.joinedCrosscutOverlay J p s epsilon extra joins)
        segmentDrawing := by
  calc
    _root_.Graph.pointSet u.innerGraph u.drawing =
        _root_.Graph.pointSet u.innerGraph
          ((Q.joinedCrosscutOverlay J p s epsilon extra joins).relabelDrawing
            u.name segmentDrawing) := by
      apply _root_.Graph.pointSet_congr
      intro e he
      simpa only [_root_.Graph.edgeArc] using congrArg
        (fun f : ℝ → Plane => f '' unitInterval) (u.drawing_of_inner he)
    _ = _root_.Graph.pointSet (Q.joinedCrosscutOverlay J p s epsilon extra joins)
        segmentDrawing := _root_.Graph.pointSet_relabelEdges u.name_inj

/-- The joined inner overlay remains plane when every joining segment lies in the open source
domain. -/
theorem graph_isDrawing (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hjoins : ∀ R ∈ joins, R.Nondeg)
    (hjoinsOpen : cover joins ⊆ srcDom \ srcOuter) :
    u.graph.IsDrawing u.drawing := by
  apply Schoenflies.Graph.isDrawing_union_of_common_vertices
    u.outer_isDrawing (u.inner_isDrawing hs hJ hjoins) u.compatible
  intro x hxOuter hxInner
  rw [u.outer_pointSet] at hxOuter
  rw [u.inner_pointSet, Q.joinedCrosscutOverlay_pointSet] at hxInner
  rcases hxInner with hxOldInner | hxJoin
  · have hxOldOuter : x ∈ _root_.Graph.pointSet w.outerGraph w.drawing := by
      rwa [w.outer_pointSet]
    have hxOldInner' : x ∈ _root_.Graph.pointSet w.innerGraph w.drawing := by
      rwa [w.inner_pointSet]
    have hOldDisjoint : Disjoint E(w.outerGraph) E(w.innerGraph) := by
      rw [Set.disjoint_left, _root_.Graph.edgeSet_map,
        _root_.Graph.edgeSet_relabelEdges]
      intro e heOuter heInner
      obtain ⟨R, hR, hname⟩ := heInner
      rw [← hname] at heOuter
      exact w.name_fresh R hR
        (P.str.mem_cells_of_mem_edgeSet (P.str.outerGraph_le.edgeSet_mono heOuter))
    have hxOldVertices :=
      Schoenflies.Graph.IsDrawing.common_vertices_of_disjoint_subgraphs
        (w.graph_isDrawing hs hJ hJgeom hwindow)
        (_root_.Graph.left_le_union _ _) w.compatible.right_le_union hOldDisjoint
        hxOldOuter hxOldInner'
    refine ⟨hxOldVertices.1, ?_⟩
    rw [_root_.Graph.vertexSet_relabelEdges] at hxOldVertices ⊢
    exact Q.crosscutOverlayVertices_subset_joinedCrosscutOverlay
      hs hJ hjoins hxOldVertices.2
  · exact ((hjoinsOpen hxJoin).2 hxOuter).elim

/-- The joined mixed graph is finite. -/
theorem graph_finite : u.graph.Finite where
  finite_vertexSet := by
    rw [graph, _root_.Graph.vertexSet_union, outerGraph, _root_.Graph.vertexSet_map,
      _root_.Graph.vertexSet_relabelEdges]
    exact ((P.str.finite_vertexSet.subset P.str.outerGraph_le.vertexSet_mono).image
      P.src.pos).union
      (_root_.Graph.finite_vertexSet
        (Q.joinedCrosscutOverlay J p s epsilon extra joins))
  finite_edgeSet := by
    rw [graph, _root_.Graph.edgeSet_union, outerGraph, _root_.Graph.edgeSet_map,
      _root_.Graph.edgeSet_relabelEdges]
    exact (P.str.finite_edgeSet.subset P.str.outerGraph_le.edgeSet_mono).union
      ((_root_.Graph.finite_edgeSet
        (Q.joinedCrosscutOverlay J p s epsilon extra joins)).image u.name)

/-- Exact carrier of the joined mixed graph. -/
theorem graph_pointSet :
    _root_.Graph.pointSet u.graph u.drawing =
      _root_.Graph.pointSet w.graph w.drawing ∪ cover joins := by
  rw [graph, _root_.Graph.pointSet_union, u.outer_pointSet, u.inner_pointSet,
    Q.joinedCrosscutOverlay_pointSet]
  calc
    srcOuter ∪
        (_root_.Graph.pointSet (Q.crosscutOverlay J p s epsilon extra)
          segmentDrawing ∪ cover joins) =
        (srcOuter ∪
          _root_.Graph.pointSet (Q.crosscutOverlay J p s epsilon extra) segmentDrawing) ∪
            cover joins := by ac_rfl
    _ = _root_.Graph.pointSet w.graph w.drawing ∪ cover joins := by
      rw [CrosscutOverlayRelabeling.graph, _root_.Graph.pointSet_union,
        w.outer_pointSet, w.inner_pointSet]

/-- Every vertex of the old mixed crosscut graph survives the joining re-overlay. -/
theorem oldVertices_subset_graph (hs : 0 < s) (hJ : J.Nondeg)
    (hjoins : ∀ R ∈ joins, R.Nondeg) :
    V(w.graph) ⊆ V(u.graph) := by
  intro x hx
  rw [CrosscutOverlayRelabeling.graph, _root_.Graph.vertexSet_union] at hx
  rw [graph, _root_.Graph.vertexSet_union]
  rcases hx with hxOuter | hxInner
  · exact Or.inl hxOuter
  · exact Or.inr (by
      rw [_root_.Graph.vertexSet_relabelEdges] at hxInner ⊢
      exact Q.crosscutOverlayVertices_subset_joinedCrosscutOverlay
        hs hJ hjoins hxInner)

/-- A new mixed edge meeting an old mixed edge away from new vertices is one of that old edge's
subdivision pieces. -/
theorem old_edge_subset (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hjoins : ∀ R ∈ joins, R.Nondeg)
    (hjoinsOpen : cover joins ⊆ srcDom \ srcOuter) :
    ∀ {e : γ}, e ∈ E(w.graph) → ∀ {f : γ}, f ∈ E(u.graph) →
      (_root_.Graph.edgeArc u.drawing f ∩
        (_root_.Graph.edgeArc w.drawing e \ V(u.graph))).Nonempty →
      _root_.Graph.edgeArc u.drawing f ⊆ _root_.Graph.edgeArc w.drawing e := by
  intro e he f hf hmeet
  obtain ⟨z, hzf, hze, hznot⟩ := hmeet
  rcases he with heOuter | heInner
  · have heAbstract : e ∈ E(P.str.outerGraph) := by
      rwa [_root_.Graph.edgeSet_map] at heOuter
    have heNew : e ∈ E(u.graph) := Or.inl heOuter
    have hzeNew : z ∈ _root_.Graph.edgeArc u.drawing e := by
      have hu := u.drawing_of_outer heAbstract
      have hw := w.drawing_of_outer heAbstract
      rw [_root_.Graph.edgeArc, hu]
      rw [_root_.Graph.edgeArc, hw] at hze
      exact hze
    have hef : e = f :=
      (u.graph_isDrawing hs hJ hJgeom hwindow hjoins hjoinsOpen).unique_edge_at
        heNew hf hznot hzeNew hzf
    subst f
    have hu := u.drawing_of_outer heAbstract
    have hw := w.drawing_of_outer heAbstract
    intro y hy
    rw [_root_.Graph.edgeArc, hu] at hy
    rw [_root_.Graph.edgeArc, hw]
    exact hy
  · obtain ⟨A, hA, rfl⟩ := heInner
    have hAOld : w.name A ∈ E(w.innerGraph) := ⟨A, hA, rfl⟩
    have hOldArc : _root_.Graph.edgeArc w.drawing (w.name A) =
        _root_.Graph.edgeArc segmentDrawing A := by
      calc
        _root_.Graph.edgeArc w.drawing (w.name A) =
            _root_.Graph.edgeArc
              ((Q.crosscutOverlay J p s epsilon extra).relabelDrawing
                w.name segmentDrawing) (w.name A) := by
          simpa only [_root_.Graph.edgeArc] using congrArg
            (fun g : ℝ → Plane => g '' unitInterval) (w.drawing_of_inner hAOld)
        _ = _root_.Graph.edgeArc segmentDrawing A :=
          _root_.Graph.edgeArc_relabelDrawing w.name_inj hA
    rcases hf with hfOuter | hfInner
    · exfalso
      have hzOldOuter : z ∈ _root_.Graph.pointSet w.outerGraph w.drawing := by
        rw [w.outer_pointSet, ← u.outer_pointSet]
        exact _root_.Graph.edgeArc_subset_pointSet hfOuter hzf
      have hzOldInner : z ∈ _root_.Graph.pointSet w.innerGraph w.drawing :=
        _root_.Graph.edgeArc_subset_pointSet hAOld (hOldArc ▸ hze)
      have hOldDisjoint : Disjoint E(w.outerGraph) E(w.innerGraph) := by
        rw [Set.disjoint_left, _root_.Graph.edgeSet_map,
          _root_.Graph.edgeSet_relabelEdges]
        intro g hgOuter hgInner
        obtain ⟨R, hR, hname⟩ := hgInner
        rw [← hname] at hgOuter
        exact w.name_fresh R hR
          (P.str.mem_cells_of_mem_edgeSet
            (P.str.outerGraph_le.edgeSet_mono hgOuter))
      have hzOldVertex :=
        Schoenflies.Graph.IsDrawing.common_vertices_of_disjoint_subgraphs
          (w.graph_isDrawing hs hJ hJgeom hwindow)
          (_root_.Graph.left_le_union _ _) w.compatible.right_le_union hOldDisjoint
          hzOldOuter hzOldInner |>.2
      apply hznot
      rw [graph, _root_.Graph.vertexSet_union]
      exact Or.inr (by
        rw [_root_.Graph.vertexSet_relabelEdges] at hzOldVertex ⊢
        exact Q.crosscutOverlayVertices_subset_joinedCrosscutOverlay
          hs hJ hjoins hzOldVertex)
    · obtain ⟨R, hR, rfl⟩ := hfInner
      have hRNew : u.name R ∈ E(u.innerGraph) := ⟨R, hR, rfl⟩
      have hNewArc : _root_.Graph.edgeArc u.drawing (u.name R) =
          _root_.Graph.edgeArc segmentDrawing R := by
        calc
          _root_.Graph.edgeArc u.drawing (u.name R) =
              _root_.Graph.edgeArc
                ((Q.joinedCrosscutOverlay J p s epsilon extra joins).relabelDrawing
                  u.name segmentDrawing) (u.name R) := by
            simpa only [_root_.Graph.edgeArc] using congrArg
              (fun g : ℝ → Plane => g '' unitInterval) (u.drawing_of_inner hRNew)
          _ = _root_.Graph.edgeArc segmentDrawing R :=
            _root_.Graph.edgeArc_relabelDrawing u.name_inj hR
      rw [hNewArc, hOldArc]
      apply Q.joinedCrosscutOverlay_old_edge_subset hs hJ hjoins hA hR
      refine ⟨z, hNewArc ▸ hzf, hOldArc ▸ hze, ?_⟩
      intro hzLocal
      apply hznot
      rw [graph, _root_.Graph.vertexSet_union]
      exact Or.inr (by rwa [_root_.Graph.vertexSet_relabelEdges])

/-- The joined mixed graph is a plane subdivision extension of the complete old mixed graph. -/
theorem oldGraph_isPlaneSubdivisionExtension (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hjoins : ∀ R ∈ joins, R.Nondeg)
    (hjoinsOpen : cover joins ⊆ srcDom \ srcOuter) :
    IsPlaneSubdivisionExtension w.graph w.drawing u.graph u.drawing where
  finite := u.graph_finite
  oldIsDrawing := w.graph_isDrawing hs hJ hJgeom hwindow
  isDrawing := u.graph_isDrawing hs hJ hJgeom hwindow hjoins hjoinsOpen
  vertexSet_subset := u.oldVertices_subset_graph hs hJ hjoins
  pointSet_subset := by
    rw [u.graph_pointSet]
    exact subset_union_left
  edge_subset := by
    intro e he f hf hmeet
    exact u.old_edge_subset hs hJ hJgeom hwindow hjoins hjoinsOpen he hf hmeet

/-- The exact trace of the old mixed carrier remains 2-connected in the joined graph. -/
theorem oldTrace_isTwoConnected (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hjoins : ∀ R ∈ joins, R.Nondeg)
    (hjoinsOpen : cover joins ⊆ srcDom \ srcOuter)
    (htwo : w.graph.IsTwoConnected) :
    (_root_.Graph.traceGraph u.graph u.drawing
      (_root_.Graph.pointSet w.graph w.drawing)).IsTwoConnected :=
  (u.oldGraph_isPlaneSubdivisionExtension hs hJ hJgeom hwindow hjoins hjoinsOpen)
    |>.trace_isTwoConnected htwo

/-- Every endpoint of a joining segment is a vertex of the joined mixed graph. -/
theorem joinEnds_subset_graph (hs : 0 < s) (hJ : J.Nondeg)
    (hjoins : ∀ R ∈ joins, R.Nondeg) :
    endSet joins ⊆ V(u.graph) := by
  intro x hx
  rw [graph, _root_.Graph.vertexSet_union]
  exact Or.inr (by
    rw [_root_.Graph.vertexSet_relabelEdges]
    exact Q.joinEnds_subset_joinedCrosscutOverlay hs hJ hjoins hx)

/-- The complete polygonal joining carrier lies in the joined mixed graph. -/
theorem joins_subset_graph :
    cover joins ⊆ _root_.Graph.pointSet u.graph u.drawing := by
  rw [u.graph_pointSet]
  exact subset_union_right

/-- A joined mixed edge meeting the polygonal joining carrier away from mixed vertices is
absorbed by that carrier. -/
theorem graph_join_subset (hs : 0 < s) (hJ : J.Nondeg)
    (hjoins : ∀ R ∈ joins, R.Nondeg)
    (hjoinsOpen : cover joins ⊆ srcDom \ srcOuter) :
    ∀ {f : γ}, f ∈ E(u.graph) →
      (_root_.Graph.edgeArc u.drawing f ∩ (cover joins \ V(u.graph))).Nonempty →
      _root_.Graph.edgeArc u.drawing f ⊆ cover joins := by
  intro f hf hmeet
  obtain ⟨z, hzf, hzJoin, hznot⟩ := hmeet
  rcases hf with hfOuter | hfInner
  · exfalso
    have hzOuter : z ∈ srcOuter := by
      rw [← u.outer_pointSet]
      exact _root_.Graph.edgeArc_subset_pointSet hfOuter hzf
    exact (hjoinsOpen hzJoin).2 hzOuter
  · obtain ⟨R, hR, rfl⟩ := hfInner
    have hRInner : u.name R ∈ E(u.innerGraph) := ⟨R, hR, rfl⟩
    have hArc : _root_.Graph.edgeArc u.drawing (u.name R) =
        _root_.Graph.edgeArc segmentDrawing R := by
      calc
        _root_.Graph.edgeArc u.drawing (u.name R) =
            _root_.Graph.edgeArc
              ((Q.joinedCrosscutOverlay J p s epsilon extra joins).relabelDrawing
                u.name segmentDrawing) (u.name R) := by
          simpa only [_root_.Graph.edgeArc] using congrArg
            (fun g : ℝ → Plane => g '' unitInterval) (u.drawing_of_inner hRInner)
        _ = _root_.Graph.edgeArc segmentDrawing R :=
          _root_.Graph.edgeArc_relabelDrawing u.name_inj hR
    rw [hArc]
    apply Q.joinedCrosscutOverlay_join_subset hs hJ hjoins hR
    refine ⟨z, hArc ▸ hzf, hzJoin, ?_⟩
    intro hzLocal
    apply hznot
    rw [graph, _root_.Graph.vertexSet_union]
    exact Or.inr (by rwa [_root_.Graph.vertexSet_relabelEdges])

/-- The trace supported on the polygonal joining carrier occupies that carrier exactly. -/
theorem joinTrace_pointSet (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hjoins : ∀ R ∈ joins, R.Nondeg)
    (hjoinsOpen : cover joins ⊆ srcDom \ srcOuter) :
    _root_.Graph.pointSet
      (_root_.Graph.traceGraph u.graph u.drawing (cover joins)) u.drawing = cover joins :=
  _root_.Graph.pointSet_traceGraph_eq
    (u.graph_isDrawing hs hJ hJgeom hwindow hjoins hjoinsOpen)
    _ u.joins_subset_graph (by
      intro f hf hmeet
      exact u.graph_join_subset hs hJ hjoins hjoinsOpen hf hmeet)

/-- An arc presented by the joining pieces is the exact carrier of a path in the joined mixed
graph. -/
theorem exists_join_trace (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hjoins : ∀ R ∈ joins, R.Nondeg)
    (hjoinsOpen : cover joins ⊆ srcDom \ srcOuter)
    {x y : Plane} (hxy : x ≠ y) (hxEnd : x ∈ endSet joins)
    (hyEnd : y ∈ endSet joins) (hArc : IsArcBetween (cover joins) x y) :
    ∃ D : List γ, u.graph.IsPath x D y ∧
      _root_.Graph.edgesCover u.drawing D = cover joins := by
  let T := _root_.Graph.traceGraph u.graph u.drawing (cover joins)
  have hTle : T ≤ u.graph := _root_.Graph.traceGraph_le _
  letI : u.graph.Finite := u.graph_finite
  letI : T.Finite := _root_.Graph.Finite.of_le hTle
  have hpoint : _root_.Graph.pointSet T u.drawing = cover joins :=
    u.joinTrace_pointSet hs hJ hJgeom hwindow hjoins hjoinsOpen
  have hxGraph : x ∈ V(u.graph) := u.joinEnds_subset_graph hs hJ hjoins hxEnd
  have hyGraph : y ∈ V(u.graph) := u.joinEnds_subset_graph hs hJ hjoins hyEnd
  have hxT : x ∈ V(T) := by
    rw [_root_.Graph.traceGraph_vertexSet]
    exact ⟨hxGraph, hArc.left_mem⟩
  have hyT : y ∈ V(T) := by
    rw [_root_.Graph.traceGraph_vertexSet]
    exact ⟨hyGraph, hArc.right_mem⟩
  have hTconn : T.Connected := _root_.Graph.connected_of_isPreconnected_pointSet
    ((u.graph_isDrawing hs hJ hJgeom hwindow hjoins hjoinsOpen).mono hTle)
    (hpoint.symm ▸ hArc.isArc.isConnected.isPreconnected) ⟨x, hxT⟩
  obtain ⟨D, hD⟩ := (hTconn.reaches hxT hyT).exists_isPath
  have hDGraph : u.graph.IsPath x D y := hD.mono hTle
  have hPathArc : IsArcBetween (_root_.Graph.edgesCover u.drawing D) x y :=
    (u.graph_isDrawing hs hJ hJgeom hwindow hjoins hjoinsOpen).path_isArcBetween
      hDGraph (hDGraph.ne_nil hxy)
  have hcoverSub : _root_.Graph.edgesCover u.drawing D ⊆ cover joins := by
    rw [← hpoint]
    exact _root_.Graph.edgesCover_subset_pointSet fun g hg => hD.edge_mem hg
  exact ⟨D, hDGraph,
    hPathArc.eq_of_subset_arc hArc hArc hcoverSub Set.Subset.rfl⟩

/-- Attaching a polygonal joining arc between two old-carrier points makes the entire joined
mixed graph 2-connected. -/
theorem graph_isTwoConnected_of_join (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hjoins : ∀ R ∈ joins, R.Nondeg)
    (hjoinsOpen : cover joins ⊆ srcDom \ srcOuter)
    (hOldTwo : w.graph.IsTwoConnected)
    {x y : Plane} (hxy : x ≠ y) (hxEnd : x ∈ endSet joins)
    (hyEnd : y ∈ endSet joins) (hxOld : x ∈ _root_.Graph.pointSet w.graph w.drawing)
    (hyOld : y ∈ _root_.Graph.pointSet w.graph w.drawing)
    (hArc : IsArcBetween (cover joins) x y) :
    u.graph.IsTwoConnected := by
  obtain ⟨D, hD, hcover⟩ :=
    u.exists_join_trace hs hJ hJgeom hwindow hjoins hjoinsOpen
      hxy hxEnd hyEnd hArc
  let T := _root_.Graph.traceGraph u.graph u.drawing
    (_root_.Graph.pointSet w.graph w.drawing)
  let C := u.graph.pathGraphOf x D
  have hT2 : T.IsTwoConnected :=
    u.oldTrace_isTwoConnected hs hJ hJgeom hwindow hjoins hjoinsOpen hOldTwo
  have hxGraph : x ∈ V(u.graph) := u.joinEnds_subset_graph hs hJ hjoins hxEnd
  have hyGraph : y ∈ V(u.graph) := u.joinEnds_subset_graph hs hJ hjoins hyEnd
  have hxT : x ∈ V(T) := by
    rw [_root_.Graph.traceGraph_vertexSet]
    exact ⟨hxGraph, hxOld⟩
  have hyT : y ∈ V(T) := by
    rw [_root_.Graph.traceGraph_vertexSet]
    exact ⟨hyGraph, hyOld⟩
  have hTC : T.Compatible C :=
    _root_.Graph.Compatible.of_le_le (_root_.Graph.traceGraph_le _)
      (_root_.Graph.pathGraphOf_le hD.isWalk)
  have hUnion2 : (T.union C).IsTwoConnected :=
    hT2.ear hTC hD.isPathGraph_pathGraphOf hxy hxT hyT
  apply hUnion2.of_le_of_vertexSet_subset
    (_root_.Graph.union_le (_root_.Graph.traceGraph_le _)
      (_root_.Graph.pathGraphOf_le hD.isWalk))
  intro z hz
  rw [_root_.Graph.vertexSet_union]
  have hzPoint : z ∈ _root_.Graph.pointSet u.graph u.drawing :=
    _root_.Graph.vertexSet_subset_pointSet hz
  rw [u.graph_pointSet] at hzPoint
  rcases hzPoint with hzOld | hzJoin
  · exact Or.inl (by
      rw [_root_.Graph.traceGraph_vertexSet]
      exact ⟨hz, hzOld⟩)
  · exact Or.inr (by
      rw [_root_.Graph.pathGraphOf_vertexSet]
      apply (u.graph_isDrawing hs hJ hJgeom hwindow hjoins hjoinsOpen)
        |>.mem_walkVertices_of_mem_edgesCover_walk hD.isWalk hz
      rw [hcover]
      exact hzJoin)

/-- The joined graph remains a plane subdivision extension of the complete old source drawing. -/
theorem source_isPlaneSubdivisionExtension (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hjoins : ∀ R ∈ joins, R.Nondeg)
    (hjoinsOpen : cover joins ⊆ srcDom \ srcOuter) :
    IsPlaneSubdivisionExtension P.src.graph P.src.drawing u.graph u.drawing :=
  (w.source_isPlaneSubdivisionExtension hs hJ hJgeom hwindow).trans
    (u.oldGraph_isPlaneSubdivisionExtension hs hJ hJgeom hwindow hjoins hjoinsOpen)

/-- The joined graph stays in the closed source domain. -/
theorem graph_pointSet_subset (hs : 0 < s)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hjoinsOpen : cover joins ⊆ srcDom \ srcOuter) :
    _root_.Graph.pointSet u.graph u.drawing ⊆ srcDom := by
  rw [u.graph_pointSet]
  exact Set.union_subset (w.graph_pointSet_subset hs hJgeom hwindow)
    (hjoinsOpen.trans sdiff_subset)

/-- Every joined inner edge is cut either from an old core/crosscut/grid edge or from one of
the polygonal joining segments. -/
theorem joinedInner_edge_source {R : Piece}
    (hR : R ∈ E(Q.joinedCrosscutOverlay J p s epsilon extra joins)) :
    (∃ A ∈ E(Q.crosscutOverlay J p s epsilon extra), R.seg ⊆ A.seg) ∨
      ∃ A ∈ joins, R.seg ⊆ A.seg := by
  exact extendOverlay_edge_source hR

/-- Every joined mixed edge either lies on the wild outer curve or is polygonal with all
nonvertex points in the open source domain. -/
theorem graph_edge_dichotomy (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hjoins : ∀ R ∈ joins, R.Nondeg)
    (hjoinsOpen : cover joins ⊆ srcDom \ srcOuter) :
    ∀ {e : γ}, e ∈ E(u.graph) → _root_.Graph.edgeArc u.drawing e ⊆ srcOuter ∨
      (IsPolygonal (_root_.Graph.edgeArc u.drawing e) ∧
        _root_.Graph.edgeArc u.drawing e \ V(u.graph) ⊆ srcDom \ srcOuter) := by
  intro e he
  rcases he with heOuter | heInner
  · exact Or.inl (by
      intro x hx
      rw [← u.outer_pointSet]
      exact _root_.Graph.edgeArc_subset_pointSet heOuter hx)
  · obtain ⟨R, hR, rfl⟩ := heInner
    have hRInner : u.name R ∈ E(u.innerGraph) := ⟨R, hR, rfl⟩
    have hArc : _root_.Graph.edgeArc u.drawing (u.name R) =
        _root_.Graph.edgeArc segmentDrawing R := by
      calc
        _root_.Graph.edgeArc u.drawing (u.name R) =
            _root_.Graph.edgeArc
              ((Q.joinedCrosscutOverlay J p s epsilon extra joins).relabelDrawing
                u.name segmentDrawing) (u.name R) := by
          simpa only [_root_.Graph.edgeArc] using congrArg
            (fun g : ℝ → Plane => g '' unitInterval) (u.drawing_of_inner hRInner)
        _ = _root_.Graph.edgeArc segmentDrawing R :=
          _root_.Graph.edgeArc_relabelDrawing u.name_inj hR
    rw [hArc]
    refine Or.inr ⟨by rw [edgeArc_segmentDrawing]; exact isPolygonal_segment _ _, ?_⟩
    intro x hx
    have hxSeg : x ∈ R.seg := by
      rw [← edgeArc_segmentDrawing]
      exact hx.1
    rcases joinedInner_edge_source (Q := Q) hR with hOld | hJoin
    · obtain ⟨A, hA, hRA⟩ := hOld
      obtain ⟨-, hAopen⟩ :=
        Q.crosscutOverlay_edge_dichotomy hs hJ hJgeom hwindow extra hA
      apply hAopen
      refine ⟨by
        rw [edgeArc_segmentDrawing]
        exact hRA hxSeg, ?_⟩
      intro hxOldVertex
      apply hx.2
      rw [graph, _root_.Graph.vertexSet_union]
      exact Or.inr (by
        rw [_root_.Graph.vertexSet_relabelEdges]
        exact Q.crosscutOverlayVertices_subset_joinedCrosscutOverlay
          hs hJ hjoins hxOldVertex)
    · obtain ⟨A, hA, hRA⟩ := hJoin
      exact hjoinsOpen (mem_cover_iff.2 ⟨A, hA, hRA hxSeg⟩)

/-- A joined edge meeting an old source cell away from joined vertices is absorbed by that old
source edge. -/
theorem graph_edge_subset (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hjoins : ∀ R ∈ joins, R.Nondeg)
    (hjoinsOpen : cover joins ⊆ srcDom \ srcOuter) :
    ∀ {e : γ}, e ∈ E(P.str.skel) → ∀ {f : γ}, f ∈ E(u.graph) →
      (_root_.Graph.edgeArc u.drawing f ∩ (P.src.cell e \ V(u.graph))).Nonempty →
      _root_.Graph.edgeArc u.drawing f ⊆ _root_.Graph.edgeArc P.src.drawing e := by
  intro e he f hf hmeet
  obtain ⟨z, hzf, hzCell, hznot⟩ := hmeet
  obtain ⟨a, b, hab⟩ := P.str.skel.exists_isLink_of_mem_edgeSet he
  have heSrc : e ∈ E(P.src.graph) := by rwa [P.src.edgeSet_graph]
  apply (u.source_isPlaneSubdivisionExtension hs hJ hJgeom hwindow hjoins hjoinsOpen).edge_subset
    heSrc hf
  refine ⟨z, hzf, ?_, hznot⟩
  rw [P.src.cell_edge hab] at hzCell
  exact hzCell.1

/-- A join running from the open crosscut to the old nonboundary source carrier makes the
joined carrier connected after deletion of the wild outer curve. -/
theorem graph_isConnected_diff_of_join (hs : 0 < s)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hsource : IsConnected (P.src.skeletonSet \ srcOuter))
    (hjoinsOpen : cover joins ⊆ srcDom \ srcOuter)
    {A : Piece} (hA : A ∈ E(localGrid p s (localGridCount s epsilon)))
    (hAJ : A.seg ⊆ J.seg)
    {x y : Plane} (hxJ : x ∈ J.interior)
    (hySource : y ∈ P.src.skeletonSet \ srcOuter)
    (hArc : IsArcBetween (cover joins) x y) :
    IsConnected (_root_.Graph.pointSet u.graph u.drawing \ srcOuter) := by
  let Sset := P.src.skeletonSet \ srcOuter
  let Jset := J.seg \ srcOuter
  let Kset := _root_.Graph.pointSet
    (localGrid p s (localGridCount s epsilon)) segmentDrawing
  have hJinteriorConn : IsConnected J.interior :=
    (convex_openSegment J.1 J.2).isConnected
      ⟨midpoint ℝ J.1 J.2, midpoint_mem_openSegment J.1 J.2⟩
  have hJconn : IsConnected Jset := by
    apply hJinteriorConn.subset_closure
    · intro z hz
      exact ⟨openSegment_subset_segment ℝ _ _ hz, (hJgeom.interior_subset hz).2⟩
    · change J.seg \ srcOuter ⊆ closure (openSegment ℝ J.1 J.2)
      rw [closure_openSegment]
      exact sdiff_subset
  have hKconn : IsConnected Kset :=
    Schoenflies.Graph.IsDrawing.isConnected_pointSet
      (localGrid_isDrawing hs (one_le_localGridCount s epsilon))
      (localGrid_isTwoConnected hs (one_le_localGridCount s epsilon)).connected
  have hKmiss : Kset ⊆ srcOuterᶜ := by
    intro z hzK hzOuter
    have hzCover : z ∈ cover (localGridEdges p s (localGridCount s epsilon)) := by
      simpa only [Kset, localGrid_eq, pieceListGraph_pointSet] using hzK
    have hzWindow := cover_localGridEdges_subset_closedSquare hs
      (one_le_localGridCount s epsilon) hzCover
    exact (hwindow hzWindow).2 hzOuter
  have hcarrier : _root_.Graph.pointSet u.graph u.drawing \ srcOuter =
      ((Sset ∪ Jset) ∪ Kset) ∪ cover joins := by
    ext z
    rw [Set.mem_sdiff, Set.mem_union, Set.mem_union, Set.mem_union,
      Set.mem_sdiff, Set.mem_sdiff]
    constructor
    · rintro ⟨hzGraph, hzNotOuter⟩
      rw [u.graph_pointSet, w.graph_pointSet] at hzGraph
      rcases hzGraph with hzOld | hzJoin
      · rcases hzOld with hzOuter | hzRest
        · exact (hzNotOuter hzOuter).elim
        · rcases hzRest with hzCoreJ | hzGrid
          · rcases hzCoreJ with hzCore | hzJ
            · exact Or.inl (Or.inl (Or.inl ⟨by
                rw [P.skeletonSet_eq_sourceNonboundaryGraph_union]
                exact Or.inl hzCore, hzNotOuter⟩))
            · exact Or.inl (Or.inl (Or.inr ⟨hzJ, hzNotOuter⟩))
          · exact Or.inl (Or.inr (by
              simpa only [Kset, localGrid_eq, pieceListGraph_pointSet] using hzGrid))
      · exact Or.inr hzJoin
    · rintro (⟨⟨⟨hzSource, hzNotOuter⟩ | ⟨hzJ, hzNotOuter⟩⟩ | hzK⟩ | hzJoin)
      · refine ⟨?_, hzNotOuter⟩
        rw [P.skeletonSet_eq_sourceNonboundaryGraph_union] at hzSource
        rw [u.graph_pointSet, w.graph_pointSet]
        rcases hzSource with hzCore | hzOuter
        · exact Or.inl (Or.inr (Or.inl (Or.inl hzCore)))
        · exact Or.inl (Or.inl hzOuter)
      · exact ⟨by
          rw [u.graph_pointSet, w.graph_pointSet]
          exact Or.inl (Or.inr (Or.inl (Or.inr hzJ))), hzNotOuter⟩
      · exact ⟨by
          rw [u.graph_pointSet, w.graph_pointSet]
          exact Or.inl (Or.inr (Or.inr (by
            simpa only [Kset, localGrid_eq, pieceListGraph_pointSet] using hzK))), hKmiss hzK⟩
      · exact ⟨by rw [u.graph_pointSet]; exact Or.inr hzJoin,
          (hjoinsOpen hzJoin).2⟩
  have hA1K : A.1 ∈ Kset := by
    apply _root_.Graph.edgeArc_subset_pointSet hA
    rw [edgeArc_segmentDrawing]
    exact left_mem_segment ℝ _ _
  have hA1J : A.1 ∈ Jset :=
    ⟨hAJ (left_mem_segment ℝ _ _), hKmiss hA1K⟩
  have hJK : IsConnected (Jset ∪ Kset) :=
    IsConnected.union ⟨A.1, hA1J, hA1K⟩ hJconn hKconn
  have hJoinConn : IsConnected (cover joins) := hArc.isArc.isConnected
  have hSourceJoin : IsConnected (Sset ∪ cover joins) :=
    IsConnected.union ⟨y, hySource, hArc.right_mem⟩ hsource hJoinConn
  have hxJset : x ∈ Jset :=
    ⟨openSegment_subset_segment ℝ _ _ hxJ, (hJgeom.interior_subset hxJ).2⟩
  have hAll : IsConnected ((Sset ∪ cover joins) ∪ (Jset ∪ Kset)) :=
    IsConnected.union ⟨x, Or.inr hArc.left_mem, Or.inl hxJset⟩ hSourceJoin hJK
  rw [hcarrier]
  convert hAll using 1
  ac_rfl

/-- The joined construction is a complete source extension. -/
theorem isSourceExtension (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hjoins : ∀ R ∈ joins, R.Nondeg)
    (hjoinsOpen : cover joins ⊆ srcDom \ srcOuter)
    (hOldTwo : w.graph.IsTwoConnected)
    {x y : Plane} (hxy : x ≠ y) (hxEnd : x ∈ endSet joins)
    (hyEnd : y ∈ endSet joins) (hxOld : x ∈ _root_.Graph.pointSet w.graph w.drawing)
    (hyOld : y ∈ _root_.Graph.pointSet w.graph w.drawing)
    (hArc : IsArcBetween (cover joins) x y)
    (hconnected : IsConnected
      (_root_.Graph.pointSet u.graph u.drawing \ srcOuter)) :
    IsSourceExtension P.src srcOuter srcDom u.graph u.drawing where
  finite := u.graph_finite
  isDrawing := u.graph_isDrawing hs hJ hJgeom hwindow hjoins hjoinsOpen
  isTwoConnected := u.graph_isTwoConnected_of_join hs hJ hJgeom hwindow
    hjoins hjoinsOpen hOldTwo hxy hxEnd hyEnd hxOld hyOld hArc
  vertexSet_subset :=
    (u.source_isPlaneSubdivisionExtension hs hJ hJgeom hwindow hjoins hjoinsOpen)
      |>.vertexSet_subset
  skeletonSet_subset :=
    (u.source_isPlaneSubdivisionExtension hs hJ hJgeom hwindow hjoins hjoinsOpen)
      |>.pointSet_subset
  edge_subset := by
    intro e he f hf hmeet
    exact u.graph_edge_subset hs hJ hJgeom hwindow hjoins hjoinsOpen he hf hmeet
  pointSet_subset := u.graph_pointSet_subset hs hJgeom hwindow hjoinsOpen
  edge_dichotomy := by
    intro e he
    exact u.graph_edge_dichotomy hs hJ hJgeom hwindow hjoins hjoinsOpen he
  isConnected := hconnected

end JoinedCrosscutOverlayRelabeling

end SourceNonboundarySegmentCover

/-- The complete output of the boundary-crosscut joining construction. -/
structure JoinedLocalGridSourceExtensionData
    {F : γ} {A : Piece} (r : RefinedSourceFaceCrosscutData P F A)
    (p : Plane) (s epsilon : ℝ) where
  oldOverlay : RefinedCrosscutOverlayData r p s epsilon
  joins : List Piece
  joinedRelabeling :
    SourceNonboundarySegmentCover.JoinedCrosscutOverlayRelabeling
      oldOverlay.relabeling joins
  isSourceExtension :
    IsSourceExtension r.subdivision.pair.src srcOuter srcDom
      joinedRelabeling.graph joinedRelabeling.drawing
  localGrid_subset :
    _root_.Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing ⊆
      _root_.Graph.pointSet joinedRelabeling.graph joinedRelabeling.drawing

/-- Construct the manuscript's final polygonal component-joining ear.  A midpoint of the open
crosscut and a point of the connected old nonboundary carrier lie in the same open connected
source domain, so polygonal connectedness supplies a simple joining arc.  Re-overlaying its
segments and attaching its exact trace gives a complete local-grid source extension even when
both crosscut endpoints lie on the wild outer curve. -/
theorem RefinedCrosscutOverlayData.exists_joinedLocalGridSourceExtensionData
    [Infinite γ] {F : γ} {A : Piece} {p : Plane} {s epsilon : ℝ}
    {r : RefinedSourceFaceCrosscutData P F A}
    (o : RefinedCrosscutOverlayData r p s epsilon)
    (hs : 0 < s) (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hopen : IsOpen (srcDom \ srcOuter))
    (hconn : IsPreconnected (srcDom \ srcOuter))
    (hsource : IsConnected r.subdivision.pair.src.nonboundary)
    (hA : A ∈ E(localGrid p s (localGridCount s epsilon))) :
    Nonempty (JoinedLocalGridSourceExtensionData r p s epsilon) := by
  let d := r.crosscutData
  let x : Plane := midpoint ℝ d.crosscut.1 d.crosscut.2
  have hxJ : x ∈ d.crosscut.interior := midpoint_mem_openSegment _ _
  have hxOpen : x ∈ srcDom \ srcOuter := r.geometry.interior_subset hxJ
  obtain ⟨y, hyNonboundary⟩ := hsource.nonempty
  have hySource : y ∈ r.subdivision.pair.src.skeletonSet \ srcOuter := by
    rwa [r.subdivision.pair.src_nonboundary_eq] at hyNonboundary
  have hyOpen : y ∈ srcDom \ srcOuter :=
    ⟨r.subdivision.pair.src_isWeaklyAdmissible.skeletonSet_subset hySource.1,
      hySource.2⟩
  have hxy : x ≠ y := by
    intro hxy
    have hxFace : x ∈ P.src.cell F := r.crosscutData.interior_subset_face hxJ
    have hyOldSource : y ∈ P.src.skeletonSet := by
      rw [← r.subdivision.skeletonSet_eq]
      exact hySource.1
    exact Set.disjoint_left.1
      (P.src.disjoint_cell_skeletonSet P.src_isCellDecomposition
        r.crosscutData.face_mem) hxFace (hxy ▸ hyOldSource)
  obtain ⟨vs, hvs, hhead, hlast, hpolyOpen, hpolyArc⟩ :=
    exists_simple_poly_of_isPreconnected hopen hconn hxOpen hyOpen hxy
  let joins := segsOf vs
  have hxPoly : x ∈ poly vs := hpolyArc.left_mem
  have hyPoly : y ∈ poly vs := hpolyArc.right_mem
  have hcover : Schoenflies.cover joins = poly vs :=
    cover_segsOf_eq hxPoly hyPoly hxy
  have hjoins : ∀ R ∈ joins, R.Nondeg := segsOf_nondeg vs
  have hjoinsOpen : Schoenflies.cover joins ⊆ srcDom \ srcOuter := by
    rw [hcover]
    exact hpolyOpen
  have hjoinArc : IsArcBetween (Schoenflies.cover joins) x y := by
    rw [hcover]
    exact hpolyArc
  have hHeadLastNe : vs.head hvs ≠ vs.getLast hvs := by
    rw [hhead, hlast]
    exact hxy
  obtain ⟨hheadEnd, hlastEnd⟩ :=
    head_getLast_mem_endSet_segsOf hvs hHeadLastNe
  have hxEnd : x ∈ endSet joins := by
    rw [← hhead]
    exact hheadEnd
  have hyEnd : y ∈ endSet joins := by
    rw [← hlast]
    exact hlastEnd
  obtain ⟨u⟩ := o.relabeling.exists_joinedRelabeling joins
  have hxOld : x ∈ _root_.Graph.pointSet o.relabeling.graph o.relabeling.drawing := by
    rw [o.relabeling.graph_pointSet]
    exact Or.inr (Or.inl (Or.inr
      (openSegment_subset_segment ℝ _ _ hxJ)))
  have hyOld : y ∈ _root_.Graph.pointSet o.relabeling.graph o.relabeling.drawing :=
    o.relabeling.sourceSkeleton_subset_graph hySource.1
  have hsource' : IsConnected
      (r.subdivision.pair.src.skeletonSet \ srcOuter) := by
    rwa [r.subdivision.pair.src_nonboundary_eq] at hsource
  have hconnected : IsConnected
      (_root_.Graph.pointSet u.graph u.drawing \ srcOuter) :=
    u.graph_isConnected_diff_of_join hs r.geometry hwindow hsource'
      hjoinsOpen hA r.crosscutData.grid_subset hxJ hySource hjoinArc
  exact ⟨{
    oldOverlay := o
    joins := joins
    joinedRelabeling := u
    isSourceExtension :=
      u.isSourceExtension hs r.crosscutData.nondeg r.geometry hwindow
        hjoins hjoinsOpen o.isTwoConnected hxy hxEnd hyEnd hxOld hyOld
        hjoinArc hconnected
    localGrid_subset := o.localGrid_subset.trans (by
      rw [u.graph_pointSet]
      exact subset_union_left)
  }⟩

/-- Complete the boundary-touching local-grid attachment starting only from a bounded source
face and a grid edge whose relative interior lies on a line through that face.  The preliminary
matched subdivision preserves the old source carrier, so connectedness of the original
nonboundary source graph is exactly the connectedness needed by the polygonal joining step. -/
theorem GeneratedPair.exists_joinedLocalGridSourceExtensionData
    [Infinite γ] {F : γ} {A : Piece} {p : Plane} {s epsilon : ℝ}
    (hF : F ∈ P.str.faces) (hFbdd : Bornology.IsBounded (P.src.cell F))
    {a b y : Plane} (hab : a ≠ b)
    (hAline : A.interior ⊆ Plane.line a b ∩ P.src.cell F)
    (hy : y ∈ A.interior)
    (hs : 0 < s) (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hopen : IsOpen (srcDom \ srcOuter))
    (hconn : IsPreconnected (srcDom \ srcOuter))
    (hsource : IsConnected P.src.nonboundary)
    (hA : A ∈ E(localGrid p s (localGridCount s epsilon))) :
    Nonempty (Σ r : RefinedSourceFaceCrosscutData P F A,
      JoinedLocalGridSourceExtensionData r p s epsilon) := by
  obtain ⟨⟨r, o⟩⟩ := P.exists_refinedCrosscutOverlayData
    hF hFbdd hab hAline hy hs hwindow hA
  have hrsource : IsConnected r.subdivision.pair.src.nonboundary := by
    rw [r.subdivision.pair.src_nonboundary_eq, r.subdivision.skeletonSet_eq,
      ← P.src_nonboundary_eq]
    exact hsource
  obtain ⟨j⟩ := o.exists_joinedLocalGridSourceExtensionData
    hs hwindow hopen hconn hrsource hA
  exact ⟨⟨r, j⟩⟩

/-- In the actual Schönflies source domain, the hypotheses needed to draw the final joining
arc are automatic consequences of Jordan separation: the closed domain minus its boundary is
the connected open inside region. -/
theorem GeneratedPair.exists_joinedLocalGridSourceExtensionData_inside
    [Infinite γ] {C : Set Plane}
    {P : GeneratedPair S₀ C (C ∪ inside C) tgtOuter tgtDom}
    {F : γ} {A : Piece} {p : Plane} {s epsilon : ℝ}
    (hC : IsSeparating C)
    (hF : F ∈ P.str.faces) (hFbdd : Bornology.IsBounded (P.src.cell F))
    {a b y : Plane} (hab : a ≠ b)
    (hAline : A.interior ⊆ Plane.line a b ∩ P.src.cell F)
    (hy : y ∈ A.interior)
    (hs : 0 < s) (hwindow : Plane.closedSquare p s ⊆ (C ∪ inside C) \ C)
    (hsource : IsConnected P.src.nonboundary)
    (hA : A ∈ E(localGrid p s (localGridCount s epsilon))) :
    Nonempty (Σ r : RefinedSourceFaceCrosscutData P F A,
      JoinedLocalGridSourceExtensionData r p s epsilon) := by
  apply P.exists_joinedLocalGridSourceExtensionData hF hFbdd hab hAline hy
    hs hwindow
  · rw [union_inside_sdiff]
    exact hC.isOpen_inside
  · rw [union_inside_sdiff]
    exact hC.isConnected_inside.isPreconnected
  · exact hsource
  · exact hA

/-- Every point in the relative interior of a horizontal grid edge has the row's fixed second
coordinate. -/
theorem gridHEdge_interior_snd {xc yc : ℕ → ℝ} {i j : ℕ} {z : Plane}
    (hz : z ∈ (gridHEdge xc yc i j).interior) : z 1 = yc j := by
  change z ∈ openSegment ℝ (gridPt xc yc i j) (gridPt xc yc (i + 1) j) at hz
  rw [openSegment_eq_image_lineMap] at hz
  obtain ⟨t, -, rfl⟩ := hz
  simp [AffineMap.lineMap_apply, gridPt]

/-- The relative interiors of a local grid's bottom and top leftmost edges are disjoint. -/
theorem localGrid_horizontal_extremes_interior_disjoint
    {p : Plane} {s : ℝ} {k : ℕ} (hs : 0 < s) (hk : 1 ≤ k) :
    Disjoint
      (gridHEdge (localGridX p s k) (localGridY p s k) 0 0).interior
      (gridHEdge (localGridX p s k) (localGridY p s k) 0 k).interior := by
  rw [Set.disjoint_left]
  intro z hzBottom hzTop
  have hzBottomCoord := gridHEdge_interior_snd hzBottom
  have hzTopCoord := gridHEdge_interior_snd hzTop
  have hrows : localGridY p s k 0 ≠ localGridY p s k k :=
    ne_of_lt ((localGridY_strictMono hs hk) (by omega))
  exact hrows (hzBottomCoord.symm.trans hzTopCoord)

/-- If the complete source/grid intersection has at most one point, at least one of two
opposite horizontal grid edges has relative interior disjoint from the source skeleton. -/
theorem GeneratedPair.exists_localGridEdge_interior_disjoint_of_common_subsingleton
    {p : Plane} {s epsilon : ℝ} (hs : 0 < s)
    (hcommon :
      (P.src.skeletonSet ∩
        _root_.Graph.pointSet (localGrid p s (localGridCount s epsilon))
          segmentDrawing).Subsingleton) :
    ∃ A ∈ E(localGrid p s (localGridCount s epsilon)),
      Disjoint A.interior P.src.skeletonSet := by
  classical
  let k := localGridCount s epsilon
  let A₀ := gridHEdge (localGridX p s k) (localGridY p s k) 0 0
  let A₁ := gridHEdge (localGridX p s k) (localGridY p s k) 0 k
  have hk : 1 ≤ k := one_le_localGridCount s epsilon
  have hA₀List : A₀ ∈ localGridEdges p s k := by
    change A₀ ∈ gridEdges (localGridX p s k) (localGridY p s k) k k
    exact gridHEdge_mem_gridEdges (by omega) (Nat.zero_le k) hk
  have hA₁List : A₁ ∈ localGridEdges p s k := by
    change A₁ ∈ gridEdges (localGridX p s k) (localGridY p s k) k k
    exact gridHEdge_mem_gridEdges (by omega) (le_refl k) hk
  have hA₀ : A₀ ∈ E(localGrid p s k) := by
    simpa only [localGrid_eq, pieceListGraph_mem_edgeSet] using hA₀List
  have hA₁ : A₁ ∈ E(localGrid p s k) := by
    simpa only [localGrid_eq, pieceListGraph_mem_edgeSet] using hA₁List
  by_cases hdisj₀ : Disjoint A₀.interior P.src.skeletonSet
  · exact ⟨A₀, hA₀, hdisj₀⟩
  · have hdisj₁ : Disjoint A₁.interior P.src.skeletonSet := by
      by_contra hnot
      rw [Set.disjoint_left] at hdisj₀ hnot
      push Not at hdisj₀ hnot
      obtain ⟨z₀, hz₀Int, hz₀Source⟩ := hdisj₀
      obtain ⟨z₁, hz₁Int, hz₁Source⟩ := hnot
      have hz₀Grid : z₀ ∈ _root_.Graph.pointSet (localGrid p s k) segmentDrawing := by
        rw [localGrid_eq, pieceListGraph_pointSet]
        exact mem_cover_iff.2 ⟨A₀, hA₀List,
          openSegment_subset_segment ℝ _ _ hz₀Int⟩
      have hz₁Grid : z₁ ∈ _root_.Graph.pointSet (localGrid p s k) segmentDrawing := by
        rw [localGrid_eq, pieceListGraph_pointSet]
        exact mem_cover_iff.2 ⟨A₁, hA₁List,
          openSegment_subset_segment ℝ _ _ hz₁Int⟩
      have hzEq : z₀ = z₁ :=
        hcommon ⟨hz₀Source, hz₀Grid⟩ ⟨hz₁Source, hz₁Grid⟩
      exact Set.disjoint_left.1
        (localGrid_horizontal_extremes_interior_disjoint hs hk)
        hz₀Int (hzEq ▸ hz₁Int)
    exact ⟨A₁, hA₁, hdisj₁⟩

/-- In the two-common-point branch, retaining those points explicitly in the raw source/grid
overlay gives the complete local-grid source extension directly. -/
theorem GeneratedPair.exists_localGridSourceExtensionData_of_common_not_subsingleton
    [Infinite γ] {p : Plane} {s epsilon : ℝ}
    (hs : 0 < s) (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hsource : IsConnected P.src.nonboundary)
    (hcommon : ¬(P.src.skeletonSet ∩
      _root_.Graph.pointSet (localGrid p s (localGridCount s epsilon))
        segmentDrawing).Subsingleton) :
    Nonempty (LocalGridSourceExtensionData P p s epsilon) := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.mp hcommon
  obtain ⟨Q⟩ := P.exists_sourceNonboundarySegmentCover
  obtain ⟨w⟩ := Q.exists_localOverlayRelabeling p s epsilon [a, b]
  have commonVertex : ∀ {x : Plane}, x ∈ [a, b] →
      x ∈ P.src.skeletonSet →
      x ∈ _root_.Graph.pointSet
        (localGrid p s (localGridCount s epsilon)) segmentDrawing →
      x ∈ V(w.graph) := by
    intro x hxList hxSource hxGrid
    have hxCover : x ∈ cover (localGridEdges p s (localGridCount s epsilon)) := by
      simpa only [localGrid_eq, pieceListGraph_pointSet] using hxGrid
    have hxWindow : x ∈ Plane.closedSquare p s :=
      SourceNonboundarySegmentCover.cover_localGridEdges_subset_closedSquare hs
        (one_le_localGridCount s epsilon) hxCover
    have hxNotOuter : x ∉ srcOuter := (hwindow hxWindow).2
    have hxCore : x ∈
        _root_.Graph.pointSet P.sourceNonboundaryGraph P.src.drawing := by
      rw [P.skeletonSet_eq_sourceNonboundaryGraph_union] at hxSource
      exact hxSource.resolve_right hxNotOuter
    change x ∈ V(w.outerGraph.union w.innerGraph)
    rw [_root_.Graph.vertexSet_union]
    refine Or.inr ?_
    rw [_root_.Graph.vertexSet_relabelEdges]
    change x ∈ V(overlayGraph (Q.localPieces p s epsilon)
      (attachPoints (Q.localPieces p s epsilon)
        ([a, b] ++ P.sourceNonboundaryGraph.vertexFinset.toList)))
    apply overlayGraph_mem_vertexSet_of_mem_cover (Q.localPieces_nondeg hs)
    · exact mem_attachPoints_of_mem (List.mem_append_left _ hxList)
    · change x ∈ cover (Q.pieces ++
        localGridEdges p s (localGridCount s epsilon))
      rw [cover_append, Q.cover_eq]
      exact Or.inl hxCore
  have haV : a ∈ V(w.graph) := commonVertex (by simp) ha.1 ha.2
  have hbV : b ∈ V(w.graph) := commonVertex (by simp) hb.1 hb.2
  exact ⟨{
    graph := w.graph
    drawing := w.drawing
    isSourceExtension :=
      w.isSourceExtension_of_source_connected_two_common hs hwindow hsource
        hab haV hbV ha.1 hb.1 ha.2 hb.2
    localGrid_subset := w.localGrid_subset_graph
  }⟩

/-- A raw grid edge whose open segment misses the current source skeleton lies in one bounded
source face.  Thus it supplies all of the face-selection data required by the auxiliary
crosscut and joining construction. -/
theorem GeneratedPair.exists_joinedLocalGridSourceExtensionData_of_disjoint_edge
    [Infinite γ] {C : Set Plane}
    {P : GeneratedPair S₀ C (C ∪ inside C) tgtOuter tgtDom}
    {A : Piece} {p : Plane} {s epsilon : ℝ}
    (hC : IsSeparating C)
    (hs : 0 < s) (hwindow : Plane.closedSquare p s ⊆ (C ∪ inside C) \ C)
    (hsource : IsConnected P.src.nonboundary)
    (hA : A ∈ E(localGrid p s (localGridCount s epsilon)))
    (hdisj : Disjoint A.interior P.src.skeletonSet) :
    Nonempty (Σ F : γ, Σ r : RefinedSourceFaceCrosscutData P F A,
      JoinedLocalGridSourceExtensionData r p s epsilon) := by
  have hAList : A ∈ localGridEdges p s (localGridCount s epsilon) := by
    simpa only [localGrid_eq, pieceListGraph_mem_edgeSet] using hA
  have hAne : A.Nondeg :=
    localGridEdges_nondeg hs (one_le_localGridCount s epsilon) A hAList
  have hADom : A.interior ⊆ C ∪ inside C := by
    intro z hz
    exact (hwindow (SourceNonboundarySegmentCover.cover_localGridEdges_subset_closedSquare hs
      (one_le_localGridCount s epsilon)
      (mem_cover_iff.2 ⟨A, hAList, openSegment_subset_segment ℝ _ _ hz⟩))).1
  obtain ⟨F, hF, hAF, -⟩ :=
    P.src_isCellDecomposition.exists_unique_face_subset_cell
      (P.src_isCellDecomposition.cellsAbsorb P.src_isFaceJordan)
      (convex_openSegment A.1 A.2).isPreconnected
      ⟨midpoint ℝ A.1 A.2, midpoint_mem_openSegment A.1 A.2⟩
      hADom hdisj
  have hAline : A.interior ⊆ Plane.line A.1 A.2 ∩ P.src.cell F := by
    intro z hz
    refine ⟨?_, hAF hz⟩
    change z ∈ openSegment ℝ A.1 A.2 at hz
    rw [openSegment_eq_image_lineMap] at hz
    obtain ⟨t, -, rfl⟩ := hz
    exact Plane.lineMap_mem_line A.1 A.2 t
  obtain ⟨⟨r, j⟩⟩ := P.exists_joinedLocalGridSourceExtensionData_inside
    hC hF (P.src_isFaceJordan.isBounded hF) hAne hAline
      (midpoint_mem_openSegment A.1 A.2) hs hwindow hsource hA
  exact ⟨⟨F, r, j⟩⟩

/-- The at-most-one-common-point branch automatically supplies a skeleton-disjoint grid edge,
so the completed face-crosscut and joining construction applies without further choices. -/
theorem GeneratedPair.exists_joinedLocalGridSourceExtensionData_of_common_subsingleton
    [Infinite γ] {C : Set Plane}
    {P : GeneratedPair S₀ C (C ∪ inside C) tgtOuter tgtDom}
    {p : Plane} {s epsilon : ℝ}
    (hC : IsSeparating C)
    (hs : 0 < s) (hwindow : Plane.closedSquare p s ⊆ (C ∪ inside C) \ C)
    (hsource : IsConnected P.src.nonboundary)
    (hcommon :
      (P.src.skeletonSet ∩
        _root_.Graph.pointSet (localGrid p s (localGridCount s epsilon))
          segmentDrawing).Subsingleton) :
    Nonempty (Σ F : γ, Σ A : Piece,
      Σ r : RefinedSourceFaceCrosscutData P F A,
        JoinedLocalGridSourceExtensionData r p s epsilon) := by
  obtain ⟨A, hA, hdisj⟩ :=
    P.exists_localGridEdge_interior_disjoint_of_common_subsingleton hs hcommon
  obtain ⟨⟨F, r, j⟩⟩ :=
    P.exists_joinedLocalGridSourceExtensionData_of_disjoint_edge
      hC hs hwindow hsource hA hdisj
  exact ⟨⟨F, A, r, j⟩⟩

/-- Exhaustive local-grid attachment.  With two distinct source/grid intersection points the
raw overlay extends the current pair directly.  Otherwise a raw grid edge misses the skeleton
in its relative interior, and a matched endpoint subdivision followed by the crosscut and
polygonal joining ears produces the extension. -/
theorem GeneratedPair.exists_localGridSourceExtensionData_cases
    [Infinite γ] {C : Set Plane}
    {P : GeneratedPair S₀ C (C ∪ inside C) tgtOuter tgtDom}
    {p : Plane} {s epsilon : ℝ}
    (hC : IsSeparating C)
    (hs : 0 < s) (hwindow : Plane.closedSquare p s ⊆ (C ∪ inside C) \ C)
    (hsource : IsConnected P.src.nonboundary) :
    Nonempty (LocalGridSourceExtensionData P p s epsilon) ∨
      Nonempty (Σ F : γ, Σ A : Piece,
        Σ r : RefinedSourceFaceCrosscutData P F A,
          JoinedLocalGridSourceExtensionData r p s epsilon) := by
  classical
  by_cases hcommon :
      (P.src.skeletonSet ∩
        _root_.Graph.pointSet (localGrid p s (localGridCount s epsilon))
          segmentDrawing).Subsingleton
  · exact Or.inr
      (P.exists_joinedLocalGridSourceExtensionData_of_common_subsingleton
        hC hs hwindow hsource hcommon)
  · exact Or.inl
      (P.exists_localGridSourceExtensionData_of_common_not_subsingleton
        hs hwindow hsource hcommon)

namespace GeneratedPair.SubdivideSetData

/-- A matched finite source-skeleton subdivision is already a stage transition. -/
theorem stageTransition {s : Set Plane} (r : GeneratedPair.SubdivideSetData P s) :
    StageTransition r.pair P r.parent where
  refines_src := r.refines_src
  refines_tgt := r.refines_tgt
  sourceSkeletonSet_subset := by
    rw [r.skeletonSet_eq]
  homeo_eqOn := r.homeo_eqOn

end GeneratedPair.SubdivideSetData

/-- The uniform stage-level output of local-grid attachment, after running forward finite
transfer.  Both geometric branches now return one generated refinement of the original pair,
with admissibility restored and the complete raw local grid in its source skeleton. -/
structure LocalGridForwardStageData {C : Set Plane}
    (P : GeneratedPair S₀ C (C ∪ inside C) tgtOuter tgtDom)
    (p : Plane) (s epsilon : ℝ) where
  pair : GeneratedPair S₀ C (C ∪ inside C) tgtOuter tgtDom
  parent : γ → γ
  transition : StageTransition pair P parent
  src_isAdmissible : pair.src.IsAdmissible C (C ∪ inside C)
  tgt_isAdmissible : pair.tgt.IsAdmissible tgtOuter tgtDom
  localGrid_subset :
    _root_.Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing ⊆
      pair.src.skeletonSet

/-- **Local-grid forward successor.** The source/grid intersection dichotomy,
the auxiliary face crosscut, endpoint subdivisions, polygonal joining ear, and forward finite
transfer are all internal. -/
theorem GeneratedPair.exists_localGridForwardStageData
    [Infinite γ] {C : Set Plane}
    {P : GeneratedPair S₀ C (C ∪ inside C) tgtOuter tgtDom}
    {p : Plane} {s epsilon : ℝ}
    (hC : IsSeparating C)
    (hs : 0 < s) (hwindow : Plane.closedSquare p s ⊆ (C ∪ inside C) \ C)
    (hsource : IsConnected P.src.nonboundary) :
    Nonempty (LocalGridForwardStageData P p s epsilon) := by
  rcases P.exists_localGridSourceExtensionData_cases hC hs hwindow hsource with
    hdirect | hrefined
  · obtain ⟨d⟩ := hdirect
    obtain ⟨T, par, hT⟩ :=
      finite_transfer_toward_square d.isSourceExtension
    exact ⟨{
      pair := T
      parent := par
      transition := hT.stageTransition
      src_isAdmissible := hT.src_isAdmissible
      tgt_isAdmissible := hT.tgt_isAdmissible
      localGrid_subset := by
        rw [hT.skeletonSet_eq]
        exact d.localGrid_subset
    }⟩
  · obtain ⟨⟨F, A, r, j⟩⟩ := hrefined
    obtain ⟨T, par, hT⟩ :=
      finite_transfer_toward_square j.isSourceExtension
    exact ⟨{
      pair := T
      parent := r.subdivision.parent ∘ par
      transition := hT.stageTransition.trans r.subdivision.stageTransition
      src_isAdmissible := hT.src_isAdmissible
      tgt_isAdmissible := hT.tgt_isAdmissible
      localGrid_subset := by
        rw [hT.skeletonSet_eq]
        exact j.localGrid_subset
    }⟩

end Schoenflies

end

-- Schoenflies.QuantitativeForwardStages
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/





/-!
# Quantitative forward local-grid stages

The local-grid attachment supplies a complete raw grid in the source skeleton.
This module turns that containment into the pointwise source-star estimate used by
`prop:shrinking-stars`, and records that the target face mesh from the preceding reverse stage
survives the forward refinement.
-/

open Metric Set

namespace Schoenflies

variable {γ : Type*} [Nonempty γ] {S₀ : CellStructure γ} {C : Set Plane}
  {P : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1)}

/-- The frame of a positive local-grid square is contained in its raw grid carrier. -/
theorem localGrid_frame_subset {p : Plane} {s : ℝ} {k : ℕ}
    (hs : 0 < s) (hk : 1 ≤ k) :
    Plane.closedSquare p s \ Plane.openSquare p s ⊆
      cover (localGridEdges p s k) := by
  intro z hz
  have hclosed := hz.1
  rw [Plane.closedSquare_eq_inter] at hclosed
  have hopen := hz.2
  rw [Plane.openSquare_eq_inter] at hopen
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq] at hclosed
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, not_and_or, not_lt] at hopen
  rcases hopen with hX | hY
  · rcases hX with hleft | hright
    · exact mem_cover_of_coord_eq hs hk (Nat.zero_le k) hz.1 (by
        rw [localGridX_zero]
        linarith [hclosed.1.1])
    · exact mem_cover_of_coord_eq hs hk (le_refl k) hz.1 (by
        rw [localGridX_last hk]
        linarith [hclosed.1.2])
  · rcases hY with hbottom | htop
    · exact mem_cover_of_coord_eq' hs hk (Nat.zero_le k) hz.1 (by
        rw [localGridY_zero]
        linarith [hclosed.2.1])
    · exact mem_cover_of_coord_eq' hs hk (le_refl k) hz.1 (by
        rw [localGridY_last hk]
        linarith [hclosed.2.2])

namespace LocalGridForwardStageData

variable {p : Plane} {s epsilon : ℝ}
  (w : LocalGridForwardStageData P p s epsilon)

/-- Every new source face incident with a point in the open grid window stays inside that
window.  Its connected open cell cannot cross the grid's outer frame, which is now part of the
source skeleton. -/
theorem face_subset_openSquare (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ (C ∪ inside C) \ C)
    {x : Plane} (hx : x ∈ Plane.openSquare p s)
    {F : γ} (hF : F ∈ w.pair.str.faces)
    (hsub : w.pair.str.sub (w.pair.src.carrier x) F) :
    w.pair.src.cell F ⊆ Plane.openSquare p s := by
  have hxClosed : x ∈ Plane.closedSquare p s := by
    change Plane.supDist x p ≤ s
    exact hx.le
  have hxDom : x ∈ C ∪ inside C := (hwindow hxClosed).1
  have hxCell : x ∈ w.pair.src.cell (w.pair.src.carrier x) :=
    w.pair.src_isCellDecomposition.mem_cell_carrier hxDom
  have hxClosure : x ∈ closure (w.pair.src.cell F) :=
    w.pair.src_isCellDecomposition.mem_closure_face
      (w.pair.src_isCellDecomposition.mem_cells_carrier hxDom) hF hsub hxCell
  obtain ⟨ρ, hρ, hball⟩ :=
    Metric.isOpen_iff.1 (Plane.isOpen_openSquare p s) x hx
  obtain ⟨y, hyFace, hyDist⟩ := Metric.mem_closure_iff.1 hxClosure ρ hρ
  have hyOpen : y ∈ Plane.openSquare p s := hball (by
    rw [mem_ball, dist_comm]
    exact hyDist)
  have hfrontier : frontier (Plane.openSquare p s) ⊆ w.pair.src.skeletonSet := by
    intro z hz
    apply w.localGrid_subset
    rw [localGrid_eq, pieceListGraph_pointSet]
    exact localGrid_frame_subset hs (one_le_localGridCount s epsilon)
      (frontier_openSquare_subset p s hz)
  exact subset_of_isPreconnected_of_frontier_disjoint
    (Plane.isOpen_openSquare p s)
    (w.pair.src_isFaceJordan.isConnected hF).isPreconnected
    ((w.pair.src.disjoint_cell_skeletonSet
      w.pair.src_isCellDecomposition hF).mono_right hfrontier)
    ⟨y, hyFace, hyOpen⟩

/-- Every source face incident with a point in the open window has closed diameter at most the
chosen local-grid mesh bound. -/
theorem diam_closure_face_le (hs : 0 < s) (hepsilon : 0 < epsilon)
    (hwindow : Plane.closedSquare p s ⊆ (C ∪ inside C) \ C)
    {x : Plane} (hx : x ∈ Plane.openSquare p s)
    {F : γ} (hF : F ∈ w.pair.str.faces)
    (hsub : w.pair.str.sub (w.pair.src.carrier x) F) :
    diam (closure (w.pair.src.cell F)) ≤ epsilon := by
  rw [Metric.diam_closure]
  apply Metric.diam_le_of_forall_dist_le hepsilon.le
  intro y hy z hz
  apply le_of_lt
  refine lt_trans ?_ (localGridCount_spec (s := s) hepsilon)
  apply dist_lt_of_avoiding_localGrid (p := p) hs
    (one_le_localGridCount s epsilon)
    (w.pair.src_isFaceJordan.isConnected hF).isPreconnected
    ((w.face_subset_openSquare hs hwindow hx hF hsub).trans fun q hq => by
      change Plane.supDist q p ≤ s
      exact hq.le)
  · intro q hq hqGrid
    exact Set.disjoint_left.1
      (w.pair.src.disjoint_cell_skeletonSet
        w.pair.src_isCellDecomposition hF) hq
      (w.localGrid_subset (by
        rw [localGrid_eq, pieceListGraph_pointSet]
        exact hqGrid))
  · exact hy
  · exact hz

/-- **`lem:grid-star-estimate`.** At a point in the open grid window, the new source star has
diameter at most twice the selected mesh bound. -/
theorem diam_sourceStar_le (hC : IsSeparating C)
    (hs : 0 < s) (hepsilon : 0 < epsilon)
    (hwindow : Plane.closedSquare p s ⊆ (C ∪ inside C) \ C)
    {x : Plane} (hx : x ∈ Plane.openSquare p s) :
    diam (w.pair.src.star (w.pair.src.carrier x)) ≤ 2 * epsilon := by
  have hxClosed : x ∈ Plane.closedSquare p s := by
    change Plane.supDist x p ≤ s
    exact hx.le
  have hxDom : x ∈ C ∪ inside C := (hwindow hxClosed).1
  exact w.pair.src_isCellDecomposition.diam_star_le
    w.pair.str_combInvariants (isBounded_union_inside hC)
    (w.pair.src_isCellDecomposition.mem_cells_carrier hxDom)
    (fun F hF hsub => w.diam_closure_face_le hs hepsilon hwindow hx hF hsub)

omit [Nonempty γ] in
/-- A target face-mesh estimate survives the forward local-grid stage. -/
theorem targetFaceMesh {bound : ℝ} (hmesh : TargetFaceMesh P bound) :
    TargetFaceMesh w.pair bound :=
  hmesh.refine w.transition.refines_tgt

end LocalGridForwardStageData

omit [Nonempty γ] in
/-- The window used by quantitative refinement automatically satisfies every geometric
hypothesis of the local-grid forward constructor. -/
theorem GeneratedPair.exists_localGridForwardStageData_window [Infinite γ]
    (P : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1))
    (hC : IsSeparating C) {p : Plane} (hp : p ∈ inside C)
    {windowEpsilon meshEpsilon : ℝ}
    (hwindowEpsilon : 0 < windowEpsilon) (_hmeshEpsilon : 0 < meshEpsilon)
    (hsource : IsConnected P.src.nonboundary) :
    Nonempty (LocalGridForwardStageData P p
      (windowRadius C windowEpsilon p) meshEpsilon) := by
  have hpC : p ∉ C := fun hpC => inside_subset_compl hp hpC
  have hs : 0 < windowRadius C windowEpsilon p :=
    windowRadius_pos hC.isJordanCurve.isCompact
      hC.isJordanCurve.nonempty hpC
  have hwindow : window C windowEpsilon p ⊆ (C ∪ inside C) \ C := by
    intro x hx
    have hxInside := window_subset_inside hC.isJordanCurve.isCompact
      hC.isJordanCurve.nonempty hC hp hwindowEpsilon hx
    exact ⟨Or.inr hxInside, inside_subset_compl hxInside⟩
  exact P.exists_localGridForwardStageData hC hs hwindow hsource

/-- One quantitative forward successor: the local-grid refinement together with
the target face-mesh estimate inherited from the preceding reverse stage. -/
structure QuantitativeForwardStage
    (P : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1))
    (p : Plane) (windowEpsilon meshEpsilon targetBound : ℝ) where
  forward : LocalGridForwardStageData P p
    (windowRadius C windowEpsilon p) meshEpsilon
  targetFaceMesh : TargetFaceMesh forward.pair targetBound

namespace QuantitativeForwardStage

variable {p : Plane} {windowEpsilon meshEpsilon targetBound : ℝ}
  (w : QuantitativeForwardStage P p windowEpsilon meshEpsilon targetBound)

/-- The generated pair at the forward successor. -/
abbrev pair : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1) :=
  w.forward.pair

/-- The shared parent map to the preceding stage. -/
abbrev parent : γ → γ := w.forward.parent

omit [Nonempty γ] in
/-- The forward successor exposes the common transition interface. -/
theorem transition : StageTransition w.pair P w.parent := w.forward.transition

/-- The local-grid estimate in the window form used by `prop:shrinking-stars`. -/
theorem diam_sourceStar_le (hC : IsSeparating C)
    (hp : p ∈ inside C)
    (hwindowEpsilon : 0 < windowEpsilon) (hmeshEpsilon : 0 < meshEpsilon)
    {x : Plane} (hx : x ∈ openWindow C windowEpsilon p) :
    diam (w.pair.src.star (w.pair.src.carrier x)) ≤ 2 * meshEpsilon := by
  have hwindow : window C windowEpsilon p ⊆ (C ∪ inside C) \ C := by
    intro z hz
    have hzInside := window_subset_inside hC.isJordanCurve.isCompact
      hC.isJordanCurve.nonempty hC hp hwindowEpsilon hz
    exact ⟨Or.inr hzInside, inside_subset_compl hzInside⟩
  exact w.forward.diam_sourceStar_le hC
    (windowRadius_pos hC.isJordanCurve.isCompact hC.isJordanCurve.nonempty
      (fun hpC => inside_subset_compl hp hpC))
    hmeshEpsilon hwindow hx

end QuantitativeForwardStage

omit [Nonempty γ] in
/-- Construct a quantitative forward successor from any target face-mesh estimate on the
preceding stage. -/
theorem GeneratedPair.exists_quantitativeForwardStage [Infinite γ]
    (P : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1))
    (hC : IsSeparating C) {p : Plane} (hp : p ∈ inside C)
    {windowEpsilon meshEpsilon targetBound : ℝ}
    (hwindowEpsilon : 0 < windowEpsilon) (hmeshEpsilon : 0 < meshEpsilon)
    (hsource : IsConnected P.src.nonboundary)
    (hmesh : TargetFaceMesh P targetBound) :
    Nonempty (QuantitativeForwardStage P p windowEpsilon meshEpsilon targetBound) := by
  obtain ⟨w⟩ := P.exists_localGridForwardStageData_window hC hp
    hwindowEpsilon hmeshEpsilon hsource
  exact ⟨{ forward := w, targetFaceMesh := w.targetFaceMesh hmesh }⟩

/-- One complete quantitative successor consists of the uniform reverse target refinement and
the pointwise forward source-grid refinement. -/
structure QuantitativeSuccessor
    (P : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1))
    (anchors : List Plane) (p : Plane)
    (windowEpsilon sourceBound targetBound : ℝ) where
  reverse : QuantitativeReverseStage P anchors targetBound
  forward : QuantitativeForwardStage reverse.pair p windowEpsilon sourceBound
    reverse.overlay.delta

namespace QuantitativeSuccessor

variable {anchors : List Plane} {p : Plane}
  {windowEpsilon sourceBound targetBound : ℝ}
  (w : QuantitativeSuccessor P anchors p windowEpsilon sourceBound targetBound)

/-- The generated pair at the end of the two half-steps. -/
abbrev pair : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1) :=
  w.forward.pair

/-- The composite shared parent map to the preceding full stage. -/
abbrev parent : γ → γ := w.reverse.parent ∘ w.forward.parent

omit [Nonempty γ] in
/-- The reverse and forward transitions compose to one full-stage transition. -/
theorem transition : StageTransition w.pair P w.parent :=
  w.forward.transition.trans w.reverse.transition

omit [Nonempty γ] in
/-- The uniform target-star estimate survives the following forward refinement. -/
theorem diam_targetStar_lt {σ : γ} (hσ : σ ∈ w.pair.str.cells) :
    diam (w.pair.tgt.star σ) < targetBound := by
  have hstar := TargetFaceMesh.diam_star_lt w.forward.targetFaceMesh hσ
  linarith [w.reverse.delta_lt_half_bound]

/-- The pointwise source-star estimate at every point caught by this stage's window. -/
theorem diam_sourceStar_le (hC : IsSeparating C) (hp : p ∈ inside C)
    (hwindowEpsilon : 0 < windowEpsilon) (hsourceBound : 0 < sourceBound)
    {x : Plane} (hx : x ∈ openWindow C windowEpsilon p) :
    diam (w.pair.src.star (w.pair.src.carrier x)) ≤ 2 * sourceBound :=
  w.forward.diam_sourceStar_le hC hp hwindowEpsilon hsourceBound hx

end QuantitativeSuccessor

omit [Nonempty γ] in
/-- **Quantitative successor.** Starting from any generated stage, construct a
refinement with the requested target-star bound and a source-star bound throughout the selected
window. -/
theorem GeneratedPair.exists_quantitativeSuccessor [Infinite γ]
    (P : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1))
    (hC : IsSeparating C) (hcycle : S₀.OuterEdgesFormCycle)
    (anchors : List Plane) {p : Plane} (hp : p ∈ inside C)
    {windowEpsilon sourceBound targetBound : ℝ}
    (hwindowEpsilon : 0 < windowEpsilon) (hsourceBound : 0 < sourceBound)
    (htargetBound : 0 < targetBound) :
    Nonempty (QuantitativeSuccessor P anchors p
      windowEpsilon sourceBound targetBound) := by
  obtain ⟨r⟩ := exists_quantitativeReverseStage P
    hC hcycle anchors htargetBound
  obtain ⟨f⟩ := r.pair.exists_quantitativeForwardStage hC hp
    hwindowEpsilon hsourceBound
    r.overlay.transfer.src_isAdmissible.isConnected_nonboundary r.targetFaceMesh
  exact ⟨{ reverse := r, forward := f }⟩

end Schoenflies

end

-- Schoenflies.QuantitativeRecursion
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/


/-!
# The recursive quantitative stage construction

This module iterates the two-sided quantitative successor. Window centres are
read from a recurrent sequence and all three quantitative parameters use a dyadic scale.
-/

open Filter Metric Set

namespace Schoenflies

variable {γ : Type*} {S₀ : CellStructure γ} {C : Set Plane}

/-- The external choices needed by the quantitative recursion.  `centreBase` will be wrapped
by `recur`, so every one of its values occurs at arbitrarily late stages. -/
structure QuantitativeSchedule (C : Set Plane) where
  centreBase : ℕ → Plane
  centreBase_mem : ∀ n, centreBase n ∈ inside C
  anchors : ℕ → List Plane

namespace QuantitativeSchedule

variable (q : QuantitativeSchedule C)

/-- The recurrent centre used at stage `n`. -/
def centre (n : ℕ) : Plane := recur q.centreBase n

theorem centre_mem (n : ℕ) : q.centre n ∈ inside C := q.centreBase_mem _

end QuantitativeSchedule

/-- The dyadic window and source-mesh scale at successor `n`. -/
noncomputable def dyadicScale (n : ℕ) : ℝ := ((2 : ℝ) ^ n)⁻¹ / 2

theorem dyadicScale_pos (n : ℕ) : 0 < dyadicScale n := by
  rw [dyadicScale]
  positivity

theorem tendsto_dyadicScale : Tendsto dyadicScale atTop (nhds 0) := by
  change Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹ / 2) atTop (nhds 0)
  simpa only [zero_div] using tendsto_two_pow_neg.div_const (2 : ℝ)

/-- The target bound leaves an inessential factor four for the initial-stage estimate. -/
noncomputable def dyadicTargetBound (n : ℕ) : ℝ := 4 * dyadicScale n

theorem dyadicTargetBound_pos (n : ℕ) : 0 < dyadicTargetBound n :=
  mul_pos (by norm_num) (dyadicScale_pos n)

theorem tendsto_dyadicTargetBound :
    Tendsto dyadicTargetBound atTop (nhds 0) := by
  change Tendsto (fun n => 4 * dyadicScale n) atTop (nhds 0)
  simpa only [mul_zero] using tendsto_const_nhds.mul tendsto_dyadicScale

/-- A target-star bound indexed by the actual stages.  The initial pair receives one coarse
bound; every successor uses the estimate established when it was constructed. -/
noncomputable def quantitativeTargetEps : ℕ → ℝ
  | 0 => 4
  | n + 1 => dyadicTargetBound n

theorem tendsto_quantitativeTargetEps :
    Tendsto quantitativeTargetEps atTop (nhds 0) := by
  apply (tendsto_add_atTop_iff_nat (f := quantitativeTargetEps) 1).mp
  simpa only [quantitativeTargetEps] using tendsto_dyadicTargetBound

variable [Infinite γ]
  (P₀ : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1))
  (hC : IsSeparating C) (hcycle : S₀.OuterEdgesFormCycle)
  (q : QuantitativeSchedule C)

/-- Choose a quantitative successor at stage `n`. -/
noncomputable def scheduledQuantitativeSuccessor
    (n : ℕ)
    (P : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1)) :
    QuantitativeSuccessor P (q.anchors n) (q.centre n)
      (dyadicScale n) (dyadicScale n) (dyadicTargetBound n) :=
  Classical.choice (P.exists_quantitativeSuccessor hC hcycle (q.anchors n)
    (q.centre_mem n) (dyadicScale_pos n) (dyadicScale_pos n)
      (dyadicTargetBound_pos n))

/-- The recursively chosen generated pairs. -/
noncomputable def quantitativeStage : ℕ →
    GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1) :=
  fun n => Nat.rec P₀
    (fun k P => (scheduledQuantitativeSuccessor hC hcycle q k P).pair) n

@[simp] theorem quantitativeStage_zero :
    quantitativeStage P₀ hC hcycle q 0 = P₀ := rfl

@[simp] theorem quantitativeStage_succ (n : ℕ) :
    quantitativeStage P₀ hC hcycle q (n + 1) =
      (scheduledQuantitativeSuccessor hC hcycle q n
        (quantitativeStage P₀ hC hcycle q n)).pair := by
  rfl

/-- The composite parent map selected at successor `n`. -/
noncomputable def quantitativeParent (n : ℕ) : γ → γ :=
  (scheduledQuantitativeSuccessor hC hcycle q n
    (quantitativeStage P₀ hC hcycle q n)).parent

/-- Consecutive recursively chosen stages satisfy the common transition interface. -/
theorem quantitativeTransition (n : ℕ) :
    StageTransition
      (quantitativeStage P₀ hC hcycle q (n + 1))
      (quantitativeStage P₀ hC hcycle q n)
      (quantitativeParent P₀ hC hcycle q n) := by
  rw [quantitativeStage_succ]
  exact (scheduledQuantitativeSuccessor hC hcycle q n
    (quantitativeStage P₀ hC hcycle q n)).transition

/-- Every noninitial target star satisfies the scheduled dyadic bound. -/
theorem quantitativeStage_diam_targetStar_lt (n : ℕ) {σ : γ}
    (hσ : σ ∈ (quantitativeStage P₀ hC hcycle q (n + 1)).str.cells) :
    diam ((quantitativeStage P₀ hC hcycle q (n + 1)).tgt.star σ) <
      dyadicTargetBound n := by
  rw [quantitativeStage_succ] at hσ ⊢
  exact (scheduledQuantitativeSuccessor hC hcycle q n
    (quantitativeStage P₀ hC hcycle q n)).diam_targetStar_lt hσ

/-- Every target star satisfies the stage-indexed uniform bound, including stage zero. -/
theorem quantitativeStage_diam_targetStar_le (n : ℕ) {σ : γ}
    (hσ : σ ∈ (quantitativeStage P₀ hC hcycle q n).str.cells) :
    diam ((quantitativeStage P₀ hC hcycle q n).tgt.star σ) ≤
      quantitativeTargetEps n := by
  cases n with
  | zero =>
      have hstar : P₀.tgt.star σ ⊆ Plane.closedSquare 0 1 :=
        (P₀.tgt_isCellDecomposition.star_subset_closure_domain
          P₀.str_combInvariants).trans
            (Plane.isClosed_closedSquare 0 1).closure_subset
      have hsquare : Plane.closedSquare 0 1 ⊆ ball (0 : Plane) 2 := by
        simpa only [show (2 : ℝ) / 2 = 1 by norm_num] using
          (Plane.closedSquare_subset_ball (c := (0 : Plane)) (ρ := 2) (by norm_num))
      change diam (P₀.tgt.star σ) ≤ 4
      calc
        diam (P₀.tgt.star σ) ≤ 2 * (2 : ℝ) :=
          Metric.diam_le_of_subset_closedBall (by norm_num)
            (hstar.trans (hsquare.trans ball_subset_closedBall))
        _ = 4 := by norm_num
  | succ n =>
      exact (quantitativeStage_diam_targetStar_lt P₀ hC hcycle q n hσ).le

/-- At every point caught by the stage-`n` window, the successor source star satisfies the
scheduled dyadic bound. -/
theorem quantitativeStage_diam_sourceStar_le (n : ℕ) {x : Plane}
    (hx : x ∈ openWindow C (dyadicScale n) (q.centre n)) :
    diam ((quantitativeStage P₀ hC hcycle q (n + 1)).src.star
      ((quantitativeStage P₀ hC hcycle q (n + 1)).src.carrier x)) ≤
        2 * dyadicScale n := by
  rw [quantitativeStage_succ]
  exact (scheduledQuantitativeSuccessor hC hcycle q n
    (quantitativeStage P₀ hC hcycle q n)).diam_sourceStar_le
      hC (q.centre_mem n) (dyadicScale_pos n) (dyadicScale_pos n) hx

/-- Source stars at a fixed point shrink monotonically through all later recursive stages. -/
theorem quantitativeStage_sourceStar_subset_of_le {n m : ℕ} (hnm : n ≤ m)
    {x : Plane} (hx : x ∈ C ∪ inside C) :
    (quantitativeStage P₀ hC hcycle q m).src.star
        ((quantitativeStage P₀ hC hcycle q m).src.carrier x) ⊆
      (quantitativeStage P₀ hC hcycle q n).src.star
        ((quantitativeStage P₀ hC hcycle q n).src.carrier x) := by
  induction m, hnm using Nat.le_induction with
  | base => exact subset_rfl
  | @succ m hnm ih =>
      exact ((quantitativeTransition P₀ hC hcycle q m).refines_src.star_carrier_subset
        (quantitativeStage P₀ hC hcycle q (m + 1)).str_combInvariants
        (quantitativeStage P₀ hC hcycle q m).src_isCellDecomposition
        (quantitativeStage P₀ hC hcycle q (m + 1)).src_isCellDecomposition hx).trans ih

/-- Metric density of the base centre sequence inside the Jordan domain. -/
def QuantitativeSchedule.CentresDense (q : QuantitativeSchedule C) : Prop :=
  ∀ x ∈ inside C, ∀ δ : ℝ, 0 < δ →
    ∃ k, Plane.supDist (q.centreBase k) x < δ

/-- A canonical schedule obtained by taking a dense sequence in the open Jordan domain.
The auxiliary anchor list may be empty: each target-mesh constructor adds whatever fresh
boundary anchors it needs. -/
noncomputable def denseQuantitativeSchedule (hC : IsSeparating C) :
    QuantitativeSchedule C := by
  letI : Nonempty (inside C) := hC.isConnected_inside.nonempty.to_subtype
  exact
    { centreBase := fun n => (TopologicalSpace.denseSeq (inside C) n : Plane)
      centreBase_mem := fun n => (TopologicalSpace.denseSeq (inside C) n).property
      anchors := fun _ => [] }

theorem denseQuantitativeSchedule_centresDense (hC : IsSeparating C) :
    (denseQuantitativeSchedule hC).CentresDense := by
  letI : Nonempty (inside C) := hC.isConnected_inside.nonempty.to_subtype
  intro x hx δ hδ
  obtain ⟨k, hk⟩ :=
    (TopologicalSpace.denseRange_denseSeq (inside C)).exists_dist_lt
      (⟨x, hx⟩ : inside C) hδ
  refine ⟨k, lt_of_le_of_lt (Plane.supDist_eq_dist_le _ _) ?_⟩
  rw [dist_comm] at hk
  simpa only [denseQuantitativeSchedule, Subtype.dist_eq] using hk

/-- The recurrent dense windows and dyadic mesh bounds force pointwise convergence of the
source-star diameters. -/
theorem tendsto_quantitativeStage_diam_sourceStar
    (hdense : q.CentresDense) {x : Plane} (hx : x ∈ inside C) :
    Tendsto (fun n => diam ((quantitativeStage P₀ hC hcycle q n).src.star
      ((quantitativeStage P₀ hC hcycle q n).src.carrier x))) atTop (nhds 0) := by
  apply Metric.tendsto_atTop.2
  intro η hη
  have hxC : x ∉ C := fun hxC => inside_subset_compl hx hxC
  have hr : 0 < supRadius C x :=
    supRadius_pos hC.isJordanCurve.isCompact hC.isJordanCurve.nonempty hxC
  obtain ⟨k, hk⟩ := hdense x hx (supRadius C x / 8) (by positivity)
  have hthreshold : 0 < min (supRadius C x / 8) (η / 2) := by positivity
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 tendsto_dyadicScale
    _ hthreshold
  obtain ⟨n, hnN₀, hncentre⟩ := exists_le_recur_eq q.centreBase k N₀
  have hnscaleDist := hN₀ n hnN₀
  have hnscale : dyadicScale n < min (supRadius C x / 8) (η / 2) := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (dyadicScale_pos n)] at hnscaleDist
    exact hnscaleDist
  have hnwindow : x ∈ openWindow C (dyadicScale n) (q.centre n) := by
    apply mem_openWindow_of_supDist_lt hC.isJordanCurve.isCompact
      hC.isJordanCurve.nonempty
    · rw [QuantitativeSchedule.centre, hncentre]
      exact hk
    · exact hnscale.trans_le (min_le_left _ _)
  have hnstar := quantitativeStage_diam_sourceStar_le P₀ hC hcycle q n hnwindow
  refine ⟨n + 1, fun m hm => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg diam_nonneg]
  exact lt_of_le_of_lt
    (Metric.diam_mono
      (quantitativeStage_sourceStar_subset_of_le P₀ hC hcycle q hm (Or.inr hx))
      ((quantitativeStage P₀ hC hcycle q (n + 1)).src_isCellDecomposition.isBounded_star
        (quantitativeStage P₀ hC hcycle q (n + 1)).str_combInvariants
        (isBounded_union_inside hC)))
    (lt_of_le_of_lt hnstar (by
      have := hnscale.trans_le (min_le_right _ _)
      linarith))

/-- The complete quantitative recursion, in the exact interface consumed by the limit-map
construction. -/
noncomputable def quantitativeStageSequence
    (hbase : S₀.CombInvariants) (hdense : q.CentresDense) :
    StageSequence γ S₀ C where
  stage := quantitativeStage P₀ hC hcycle q
  par := quantitativeParent P₀ hC hcycle q
  transition := quantitativeTransition P₀ hC hcycle q
  eps := quantitativeTargetEps
  diam_tgtStar_le := quantitativeStage_diam_targetStar_le P₀ hC hcycle q
  tendsto_eps := tendsto_quantitativeTargetEps
  tendsto_diam_srcStar := by
    intro x hx
    exact tendsto_quantitativeStage_diam_sourceStar P₀ hC hcycle q hdense hx
  base := hbase
  isSeparating := hC

/-- The recursion with its canonical dense schedule.  No convergence hypothesis remains in
this interface. -/
noncomputable def denseQuantitativeStageSequence (hbase : S₀.CombInvariants) :
    StageSequence γ S₀ C :=
  quantitativeStageSequence P₀ hC hcycle (denseQuantitativeSchedule hC) hbase
    (denseQuantitativeSchedule_centresDense hC)

end Schoenflies

end

-- Schoenflies.InteriorHomeomorphism
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/




/-!
# The interior homeomorphism

This module starts the quantitative recursion at the canonical initial matched pair.  It closes
the construction of the nested stage sequence and therefore obtains the limit homeomorphism
between the inside of an arbitrary Jordan curve and the open square.
-/

open Set

namespace Schoenflies

variable {C : Set Plane}

/-- The initial-pair interface and the endgame interface express the same restricted
homeomorphism data with fields in a different order. -/
theorem IsHomeoOn.toIsSetHomeoOn {u v : Plane → Plane} {X Y : Set Plane}
    (h : IsHomeoOn u v X Y) : IsSetHomeoOn u v X Y where
  continuousOn := h.continuousOn
  continuousOn_inv := h.continuousOn_inv
  mapsTo := h.mapsTo
  mapsTo_inv := h.mapsTo_inv
  leftInvOn := h.invOn.1
  rightInvOn := h.invOn.2

/-- The anchored initial pair using the boundary homeomorphism supplied by the caller. -/
noncomputable def prescribedAnchoredInitialData (hC : IsJordanCurve C)
    (u v : Plane → Plane) (hu : IsHomeoOn u v C modelCurve) :
    AnchoredInitialData C (anchorSet hC) :=
  (exists_anchoredInitialData_of_homeo hC (anchorSet hC) u v
    hu.toIsSetHomeoOn).choose

theorem prescribedAnchoredInitialData_u (hC : IsJordanCurve C)
    (u v : Plane → Plane) (hu : IsHomeoOn u v C modelCurve) :
    (prescribedAnchoredInitialData hC u v hu).toInitialData.u = u :=
  (exists_anchoredInitialData_of_homeo hC (anchorSet hC) u v
    hu.toIsSetHomeoOn).choose_spec.1

/-- The quantitative sequence starting with a prescribed boundary homeomorphism. -/
noncomputable def prescribedJordanStageSequence (hC : IsJordanCurve C)
    (u v : Plane → Plane) (hu : IsHomeoOn u v C modelCurve) :
    StageSequence InitialCell initialStructure C :=
  denseQuantitativeStageSequence
    (prescribedAnchoredInitialData hC u v hu).generatedPair
    (jordan_curve_theorem hC) outerEdgesFormCycle_initialStructure
      combInvariants_initialStructure

/-- The canonical, fully quantitative sequence of matched subdivisions associated with a
Jordan curve. -/
noncomputable def jordanStageSequence (hC : IsJordanCurve C) :
    StageSequence InitialCell initialStructure C :=
  denseQuantitativeStageSequence (initialData hC).generatedPair
    (jordan_curve_theorem hC) outerEdgesFormCycle_initialStructure
      combInvariants_initialStructure

/-- **`prop:interior-homeomorphism`.** Every Jordan curve bounds a domain homeomorphic to the
open square. -/
theorem exists_isHomeoOn_inside_openSquare (hC : IsJordanCurve C) :
    ∃ F G : Plane → Plane,
      IsHomeoOn F G (inside C) (Plane.openSquare 0 1) := by
  let T := jordanStageSequence hC
  exact ⟨T.limitTower.F, T.limitTower.inv, T.isHomeoOn_F⟩

/-- The selected limit map on the open Jordan domain. -/
noncomputable def jordanInteriorMap (hC : IsJordanCurve C) : Plane → Plane :=
  (jordanStageSequence hC).limitTower.F

/-- The selected inverse limit map on the open square. -/
noncomputable def jordanInteriorInv (hC : IsJordanCurve C) : Plane → Plane :=
  (jordanStageSequence hC).limitTower.inv

theorem jordanInteriorMap_isHomeoOn (hC : IsJordanCurve C) :
    IsHomeoOn (jordanInteriorMap hC) (jordanInteriorInv hC)
      (inside C) (Plane.openSquare 0 1) :=
  (jordanStageSequence hC).isHomeoOn_F

/-- The limit map already agrees with the prescribed initial boundary homeomorphism wherever
the latter is evaluated on the Jordan curve. `Schoenflies/BoundaryAnchors.lean` supplies the
additional data used to prove boundary continuity. -/
theorem jordanInteriorMap_eq_initialData_u (hC : IsJordanCurve C) :
    EqOn (jordanInteriorMap hC) (initialData hC).u C := by
  intro x hx
  let T := jordanStageSequence hC
  have hxskel : x ∈ (T.stage 0).src.skeletonSet := by
    change x ∈ (initialData hC).sourceRealization.skeletonSet
    rw [(initialData hC).sourceRealization_skeletonSet]
    exact Or.inl hx
  calc
    jordanInteriorMap hC x = (T.stage 0).homeo.toFun x :=
      T.F_eq_skelHomeo hxskel (Or.inl hx)
    _ = (initialData hC).skeletonHomeo.toFun x := by rfl
    _ = (initialData hC).u x := (initialData hC).skeletonHomeo_eq_u hx

/-- The limit map selected from the prescribed initial pair agrees pointwise with the caller's
boundary homeomorphism. -/
theorem prescribedJordanStageSequence_F_eq_boundary (hC : IsJordanCurve C)
    (u v : Plane → Plane) (hu : IsHomeoOn u v C modelCurve) :
    EqOn (prescribedJordanStageSequence hC u v hu).limitTower.F u C := by
  intro x hx
  let D := prescribedAnchoredInitialData hC u v hu
  let T := prescribedJordanStageSequence hC u v hu
  have hxskel : x ∈ (T.stage 0).src.skeletonSet := by
    change x ∈ D.toInitialData.sourceRealization.skeletonSet
    rw [D.toInitialData.sourceRealization_skeletonSet]
    exact Or.inl hx
  calc
    T.limitTower.F x = (T.stage 0).homeo.toFun x :=
      T.F_eq_skelHomeo hxskel (Or.inl hx)
    _ = D.toInitialData.skeletonHomeo.toFun x := by rfl
    _ = D.toInitialData.u x := D.toInitialData.skeletonHomeo_eq_u hx
    _ = u x := by rw [prescribedAnchoredInitialData_u hC u v hu]

end Schoenflies

end

