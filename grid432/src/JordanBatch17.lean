import JordanBatch06
import JordanBatch09
import JordanBatch12
import JordanBatch15
import JordanBatch16
import Mathlib.Topology.Separation.Connected

-- Schoenflies.TargetOverlay
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/



/-!
# Overlaying a target skeleton with the anchored square mesh

A fresh square mesh does not generally contain the current target skeleton: already at stage
zero the target has an arbitrary straight chord which need not be radial or lie on a mesh ring.
The ambient graph for reverse finite transfer must therefore be the polygonal overlay of the
two finite segment families.

`TargetSegmentCover` writes the whole current target skeleton as a finite exact segment cover.
It also remembers which old abstract edge supplied each segment; that provenance is what will
prove the subdivision clause after transverse intersections have been made vertices.

`TargetSegmentCover.meshOverlay` is the combined graph.  It overlays the target cover with the
already-subdivided edges of the anchored mesh, and its cut list contains both the mesh anchors
and every old target vertex.  The basic carrier, drawing, containment, edge-source, and
2-connectivity facts are established here.  The nonouter target-edge carriers form a canonical
finite connected cover of the old open skeleton.  A uniform positive width for this cover,
together with the radial mesh estimate, shows that every sufficiently fine dense mesh meets
every cover piece.  Consequently the combined overlay is a complete source extension at some
positive scale below `4`.  Relative boundary anchoring and no-new-nonouter-incidence are proved
for clean fresh lists and transported through edge relabelling, so the overlay now feeds directly
into reverse finite transfer.  `FreshDenseSelection.lean` constructs the required finite clean
separator list from the dense strongly-accessible boundary points and packages the resulting
reverse-transfer stage.

## Blueprint

* `Schoenflies.TargetSegmentCover` — the finite segment presentation of the current polygonal
  target skeleton.
* `Schoenflies.GeneratedPair.exists_targetSegmentCover` — every generated pair supplies that
  presentation.
* `Schoenflies.TargetSegmentCover.meshOverlay` — the current target skeleton overlaid with the
  anchored square mesh.
* `Schoenflies.TargetSegmentCover.meshOverlay_pointSet` — the combined graph occupies exactly
  the union of the two carriers.
* `Schoenflies.TargetSegmentCover.meshOverlay_isTwoConnected` — the two subdivision traces glue
  along two fresh boundary vertices to make the combined overlay 2-connected.
* `Schoenflies.TargetSegmentCover.noNewNonouterIncidenceAtBoundary_meshOverlay` — clean fresh
  spokes cannot create a second nonouter incidence against the current target trace.
* `Schoenflies.finiteOpenTargetCover` — the nonouter edge carriers, with the model curve
  removed, form a finite connected nontrivial cover of the old open target skeleton.
* `Schoenflies.exists_fine_openTarget_scale` — every generated target has a positive scale
  below `4` at which all pieces of that cover are wider than the mesh.
* `Schoenflies.TargetSegmentCover.exists_scale_isSourceExtension_relabelledMeshOverlay` — at
  that scale, every dense anchored mesh gives the complete relabelled source extension.
* `Schoenflies.TargetSegmentCover.finite_transfer_toward_source_relabelledMeshOverlay_of_outerCycle`
  — the accessible clean overlay performs the complete reverse finite transfer.
-/

open Set
open scoped Graph

namespace Schoenflies

open Graph

variable {γ : Type*} {S₀ : CellStructure γ}
  {srcOuter srcDom tgtOuter tgtDom : Set Plane}

/-- A finite exact segment presentation of the target skeleton, with each segment traced back
to an old abstract edge. -/
structure TargetSegmentCover
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) where
  /-- The straight segments covering the target skeleton. -/
  pieces : List Piece
  /-- No listed segment is degenerate. -/
  nondeg : ∀ Q ∈ pieces, Q.Nondeg
  /-- The listed segments occupy exactly the target skeleton. -/
  cover_eq : cover pieces = P.tgt.skeletonSet
  /-- Every listed segment came from one old target edge. -/
  source : ∀ Q ∈ pieces, ∃ e ∈ E(P.str.skel), Q.seg ⊆ edgeArc P.tgt.drawing e

namespace GeneratedPair

/-- Every generated pair has a finite segment presentation of its polygonal target skeleton. -/
theorem exists_targetSegmentCover
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) :
    Nonempty (TargetSegmentCover P) := by
  letI : Graph.Finite P.tgt.graph :=
    CellStructure.Realization.finite_graph P.tgt
  have hincident : ∀ z ∈ V(P.tgt.graph), ∃ e, P.tgt.graph.Inc e z := by
    intro z hz
    obtain ⟨w, hw, hwz, -⟩ :=
      P.tgt_isWeaklyAdmissible.isTwoConnected.hasThreeVertices.exists_ne_ne z z
    obtain ⟨D, hD⟩ :=
      (P.tgt_isWeaklyAdmissible.isTwoConnected.connected.reaches hz hw).exists_isPath
    obtain ⟨e, -, hinc⟩ := hD.isWalk.exists_inc_source
      (hD.ne_nil (Ne.symm hwz))
    exact ⟨e, hinc⟩
  have hpoly : ∀ e ∈ E(P.tgt.graph), IsPolygonal (edgeArc P.tgt.drawing e) := by
    intro e he
    apply P.tgt_isPolygonal
    rwa [P.tgt.edgeSet_graph] at he
  obtain ⟨pieces, hnd, hcover, hsource⟩ :=
    P.tgt.isDrawing.exists_segmentCover (G := P.tgt.graph) hpoly hincident
  refine ⟨⟨pieces, hnd, hcover, ?_⟩⟩
  intro Q hQ
  obtain ⟨e, he, hsub⟩ := hsource Q hQ
  exact ⟨e, by rwa [P.tgt.edgeSet_graph] at he, hsub⟩

end GeneratedPair

namespace TargetSegmentCover

variable {P : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1)}

/-- The already-subdivided edges of the anchored square mesh, listed as straight pieces. -/
noncomputable def squareMeshPieces (delta : ℝ) (fresh anchors : List Plane) : List Piece :=
  (squareMesh delta fresh anchors).edgeFinset.toList

@[simp] theorem mem_squareMeshPieces {delta : ℝ} {fresh anchors : List Plane} {R : Piece} :
    R ∈ squareMeshPieces delta fresh anchors ↔ R ∈ E(squareMesh delta fresh anchors) := by
  simp [squareMeshPieces, Graph.mem_edgeFinset]

/-- Listing the edges loses no carrier: every square-mesh vertex is an end of one of its
edges. -/
theorem cover_squareMeshPieces (delta : ℝ) (fresh anchors : List Plane) :
    cover (squareMeshPieces delta fresh anchors) =
      Graph.pointSet (squareMesh delta fresh anchors) segmentDrawing := by
  ext x
  constructor
  · intro hx
    obtain ⟨R, hR, hxR⟩ := mem_cover_iff.1 hx
    exact Or.inr (Set.mem_iUnion₂_of_mem (mem_squareMeshPieces.1 hR) (by
      rwa [edgeArc_segmentDrawing]))
  · intro hx
    rcases hx with hxV | hxE
    · obtain ⟨R, hR, hxR⟩ := meshGraph_mem_vertexSet.1 hxV
      exact mem_cover_iff.2 ⟨R, mem_squareMeshPieces.2 hR, by
        rcases hxR with rfl | rfl
        · exact left_mem_segment ℝ _ _
        · exact right_mem_segment ℝ _ _⟩
    · obtain ⟨R, hR, hxR⟩ := Set.mem_iUnion₂.1 hxE
      exact mem_cover_iff.2 ⟨R, mem_squareMeshPieces.2 hR, by
        rwa [← edgeArc_segmentDrawing]⟩

/-- The two source families for the combined target overlay. -/
noncomputable def meshPieces (Q : TargetSegmentCover P) (delta : ℝ)
    (fresh anchors : List Plane) : List Piece :=
  Q.pieces ++ squareMeshPieces delta fresh anchors

/-- The target skeleton overlaid with the anchored square mesh.  Old vertices and prescribed
mesh anchors are explicitly included in the cut list. -/
noncomputable def meshOverlay (Q : TargetSegmentCover P) (delta : ℝ)
    (fresh anchors : List Plane) : Graph Plane Piece :=
  attachGraph (Q.meshPieces delta fresh anchors)
    (anchors ++ P.tgt.graph.vertexFinset.toList)

instance meshOverlay_finite (Q : TargetSegmentCover P) (delta : ℝ)
    (fresh anchors : List Plane) : (Q.meshOverlay delta fresh anchors).Finite :=
  attachGraph_finite _ _

/-- Every source segment of the combined overlay is nondegenerate. -/
theorem meshPieces_nondeg (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) (delta : ℝ)
    (anchors : List Plane) :
    ∀ R ∈ Q.meshPieces delta fresh anchors, R.Nondeg := by
  intro R hR
  rcases List.mem_append.1 hR with hR | hR
  · exact Q.nondeg R hR
  · exact meshGraph_edge_nondeg (two_le_meshCount delta) hfresh
      (mem_squareMeshPieces.1 hR)

/-- The combined overlay is a finite straight-line plane graph. -/
theorem meshOverlay_isDrawing (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (delta : ℝ) (anchors : List Plane) :
    Graph.IsDrawing (Q.meshOverlay delta fresh anchors) segmentDrawing :=
  attachGraph_isDrawing (Q.meshPieces_nondeg hfresh delta anchors) _

/-- The combined overlay occupies exactly the current target skeleton together with the square
mesh. -/
theorem meshOverlay_pointSet (Q : TargetSegmentCover P)
    (delta : ℝ) (fresh anchors : List Plane) :
    Graph.pointSet (Q.meshOverlay delta fresh anchors) segmentDrawing =
      P.tgt.skeletonSet ∪
        Graph.pointSet (squareMesh delta fresh anchors) segmentDrawing := by
  rw [meshOverlay, attachGraph_pointSet, meshPieces, cover_append, Q.cover_eq,
    cover_squareMeshPieces]

/-- The current target skeleton is contained in the combined overlay. -/
theorem targetSkeleton_subset_meshOverlay (Q : TargetSegmentCover P)
    (delta : ℝ) (fresh anchors : List Plane) :
    P.tgt.skeletonSet ⊆
      Graph.pointSet (Q.meshOverlay delta fresh anchors) segmentDrawing := by
  rw [Q.meshOverlay_pointSet]
  exact subset_union_left

/-- The whole anchored square mesh is contained in the combined overlay. -/
theorem squareMesh_subset_meshOverlay (Q : TargetSegmentCover P)
    (delta : ℝ) (fresh anchors : List Plane) :
    Graph.pointSet (squareMesh delta fresh anchors) segmentDrawing ⊆
      Graph.pointSet (Q.meshOverlay delta fresh anchors) segmentDrawing := by
  rw [Q.meshOverlay_pointSet]
  exact subset_union_right

/-- Every old target vertex is explicitly retained as a vertex of the combined overlay. -/
theorem targetVertices_subset_meshOverlay (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (delta : ℝ) (anchors : List Plane) :
    V(P.tgt.graph) ⊆ V(Q.meshOverlay delta fresh anchors) := by
  intro x hx
  change x ∈ V(overlayGraph (Q.meshPieces delta fresh anchors)
    (attachPoints (Q.meshPieces delta fresh anchors)
      (anchors ++ P.tgt.graph.vertexFinset.toList)))
  apply overlayGraph_mem_vertexSet_of_mem_cover (Q.meshPieces_nondeg hfresh delta anchors)
  · apply mem_attachPoints_of_mem
    exact List.mem_append_right anchors (by
      rw [Finset.mem_toList, mem_vertexFinset]
      exact hx)
  · rw [meshPieces, cover_append, Q.cover_eq]
    exact Or.inl (Graph.vertexSet_subset_pointSet hx)

/-- Every square-mesh vertex is an endpoint of a source piece for the combined overlay. -/
theorem squareMeshVertices_subset_meshOverlay (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (delta : ℝ) (anchors : List Plane) :
    V(squareMesh delta fresh anchors) ⊆ V(Q.meshOverlay delta fresh anchors) := by
  intro x hx
  obtain ⟨R, hR, hxR⟩ := meshGraph_mem_vertexSet.1 hx
  change x ∈ V(overlayGraph (Q.meshPieces delta fresh anchors)
    (attachPoints (Q.meshPieces delta fresh anchors)
      (anchors ++ P.tgt.graph.vertexFinset.toList)))
  apply overlayGraph_mem_vertexSet_of_mem_cover (Q.meshPieces_nondeg hfresh delta anchors)
  · exact attachPoints_endsAreCut _ _ R
      (List.mem_append_right Q.pieces (mem_squareMeshPieces.2 hR)) x hxR
  · exact mem_cover_iff.2 ⟨R,
      List.mem_append_right Q.pieces (mem_squareMeshPieces.2 hR), by
        rcases hxR with rfl | rfl
        · exact left_mem_segment ℝ _ _
        · exact right_mem_segment ℝ _ _⟩

/-- Every edge of the combined overlay is a subsegment either of an old target segment or of a
square-mesh source segment. -/
theorem meshOverlay_edge_source (Q : TargetSegmentCover P)
    {delta : ℝ} {fresh anchors : List Plane} {R : Piece}
    (hR : R ∈ E(Q.meshOverlay delta fresh anchors)) :
    (∃ A ∈ Q.pieces, R.seg ⊆ A.seg) ∨
      ∃ A ∈ meshSegments (meshCount delta) fresh, R.seg ⊆ A.seg := by
  change R ∈ overlayPieces (Q.meshPieces delta fresh anchors)
    (attachPoints (Q.meshPieces delta fresh anchors)
      (anchors ++ P.tgt.graph.vertexFinset.toList)) at hR
  obtain ⟨R₀, hR₀, rfl⟩ := mem_overlayPieces.1 hR
  obtain ⟨A, hA, hsub, -⟩ := subdivide_subset _ _ R₀ hR₀
  rw [orientPiece_seg]
  rcases List.mem_append.1 hA with hA | hA
  · exact Or.inl ⟨A, hA, hsub⟩
  · obtain ⟨B, hB, hAB⟩ := meshGraph_edge_source (mem_squareMeshPieces.1 hA)
    exact Or.inr ⟨B, hB, hsub.trans hAB⟩

/-- The sharper edge-source dichotomy used at the boundary: a mesh-sourced overlay edge lies
inside one actual edge of the already-subdivided square mesh. -/
theorem meshOverlay_edge_source_squareMesh (Q : TargetSegmentCover P)
    {delta : ℝ} {fresh anchors : List Plane} {R : Piece}
    (hR : R ∈ E(Q.meshOverlay delta fresh anchors)) :
    (∃ A ∈ Q.pieces, R.seg ⊆ A.seg) ∨
      ∃ A ∈ E(squareMesh delta fresh anchors), R.seg ⊆ A.seg := by
  change R ∈ overlayPieces (Q.meshPieces delta fresh anchors)
    (attachPoints (Q.meshPieces delta fresh anchors)
      (anchors ++ P.tgt.graph.vertexFinset.toList)) at hR
  obtain ⟨R₀, hR₀, rfl⟩ := mem_overlayPieces.1 hR
  obtain ⟨A, hA, hsub, -⟩ := subdivide_subset _ _ R₀ hR₀
  rw [orientPiece_seg]
  rcases List.mem_append.1 hA with hA | hA
  · exact Or.inl ⟨A, hA, hsub⟩
  · exact Or.inr ⟨A, mem_squareMeshPieces.1 hA, hsub⟩

/-- Two subsegments of one nondegenerate segment that start at the same end are comparable by
inclusion. -/
theorem segments_from_common_end_comparable {z a r s : Plane} (hza : z ≠ a)
    (hr : r ∈ segment ℝ z a) (hs : s ∈ segment ℝ z a) :
    segment ℝ z r ⊆ segment ℝ z s ∨ segment ℝ z s ⊆ segment ℝ z r := by
  rcases le_total (dist z r) (dist z s) with hrs | hsr
  · apply Or.inl
    apply (convex_segment z s).segment_subset (left_mem_segment ℝ z s)
    exact mem_segment_of_dist_le hza (left_mem_segment ℝ z a) hs hr
      (by simp) hrs
  · apply Or.inr
    apply (convex_segment z r).segment_subset (left_mem_segment ℝ z r)
    exact mem_segment_of_dist_le hza (left_mem_segment ℝ z a) hr hs
      (by simp) hsr

/-- Two pieces contained in the same nondegenerate source piece and sharing one of its ends
are comparable.  This is the piece-level form needed to identify two overlay fragments cut
from the unique square-mesh spoke at a fresh boundary point. -/
theorem piece_segments_comparable_of_common_source_end
    {A R S : Piece} {z : Plane} (hA : A.Nondeg)
    (hzA : z = A.1 ∨ z = A.2) (hRA : R.seg ⊆ A.seg) (hSA : S.seg ⊆ A.seg)
    (hzR : z = R.1 ∨ z = R.2) (hzS : z = S.1 ∨ z = S.2) :
    R.seg ⊆ S.seg ∨ S.seg ⊆ R.seg := by
  obtain ⟨a, hAseg, hza⟩ : ∃ a, A.seg = segment ℝ z a ∧ z ≠ a := by
    rcases hzA with hzA | hzA
    · refine ⟨A.2, ?_, ?_⟩
      · simp only [Piece.seg, hzA]
      · intro h
        exact hA (hzA.symm.trans h)
    · refine ⟨A.1, ?_, ?_⟩
      · simp only [Piece.seg, hzA, segment_symm]
      · intro h
        exact hA (h.symm.trans hzA)
  obtain ⟨r, hRseg, hrA⟩ : ∃ r, R.seg = segment ℝ z r ∧ r ∈ A.seg := by
    rcases hzR with hzR | hzR
    · exact ⟨R.2, by simp only [Piece.seg, hzR],
        hRA (right_mem_segment ℝ R.1 R.2)⟩
    · exact ⟨R.1, by simp only [Piece.seg, hzR, segment_symm],
        hRA (left_mem_segment ℝ R.1 R.2)⟩
  obtain ⟨s, hSseg, hsA⟩ : ∃ s, S.seg = segment ℝ z s ∧ s ∈ A.seg := by
    rcases hzS with hzS | hzS
    · exact ⟨S.2, by simp only [Piece.seg, hzS],
        hSA (right_mem_segment ℝ S.1 S.2)⟩
    · exact ⟨S.1, by simp only [Piece.seg, hzS, segment_symm],
        hSA (left_mem_segment ℝ S.1 S.2)⟩
  rw [hRseg, hSseg]
  exact segments_from_common_end_comparable hza (hAseg ▸ hrA) (hAseg ▸ hsA)

/-- Away from the vertices created by the overlay, an overlay edge meeting an old open target
edge is one of its subdivision pieces.  At a transverse crossing the common point is an overlay
vertex, so the hypothesis is intentionally false there. -/
theorem meshOverlay_edge_subset (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (delta : ℝ) (anchors : List Plane) :
    ∀ ⦃e⦄, e ∈ E(P.str.skel) → ∀ ⦃R : Piece⦄,
      R ∈ E(Q.meshOverlay delta fresh anchors) →
      (edgeArc segmentDrawing R ∩
        (P.tgt.cell e \ V(Q.meshOverlay delta fresh anchors))).Nonempty →
      edgeArc segmentDrawing R ⊆ edgeArc P.tgt.drawing e := by
  intro e he R hR hmeet
  obtain ⟨z, hzR, hzCell, hznotOverlay⟩ := hmeet
  obtain ⟨a, b, hab⟩ := P.str.skel.exists_isLink_of_mem_edgeSet he
  have hzOldArc : z ∈ edgeArc P.tgt.drawing e := by
    rw [P.tgt.cell_edge hab] at hzCell
    exact hzCell.1
  have hznotOldVertex : z ∉ V(P.tgt.graph) := by
    intro hzV
    rcases P.tgt.isDrawing.vertex_mem_edgeArc (hab.map P.tgt.pos) hzV hzOldArc with
      hza | hzb
    · rw [P.tgt.cell_edge hab] at hzCell
      exact hzCell.2 (by simp [hza])
    · rw [P.tgt.cell_edge hab] at hzCell
      exact hzCell.2 (by simp [hzb])
  have hzSkeleton : z ∈ P.tgt.skeletonSet :=
    P.tgt.cell_subset_skeletonSet (Or.inr he) hzCell
  have hzCover : z ∈ cover Q.pieces := by
    rw [Q.cover_eq]
    exact hzSkeleton
  obtain ⟨A, hA, hzA⟩ := ClosedPolygon.exists_of_mem_cover hzCover
  obtain ⟨g, hg, hAg⟩ := Q.source A hA
  have hzg : z ∈ edgeArc P.tgt.drawing g := hAg hzA
  have heg : e = g := P.tgt.isDrawing.unique_edge_at
    (by change e ∈ E(P.str.skel); exact he)
    (by change g ∈ E(P.str.skel); exact hg)
    hznotOldVertex hzOldArc hzg
  have hAold : A.seg ⊆ edgeArc P.tgt.drawing e := by rwa [heg]
  obtain ⟨R', hR', hzR', hR'A⟩ :=
    exists_overlayPiece_mem_subset
      (points := attachPoints (Q.meshPieces delta fresh anchors)
        (anchors ++ P.tgt.graph.vertexFinset.toList))
      (P₀ := A) (List.mem_append_left _ hA) hzA
  have hzR'Arc : z ∈ edgeArc segmentDrawing R' := by
    rwa [edgeArc_segmentDrawing]
  have hRR' : R = R' :=
    (Q.meshOverlay_isDrawing hfresh delta anchors).unique_edge_at
      hR hR' hznotOverlay hzR hzR'Arc
  rw [hRR', edgeArc_segmentDrawing]
  exact hR'A.trans hAold

/-- The combined overlay locally contains an edge subdivision of the old target drawing. -/
theorem target_isPlaneSubdivisionExtension (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (delta : ℝ) (anchors : List Plane) :
    IsPlaneSubdivisionExtension P.tgt.graph P.tgt.drawing
      (Q.meshOverlay delta fresh anchors) segmentDrawing where
  finite := inferInstance
  oldIsDrawing := P.tgt.isDrawing
  isDrawing := Q.meshOverlay_isDrawing hfresh delta anchors
  vertexSet_subset := Q.targetVertices_subset_meshOverlay hfresh delta anchors
  pointSet_subset := by
    change P.tgt.skeletonSet ⊆ _
    exact Q.targetSkeleton_subset_meshOverlay delta fresh anchors
  edge_subset := by
    intro e he R hR hmeet
    have heS : e ∈ E(P.str.skel) := by
      rwa [P.tgt.edgeSet_graph] at he
    obtain ⟨a, b, hab⟩ := P.str.skel.exists_isLink_of_mem_edgeSet heS
    apply Q.meshOverlay_edge_subset hfresh delta anchors heS hR
    obtain ⟨z, hzR, hze, hznot⟩ := hmeet
    refine ⟨z, hzR, ?_, hznot⟩
    rw [P.tgt.cell_edge hab]
    refine ⟨hze, ?_⟩
    intro hzEnds
    rcases hzEnds with hza | hzb
    · apply hznot
      rw [hza]
      exact Q.targetVertices_subset_meshOverlay hfresh delta anchors (by
        rw [P.tgt.vertexSet_graph]
        exact ⟨a, hab.left_mem, rfl⟩)
    · apply hznot
      rw [hzb]
      exact Q.targetVertices_subset_meshOverlay hfresh delta anchors (by
        rw [P.tgt.vertexSet_graph]
        exact ⟨b, hab.right_mem, rfl⟩)

/-- The combined overlay also locally contains an edge subdivision of the anchored square
mesh.  Using the mesh's already-subdivided edges as source pieces makes the proof immediate. -/
theorem squareMesh_isPlaneSubdivisionExtension (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (delta : ℝ) (anchors : List Plane) :
    IsPlaneSubdivisionExtension (squareMesh delta fresh anchors) segmentDrawing
      (Q.meshOverlay delta fresh anchors) segmentDrawing where
  finite := inferInstance
  oldIsDrawing := squareMesh_isDrawing hfresh delta anchors
  isDrawing := Q.meshOverlay_isDrawing hfresh delta anchors
  vertexSet_subset := Q.squareMeshVertices_subset_meshOverlay hfresh delta anchors
  pointSet_subset := Q.squareMesh_subset_meshOverlay delta fresh anchors
  edge_subset := by
    intro e he R hR hmeet
    obtain ⟨z, hzR, hze, hznot⟩ := hmeet
    obtain ⟨R', hR', hzR', hR'e⟩ :=
      exists_overlayPiece_mem_subset
        (points := attachPoints (Q.meshPieces delta fresh anchors)
          (anchors ++ P.tgt.graph.vertexFinset.toList))
        (P₀ := e) (List.mem_append_right Q.pieces (mem_squareMeshPieces.2 he))
        (by rwa [edgeArc_segmentDrawing] at hze)
    have hzR'Arc : z ∈ edgeArc segmentDrawing R' := by
      rwa [edgeArc_segmentDrawing]
    have hRR' : R = R' :=
      (Q.meshOverlay_isDrawing hfresh delta anchors).unique_edge_at
        hR hR' hznot hzR hzR'Arc
    rw [hRR', edgeArc_segmentDrawing, edgeArc_segmentDrawing]
    exact hR'e

/-- The old-target trace inside the combined overlay remains 2-connected. -/
theorem targetTrace_isTwoConnected (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (delta : ℝ) (anchors : List Plane) :
    (Graph.traceGraph (Q.meshOverlay delta fresh anchors) segmentDrawing
      P.tgt.skeletonSet).IsTwoConnected :=
  (Q.target_isPlaneSubdivisionExtension hfresh delta anchors).trace_isTwoConnected
    P.tgt_isWeaklyAdmissible.isTwoConnected

/-- Under the usual density hypotheses, the square-mesh trace inside the combined overlay
remains 2-connected. -/
theorem squareMeshTrace_isTwoConnected (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    {delta : ℝ} (hdense : FreshDense fresh delta) (hdelta : delta < 4)
    (anchors : List Plane) :
    (Graph.traceGraph (Q.meshOverlay delta fresh anchors) segmentDrawing
      (Graph.pointSet (squareMesh delta fresh anchors) segmentDrawing)).IsTwoConnected :=
  (Q.squareMesh_isPlaneSubdivisionExtension hfresh delta anchors).trace_isTwoConnected
    (squareMesh_isTwoConnected hfresh hdense hdelta anchors)

/-- The combined target/mesh overlay is 2-connected.  The two subdivision traces are glued at
two distinct fresh boundary vertices, and together they contain every overlay vertex. -/
theorem meshOverlay_isTwoConnected (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    {delta : ℝ} (hdense : FreshDense fresh delta) (hdelta : delta < 4)
    (anchors : List Plane) :
    (Q.meshOverlay delta fresh anchors).IsTwoConnected := by
  let T := Graph.traceGraph (Q.meshOverlay delta fresh anchors) segmentDrawing
    P.tgt.skeletonSet
  let M := Graph.traceGraph (Q.meshOverlay delta fresh anchors) segmentDrawing
    (Graph.pointSet (squareMesh delta fresh anchors) segmentDrawing)
  have hT2 : T.IsTwoConnected := Q.targetTrace_isTwoConnected hfresh delta anchors
  have hM2 : M.IsTwoConnected :=
    Q.squareMeshTrace_isTwoConnected hfresh hdense hdelta anchors
  obtain ⟨z, hz, w, hw, hzw⟩ := exists_two_distinct_fresh_of_freshDense hdense hdelta
  have hzSquare : z ∈ V(squareMesh delta fresh anchors) :=
    end_mem_vertexSet_meshGraph (spokePiece_mem_meshSegments hz) (Or.inl rfl)
  have hwSquare : w ∈ V(squareMesh delta fresh anchors) :=
    end_mem_vertexSet_meshGraph (spokePiece_mem_meshSegments hw) (Or.inl rfl)
  have hzOverlay : z ∈ V(Q.meshOverlay delta fresh anchors) :=
    Q.squareMeshVertices_subset_meshOverlay hfresh delta anchors
      hzSquare
  have hwOverlay : w ∈ V(Q.meshOverlay delta fresh anchors) :=
    Q.squareMeshVertices_subset_meshOverlay hfresh delta anchors
      hwSquare
  have hzTarget : z ∈ P.tgt.skeletonSet := by
    apply P.tgt.outerSet_subset_skeletonSet
    rw [P.tgt_isWeaklyAdmissible.outerSet_eq]
    exact hfresh z hz
  have hwTarget : w ∈ P.tgt.skeletonSet := by
    apply P.tgt.outerSet_subset_skeletonSet
    rw [P.tgt_isWeaklyAdmissible.outerSet_eq]
    exact hfresh w hw
  have hzMesh : z ∈ Graph.pointSet (squareMesh delta fresh anchors) segmentDrawing :=
    Graph.vertexSet_subset_pointSet hzSquare
  have hwMesh : w ∈ Graph.pointSet (squareMesh delta fresh anchors) segmentDrawing :=
    Graph.vertexSet_subset_pointSet hwSquare
  have hzT : z ∈ V(T) := by
    rw [Graph.traceGraph_vertexSet]
    exact ⟨hzOverlay, hzTarget⟩
  have hwT : w ∈ V(T) := by
    rw [Graph.traceGraph_vertexSet]
    exact ⟨hwOverlay, hwTarget⟩
  have hzM : z ∈ V(M) := by
    rw [Graph.traceGraph_vertexSet]
    exact ⟨hzOverlay, hzMesh⟩
  have hwM : w ∈ V(M) := by
    rw [Graph.traceGraph_vertexSet]
    exact ⟨hwOverlay, hwMesh⟩
  have hcompat : T.Compatible M :=
    Graph.Compatible.of_le_le (Graph.traceGraph_le _) (Graph.traceGraph_le _)
  have hU2 : (T.union M).IsTwoConnected :=
    hT2.union hcompat hM2 hzw hzT hzM hwT hwM
  apply hU2.of_le_of_vertexSet_subset
    (Graph.union_le (Graph.traceGraph_le _) (Graph.traceGraph_le _))
  intro x hx
  rw [Graph.vertexSet_union]
  have hxPoint : x ∈ Graph.pointSet (Q.meshOverlay delta fresh anchors) segmentDrawing :=
    Graph.vertexSet_subset_pointSet hx
  rw [Q.meshOverlay_pointSet] at hxPoint
  rcases hxPoint with hxTarget | hxMesh
  · exact Or.inl (by rw [Graph.traceGraph_vertexSet]; exact ⟨hx, hxTarget⟩)
  · exact Or.inr (by rw [Graph.traceGraph_vertexSet]; exact ⟨hx, hxMesh⟩)

/-- The combined overlay stays in the closed target square. -/
theorem meshOverlay_pointSet_subset (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (delta : ℝ) (anchors : List Plane) :
    Graph.pointSet (Q.meshOverlay delta fresh anchors) segmentDrawing ⊆
      Plane.closedSquare 0 1 := by
  rw [Q.meshOverlay_pointSet]
  exact Set.union_subset P.tgt_isWeaklyAdmissible.skeletonSet_subset
    (squareMesh_pointSet_subset hfresh delta anchors)

/-- Every combined-overlay edge either lies on the model curve or is a polygonal edge whose
nonvertex points lie in the open target square.  A nonouter edge cannot meet the model curve
away from overlay vertices: the outer-ring segment through such a point would give a second
edge of the plane drawing there. -/
theorem meshOverlay_edge_dichotomy (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (delta : ℝ) (anchors : List Plane) :
    ∀ ⦃R⦄, R ∈ E(Q.meshOverlay delta fresh anchors) →
      edgeArc segmentDrawing R ⊆ modelCurve ∨
        (IsPolygonal (edgeArc segmentDrawing R) ∧
          edgeArc segmentDrawing R \ V(Q.meshOverlay delta fresh anchors) ⊆
            Plane.closedSquare 0 1 \ modelCurve) := by
  intro R hR
  by_cases houter : edgeArc segmentDrawing R ⊆ modelCurve
  · exact Or.inl houter
  · refine Or.inr ⟨?_, ?_⟩
    · rw [edgeArc_segmentDrawing]
      exact isPolygonal_segment _ _
    · intro x hx
      refine ⟨Q.meshOverlay_pointSet_subset hfresh delta anchors
        (Graph.edgeArc_subset_pointSet hR hx.1), ?_⟩
      intro hxOuter
      have hxMeshOuter :
          x ∈ ⋃ A ∈ outerEdges (meshCount delta) fresh anchors, A.seg := by
        rw [squareMesh_cover_outerEdges]
        exact hxOuter
      obtain ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.1 hxMeshOuter
      obtain ⟨R', hR', hxR', hR'A⟩ :=
        exists_overlayPiece_mem_subset
          (points := attachPoints (Q.meshPieces delta fresh anchors)
            (anchors ++ P.tgt.graph.vertexFinset.toList))
          (P₀ := A) (List.mem_append_right Q.pieces
            (mem_squareMeshPieces.2 hA.1)) hxA
      have hxR'Arc : x ∈ edgeArc segmentDrawing R' := by
        rwa [edgeArc_segmentDrawing]
      have hRR' : R = R' :=
        (Q.meshOverlay_isDrawing hfresh delta anchors).unique_edge_at
          hR hR' hx.2 hx.1 hxR'Arc
      apply houter
      rw [hRR', edgeArc_segmentDrawing]
      exact hR'A.trans hA.2

/-- New nonouter boundary edges of the combined overlay come from the square mesh and hence
end at prescribed fresh points.  Old-target-sourced overlay edges are already covered by every
trace containing the original target skeleton, so they cannot be new. -/
theorem newTargetBoundaryAnchored_meshOverlay (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (hstrong : ∀ z ∈ fresh,
      StronglyAccessible (srcDom \ srcOuter) (P.homeo.invFun z))
    (delta : ℝ) (anchors : List Plane) :
    NewTargetBoundaryAnchored P P.tgt.skeletonSet
      (Q.meshOverlay delta fresh anchors) segmentDrawing := by
  intro B hBH hbase R z hR hRnew hinc hz hnot
  have hdraw := Q.meshOverlay_isDrawing hfresh delta anchors
  have hzRarc : z ∈ edgeArc segmentDrawing R := hdraw.inc_mem_edgeArc hinc
  have hzRseg : z ∈ R.seg := by rwa [edgeArc_segmentDrawing] at hzRarc
  rcases Q.meshOverlay_edge_source_squareMesh hR with hOld | hMesh
  · obtain ⟨A, hA, hRA⟩ := hOld
    obtain ⟨e, he, hAe⟩ := Q.source A hA
    have hRbase : edgeArc segmentDrawing R ⊆ P.tgt.skeletonSet := by
      rw [edgeArc_segmentDrawing]
      exact hRA.trans (hAe.trans (Graph.edgeArc_subset_pointSet (by
        rw [P.tgt.edgeSet_graph]
        exact he)))
    exact (hRnew (edge_mem_of_edgeArc_subset_pointSet hdraw hBH hR
      (hRbase.trans hbase))).elim
  · obtain ⟨A, hA, hRA⟩ := hMesh
    have hzA : z ∈ A.seg := hRA hzRseg
    have hAnot : ¬ A.seg ⊆ modelCurve := by
      intro hAouter
      apply hnot
      rw [edgeArc_segmentDrawing]
      exact hRA.trans hAouter
    obtain ⟨w, hwFresh, hinter, -, -⟩ :=
      squareMesh_inner_edge_at_fresh hfresh delta hA ⟨z, hzA, hz⟩ hAnot
    have hzw : z = w := by
      have : z ∈ ({w} : Set Plane) := hinter ▸ ⟨hzA, hz⟩
      simpa only [Set.mem_singleton_iff] using this
    rw [hzw]
    exact hstrong w hwFresh

/-- Fresh mesh anchors avoid the carriers of all old nonouter target edges.  This is the
finite cleanliness condition which separates a genuinely new spoke from the current target
trace at the distinguished boundary. -/
def FreshAvoidsTargetNonouterEdges
    (P : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1))
    (fresh : List Plane) : Prop :=
  ∀ z ∈ fresh, ∀ e ∈ E(P.str.skel), e ∉ E(P.str.outerGraph) →
    z ∉ edgeArc P.tgt.drawing e

/-- A nonouter target edge can meet the distinguished boundary only at an old target vertex.
This turns the cleanliness requirement into avoidance of one finite vertex set. -/
theorem mem_targetVertex_of_mem_nonouter_edgeArc_modelCurve
    {e : γ} (he : e ∈ E(P.str.skel)) (heNotOuter : e ∉ E(P.str.outerGraph))
    {z : Plane} (hze : z ∈ edgeArc P.tgt.drawing e) (hz : z ∈ modelCurve) :
    z ∈ V(P.tgt.graph) := by
  have hzOuter : z ∈ P.tgt.outerSet := by
    rw [P.tgt_isWeaklyAdmissible.outerSet_eq]
    exact hz
  rcases hzOuter with hzV | hzE
  · exact (P.str.outerGraph_le.map P.tgt.pos).vertexSet_mono hzV
  · obtain ⟨f, hfOuter, hzf⟩ := Set.mem_iUnion₂.1 hzE
    have hf : f ∈ E(P.str.outerGraph) := by
      rwa [Graph.edgeSet_map] at hfOuter
    have heTgt : e ∈ E(P.tgt.graph) := by rwa [P.tgt.edgeSet_graph]
    have hfTgt : f ∈ E(P.tgt.graph) := by
      rw [P.tgt.edgeSet_graph]
      exact P.str.outerGraph_le.edgeSet_mono hf
    exact (P.tgt.isDrawing.edge_inter heTgt hfTgt
      (fun hef => heNotOuter (hef ▸ hf)) hze hzf).1

/-- Avoiding the finite old target vertex set is sufficient for clean fresh anchors. -/
theorem freshAvoidsTargetNonouterEdges_of_avoids_targetVertices
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (havoid : ∀ z ∈ fresh, z ∉ V(P.tgt.graph)) :
    FreshAvoidsTargetNonouterEdges P fresh := by
  intro z hzFresh e he heNotOuter hze
  exact havoid z hzFresh
    (mem_targetVertex_of_mem_nonouter_edgeArc_modelCurve he heNotOuter hze
      (hfresh z hzFresh))

/-- Incidence with an edge of the target/mesh overlay means being one of the two endpoints of
that piece. -/
theorem meshOverlay_inc_endpoint (Q : TargetSegmentCover P)
    {delta : ℝ} {fresh anchors : List Plane} {R : Piece} {z : Plane}
    (hinc : (Q.meshOverlay delta fresh anchors).Inc R z) :
    z = R.1 ∨ z = R.2 := by
  obtain ⟨w, hw⟩ := hinc
  change (overlayGraph (Q.meshPieces delta fresh anchors)
    (attachPoints (Q.meshPieces delta fresh anchors)
      (anchors ++ P.tgt.graph.vertexFinset.toList))).IsLink R z w at hw
  rcases (overlayGraph_isLink.1 hw).2 with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

/-- Two mesh-sourced, nonouter overlay edges incident at the same boundary point coincide.
The square mesh has one spoke there; both overlay pieces start at the boundary end of that
spoke, so their segment carriers are nested, and planarity identifies their edge names. -/
theorem meshOverlay_mesh_edges_eq_at_boundary (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (delta : ℝ) (anchors : List Plane) {z : Plane} (hz : z ∈ modelCurve)
    {R S : Piece} (hR : R ∈ E(Q.meshOverlay delta fresh anchors))
    (hS : S ∈ E(Q.meshOverlay delta fresh anchors))
    (hRinc : (Q.meshOverlay delta fresh anchors).Inc R z)
    (hSinc : (Q.meshOverlay delta fresh anchors).Inc S z)
    (hRnot : ¬ edgeArc segmentDrawing R ⊆ modelCurve)
    (hSnot : ¬ edgeArc segmentDrawing S ⊆ modelCurve)
    {A C : Piece} (hA : A ∈ E(squareMesh delta fresh anchors))
    (hC : C ∈ E(squareMesh delta fresh anchors))
    (hRA : R.seg ⊆ A.seg) (hSC : S.seg ⊆ C.seg) : R = S := by
  have hdraw := Q.meshOverlay_isDrawing hfresh delta anchors
  have hzRarc : z ∈ edgeArc segmentDrawing R := hdraw.inc_mem_edgeArc hRinc
  have hzSarc : z ∈ edgeArc segmentDrawing S := hdraw.inc_mem_edgeArc hSinc
  have hzRseg : z ∈ R.seg := by rwa [edgeArc_segmentDrawing] at hzRarc
  have hzSseg : z ∈ S.seg := by rwa [edgeArc_segmentDrawing] at hzSarc
  have hzA : z ∈ A.seg := hRA hzRseg
  have hzC : z ∈ C.seg := hSC hzSseg
  have hAnot : ¬ A.seg ⊆ modelCurve := by
    intro hAouter
    apply hRnot
    rw [edgeArc_segmentDrawing]
    exact hRA.trans hAouter
  have hCnot : ¬ C.seg ⊆ modelCurve := by
    intro hCouter
    apply hSnot
    rw [edgeArc_segmentDrawing]
    exact hSC.trans hCouter
  obtain ⟨w, hwFresh, hAw, hwA, -⟩ :=
    squareMesh_inner_edge_at_fresh hfresh delta hA ⟨z, hzA, hz⟩ hAnot
  obtain ⟨v, hvFresh, hCv, hvC, -⟩ :=
    squareMesh_inner_edge_at_fresh hfresh delta hC ⟨z, hzC, hz⟩ hCnot
  have hzw : z = w := by
    have : z ∈ ({w} : Set Plane) := hAw ▸ ⟨hzA, hz⟩
    simpa only [Set.mem_singleton_iff] using this
  have hzv : z = v := by
    have : z ∈ ({v} : Set Plane) := hCv ▸ ⟨hzC, hz⟩
    simpa only [Set.mem_singleton_iff] using this
  have hzFresh : z ∈ fresh := hzw ▸ hwFresh
  have hzAend : z = A.1 ∨ z = A.2 := hzw ▸ hwA
  have hzCend : z = C.1 ∨ z = C.2 := hzv ▸ hvC
  obtain ⟨U, hU, huniq⟩ :=
    squareMesh_unique_inner_edge hfresh delta anchors hzFresh
  have hAU : A = U := huniq A ⟨hA, hzAend, hAnot⟩
  have hCU : C = U := huniq C ⟨hC, hzCend, hCnot⟩
  have hAC : A = C := hAU.trans hCU.symm
  have hSA : S.seg ⊆ A.seg := by rwa [hAC]
  have hcomp := piece_segments_comparable_of_common_source_end
    (meshGraph_edge_nondeg (two_le_meshCount delta) hfresh hA)
    hzAend hRA hSA (Q.meshOverlay_inc_endpoint hRinc)
      (Q.meshOverlay_inc_endpoint hSinc)
  rcases hcomp with hsub | hsub
  · exact eq_of_edgeArc_subset hdraw hR hS (by
      simpa only [edgeArc_segmentDrawing] using hsub)
  · exact (eq_of_edgeArc_subset hdraw hS hR (by
      simpa only [edgeArc_segmentDrawing] using hsub)).symm

/-- Under the finite cleanliness condition, no new nonouter overlay edge can meet a nonouter
edge of a trace already covering the old target skeleton at the distinguished boundary. -/
theorem noNewNonouterIncidenceAtBoundary_meshOverlay (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (havoid : FreshAvoidsTargetNonouterEdges P fresh)
    (delta : ℝ) (anchors : List Plane) :
    NoNewNonouterIncidenceAtBoundary P.tgt.skeletonSet
      (Q.meshOverlay delta fresh anchors) segmentDrawing modelCurve := by
  intro B hBH hbase z R S hz hR hSB hRinc hSincB hRnot hSnot hRnew
  have hdraw := Q.meshOverlay_isDrawing hfresh delta anchors
  have hS : S ∈ E(Q.meshOverlay delta fresh anchors) := hBH.edgeSet_mono hSB
  have hSinc : (Q.meshOverlay delta fresh anchors).Inc S z :=
    (hBH.inc_congr hSB).1 hSincB
  have hzRarc : z ∈ edgeArc segmentDrawing R := hdraw.inc_mem_edgeArc hRinc
  have hzRseg : z ∈ R.seg := by rwa [edgeArc_segmentDrawing] at hzRarc
  rcases Q.meshOverlay_edge_source_squareMesh hR with hROld | hRMesh
  · obtain ⟨A, hA, hRA⟩ := hROld
    obtain ⟨e, he, hAe⟩ := Q.source A hA
    have hRbase : edgeArc segmentDrawing R ⊆ P.tgt.skeletonSet := by
      rw [edgeArc_segmentDrawing]
      exact hRA.trans (hAe.trans (Graph.edgeArc_subset_pointSet (by
        rw [P.tgt.edgeSet_graph]
        exact he)))
    exact (hRnew (edge_mem_of_edgeArc_subset_pointSet hdraw hBH hR
      (hRbase.trans hbase))).elim
  · obtain ⟨A, hA, hRA⟩ := hRMesh
    have hzA : z ∈ A.seg := hRA hzRseg
    have hAnot : ¬ A.seg ⊆ modelCurve := by
      intro hAouter
      apply hRnot
      rw [edgeArc_segmentDrawing]
      exact hRA.trans hAouter
    obtain ⟨w, hwFresh, hAw, -, -⟩ :=
      squareMesh_inner_edge_at_fresh hfresh delta hA ⟨z, hzA, hz⟩ hAnot
    have hzw : z = w := by
      have : z ∈ ({w} : Set Plane) := hAw ▸ ⟨hzA, hz⟩
      simpa only [Set.mem_singleton_iff] using this
    have hzFresh : z ∈ fresh := hzw ▸ hwFresh
    rcases Q.meshOverlay_edge_source_squareMesh hS with hSOld | hSMesh
    · obtain ⟨C, hC, hSC⟩ := hSOld
      obtain ⟨e, he, hCe⟩ := Q.source C hC
      have heNotOuter : e ∉ E(P.str.outerGraph) := by
        intro heOuter
        apply hSnot
        rw [edgeArc_segmentDrawing]
        apply hSC.trans
        apply hCe.trans
        intro x hx
        rw [← P.tgt_isWeaklyAdmissible.outerSet_eq]
        exact Graph.edgeArc_subset_pointSet (by
          rw [Graph.edgeSet_map]
          exact heOuter) hx
      apply havoid z hzFresh e he heNotOuter
      apply hCe
      apply hSC
      have hzSarc : z ∈ edgeArc segmentDrawing S := hdraw.inc_mem_edgeArc hSinc
      rwa [edgeArc_segmentDrawing] at hzSarc
    · obtain ⟨C, hC, hSC⟩ := hSMesh
      have hRS : R = S := Q.meshOverlay_mesh_edges_eq_at_boundary hfresh delta anchors
        hz hR hS hRinc hSinc hRnot hSnot hA hC hRA hSC
      exact hRnew (hRS ▸ hSB)

/-- The relative boundary anchoring of the overlay survives its injective edge renaming. -/
theorem newTargetBoundaryAnchored_relabelledMeshOverlay (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (hstrong : ∀ z ∈ fresh,
      StronglyAccessible (srcDom \ srcOuter) (P.homeo.invFun z))
    (delta : ℝ) (anchors : List Plane) (name : Piece → γ)
    (hname : InjOn name E(Q.meshOverlay delta fresh anchors)) :
    NewTargetBoundaryAnchored P P.tgt.skeletonSet
      ((Q.meshOverlay delta fresh anchors).relabelEdges name hname)
      ((Q.meshOverlay delta fresh anchors).relabelDrawing name segmentDrawing) := by
  intro B hBH hbase d z hd hdnew hinc hz hnot
  obtain ⟨R, hR, rfl⟩ := hd
  obtain ⟨R', hR', hR'name, hR'inc⟩ :=
    (Graph.relabelEdges_inc (Q.meshOverlay delta fresh anchors) name hname
      (name R) z).1 hinc
  have hR'R : R' = R := hname hR' hR hR'name
  subst R'
  have hdraw := Q.meshOverlay_isDrawing hfresh delta anchors
  have hdrawRelabelled := hdraw.relabelEdges hname
  have hzRarc : z ∈ edgeArc segmentDrawing R := hdraw.inc_mem_edgeArc hR'inc
  have hzRseg : z ∈ R.seg := by rwa [edgeArc_segmentDrawing] at hzRarc
  have hRnot : ¬ edgeArc segmentDrawing R ⊆ modelCurve := by
    intro hsub
    apply hnot
    rwa [Graph.edgeArc_relabelDrawing hname hR]
  rcases Q.meshOverlay_edge_source_squareMesh hR with hOld | hMesh
  · obtain ⟨A, hA, hRA⟩ := hOld
    obtain ⟨e, he, hAe⟩ := Q.source A hA
    have hRbase :
        edgeArc ((Q.meshOverlay delta fresh anchors).relabelDrawing name segmentDrawing)
          (name R) ⊆ P.tgt.skeletonSet := by
      rw [Graph.edgeArc_relabelDrawing hname hR, edgeArc_segmentDrawing]
      exact hRA.trans (hAe.trans (Graph.edgeArc_subset_pointSet (by
        rw [P.tgt.edgeSet_graph]
        exact he)))
    exact (hdnew (edge_mem_of_edgeArc_subset_pointSet hdrawRelabelled hBH
      ⟨R, hR, rfl⟩ (hRbase.trans hbase))).elim
  · obtain ⟨A, hA, hRA⟩ := hMesh
    have hzA : z ∈ A.seg := hRA hzRseg
    have hAnot : ¬ A.seg ⊆ modelCurve := by
      intro hAouter
      apply hRnot
      rw [edgeArc_segmentDrawing]
      exact hRA.trans hAouter
    obtain ⟨w, hwFresh, hinter, -, -⟩ :=
      squareMesh_inner_edge_at_fresh hfresh delta hA ⟨z, hzA, hz⟩ hAnot
    have hzw : z = w := by
      have : z ∈ ({w} : Set Plane) := hinter ▸ ⟨hzA, hz⟩
      simpa only [Set.mem_singleton_iff] using this
    rw [hzw]
    exact hstrong w hwFresh

/-- The relative no-new-incidence property of a clean overlay survives its injective edge
renaming. -/
theorem noNewNonouterIncidenceAtBoundary_relabelledMeshOverlay
    (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (havoid : FreshAvoidsTargetNonouterEdges P fresh)
    (delta : ℝ) (anchors : List Plane) (name : Piece → γ)
    (hname : InjOn name E(Q.meshOverlay delta fresh anchors)) :
    NoNewNonouterIncidenceAtBoundary P.tgt.skeletonSet
      ((Q.meshOverlay delta fresh anchors).relabelEdges name hname)
      ((Q.meshOverlay delta fresh anchors).relabelDrawing name segmentDrawing)
      modelCurve := by
  intro B hBH hbase z d k hz hd hk hdinc hkinc hdnot hknot hdnew
  obtain ⟨R, hR, rfl⟩ := hd
  have hkH : k ∈ E((Q.meshOverlay delta fresh anchors).relabelEdges name hname) :=
    hBH.edgeSet_mono hk
  obtain ⟨S, hS, rfl⟩ := hkH
  obtain ⟨R', hR', hR'name, hR'inc⟩ :=
    (Graph.relabelEdges_inc (Q.meshOverlay delta fresh anchors) name hname
      (name R) z).1 hdinc
  have hR'R : R' = R := hname hR' hR hR'name
  subst R'
  have hSincRelabelled :
      ((Q.meshOverlay delta fresh anchors).relabelEdges name hname).Inc
        (name S) z := (hBH.inc_congr hk).1 hkinc
  obtain ⟨S', hS', hS'name, hS'inc⟩ :=
    (Graph.relabelEdges_inc (Q.meshOverlay delta fresh anchors) name hname
      (name S) z).1 hSincRelabelled
  have hS'S : S' = S := hname hS' hS hS'name
  subst S'
  have hdraw := Q.meshOverlay_isDrawing hfresh delta anchors
  have hdrawRelabelled := hdraw.relabelEdges hname
  have hRnot : ¬ edgeArc segmentDrawing R ⊆ modelCurve := by
    intro hsub
    apply hdnot
    rwa [Graph.edgeArc_relabelDrawing hname hR]
  have hSnot : ¬ edgeArc segmentDrawing S ⊆ modelCurve := by
    intro hsub
    apply hknot
    rwa [Graph.edgeArc_relabelDrawing hname hS]
  have hzRarc : z ∈ edgeArc segmentDrawing R := hdraw.inc_mem_edgeArc hR'inc
  have hzRseg : z ∈ R.seg := by rwa [edgeArc_segmentDrawing] at hzRarc
  rcases Q.meshOverlay_edge_source_squareMesh hR with hROld | hRMesh
  · obtain ⟨A, hA, hRA⟩ := hROld
    obtain ⟨e, he, hAe⟩ := Q.source A hA
    have hRbase :
        edgeArc ((Q.meshOverlay delta fresh anchors).relabelDrawing name segmentDrawing)
          (name R) ⊆ P.tgt.skeletonSet := by
      rw [Graph.edgeArc_relabelDrawing hname hR, edgeArc_segmentDrawing]
      exact hRA.trans (hAe.trans (Graph.edgeArc_subset_pointSet (by
        rw [P.tgt.edgeSet_graph]
        exact he)))
    exact (hdnew (edge_mem_of_edgeArc_subset_pointSet hdrawRelabelled hBH
      ⟨R, hR, rfl⟩ (hRbase.trans hbase))).elim
  · obtain ⟨A, hA, hRA⟩ := hRMesh
    have hzA : z ∈ A.seg := hRA hzRseg
    have hAnot : ¬ A.seg ⊆ modelCurve := by
      intro hAouter
      apply hRnot
      rw [edgeArc_segmentDrawing]
      exact hRA.trans hAouter
    obtain ⟨w, hwFresh, hAw, -, -⟩ :=
      squareMesh_inner_edge_at_fresh hfresh delta hA ⟨z, hzA, hz⟩ hAnot
    have hzw : z = w := by
      have : z ∈ ({w} : Set Plane) := hAw ▸ ⟨hzA, hz⟩
      simpa only [Set.mem_singleton_iff] using this
    have hzFresh : z ∈ fresh := hzw ▸ hwFresh
    rcases Q.meshOverlay_edge_source_squareMesh hS with hSOld | hSMesh
    · obtain ⟨C, hC, hSC⟩ := hSOld
      obtain ⟨e, he, hCe⟩ := Q.source C hC
      have heNotOuter : e ∉ E(P.str.outerGraph) := by
        intro heOuter
        apply hSnot
        rw [edgeArc_segmentDrawing]
        apply hSC.trans
        apply hCe.trans
        intro x hx
        rw [← P.tgt_isWeaklyAdmissible.outerSet_eq]
        exact Graph.edgeArc_subset_pointSet (by
          rw [Graph.edgeSet_map]
          exact heOuter) hx
      apply havoid z hzFresh e he heNotOuter
      apply hCe
      apply hSC
      have hzSarc : z ∈ edgeArc segmentDrawing S := hdraw.inc_mem_edgeArc hS'inc
      rwa [edgeArc_segmentDrawing] at hzSarc
    · obtain ⟨C, hC, hSC⟩ := hSMesh
      have hRS : R = S := Q.meshOverlay_mesh_edges_eq_at_boundary hfresh delta anchors
        hz hR hS hR'inc hS'inc hRnot hSnot hA hC hRA hSC
      exact hdnew (hRS ▸ hk)

/-- A quantitative local-width condition on the old open target skeleton.  Every point lies in
a connected subset containing two points farther apart than the proposed mesh scale. -/
def OpenTargetLocallyWiderThan (P : GeneratedPair S₀ srcOuter srcDom modelCurve
    (Plane.closedSquare 0 1)) (delta : ℝ) : Prop :=
  ∀ z ∈ P.tgt.skeletonSet \ modelCurve,
    ∃ A : Set Plane, A ⊆ P.tgt.skeletonSet \ modelCurve ∧
      IsPreconnected A ∧ z ∈ A ∧
        ∃ x ∈ A, ∃ y ∈ A, delta < dist x y

/-- Finitely many nontrivial connected pieces cover the old open target skeleton.  This is the
purely target-side finiteness datum from which a uniform positive mesh scale is extracted. -/
structure FiniteOpenTargetCover
    (P : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1)) where
  /-- The connected pieces. -/
  pieces : List (Set Plane)
  /-- Every open-skeleton point lies in one listed piece. -/
  covers : ∀ z ∈ P.tgt.skeletonSet \ modelCurve, ∃ A ∈ pieces, z ∈ A
  /-- Every listed piece lies in the old open skeleton. -/
  subset_open : ∀ A ∈ pieces, A ⊆ P.tgt.skeletonSet \ modelCurve
  /-- Every listed piece is connected. -/
  preconnected : ∀ A ∈ pieces, IsPreconnected A
  /-- No listed piece is a singleton. -/
  nontrivial : ∀ A ∈ pieces, ∃ x ∈ A, ∃ y ∈ A, x ≠ y

/-- The interior of a nondegenerate arc contains two distinct points. -/
theorem IsArcBetween.exists_two_mem_diff {A : Set Plane} {p q : Plane}
    (h : IsArcBetween A p q) :
    ∃ x ∈ A \ {p, q}, ∃ y ∈ A \ {p, q}, x ≠ y := by
  obtain ⟨f, -, hinj, himage, hzero, hone⟩ := h
  let x := f (1 / 3)
  let y := f (2 / 3)
  have hxI : (1 / 3 : ℝ) ∈ unitInterval := by norm_num [unitInterval]
  have hyI : (2 / 3 : ℝ) ∈ unitInterval := by norm_num [unitInterval]
  have hzeroI : (0 : ℝ) ∈ unitInterval := zero_mem_I
  have honeI : (1 : ℝ) ∈ unitInterval := one_mem_I
  have hxA : x ∈ A := by
    rw [← himage]
    exact ⟨1 / 3, hxI, rfl⟩
  have hyA : y ∈ A := by
    rw [← himage]
    exact ⟨2 / 3, hyI, rfl⟩
  have hxEnds : x ∉ ({p, q} : Set Plane) := by
    rintro (hxp | hxq)
    · have hfun : f (1 / 3) = f 0 := by
        calc f (1 / 3) = x := rfl
          _ = p := hxp
          _ = f 0 := hzero.symm
      have : (1 / 3 : ℝ) = 0 := hinj hxI hzeroI hfun
      norm_num at this
    · have hxq' : x = q := by simpa using hxq
      have hfun : f (1 / 3) = f 1 := by
        calc f (1 / 3) = x := rfl
          _ = q := hxq'
          _ = f 1 := hone.symm
      have : (1 / 3 : ℝ) = 1 := hinj hxI honeI hfun
      norm_num at this
  have hyEnds : y ∉ ({p, q} : Set Plane) := by
    rintro (hyp | hyq)
    · have hfun : f (2 / 3) = f 0 := by
        calc f (2 / 3) = y := rfl
          _ = p := hyp
          _ = f 0 := hzero.symm
      have : (2 / 3 : ℝ) = 0 := hinj hyI hzeroI hfun
      norm_num at this
    · have hyq' : y = q := by simpa using hyq
      have hfun : f (2 / 3) = f 1 := by
        calc f (2 / 3) = y := rfl
          _ = q := hyq'
          _ = f 1 := hone.symm
      have : (2 / 3 : ℝ) = 1 := hinj hyI honeI hfun
      norm_num at this
  refine ⟨x, ⟨hxA, hxEnds⟩, y, ⟨hyA, hyEnds⟩, ?_⟩
  intro hxy
  have : (1 / 3 : ℝ) = 2 / 3 := hinj hxI hyI hxy
  norm_num at this

/-- The finite family of nonouter target-edge carriers, with the model curve removed. -/
noncomputable def openTargetEdgePieces
    (P : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1)) :
    List (Set Plane) := by
  classical
  letI : P.str.skel.Finite :=
    ⟨P.str.finite_vertexSet, P.str.finite_edgeSet⟩
  exact (P.str.skel.edgeFinset.filter fun e => e ∉ E(P.str.outerGraph)).toList.map
    fun e => edgeArc P.tgt.drawing e \ modelCurve

@[simp] theorem mem_openTargetEdgePieces
    {P : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1)}
    {A : Set Plane} :
    A ∈ openTargetEdgePieces P ↔
      ∃ e ∈ E(P.str.skel), e ∉ E(P.str.outerGraph) ∧
        A = edgeArc P.tgt.drawing e \ modelCurve := by
  letI : P.str.skel.Finite :=
    ⟨P.str.finite_vertexSet, P.str.finite_edgeSet⟩
  simp only [openTargetEdgePieces, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Graph.mem_edgeFinset]
  constructor
  · rintro ⟨e, ⟨he, hnot⟩, hEq⟩
    exact ⟨e, he, hnot, hEq.symm⟩
  · rintro ⟨e, he, hnot, hEq⟩
    exact ⟨e, ⟨he, hnot⟩, hEq.symm⟩

/-- The nonouter edge carriers form a finite connected, nontrivial cover of the whole old open
target skeleton. -/
noncomputable def finiteOpenTargetCover
    (P : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1)) :
    FiniteOpenTargetCover P where
  pieces := openTargetEdgePieces P
  covers := by
    intro z hz
    have edge_mem_open : ∀ {e : γ}, e ∈ E(P.str.skel) →
        e ∉ E(P.str.outerGraph) → z ∈ edgeArc P.tgt.drawing e →
        ∃ A ∈ openTargetEdgePieces P, z ∈ A := by
      intro e he hnot hze
      refine ⟨edgeArc P.tgt.drawing e \ modelCurve,
        mem_openTargetEdgePieces.2 ⟨e, he, hnot, rfl⟩, hze, hz.2⟩
    rcases hz.1 with hzV | hzE
    · rw [P.tgt.vertexSet_graph] at hzV
      obtain ⟨v, hv, rfl⟩ := hzV
      have hvNotOuter : v ∉ V(P.str.outerGraph) := by
        intro hvOuter
        have hmem : P.tgt.pos v ∈ P.tgt.outerSet := Or.inl (by
          rw [Graph.vertexSet_map]
          exact ⟨v, hvOuter, rfl⟩)
        rw [P.tgt_isWeaklyAdmissible.outerSet_eq] at hmem
        exact hz.2 hmem
      obtain ⟨w, hw, hwv, -⟩ :=
        P.tgt_isWeaklyAdmissible.isTwoConnected.hasThreeVertices.exists_ne_ne
          (P.tgt.pos v) (P.tgt.pos v)
      have hvReal : P.tgt.pos v ∈ V(P.tgt.graph) := by
        rw [P.tgt.vertexSet_graph]
        exact ⟨v, hv, rfl⟩
      obtain ⟨D, hD⟩ :=
        (P.tgt_isWeaklyAdmissible.isTwoConnected.connected.reaches hvReal hw).exists_isPath
      obtain ⟨e, -, hinc⟩ := hD.isWalk.exists_inc_source
        (hD.ne_nil (Ne.symm hwv))
      change (P.str.skel.map P.tgt.pos).Inc e (P.tgt.pos v) at hinc
      rw [Graph.map_inc] at hinc
      obtain ⟨a, hinca, hva⟩ := hinc
      have hav : v = a := P.tgt.injOn_pos hv hinca.vertex_mem hva
      have hincv : P.str.skel.Inc e v := by rwa [hav]
      obtain ⟨b, hab⟩ := hincv
      have heNotOuter : e ∉ E(P.str.outerGraph) := by
        intro heOuter
        have hlinkOuter := isLink_of_le_of_mem_edgeSet P.str.outerGraph_le heOuter hab
        exact hvNotOuter hlinkOuter.left_mem
      apply edge_mem_open hab.edge_mem heNotOuter
      have hArc := P.tgt.isDrawing.edge_isArcBetween (hab.map P.tgt.pos)
      exact hArc.left_mem
    · obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.1 hzE
      have heS : e ∈ E(P.str.skel) := by rwa [P.tgt.edgeSet_graph] at he
      have heNotOuter : e ∉ E(P.str.outerGraph) := by
        intro heOuter
        have hmem : z ∈ P.tgt.outerSet := Or.inr (Set.mem_iUnion₂_of_mem (by
          rw [Graph.edgeSet_map]
          exact heOuter) hze)
        rw [P.tgt_isWeaklyAdmissible.outerSet_eq] at hmem
        exact hz.2 hmem
      exact edge_mem_open heS heNotOuter hze
  subset_open := by
    intro A hA
    obtain ⟨e, he, ⟨-, rfl⟩⟩ := mem_openTargetEdgePieces.1 hA
    exact Set.sdiff_subset_sdiff_left (Graph.edgeArc_subset_pointSet (by
      rwa [P.tgt.edgeSet_graph]))
  preconnected := by
    intro A hA
    obtain ⟨e, he, ⟨heNotOuter, rfl⟩⟩ := mem_openTargetEdgePieces.1 hA
    obtain ⟨a, b, hab⟩ := P.str.skel.exists_isLink_of_mem_edgeSet he
    have hArc := P.tgt.isDrawing.edge_isArcBetween (hab.map P.tgt.pos)
    have hcell : P.tgt.cell e =
        edgeArc P.tgt.drawing e \ {P.tgt.pos a, P.tgt.pos b} := P.tgt.cell_edge hab
    apply hArc.isPreconnected_diff.subset_closure
    · intro x hx
      have hxCell : x ∈ P.tgt.cell e := by
        rw [hcell]
        exact hx
      exact ⟨hx.1, (P.tgt_isWeaklyAdmissible.cell_subset he heNotOuter hxCell).2⟩
    · rw [Schoenflies.IsArcBetween.closure_diff_eq hArc]
      exact Set.sdiff_subset
  nontrivial := by
    intro A hA
    obtain ⟨e, he, ⟨heNotOuter, rfl⟩⟩ := mem_openTargetEdgePieces.1 hA
    obtain ⟨a, b, hab⟩ := P.str.skel.exists_isLink_of_mem_edgeSet he
    have hArc := P.tgt.isDrawing.edge_isArcBetween (hab.map P.tgt.pos)
    obtain ⟨x, hx, y, hy, hxy⟩ := IsArcBetween.exists_two_mem_diff hArc
    have hcell : P.tgt.cell e =
        edgeArc P.tgt.drawing e \ {P.tgt.pos a, P.tgt.pos b} := P.tgt.cell_edge hab
    have hsub : edgeArc P.tgt.drawing e \ {P.tgt.pos a, P.tgt.pos b} ⊆
        edgeArc P.tgt.drawing e \ modelCurve := by
      intro u hu
      have huCell : u ∈ P.tgt.cell e := by
        rw [hcell]
        exact hu
      exact ⟨hu.1, (P.tgt_isWeaklyAdmissible.cell_subset he heNotOuter huCell).2⟩
    exact ⟨x, hsub hx, y, hsub hy, hxy⟩

/-- A finite list of nontrivial sets has a uniform positive lower bound on one pairwise
distance chosen from each set. -/
theorem exists_uniform_piece_width (pieces : List (Set Plane))
    (hnontrivial : ∀ A ∈ pieces, ∃ x ∈ A, ∃ y ∈ A, x ≠ y) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ A ∈ pieces, ∃ x ∈ A, ∃ y ∈ A, delta < dist x y := by
  induction pieces with
  | nil => exact ⟨1, one_pos, by simp⟩
  | cons A pieces ih =>
      have htail : ∀ B ∈ pieces, ∃ x ∈ B, ∃ y ∈ B, x ≠ y :=
        fun B hB => hnontrivial B (List.mem_cons_of_mem A hB)
      obtain ⟨delta, hdelta, hwide⟩ := ih htail
      obtain ⟨x, hx, y, hy, hxy⟩ := hnontrivial A (List.mem_cons_self ..)
      let epsilon := min (delta / 2) (dist x y / 2)
      have hdist : 0 < dist x y := dist_pos.2 hxy
      have hepsilon : 0 < epsilon := by
        dsimp only [epsilon]
        positivity
      refine ⟨epsilon, hepsilon, ?_⟩
      intro B hB
      rcases List.mem_cons.1 hB with rfl | hB
      · refine ⟨x, hx, y, hy, ?_⟩
        dsimp only [epsilon]
        linarith [min_le_right (delta / 2) (dist x y / 2)]
      · obtain ⟨u, hu, v, hv, huv⟩ := hwide B hB
        refine ⟨u, hu, v, hv, ?_⟩
        dsimp only [epsilon]
        linarith [min_le_left (delta / 2) (dist x y / 2)]

/-- A finite open-target cover supplies a positive scale at which every open-skeleton point
has a connected neighborhood wider than the mesh. -/
theorem FiniteOpenTargetCover.exists_locallyWiderThan
    (C : FiniteOpenTargetCover P) :
    ∃ delta : ℝ, 0 < delta ∧ OpenTargetLocallyWiderThan P delta := by
  obtain ⟨delta, hdelta, hwide⟩ :=
    exists_uniform_piece_width C.pieces C.nontrivial
  refine ⟨delta, hdelta, ?_⟩
  intro z hz
  obtain ⟨A, hA, hzA⟩ := C.covers z hz
  obtain ⟨x, hx, y, hy, hxy⟩ := hwide A hA
  exact ⟨A, C.subset_open A hA, C.preconnected A hA, hzA, x, hx, y, hy, hxy⟩

/-- The local-width condition is preserved when the proposed mesh scale is decreased. -/
theorem OpenTargetLocallyWiderThan.mono
    {delta epsilon : ℝ} (h : OpenTargetLocallyWiderThan P delta)
    (hle : epsilon ≤ delta) : OpenTargetLocallyWiderThan P epsilon := by
  intro z hz
  obtain ⟨A, hA, hconn, hzA, x, hx, y, hy, hxy⟩ := h z hz
  exact ⟨A, hA, hconn, hzA, x, hx, y, hy, lt_of_le_of_lt hle hxy⟩

/-- Every generated target has a positive mesh scale below `4` at which all of its open edge
pieces are wider than the mesh. -/
theorem exists_fine_openTarget_scale
    (P : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1)) :
    ∃ delta : ℝ, 0 < delta ∧ delta < 4 ∧ OpenTargetLocallyWiderThan P delta := by
  obtain ⟨delta, hdelta, hwide⟩ :=
    (finiteOpenTargetCover P).exists_locallyWiderThan
  let epsilon := min delta 1
  have hepsilon : 0 < epsilon := by
    dsimp only [epsilon]
    positivity
  exact ⟨epsilon, hepsilon, lt_of_le_of_lt (min_le_right delta 1) (by norm_num),
    hwide.mono (min_le_left delta 1)⟩

/-- The locally-wide scale may be chosen below any prescribed positive bound. -/
theorem exists_fine_openTarget_scale_lt
    (P : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1))
    {bound : ℝ} (hbound : 0 < bound) :
    ∃ delta : ℝ, 0 < delta ∧ delta < 4 ∧ delta < bound ∧
      OpenTargetLocallyWiderThan P delta := by
  obtain ⟨delta, hdelta, hwide⟩ :=
    (finiteOpenTargetCover P).exists_locallyWiderThan
  let epsilon := min delta (min 1 (bound / 2))
  have hepsilon : 0 < epsilon := by
    dsimp only [epsilon]
    positivity
  refine ⟨epsilon, hepsilon,
    lt_of_le_of_lt (min_le_of_right_le (min_le_left 1 (bound / 2))) (by norm_num),
    ?_, hwide.mono (min_le_left delta (min 1 (bound / 2)))⟩
  have hle : epsilon ≤ bound / 2 :=
    (min_le_right delta (min 1 (bound / 2))).trans (min_le_right 1 (bound / 2))
  linarith

/-- A connected old-skeleton piece wider than the mesh scale must meet the mesh.  Otherwise the
radial mesh estimate bounds all of its pairwise distances by a number strictly below `delta`. -/
theorem mesh_hits_openTarget_of_locallyWider
    (P : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1))
    {fresh : List Plane}
    {delta : ℝ} (hdelta : 0 < delta) (hdense : FreshDense fresh delta)
    (hwide : OpenTargetLocallyWiderThan P delta) (anchors : List Plane) :
    ∀ z ∈ P.tgt.skeletonSet \ modelCurve,
      ∃ A : Set Plane, A ⊆ P.tgt.skeletonSet \ modelCurve ∧
        IsPreconnected A ∧ z ∈ A ∧
          (A ∩ (Graph.pointSet (squareMesh delta fresh anchors) segmentDrawing \
            modelCurve)).Nonempty := by
  intro z hz
  obtain ⟨A, hA, hAconn, hzA, x, hxA, y, hyA, hxy⟩ := hwide z hz
  refine ⟨A, hA, hAconn, hzA, ?_⟩
  have hmeet :
      (A ∩ Graph.pointSet (squareMesh delta fresh anchors) segmentDrawing).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hempty
    have hdisj : ∀ u ∈ A, u ∉ cover (meshSegments (meshCount delta) fresh) := by
      intro u huA huMesh
      apply hempty u
      refine ⟨huA, ?_⟩
      rwa [squareMesh_pointSet]
    have hzOpen := hA hzA
    have hzlt : Plane.supNorm z < 1 := by
      refine lt_of_le_of_ne
        (mem_closedSquare_zero_one.1
          (P.tgt_isWeaklyAdmissible.skeletonSet_subset hzOpen.1)) ?_
      exact hzOpen.2
    obtain ⟨-, hdist⟩ := radial_diam_bound (two_le_meshCount delta)
      (meshCount_spec hdelta).le hdense hAconn hdisj hzA hzlt
    have hNpos : (0 : ℝ) < meshCount delta := by
      exact_mod_cast Nat.zero_lt_of_lt (two_le_meshCount delta)
    have hthin : Real.sqrt 2 / (meshCount delta : ℝ) < delta / 2 := by
      rw [div_lt_div_iff₀ hNpos two_pos]
      linarith [meshCount_spec hdelta]
    have := hdist x hxA y hyA
    linarith
  obtain ⟨u, huA, huMesh⟩ := hmeet
  exact ⟨u, huA, huMesh, (hA huA).2⟩

/-- If every connected piece of the old open skeleton meets the connected open part of the
mesh, their union is connected.  This is the set-theoretic core of the quantitative
mesh-hitting argument. -/
theorem meshOverlay_isConnected_diff_of_hits (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    {z₀ : Plane} (hz₀ : z₀ ∈ fresh) (delta : ℝ) (anchors : List Plane)
    (hhit : ∀ z ∈ P.tgt.skeletonSet \ modelCurve,
      ∃ A : Set Plane, A ⊆ P.tgt.skeletonSet \ modelCurve ∧
        IsPreconnected A ∧ z ∈ A ∧
          (A ∩ (Graph.pointSet (squareMesh delta fresh anchors) segmentDrawing \
            modelCurve)).Nonempty) :
    IsConnected
      (Graph.pointSet (Q.meshOverlay delta fresh anchors) segmentDrawing \ modelCurve) := by
  let M := Graph.pointSet (squareMesh delta fresh anchors) segmentDrawing \ modelCurve
  have hM : IsConnected M := squareMesh_isConnected_diff hfresh delta anchors hz₀
  obtain ⟨r₀, hr₀⟩ := hM.nonempty
  have hunion : IsConnected ((P.tgt.skeletonSet \ modelCurve) ∪ M) := by
    refine ⟨⟨r₀, Or.inr hr₀⟩, isPreconnected_of_forall r₀ ?_⟩
    intro z hz
    rcases hz with hzOld | hzMesh
    · obtain ⟨A, hA, hAconn, hzA, w, hwA, hwM⟩ := hhit z hzOld
      refine ⟨A ∪ M, Set.union_subset (hA.trans subset_union_left) subset_union_right,
        Or.inr hr₀, Or.inl hzA, ?_⟩
      exact hAconn.union' ⟨w, hwA, hwM⟩ hM.isPreconnected
    · exact ⟨M, subset_union_right, hr₀, hzMesh, hM.isPreconnected⟩
  rw [Q.meshOverlay_pointSet]
  have heq :
      (P.tgt.skeletonSet ∪
          Graph.pointSet (squareMesh delta fresh anchors) segmentDrawing) \ modelCurve =
        (P.tgt.skeletonSet \ modelCurve) ∪ M := by
    ext x
    constructor
    · rintro ⟨hxOld | hxMesh, hxOuter⟩
      · exact Or.inl ⟨hxOld, hxOuter⟩
      · exact Or.inr ⟨hxMesh, hxOuter⟩
    · rintro (⟨hxOld, hxOuter⟩ | ⟨hxMesh, hxOuter⟩)
      · exact ⟨Or.inl hxOld, hxOuter⟩
      · exact ⟨Or.inr hxMesh, hxOuter⟩
  rw [heq]
  exact hunion

/-- After injective edge relabelling, the combined overlay is a target extension as soon as its
two genuinely global assembly properties—2-connectivity and connectedness off the boundary—are
available.  Every local subdivision and geometric field is discharged above. -/
theorem isSourceExtension_relabelledMeshOverlay
    (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (delta : ℝ) (anchors : List Plane) (name : Piece → γ)
    (hname : InjOn name E(Q.meshOverlay delta fresh anchors))
    (htwo : (Q.meshOverlay delta fresh anchors).IsTwoConnected)
    (hconnected : IsConnected
      (Graph.pointSet (Q.meshOverlay delta fresh anchors) segmentDrawing \ modelCurve)) :
    IsSourceExtension P.tgt modelCurve (Plane.closedSquare 0 1)
      ((Q.meshOverlay delta fresh anchors).relabelEdges name hname)
      ((Q.meshOverlay delta fresh anchors).relabelDrawing name segmentDrawing) where
  finite := Graph.Finite.relabelEdges hname
  isDrawing := (Q.meshOverlay_isDrawing hfresh delta anchors).relabelEdges hname
  isTwoConnected := htwo.relabelEdges hname
  vertexSet_subset := by
    rw [Graph.vertexSet_relabelEdges]
    exact Q.targetVertices_subset_meshOverlay hfresh delta anchors
  skeletonSet_subset := by
    rw [Graph.pointSet_relabelEdges hname]
    exact Q.targetSkeleton_subset_meshOverlay delta fresh anchors
  edge_subset := by
    intro e he d hd hmeet
    obtain ⟨R, hR, rfl⟩ := hd
    rw [Graph.edgeArc_relabelDrawing hname hR,
      Graph.vertexSet_relabelEdges] at hmeet
    rw [Graph.edgeArc_relabelDrawing hname hR]
    exact Q.meshOverlay_edge_subset hfresh delta anchors he hR hmeet
  pointSet_subset := by
    rw [Graph.pointSet_relabelEdges hname]
    exact Q.meshOverlay_pointSet_subset hfresh delta anchors
  edge_dichotomy := by
    intro d hd
    obtain ⟨R, hR, rfl⟩ := hd
    rw [Graph.edgeArc_relabelDrawing hname hR,
      Graph.vertexSet_relabelEdges]
    exact Q.meshOverlay_edge_dichotomy hfresh delta anchors hR
  isConnected := by
    rw [Graph.pointSet_relabelEdges hname]
    exact hconnected

/-- The mesh-hitting condition is enough to discharge the connectedness field of the target
extension.  Thus only 2-connectivity and the quantitative fact that the mesh meets every
connected piece of the old open skeleton remain. -/
theorem isSourceExtension_relabelledMeshOverlay_of_hits
    (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    {z₀ : Plane} (hz₀ : z₀ ∈ fresh)
    (delta : ℝ) (anchors : List Plane) (name : Piece → γ)
    (hname : InjOn name E(Q.meshOverlay delta fresh anchors))
    (htwo : (Q.meshOverlay delta fresh anchors).IsTwoConnected)
    (hhit : ∀ z ∈ P.tgt.skeletonSet \ modelCurve,
      ∃ A : Set Plane, A ⊆ P.tgt.skeletonSet \ modelCurve ∧
        IsPreconnected A ∧ z ∈ A ∧
          (A ∩ (Graph.pointSet (squareMesh delta fresh anchors) segmentDrawing \
            modelCurve)).Nonempty) :
    IsSourceExtension P.tgt modelCurve (Plane.closedSquare 0 1)
      ((Q.meshOverlay delta fresh anchors).relabelEdges name hname)
      ((Q.meshOverlay delta fresh anchors).relabelDrawing name segmentDrawing) :=
  Q.isSourceExtension_relabelledMeshOverlay hfresh delta anchors name hname htwo
    (Q.meshOverlay_isConnected_diff_of_hits hfresh hz₀ delta anchors hhit)

/-- With a dense fresh boundary list, 2-connectivity and the nonempty-fresh requirement are
automatic.  The mesh-hitting condition is then the only remaining assembly hypothesis. -/
theorem isSourceExtension_relabelledMeshOverlay_of_dense_hits
    (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    {delta : ℝ} (hdense : FreshDense fresh delta) (hdelta : delta < 4)
    (anchors : List Plane) (name : Piece → γ)
    (hname : InjOn name E(Q.meshOverlay delta fresh anchors))
    (hhit : ∀ z ∈ P.tgt.skeletonSet \ modelCurve,
      ∃ A : Set Plane, A ⊆ P.tgt.skeletonSet \ modelCurve ∧
        IsPreconnected A ∧ z ∈ A ∧
          (A ∩ (Graph.pointSet (squareMesh delta fresh anchors) segmentDrawing \
            modelCurve)).Nonempty) :
    IsSourceExtension P.tgt modelCurve (Plane.closedSquare 0 1)
      ((Q.meshOverlay delta fresh anchors).relabelEdges name hname)
      ((Q.meshOverlay delta fresh anchors).relabelDrawing name segmentDrawing) := by
  obtain ⟨z, hz, -, -, -⟩ := exists_two_distinct_fresh_of_freshDense hdense hdelta
  exact Q.isSourceExtension_relabelledMeshOverlay_of_hits hfresh hz delta anchors name hname
    (Q.meshOverlay_isTwoConnected hfresh hdense hdelta anchors) hhit

/-- A sufficiently fine mesh gives the target extension from the local-width condition alone:
the radial diameter estimate supplies the mesh hits, while density supplies 2-connectivity. -/
theorem isSourceExtension_relabelledMeshOverlay_of_locallyWider
    (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    {delta : ℝ} (hdelta : 0 < delta) (hdense : FreshDense fresh delta)
    (hdelta4 : delta < 4) (hwide : OpenTargetLocallyWiderThan P delta)
    (anchors : List Plane) (name : Piece → γ)
    (hname : InjOn name E(Q.meshOverlay delta fresh anchors)) :
    IsSourceExtension P.tgt modelCurve (Plane.closedSquare 0 1)
      ((Q.meshOverlay delta fresh anchors).relabelEdges name hname)
      ((Q.meshOverlay delta fresh anchors).relabelDrawing name segmentDrawing) :=
  Q.isSourceExtension_relabelledMeshOverlay_of_dense_hits hfresh hdense hdelta4 anchors
    name hname (mesh_hits_openTarget_of_locallyWider P hdelta hdense hwide anchors)

/-- There is a positive scale below `4` such that every dense anchored mesh at that scale,
after fresh injective edge relabelling, is a complete target source extension. -/
theorem exists_scale_isSourceExtension_relabelledMeshOverlay
    (Q : TargetSegmentCover P) :
    ∃ delta : ℝ, 0 < delta ∧ delta < 4 ∧
      ∀ (fresh anchors : List Plane) (name : Piece → γ),
        (∀ z ∈ fresh, z ∈ modelCurve) → FreshDense fresh delta →
        (hname : InjOn name E(Q.meshOverlay delta fresh anchors)) →
        IsSourceExtension P.tgt modelCurve (Plane.closedSquare 0 1)
          ((Q.meshOverlay delta fresh anchors).relabelEdges name hname)
          ((Q.meshOverlay delta fresh anchors).relabelDrawing name segmentDrawing) := by
  obtain ⟨delta, hdelta, hdelta4, hwide⟩ := exists_fine_openTarget_scale P
  refine ⟨delta, hdelta, hdelta4, ?_⟩
  intro fresh anchors name hfresh hdense hname
  exact Q.isSourceExtension_relabelledMeshOverlay_of_locallyWider
    hfresh hdelta hdense hdelta4 hwide anchors name hname

/-- Fresh cell names for every edge of the combined target overlay, avoiding all names already
used by the current generated structure. -/
theorem exists_meshOverlay_edgeRelabeling
    [Infinite γ] (Q : TargetSegmentCover P) (delta : ℝ)
    (fresh anchors : List Plane) :
    ∃ name : Piece → γ, InjOn name E(Q.meshOverlay delta fresh anchors) ∧
      ∀ e ∈ E(Q.meshOverlay delta fresh anchors), name e ∉ P.str.cells :=
  exists_finiteGraph_edgeRelabeling_avoiding γ (Q.meshOverlay delta fresh anchors)
    P.str.cells P.str.finite_cells

/-- **Reverse finite transfer through the combined target/mesh overlay.**  Once the overlay is
a source extension, strong accessibility of its fresh anchors and avoidance of the finitely
many old nonouter target edges discharge all remaining reverse-ear hypotheses. -/
theorem finite_transfer_toward_source_relabelledMeshOverlay_of_outerCycle
    [Infinite γ] (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (hstrong : ∀ z ∈ fresh,
      StronglyAccessible (srcDom \ srcOuter) (P.homeo.invFun z))
    (havoid : FreshAvoidsTargetNonouterEdges P fresh)
    (delta : ℝ) (anchors : List Plane) (name : Piece → γ)
    (hname : InjOn name E(Q.meshOverlay delta fresh anchors))
    (hH : IsSourceExtension P.tgt modelCurve (Plane.closedSquare 0 1)
      ((Q.meshOverlay delta fresh anchors).relabelEdges name hname)
      ((Q.meshOverlay delta fresh anchors).relabelDrawing name segmentDrawing))
    (hcycle : S₀.OuterEdgesFormCycle) :
    ∃ (T : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1))
        (par : γ → γ),
      IsTargetTransferOf T P
        ((Q.meshOverlay delta fresh anchors).relabelEdges name hname)
        ((Q.meshOverlay delta fresh anchors).relabelDrawing name segmentDrawing) par :=
  finite_transfer_toward_source_of_relativeBoundaryGeometry hH
    (Q.newTargetBoundaryAnchored_relabelledMeshOverlay
      hfresh hstrong delta anchors name hname)
    (Q.noNewNonouterIncidenceAtBoundary_relabelledMeshOverlay
      hfresh havoid delta anchors name hname)
    hcycle

/-- At a locally wide scale, the dense clean overlay automatically supplies both the source
extension and its reverse finite transfer; fresh abstract edge names are chosen internally. -/
theorem exists_finite_transfer_toward_source_meshOverlay_of_locallyWider
    [Infinite γ] (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (hstrong : ∀ z ∈ fresh,
      StronglyAccessible (srcDom \ srcOuter) (P.homeo.invFun z))
    (havoid : FreshAvoidsTargetNonouterEdges P fresh)
    {delta : ℝ} (hdelta : 0 < delta) (hdense : FreshDense fresh delta)
    (hdelta4 : delta < 4) (hwide : OpenTargetLocallyWiderThan P delta)
    (anchors : List Plane) (hcycle : S₀.OuterEdgesFormCycle) :
    ∃ (name : Piece → γ) (hname : InjOn name E(Q.meshOverlay delta fresh anchors))
        (T : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1))
        (par : γ → γ),
      IsTargetTransferOf T P
        ((Q.meshOverlay delta fresh anchors).relabelEdges name hname)
        ((Q.meshOverlay delta fresh anchors).relabelDrawing name segmentDrawing) par := by
  obtain ⟨name, hname, -⟩ := Q.exists_meshOverlay_edgeRelabeling delta fresh anchors
  have hH := Q.isSourceExtension_relabelledMeshOverlay_of_locallyWider
    hfresh hdelta hdense hdelta4 hwide anchors name hname
  obtain ⟨T, par, hT⟩ :=
    Q.finite_transfer_toward_source_relabelledMeshOverlay_of_outerCycle
      hfresh hstrong havoid delta anchors name hname hH hcycle
  exact ⟨name, hname, T, par, hT⟩

/-- Every generated target has one positive scale below `4` at which any dense, accessible,
clean fresh list produces the complete reverse finite transfer through the combined overlay. -/
theorem exists_scale_finite_transfer_toward_source_meshOverlay
    [Infinite γ] (Q : TargetSegmentCover P) (hcycle : S₀.OuterEdgesFormCycle) :
    ∃ delta : ℝ, 0 < delta ∧ delta < 4 ∧
      ∀ (fresh anchors : List Plane),
        (∀ z ∈ fresh, z ∈ modelCurve) →
        (∀ z ∈ fresh,
          StronglyAccessible (srcDom \ srcOuter) (P.homeo.invFun z)) →
        FreshAvoidsTargetNonouterEdges P fresh → FreshDense fresh delta →
        ∃ (name : Piece → γ)
            (hname : InjOn name E(Q.meshOverlay delta fresh anchors))
            (T : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1))
            (par : γ → γ),
          IsTargetTransferOf T P
            ((Q.meshOverlay delta fresh anchors).relabelEdges name hname)
            ((Q.meshOverlay delta fresh anchors).relabelDrawing name segmentDrawing) par := by
  obtain ⟨delta, hdelta, hdelta4, hwide⟩ := exists_fine_openTarget_scale P
  refine ⟨delta, hdelta, hdelta4, ?_⟩
  intro fresh anchors hfresh hstrong havoid hdense
  exact Q.exists_finite_transfer_toward_source_meshOverlay_of_locallyWider
    hfresh hstrong havoid hdelta hdense hdelta4 hwide anchors hcycle

/-- The complete reverse-transfer scale may be forced below any prescribed positive bound. -/
theorem exists_scale_finite_transfer_toward_source_meshOverlay_lt
    [Infinite γ] (Q : TargetSegmentCover P) (hcycle : S₀.OuterEdgesFormCycle)
    {bound : ℝ} (hbound : 0 < bound) :
    ∃ delta : ℝ, 0 < delta ∧ delta < 4 ∧ delta < bound ∧
      ∀ (fresh anchors : List Plane),
        (∀ z ∈ fresh, z ∈ modelCurve) →
        (∀ z ∈ fresh,
          StronglyAccessible (srcDom \ srcOuter) (P.homeo.invFun z)) →
        FreshAvoidsTargetNonouterEdges P fresh → FreshDense fresh delta →
        ∃ (name : Piece → γ)
            (hname : InjOn name E(Q.meshOverlay delta fresh anchors))
            (T : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1))
            (par : γ → γ),
          IsTargetTransferOf T P
            ((Q.meshOverlay delta fresh anchors).relabelEdges name hname)
            ((Q.meshOverlay delta fresh anchors).relabelDrawing name segmentDrawing) par := by
  obtain ⟨delta, hdelta, hdelta4, hdeltabound, hwide⟩ :=
    exists_fine_openTarget_scale_lt P hbound
  refine ⟨delta, hdelta, hdelta4, hdeltabound, ?_⟩
  intro fresh anchors hfresh hstrong havoid hdense
  exact Q.exists_finite_transfer_toward_source_meshOverlay_of_locallyWider
    hfresh hstrong havoid hdelta hdense hdelta4 hwide anchors hcycle

end TargetSegmentCover

end Schoenflies

end

-- Schoenflies.StageTower
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/




/-!
# From a sequence of transferred stages to a `LimitTower`

Two interfaces in this library were designed from opposite ends and have never met.

* `Schoenflies.GeneratedPair` (`FiniteTransfer.lean`) is what `thm:finite-transfer` consumes and
  produces: one abstract cell structure, its two realizations, the skeleton homeomorphism, the
  two cell decompositions, and weak admissibility on both sides.
* `Schoenflies.CellStructure.LimitTower` (`LimitMap.lean`) is what the limit section consumes:
  the same data indexed by `ℕ`, plus the nesting and the two halves of `prop:shrinking-stars`.

This module joins them. `Schoenflies.StageSequence` is a sequence of `GeneratedPair`s carrying
exactly the extra data the recursion of `quantitative-refinement` produces at each step — the
shared parent map, the growth of the source skeleton, the nesting of the skeleton maps, and the
two shrinking estimates — and `StageSequence.limitTower` turns one into a `LimitTower` for the
concrete source and target of the problem.

Every field is either read off a
`GeneratedPair` or is one of the four recorded facts about the concrete domains. The point of
writing it before the recursion exists is that it pins the interface down: the recursion now has
a single named target, and any mismatch between what `thm:finite-transfer` delivers and what the
limit section demands shows up here rather than at the end. Two such mismatches would otherwise
have been easy to miss, and both check out:

* `LimitTower` wants the *same* parent map on both sides (`srcRefines` and `tgtRefines` along one
  `par n`). `IsPartialTransferOf` delivers exactly that — its `refines_src` and `refines_tgt`
  share `par` — which is `lem:refinement-compatibility`(c).
* `LimitTower` wants the two cell decompositions against *closed* domains `C ∪ D` and `Q`, and
  `GeneratedPair` is parametrized by exactly those two sets.

## The four facts about the concrete domains

`LimitTower` asks for the source domain to be closed and bounded and its interior open, and the
same for the target. On the source side `IsSeparating C` gives all three:
`Schoenflies.isClosed_union_inside`, `Schoenflies.union_inside_sdiff` with
`IsSeparating.isOpen_inside`, and boundedness through `C = frontier (inside C) ⊆ closure (inside C)`
— which is why `isBounded_dom` needs no extra hypothesis, though `LimitMap.lean` warns that it is
not optional (`Metric.diam` is `0` on an unbounded set). On the target side they are the standard
facts about the square.

## Blueprint

* `Schoenflies.StageSequence` — the output of the recursion of the section *Quantitative
  refinement*: the stage-`n` matched cellulations `(Γ_n, Γ'_n)` with their parent maps and the
  two convergence statements of `prop:shrinking-stars`.
* `Schoenflies.StageSequence.limitTower` — the passage to the head of the section *The limit
  homeomorphism of the interiors*, i.e. to `tex 2568`'s "we now forget how the decompositions
  were constructed".
* `Schoenflies.StageSequence.isHomeoOn_F`, `.interior_homeomorphism` —
  **`prop:interior-homeomorphism`** for a stage sequence, which is the third conjunct of
  `Schoenflies.HasLimitHomeomorphism`.
-/

open Bornology Filter Metric Set Topology
open scoped Graph

namespace Schoenflies

variable {γ : Type*} [Nonempty γ] {S₀ : CellStructure γ} {C : Set Plane}

/-! ### The concrete domains

`LimitTower` is stated for arbitrary closed domains; the construction uses two. These are the
facts it asks about them, collected so that `limitTower` below reads as a repackaging. -/

/-- The closed Jordan domain is bounded. `IsSeparating` does not say so directly — it says the
*inside* is bounded — but `C` is the frontier of the inside, hence inside its closure. -/
theorem isBounded_union_inside (hC : IsSeparating C) : IsBounded (C ∪ inside C) := by
  rw [Set.union_comm, ← (IsRegionOf.inside C).closure_eq hC]
  exact hC.isBounded_inside.closure

/-- The interior of the closed Jordan domain is open — after the rewriting `LimitTower` needs,
which asks for `IsOpen (dom \ bdry)` rather than `IsOpen (inside C)`. -/
theorem isOpen_union_inside_sdiff (hC : IsSeparating C) : IsOpen ((C ∪ inside C) \ C) := by
  rw [union_inside_sdiff]; exact hC.isOpen_inside

/-- The interior of the closed square is open, in the same shape. -/
theorem isOpen_closedSquare_sdiff_modelCurve :
    IsOpen (Plane.closedSquare 0 1 \ modelCurve) := by
  rw [closedSquare_sdiff_modelCurve]; exact Plane.isOpen_openSquare 0 1

/-! ### A sequence of transferred stages -/

/-- **The output of the recursion of *Quantitative refinement*.**

A sequence of generated matched cellulations of the closed Jordan domain and the closed square,
each refining its predecessor along one parent map shared by the two sides, with growing source
skeletons, nested skeleton maps, and the two convergence statements of `prop:shrinking-stars`.

Every field beyond `stage` and `base` is something the recursion establishes at the step that
produces it; none is a property of a single stage, which is why they cannot live in
`GeneratedPair`. -/
structure StageSequence (γ : Type*) [Nonempty γ] (S₀ : CellStructure γ) (C : Set Plane) where
  /-- The stage-`n` matched cellulation `(Γ_n, Γ'_n)`, with both realizations. -/
  stage : ℕ → GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1)
  /-- The parent map from stage `n + 1` to stage `n`, shared by the two sides. -/
  par : ℕ → γ → γ
  /-- Both compatible refinements, source-skeleton growth, and nesting of the skeleton maps. -/
  transition : ∀ n, StageTransition (stage (n + 1)) (stage n) (par n)
  /-- The uniform target mesh, `2 ε_n` of the blueprint. -/
  eps : ℕ → ℝ
  /-- **`prop:shrinking-stars`, the uniform half.** -/
  diam_tgtStar_le : ∀ n, ∀ ⦃σ⦄, σ ∈ (stage n).str.cells → diam ((stage n).tgt.star σ) ≤ eps n
  /-- …and the mesh tends to zero. -/
  tendsto_eps : Tendsto eps atTop (nhds 0)
  /-- **`prop:shrinking-stars`, the pointwise half.** -/
  tendsto_diam_srcStar : ∀ ⦃x⦄, x ∈ inside C →
    Tendsto (fun n => diam ((stage n).src.star ((stage n).src.carrier x))) atTop (nhds 0)
  /-- The combinatorial invariants hold at the base of `def:generated-structure`; every stage
  inherits them by `GeneratedPair.combInvariants`. -/
  base : S₀.CombInvariants
  /-- `C` separates the plane — `thm:jordan`, which the caller has. -/
  isSeparating : IsSeparating C

namespace StageSequence

variable (T : StageSequence γ S₀ C)

/-- Consecutive source realizations refine along the recorded parent map. -/
theorem refines_src (n : ℕ) :
    (T.stage (n + 1)).src.Refines (T.stage n).src (T.par n) :=
  (T.transition n).refines_src

/-- The target realizations refine along the same parent map. -/
theorem refines_tgt (n : ℕ) :
    (T.stage (n + 1)).tgt.Refines (T.stage n).tgt (T.par n) :=
  (T.transition n).refines_tgt

/-- The realized source skeletons grow from one stage to the next. -/
theorem skeletonSet_mono (n : ℕ) :
    (T.stage n).src.skeletonSet ⊆ (T.stage (n + 1)).src.skeletonSet :=
  (T.transition n).sourceSkeletonSet_subset

/-- Consecutive skeleton homeomorphisms agree on the preceding source skeleton. -/
theorem skelHomeo_succ (n : ℕ) :
    Set.EqOn (T.stage (n + 1)).homeo.toFun (T.stage n).homeo.toFun
      (T.stage n).src.skeletonSet :=
  (T.transition n).homeo_eqOn

/-- **The tower the limit section consumes.** Every field is read off the stages or is one of
the four facts about the two concrete domains; there is no mathematics here beyond the two
recorded above. -/
def limitTower : CellStructure.LimitTower γ where
  str n := (T.stage n).str
  src n := (T.stage n).src
  tgt n := (T.stage n).tgt
  skelHomeo n := (T.stage n).homeo
  par := T.par
  dom := C ∪ inside C
  bdry := C
  dom' := Plane.closedSquare 0 1
  bdry' := modelCurve
  eps := T.eps
  srcDecomp n := (T.stage n).src_isCellDecomposition
  tgtDecomp n := (T.stage n).tgt_isCellDecomposition
  comb n := (T.stage n).combInvariants T.base
  srcRefines := T.refines_src
  tgtRefines := T.refines_tgt
  srcOuterSet n := (T.stage n).src_isWeaklyAdmissible.outerSet_eq
  tgtOuterSet n := (T.stage n).tgt_isWeaklyAdmissible.outerSet_eq
  isClosed_dom := isClosed_union_inside T.isSeparating
  isClosed_dom' := Plane.isClosed_closedSquare 0 1
  isBounded_dom := isBounded_union_inside T.isSeparating
  isBounded_dom' := Plane.isBounded_closedSquare 0 1
  isOpen_int := isOpen_union_inside_sdiff T.isSeparating
  isOpen_int' := isOpen_closedSquare_sdiff_modelCurve
  skeletonSet_mono := T.skeletonSet_mono
  skelHomeo_succ := T.skelHomeo_succ
  diam_tgtStar_le := T.diam_tgtStar_le
  tendsto_eps := T.tendsto_eps
  tendsto_diam_srcStar := by
    intro x hx
    exact T.tendsto_diam_srcStar (by rwa [union_inside_sdiff] at hx)

@[simp] theorem limitTower_region : T.limitTower.region = inside C := union_inside_sdiff C

@[simp] theorem limitTower_region' : T.limitTower.region' = Plane.openSquare 0 1 :=
  closedSquare_sdiff_modelCurve

/-- **`prop:interior-homeomorphism` for a stage sequence**, in the `Schoenflies.IsHomeoOn` shape
`Schoenflies.HasLimitHomeomorphism` asks for: the limit map is a homeomorphism of the open
Jordan domain onto the open square. -/
theorem isHomeoOn_F :
    IsHomeoOn T.limitTower.F T.limitTower.inv (inside C) (Plane.openSquare 0 1) := by
  have h := T.limitTower.isHomeoOn_F
  rwa [limitTower_region, limitTower_region'] at h

/-- **`prop:skeleton-agreement`** for a stage sequence: on the closed domain the limit map agrees
with every stage's skeleton homeomorphism wherever that stage's skeleton reaches.

This is the bridge that will discharge `Schoenflies.HasAnchorCrosscuts`: the crosscut a stage
produces between two anchors lies in that stage's skeleton, so `F` carries it to the target
crosscut by the *finite* map, and `Schoenflies.image_sdiff_eq_of_eqOn` finishes. -/
theorem F_eq_skelHomeo {n : ℕ} {x : Plane} (hx : x ∈ (T.stage n).src.skeletonSet)
    (hxD : x ∈ C ∪ inside C) : T.limitTower.F x = (T.stage n).homeo.toFun x :=
  CellStructure.LimitTower.F_eq_skelHomeo hx hxD

end StageSequence

end Schoenflies

end

-- Schoenflies.FreshDenseSelection
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/




/-!
# Selecting a finite dense list of fresh boundary anchors

`FreshDense fresh delta` is the order-free condition used by the anchored square mesh: every
connected subset of the model curve avoiding `fresh` has diameter at most `delta / 2`.

A dense set of eligible anchors contains a finite list with this property.  For each pair of
model-curve points at distance at least `delta / 2`, two eligible anchors separate the pair.
The same anchors separate every nearby pair, because the complementary sides of the associated
cut arcs are open.  The far-pair set is compact, so finitely many such neighborhoods cover it.
Any connected set avoiding all selected anchors must therefore have the required diameter.

## Blueprint

* `Schoenflies.exists_finite_freshDense_of_dense` — a dense eligible subset of the model curve
  supplies a finite `FreshDense` list at every positive scale.
* `Schoenflies.TargetSegmentCover.MeshOverlayTransferData` — the complete output of one
  reverse overlay-transfer stage, packaged for the stage recursion.
* `Schoenflies.TargetSegmentCover.nonempty_meshOverlayTransferData_inside` — in the standard
  closed Jordan domain, separation and the outer-cycle invariant construct that stage data.
* `Schoenflies.TargetSegmentCover.MeshOverlayTransferData.diam_targetStar_lt` — the transferred
  target stars have diameter less than twice the selected mesh scale.
-/

open Metric Set Topology
open scoped Graph

namespace Schoenflies

/-- Removing finitely many forbidden points from a relatively dense subset of a Jordan curve
leaves it relatively dense.  The proof works in the curve subtype, which is a nontrivial
connected T₁ space and therefore has no isolated points. -/
theorem IsJordanCurve.subset_closure_sdiff_finite
    {C eligible forbidden : Set Plane} (hC : IsJordanCurve C)
    (heligible : eligible ⊆ C) (hdense : C ⊆ closure eligible)
    (hforbidden : forbidden.Finite) : C ⊆ closure (eligible \ forbidden) := by
  let eligible' : Set C := {x | x.1 ∈ eligible}
  let forbidden' : Set C := {x | x.1 ∈ forbidden}
  have heligibleImage : ((↑) : C → Plane) '' eligible' = eligible := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, heligible hx⟩, hx, rfl⟩
  have heligibleDense : Dense eligible' := by
    rw [Subtype.dense_iff, heligibleImage]
    exact hdense
  have hforbiddenFinite : forbidden'.Finite := by
    apply hforbidden.preimage
    exact Set.injOn_of_injective Subtype.val_injective
  letI : ConnectedSpace C := Subtype.connectedSpace hC.isConnected
  letI : Nontrivial C := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hC.exists_ne
    exact ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, fun h => hxy (congrArg Subtype.val h)⟩⟩
  have hcleanDense : Dense (eligible' \ forbidden') :=
    heligibleDense.sdiff_finite hforbiddenFinite
  rw [Subtype.dense_iff] at hcleanDense
  have hcleanImage : ((↑) : C → Plane) '' (eligible' \ forbidden') =
      eligible \ forbidden := by
    ext x
    constructor
    · rintro ⟨y, ⟨hyEligible, hyForbidden⟩, rfl⟩
      exact ⟨hyEligible, hyForbidden⟩
    · rintro ⟨hxEligible, hxForbidden⟩
      exact ⟨⟨x, heligible hxEligible⟩, ⟨hxEligible, hxForbidden⟩, rfl⟩
  rwa [hcleanImage] at hcleanDense

/-- A dense eligible subset of the model curve contains a finite list which separates every
pair of model-curve points at distance more than `delta / 2`. -/
theorem exists_finite_freshDense_of_dense {eligible : Set Plane}
    (heligible : eligible ⊆ modelCurve) (hdense : modelCurve ⊆ closure eligible)
    {delta : ℝ} (hdelta : 0 < delta) :
    ∃ fresh : List Plane, (∀ z ∈ fresh, z ∈ eligible) ∧ FreshDense fresh delta := by
  classical
  let farPairs : Set (Plane × Plane) :=
    modelCurve ×ˢ modelCurve ∩
      {q | delta / 2 ≤ dist q.1 q.2}
  have hfarClosed : IsClosed {q : Plane × Plane | delta / 2 ≤ dist q.1 q.2} :=
    isClosed_le continuous_const (continuous_fst.dist continuous_snd)
  have hfarCompact : IsCompact farPairs :=
    (isCompact_modelCurve.prod isCompact_modelCurve).inter_right hfarClosed
  have hseparate : ∀ q : farPairs,
      ∃ a ∈ eligible, ∃ b ∈ eligible, ∃ A₁ A₂ : Set Plane,
        a ≠ b ∧ IsCutPair modelCurve a b A₁ A₂ ∧
          q.1.1 ∈ A₁ ∧ q.1.1 ∉ A₂ ∧ q.1.2 ∈ A₂ ∧ q.1.2 ∉ A₁ := by
    intro q
    have hqCurve : q.1.1 ∈ modelCurve ∧ q.1.2 ∈ modelCurve := q.2.1
    have hqne : q.1.1 ≠ q.1.2 := by
      intro h
      have hle := q.2.2
      change delta / 2 ≤ dist q.1.1 q.1.2 at hle
      rw [h, dist_self] at hle
      linarith
    exact exists_separating_anchors isJordanCurve_modelCurve heligible hdense
      hqCurve.1 hqCurve.2 hqne
  choose a haEligible b hbEligible A₁ A₂ hab hcut hxA₁ hxA₂ hyA₂ hyA₁ using hseparate
  let U : farPairs → Set (Plane × Plane) := fun q => (A₂ q)ᶜ ×ˢ (A₁ q)ᶜ
  have hUopen : ∀ q, IsOpen (U q) := by
    intro q
    exact hcut q |>.snd.isArc.isClosed.isOpen_compl.prod
      (hcut q |>.fst.isArc.isClosed.isOpen_compl)
  have hfarCover : farPairs ⊆ ⋃ q, U q := by
    intro q hq
    exact Set.mem_iUnion.2 ⟨⟨q, hq⟩, hxA₂ ⟨q, hq⟩, hyA₁ ⟨q, hq⟩⟩
  obtain ⟨indices, hindices⟩ :=
    hfarCompact.elim_finite_subcover U hUopen hfarCover
  let fresh : List Plane := indices.toList.flatMap fun q => [a q, b q]
  refine ⟨fresh, ?_, ?_⟩
  · intro z hz
    obtain ⟨q, hq, hzq⟩ := List.mem_flatMap.1 hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hzq
    rcases hzq with rfl | rfl
    · exact haEligible q
    · exact hbEligible q
  · intro S hS hSconn x hx y hy
    by_contra hxy
    have hxyFar : delta / 2 ≤ dist x y := le_of_not_ge hxy
    have hpair : (x, y) ∈ farPairs := by
      exact ⟨⟨(hS hx).1, (hS hy).1⟩, hxyFar⟩
    obtain ⟨q, hqIndices, hqU⟩ := Set.mem_iUnion₂.1 (hindices hpair)
    have hqList : q ∈ indices.toList := by simpa using hqIndices
    have haFresh : a q ∈ fresh := by
      apply List.mem_flatMap.2
      exact ⟨q, hqList, by simp⟩
    have hbFresh : b q ∈ fresh := by
      apply List.mem_flatMap.2
      exact ⟨q, hqList, by simp⟩
    have haNotS : a q ∉ S := by
      intro haS
      exact (hS haS).2 haFresh
    have hbNotS : b q ∉ S := by
      intro hbS
      exact (hS hbS).2 hbFresh
    have hScover : S ⊆ (A₂ q)ᶜ ∪ (A₁ q)ᶜ := by
      intro z hzS
      have hzCurve : z ∈ modelCurve := (hS hzS).1
      have hzUnion : z ∈ A₁ q ∪ A₂ q := by
        rw [hcut q |>.union_eq]
        exact hzCurve
      rcases hzUnion with hzA₁ | hzA₂
      · by_cases hzA₂ : z ∈ A₂ q
        · have hzEnds : z ∈ ({a q, b q} : Set Plane) := by
            rw [← hcut q |>.inter_eq]
            exact ⟨hzA₁, hzA₂⟩
          rcases hzEnds with rfl | rfl
          · exact (haNotS hzS).elim
          · exact (hbNotS hzS).elim
        · exact Or.inl hzA₂
      · by_cases hzA₁ : z ∈ A₁ q
        · have hzEnds : z ∈ ({a q, b q} : Set Plane) := by
            rw [← hcut q |>.inter_eq]
            exact ⟨hzA₁, hzA₂⟩
          rcases hzEnds with rfl | rfl
          · exact (haNotS hzS).elim
          · exact (hbNotS hzS).elim
        · exact Or.inr hzA₁
    have hxOpen : x ∈ (A₂ q)ᶜ := hqU.1
    have hyOpen : y ∈ (A₁ q)ᶜ := hqU.2
    obtain ⟨z, hzS, hzA₂, hzA₁⟩ := hSconn
      (A₂ q)ᶜ (A₁ q)ᶜ
      (hcut q |>.snd.isArc.isClosed.isOpen_compl)
      (hcut q |>.fst.isArc.isClosed.isOpen_compl) hScover
      ⟨x, hx, hxOpen⟩ ⟨y, hy, hyOpen⟩
    have hzUnion : z ∈ A₁ q ∪ A₂ q := by
      rw [hcut q |>.union_eq]
      exact (hS hzS).1
    exact hzUnion.elim hzA₁ hzA₂

/-- A finite boundary list is a metric net at scale `delta`.  This explicit consequence is
retained for the boundary-continuity construction; `FreshDense` itself is the order-free
connected-component estimate needed by the target mesh. -/
def FreshNet (fresh : List Plane) (delta : ℝ) : Prop :=
  ∀ x ∈ modelCurve, ∃ z ∈ fresh, dist x z < delta

theorem FreshDense.mono {fresh fresh' : List Plane} {delta : ℝ}
    (h : FreshDense fresh delta) (hsub : ∀ z ∈ fresh, z ∈ fresh') :
    FreshDense fresh' delta := by
  intro A hA hAconn x hx y hy
  apply h A _ hAconn x hx y hy
  intro z hz
  have hz' := hA hz
  exact ⟨hz'.1, fun hzf => hz'.2 (hsub z hzf)⟩

theorem FreshNet.mono {fresh fresh' : List Plane} {delta : ℝ}
    (h : FreshNet fresh delta) (hsub : ∀ z ∈ fresh, z ∈ fresh') :
    FreshNet fresh' delta := by
  intro x hx
  obtain ⟨z, hz, hzx⟩ := h x hx
  exact ⟨z, hsub z hz, hzx⟩

/-- A relatively dense eligible subset of the compact model curve supplies a finite metric
net consisting entirely of eligible points. -/
theorem exists_finite_freshNet_of_dense {eligible : Set Plane}
    (hdense : modelCurve ⊆ closure eligible)
    {delta : ℝ} (hdelta : 0 < delta) :
    ∃ fresh : List Plane, (∀ z ∈ fresh, z ∈ eligible) ∧ FreshNet fresh delta := by
  let U : eligible → Set Plane := fun z => ball (z : Plane) delta
  have hcover : modelCurve ⊆ ⋃ z, U z := by
    intro x hx
    obtain ⟨z, hz, hzx⟩ := Metric.mem_closure_iff.1 (hdense hx) delta hdelta
    apply Set.mem_iUnion.2
    refine ⟨⟨z, hz⟩, ?_⟩
    exact mem_ball.2 hzx
  obtain ⟨indices, hindices⟩ :=
    isCompact_modelCurve.elim_finite_subcover U (fun _ => isOpen_ball) hcover
  let fresh : List Plane := indices.toList.map Subtype.val
  refine ⟨fresh, ?_, ?_⟩
  · intro z hz
    change z ∈ indices.toList.map Subtype.val at hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    exact w.property
  · intro x hx
    obtain ⟨z, hzi, hz⟩ := Set.mem_iUnion₂.1 (hindices hx)
    refine ⟨z, ?_, ?_⟩
    · apply List.mem_map.2
      exact ⟨z, by simpa using hzi, rfl⟩
    · exact mem_ball.1 hz

/-- The two finite selections can be combined without losing either property. -/
theorem exists_finite_freshDenseNet_of_dense {eligible : Set Plane}
    (heligible : eligible ⊆ modelCurve) (hdense : modelCurve ⊆ closure eligible)
    {delta : ℝ} (hdelta : 0 < delta) :
    ∃ fresh : List Plane, (∀ z ∈ fresh, z ∈ eligible) ∧
      FreshDense fresh delta ∧ FreshNet fresh delta := by
  obtain ⟨dense, hdenseMem, hdenseProp⟩ :=
    exists_finite_freshDense_of_dense heligible hdense hdelta
  obtain ⟨net, hnetMem, hnetProp⟩ :=
    exists_finite_freshNet_of_dense hdense hdelta
  refine ⟨dense ++ net, ?_, hdenseProp.mono ?_, hnetProp.mono ?_⟩
  · intro z hz
    rcases List.mem_append.1 hz with hz | hz
    · exact hdenseMem z hz
    · exact hnetMem z hz
  · exact fun z hz => List.mem_append_left _ hz
  · exact fun z hz => List.mem_append_right _ hz

/-! ### Fresh lists for a generated target overlay -/

namespace TargetSegmentCover

variable {S₀ : CellStructure γ} {srcOuter srcDom : Set Plane}
  {P : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1)}

/-- Strongly accessible points on the source boundary. -/
def accessibleSourceBoundary
    (_P : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1)) :
    Set Plane :=
  {x | x ∈ srcOuter ∧ StronglyAccessible (srcDom \ srcOuter) x}

/-- Boundary points whose source-side preimages are strongly accessible. -/
def accessibleTargetBoundary
    (P : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1)) :
    Set Plane :=
  {z | z ∈ modelCurve ∧
    StronglyAccessible (srcDom \ srcOuter) (P.homeo.invFun z)}

/-- Relative density of strongly accessible source-boundary points transports through the
current skeleton homeomorphism to relative density on the model curve. -/
theorem accessibleTargetBoundary_dense_of_source
    (P : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1))
    (hsource : srcOuter ⊆ closure (accessibleSourceBoundary P)) :
    modelCurve ⊆ closure (accessibleTargetBoundary P) := by
  intro z hzCurve
  rw [Metric.mem_closure_iff]
  intro epsilon hepsilon
  have hzTgtOuter : z ∈ P.tgt.outerSet := by
    rw [P.tgt_isWeaklyAdmissible.outerSet_eq]
    exact hzCurve
  have hzTgtSkeleton : z ∈ P.tgt.skeletonSet :=
    P.tgt.outerSet_subset_skeletonSet hzTgtOuter
  have hxSrcOuterSet : P.homeo.invFun z ∈ P.src.outerSet := by
    rw [← P.homeo.symm.image_outerSet]
    exact ⟨z, hzTgtOuter, rfl⟩
  have hxSrcOuter : P.homeo.invFun z ∈ srcOuter := by
    exact (Set.ext_iff.mp P.src_isWeaklyAdmissible.outerSet_eq _).mp
      hxSrcOuterSet
  have hxSrcSkeleton : P.homeo.invFun z ∈ P.src.skeletonSet :=
    P.src.outerSet_subset_skeletonSet hxSrcOuterSet
  have hright : P.homeo.toFun (P.homeo.invFun z) = z :=
    P.homeo.rightInvOn hzTgtSkeleton
  obtain ⟨delta, hdelta, hclose⟩ := Metric.continuousWithinAt_iff.1
    (P.homeo.continuousOn_toFun _ hxSrcSkeleton) epsilon hepsilon
  obtain ⟨x, hxAccessible, hxdist⟩ :=
    Metric.mem_closure_iff.1 (hsource hxSrcOuter) delta hdelta
  have hxSrcOuterSet' : x ∈ P.src.outerSet := by
    rw [P.src_isWeaklyAdmissible.outerSet_eq]
    exact hxAccessible.1
  have hxSrcSkeleton' : x ∈ P.src.skeletonSet :=
    P.src.outerSet_subset_skeletonSet hxSrcOuterSet'
  have hxTgtOuter : P.homeo.toFun x ∈ P.tgt.outerSet := by
    rw [← P.homeo.image_outerSet]
    exact ⟨x, hxSrcOuterSet', rfl⟩
  have hxCurve : P.homeo.toFun x ∈ modelCurve := by
    exact (Set.ext_iff.mp P.tgt_isWeaklyAdmissible.outerSet_eq _).mp
      hxTgtOuter
  have hleft : P.homeo.invFun (P.homeo.toFun x) = x :=
    P.homeo.leftInvOn hxSrcSkeleton'
  refine ⟨P.homeo.toFun x, ⟨hxCurve, ?_⟩, ?_⟩
  · rw [hleft]
    exact hxAccessible.2
  · have := hclose hxSrcSkeleton' (by rwa [dist_comm])
    rwa [hright, dist_comm] at this

/-- In the standard generated-pair setting, tangent density on the source region supplies the
density hypothesis needed by finite fresh-list selection. -/
theorem accessibleTargetBoundary_dense_of_region
    (P : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1))
    (hsep : IsSeparating srcOuter)
    (hregion : IsRegionOf srcOuter (srcDom \ srcOuter)) :
    modelCurve ⊆ closure (accessibleTargetBoundary P) :=
  accessibleTargetBoundary_dense_of_source P (tangent_dense hsep hregion)

/-- For the closed Jordan domain used by the stage tower, the required source region is
literally `inside srcOuter`, so accessible target-boundary density follows from
separation of the source curve. -/
theorem accessibleTargetBoundary_dense_inside
    {C : Set Plane}
    (P : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1))
    (hsep : IsSeparating C) :
    modelCurve ⊆ closure (accessibleTargetBoundary P) := by
  apply accessibleTargetBoundary_dense_of_region P hsep
  rw [union_inside_sdiff]
  exact IsRegionOf.inside C

/-- If accessible target-boundary points are relatively dense, then at every positive scale
there is a finite dense list of accessible points avoiding all old target vertices and hence
all old nonouter target-edge carriers. -/
theorem exists_clean_freshDense_of_accessibleTargetBoundary_dense
    (P : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1))
    (haccessible : modelCurve ⊆ closure (accessibleTargetBoundary P))
    {delta : ℝ} (hdelta : 0 < delta) :
    ∃ fresh : List Plane,
      (∀ z ∈ fresh, z ∈ modelCurve) ∧
      (∀ z ∈ fresh,
        StronglyAccessible (srcDom \ srcOuter) (P.homeo.invFun z)) ∧
      FreshAvoidsTargetNonouterEdges P fresh ∧ FreshDense fresh delta ∧
      FreshNet fresh delta := by
  letI : Graph.Finite P.tgt.graph :=
    CellStructure.Realization.finite_graph P.tgt
  have haccessibleSubset : accessibleTargetBoundary P ⊆ modelCurve :=
    fun _ hz => hz.1
  have hcleanDense : modelCurve ⊆
      closure (accessibleTargetBoundary P \ V(P.tgt.graph)) :=
    isJordanCurve_modelCurve.subset_closure_sdiff_finite
      haccessibleSubset haccessible (Graph.finite_vertexSet (G := P.tgt.graph))
  obtain ⟨fresh, hfreshClean, hdense, hnet⟩ := exists_finite_freshDenseNet_of_dense
    (Set.sdiff_subset.trans haccessibleSubset) hcleanDense hdelta
  have hfresh : ∀ z ∈ fresh, z ∈ modelCurve := by
    intro z hz
    exact (hfreshClean z hz).1.1
  have hstrong : ∀ z ∈ fresh,
      StronglyAccessible (srcDom \ srcOuter) (P.homeo.invFun z) := by
    intro z hz
    exact (hfreshClean z hz).1.2
  have havoidVertices : ∀ z ∈ fresh, z ∉ V(P.tgt.graph) := by
    intro z hz
    exact (hfreshClean z hz).2
  exact ⟨fresh, hfresh, hstrong,
    freshAvoidsTargetNonouterEdges_of_avoids_targetVertices hfresh havoidVertices,
    hdense, hnet⟩

/-- Dense accessible boundary points now suffice for the full overlay reverse transfer.  The
mesh scale, finite clean fresh list, fresh abstract edge names, and transferred generated pair
are all selected internally. -/
theorem exists_finite_transfer_toward_source_meshOverlay_of_accessibleBoundary_dense
    [Infinite γ] (Q : TargetSegmentCover P)
    (haccessible : modelCurve ⊆ closure (accessibleTargetBoundary P))
    (hcycle : S₀.OuterEdgesFormCycle) (anchors : List Plane) :
    ∃ (delta : ℝ) (fresh : List Plane),
      0 < delta ∧ delta < 4 ∧
      (∀ z ∈ fresh, z ∈ modelCurve) ∧
      (∀ z ∈ fresh,
        StronglyAccessible (srcDom \ srcOuter) (P.homeo.invFun z)) ∧
      FreshAvoidsTargetNonouterEdges P fresh ∧ FreshDense fresh delta ∧
      FreshNet fresh delta ∧
      ∃ (name : Piece → γ) (hname : InjOn name E(Q.meshOverlay delta fresh anchors))
          (T : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1))
          (par : γ → γ),
        IsTargetTransferOf T P
          ((Q.meshOverlay delta fresh anchors).relabelEdges name hname)
          ((Q.meshOverlay delta fresh anchors).relabelDrawing name segmentDrawing) par := by
  obtain ⟨delta, hdelta, hdelta4, htransfer⟩ :=
    Q.exists_scale_finite_transfer_toward_source_meshOverlay hcycle
  obtain ⟨fresh, hfresh, hstrong, havoid, hdense, hnet⟩ :=
    exists_clean_freshDense_of_accessibleTargetBoundary_dense
      P haccessible hdelta
  obtain ⟨name, hname, T, par, hT⟩ :=
    htransfer fresh anchors hfresh hstrong havoid hdense
  exact ⟨delta, fresh, hdelta, hdelta4, hfresh, hstrong, havoid, hdense, hnet,
    name, hname, T, par, hT⟩

/-- The complete finite data selected by one reverse overlay-transfer stage.  Packaging the
dependent edge relabelling and its transferred generated pair together makes this construction
directly usable by the stage recursion. -/
structure MeshOverlayTransferData (Q : TargetSegmentCover P) (anchors : List Plane) where
  /-- The positive mesh scale selected for this target. -/
  delta : ℝ
  /-- The finite accessible boundary-anchor list. -/
  fresh : List Plane
  delta_pos : 0 < delta
  delta_lt_four : delta < 4
  fresh_mem : ∀ z ∈ fresh, z ∈ modelCurve
  fresh_accessible : ∀ z ∈ fresh,
    StronglyAccessible (srcDom \ srcOuter) (P.homeo.invFun z)
  fresh_avoids : FreshAvoidsTargetNonouterEdges P fresh
  fresh_dense : FreshDense fresh delta
  /-- The selected points also form an explicit metric net on the target boundary. -/
  fresh_net : FreshNet fresh delta
  /-- Fresh abstract names for all edges of the finite overlay. -/
  name : Piece → γ
  name_inj : InjOn name E(Q.meshOverlay delta fresh anchors)
  /-- The generated pair after reverse transfer. -/
  pair : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1)
  /-- The abstract parent map of the transfer. -/
  parent : γ → γ
  transfer : IsTargetTransferOf pair P
    ((Q.meshOverlay delta fresh anchors).relabelEdges name name_inj)
    ((Q.meshOverlay delta fresh anchors).relabelDrawing name segmentDrawing) parent

/-- Dense accessible target-boundary points construct the packaged data for one complete
reverse overlay-transfer stage. -/
theorem nonempty_meshOverlayTransferData_of_accessibleBoundary_dense
    [Infinite γ] (Q : TargetSegmentCover P)
    (haccessible : modelCurve ⊆ closure (accessibleTargetBoundary P))
    (hcycle : S₀.OuterEdgesFormCycle) (anchors : List Plane) :
    Nonempty (MeshOverlayTransferData Q anchors) := by
  obtain ⟨delta, fresh, hdelta, hdelta4, hfresh, hstrong, havoid, hdense, hnet,
      name, hname, T, par, hT⟩ :=
    Q.exists_finite_transfer_toward_source_meshOverlay_of_accessibleBoundary_dense
      haccessible hcycle anchors
  exact ⟨{
    delta := delta
    fresh := fresh
    delta_pos := hdelta
    delta_lt_four := hdelta4
    fresh_mem := hfresh
    fresh_accessible := hstrong
    fresh_avoids := havoid
    fresh_dense := hdense
    fresh_net := hnet
    name := name
    name_inj := hname
    pair := T
    parent := par
    transfer := hT }⟩

/-- **Reverse overlay-transfer stage for a closed Jordan domain.** Tangent
density supplies the accessible anchors, finite deletion avoids the old target vertices, and
compactness selects a finite `FreshDense` list at the internally chosen mesh scale. -/
theorem nonempty_meshOverlayTransferData_inside
    [Infinite γ] {C : Set Plane}
    {P : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1)}
    (Q : TargetSegmentCover P) (hsep : IsSeparating C)
    (hcycle : S₀.OuterEdgesFormCycle) (anchors : List Plane) :
    Nonempty (MeshOverlayTransferData Q anchors) :=
  nonempty_meshOverlayTransferData_of_accessibleBoundary_dense Q
    (accessibleTargetBoundary_dense_inside P hsep) hcycle anchors

/-- The packaged reverse-transfer data can be selected below any positive prescribed scale. -/
theorem exists_meshOverlayTransferData_lt_of_accessibleBoundary_dense
    [Infinite γ] (Q : TargetSegmentCover P)
    (haccessible : modelCurve ⊆ closure (accessibleTargetBoundary P))
    (hcycle : S₀.OuterEdgesFormCycle) (anchors : List Plane)
    {bound : ℝ} (hbound : 0 < bound) :
    ∃ w : MeshOverlayTransferData Q anchors, w.delta < bound := by
  obtain ⟨delta, hdelta, hdelta4, hdeltabound, htransfer⟩ :=
    Q.exists_scale_finite_transfer_toward_source_meshOverlay_lt hcycle hbound
  obtain ⟨fresh, hfresh, hstrong, havoid, hdense, hnet⟩ :=
    exists_clean_freshDense_of_accessibleTargetBoundary_dense
      P haccessible hdelta
  obtain ⟨name, hname, T, par, hT⟩ :=
    htransfer fresh anchors hfresh hstrong havoid hdense
  exact ⟨{
    delta := delta
    fresh := fresh
    delta_pos := hdelta
    delta_lt_four := hdelta4
    fresh_mem := hfresh
    fresh_accessible := hstrong
    fresh_avoids := havoid
    fresh_dense := hdense
    fresh_net := hnet
    name := name
    name_inj := hname
    pair := T
    parent := par
    transfer := hT }, hdeltabound⟩

/-- In the standard closed Jordan domain, a reverse-transfer stage exists below every positive
prescribed scale. -/
theorem exists_meshOverlayTransferData_lt_inside
    [Infinite γ] {C : Set Plane}
    {P : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1)}
    (Q : TargetSegmentCover P) (hsep : IsSeparating C)
    (hcycle : S₀.OuterEdgesFormCycle) (anchors : List Plane)
    {bound : ℝ} (hbound : 0 < bound) :
    ∃ w : MeshOverlayTransferData Q anchors, w.delta < bound :=
  exists_meshOverlayTransferData_lt_of_accessibleBoundary_dense Q
    (accessibleTargetBoundary_dense_inside P hsep) hcycle anchors hbound

namespace MeshOverlayTransferData

variable {Q : TargetSegmentCover P} {anchors : List Plane}

/-- Every target face created by the reverse overlay transfer has diameter below the selected
mesh scale.  The target cell is connected and misses the new skeleton, hence lies in one bounded
face of the contained square mesh; `squareMesh_face_small` supplies the bound. -/
theorem diam_closure_targetFace_lt (w : MeshOverlayTransferData Q anchors)
    {F : γ} (hF : F ∈ w.pair.str.faces) :
    Metric.diam (closure (w.pair.tgt.cell F)) < w.delta := by
  obtain ⟨z, hz⟩ := w.pair.tgt_isFaceJordan.nonempty hF
  have hzOpen : z ∈ Plane.openSquare 0 1 := by
    have hzInterior := w.pair.tgt_face_subset_interior hF hz
    rwa [closedSquare_sdiff_modelCurve] at hzInterior
  have hmeshSkel :
      Graph.pointSet (squareMesh w.delta w.fresh anchors) segmentDrawing ⊆
        w.pair.tgt.skeletonSet := by
    rw [w.transfer.skeletonSet_eq, Graph.pointSet_relabelEdges]
    exact Q.squareMesh_subset_meshOverlay w.delta w.fresh anchors
  have hcellExterior : w.pair.tgt.cell F ⊆
      Graph.exterior (squareMesh w.delta w.fresh anchors) segmentDrawing := by
    intro x hxCell hxMesh
    exact Set.disjoint_left.1
      (w.pair.tgt.disjoint_cell_skeletonSet w.pair.tgt_isCellDecomposition hF)
      hxCell (hmeshSkel hxMesh)
  have hzExterior :
      z ∈ Graph.exterior (squareMesh w.delta w.fresh anchors) segmentDrawing :=
    hcellExterior hz
  have hcellFace : w.pair.tgt.cell F ⊆
      Graph.face (squareMesh w.delta w.fresh anchors) segmentDrawing z :=
    (w.pair.tgt_isFaceJordan.isConnected hF).isPreconnected.subset_connectedComponentIn
      hz hcellExterior
  have hfaceCurveCompl :
      Graph.face (squareMesh w.delta w.fresh anchors) segmentDrawing z ⊆ modelCurveᶜ := by
    intro x hxFace hxCurve
    exact Graph.face_subset_exterior _ _ _ hxFace
      (modelCurve_subset_squareMesh_pointSet w.delta w.fresh anchors hxCurve)
  have hfaceOpen :
      Graph.face (squareMesh w.delta w.fresh anchors) segmentDrawing z ⊆
        Plane.openSquare 0 1 := by
    have hcomp := (Graph.isConnected_face hzExterior).isPreconnected.subset_connectedComponentIn
      (Graph.mem_face hzExterior) hfaceCurveCompl
    rw [modelCurve_eq_frontier,
      connectedComponentIn_compl_frontier_closedSquare hzOpen] at hcomp
    exact hcomp
  have hfaceBounded : Bornology.IsBounded
      (Graph.face (squareMesh w.delta w.fresh anchors) segmentDrawing z) :=
    (Plane.isBounded_closedSquare 0 1).subset
      (hfaceOpen.trans (Plane.openSquare_subset_closedSquare 0 1))
  have hsmall := squareMesh_face_small w.fresh_mem w.delta_pos w.fresh_dense
    hzExterior hfaceBounded
  calc
    Metric.diam (closure (w.pair.tgt.cell F)) =
        Metric.diam (w.pair.tgt.cell F) := Metric.diam_closure _
    _ ≤ Metric.diam
        (Graph.face (squareMesh w.delta w.fresh anchors) segmentDrawing z) :=
      Metric.diam_mono hcellFace hfaceBounded
    _ < w.delta := hsmall.2

/-- Consequently every closed target star has diameter less than twice the selected scale. -/
theorem diam_targetStar_lt (w : MeshOverlayTransferData Q anchors)
    {σ : γ} (hσ : σ ∈ w.pair.str.cells) :
    Metric.diam (w.pair.tgt.star σ) < 2 * w.delta :=
  w.pair.tgt_isCellDecomposition.diam_star_lt w.pair.str_combInvariants
    (Plane.isBounded_closedSquare 0 1) hσ
    (fun _ hF _ => w.diam_closure_targetFace_lt hF)

end MeshOverlayTransferData

end TargetSegmentCover

end Schoenflies

end

-- Schoenflies.QuantitativeStages
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/



/-!
# Quantitative successor stages

The reverse half of the quantitative-refinement recursion is now a closed construction.  From
one generated pair over the closed Jordan domain and one requested positive bound, it selects an
exact finite target-segment cover, a sufficiently fine square-mesh overlay, finitely many clean
accessible boundary anchors, and the reverse finite transfer.  Its target stars are smaller than
the requested bound.

## Blueprint

* `Schoenflies.QuantitativeReverseStage` — all construction data for one reverse quantitative
  successor.
* `Schoenflies.exists_quantitativeReverseStage` — construction from separation
  and the persistent outer-cycle invariant.
* `Schoenflies.QuantitativeReverseStage.transition` — the output is a `StageTransition`.
* `Schoenflies.QuantitativeReverseStage.diam_targetStar_lt_bound` — the uniform half of
  `prop:shrinking-stars` at this successor.
* `Schoenflies.TargetFaceMesh.refine` — subsequent forward transfers preserve the target
  face-mesh estimate.
-/

open Set

namespace Schoenflies

variable {γ : Type*} {S₀ : CellStructure γ} {C : Set Plane}
  {P : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1)}

/-- A uniform mesh bound on the closed target 2-cells of a generated pair. -/
def TargetFaceMesh
    (P : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1))
    (bound : ℝ) : Prop :=
  ∀ {F : γ}, F ∈ P.str.faces → Metric.diam (closure (P.tgt.cell F)) < bound

namespace TargetFaceMesh

variable {T : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1)}
  {par : γ → γ} {bound : ℝ}

/-- A target face-mesh bound survives any compatible refinement. -/
theorem refine (hmesh : TargetFaceMesh P bound) (href : T.tgt.Refines P.tgt par) :
    TargetFaceMesh T bound := by
  intro F hF
  exact lt_of_le_of_lt
    (href.diam_cell_le P.tgt_isCellDecomposition
      (Plane.isBounded_closedSquare 0 1) (T.str.mem_cells_of_mem_faces hF))
    (hmesh (href.parent_mem_faces hF))

/-- In particular, direction (a) of finite transfer preserves the target mesh bound. -/
theorem forwardTransfer (hmesh : TargetFaceMesh P bound)
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (h : IsTransferOf T P H Hdraw par) : TargetFaceMesh T bound :=
  hmesh.refine h.refines_tgt

/-- A target face-mesh estimate gives the corresponding factor-two bound on every star. -/
theorem diam_star_lt (hmesh : TargetFaceMesh P bound)
    {σ : γ} (hσ : σ ∈ P.str.cells) :
    Metric.diam (P.tgt.star σ) < 2 * bound :=
  P.tgt_isCellDecomposition.diam_star_lt P.str_combInvariants
    (Plane.isBounded_closedSquare 0 1) hσ
    (fun _ hF _ => hmesh hF)

end TargetFaceMesh

/-- The complete output of one quantitatively bounded reverse-transfer successor. -/
structure QuantitativeReverseStage
    (P : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1))
    (anchors : List Plane) (bound : ℝ) where
  /-- A finite exact segment presentation of the old target skeleton. -/
  cover : TargetSegmentCover P
  /-- The chosen overlay and transferred generated pair. -/
  overlay : TargetSegmentCover.MeshOverlayTransferData cover anchors
  /-- Half the requested bound leaves room for the factor two in the star estimate. -/
  delta_lt_half_bound : overlay.delta < bound / 2

namespace QuantitativeReverseStage

variable {anchors : List Plane} {bound : ℝ}
  (w : QuantitativeReverseStage P anchors bound)

/-- The generated pair at the new successor stage. -/
abbrev pair : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1) :=
  w.overlay.pair

/-- The common abstract parent map from the successor to the old stage. -/
abbrev parent : γ → γ := w.overlay.parent

/-- Reverse finite transfer supplies exactly the common transition interface used by the tower. -/
theorem transition : StageTransition w.pair P w.parent :=
  w.overlay.transfer.stageTransition

/-- Every target star at the successor has diameter below the prescribed bound. -/
theorem diam_targetStar_lt_bound {σ : γ} (hσ : σ ∈ w.pair.str.cells) :
    Metric.diam (w.pair.tgt.star σ) < bound := by
  have hstar := w.overlay.diam_targetStar_lt hσ
  linarith [w.delta_lt_half_bound]

/-- The stronger face-level estimate retained by later forward refinements. -/
theorem targetFaceMesh : TargetFaceMesh w.pair w.overlay.delta := by
  intro F hF
  exact w.overlay.diam_closure_targetFace_lt hF

end QuantitativeReverseStage

/-- **Quantitative reverse successor.** Every generated stage over the closed
Jordan domain admits a reverse transferred refinement whose target stars are smaller than any
specified positive bound. -/
theorem exists_quantitativeReverseStage [Infinite γ]
    (P : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1))
    (hsep : IsSeparating C) (hcycle : S₀.OuterEdgesFormCycle)
    (anchors : List Plane) {bound : ℝ} (hbound : 0 < bound) :
    Nonempty (QuantitativeReverseStage P anchors bound) := by
  obtain ⟨Q⟩ := P.exists_targetSegmentCover
  have hhalf : 0 < bound / 2 := by positivity
  obtain ⟨w, hw⟩ := Q.exists_meshOverlayTransferData_lt_inside
    hsep hcycle anchors hhalf
  exact ⟨{ cover := Q, overlay := w, delta_lt_half_bound := hw }⟩

end Schoenflies

end

-- Schoenflies.SourceOverlay
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/



/-!
# Finite segment overlays on the source side

The outer source curve is deliberately not polygonal, but every nonouter source edge of a
generated pair is polygonal.  This module extracts an exact finite straight-segment cover of
that compact nonboundary carrier and overlays it with the local window grid.  It is the finite
geometric core of the forward half of the quantitative-refinement recursion.

## Blueprint

* `Schoenflies.SourceNonboundarySegmentCover` — an exact finite segment presentation of the
  current source nonboundary skeleton.
* `Schoenflies.GeneratedPair.exists_sourceNonboundarySegmentCover` — every generated pair has
  such a presentation.
* `Schoenflies.SourceNonboundarySegmentCover.localOverlay` — the old compact source core
  overlaid with one fine local grid.
* `Schoenflies.SourceNonboundarySegmentCover.LocalOverlayRelabeling.graph` — the finite inner
  overlay, freshly relabelled and adjoined to the old wild outer graph.
* `Schoenflies.SourceNonboundarySegmentCover.LocalOverlayRelabeling.isSourceExtension` — all
  local source-extension fields, leaving only the two global attachment properties explicit.
* `Schoenflies.SourceNonboundarySegmentCover.LocalOverlayRelabeling.
  isSourceExtension_of_source_connected_two_common` — the global properties follow from the
  carried source-connectedness invariant and two distinct common source/grid vertices.
-/

open Set
open scoped Graph

namespace Schoenflies

open Graph

namespace Graph

variable {β : Type*} {G H : Graph Plane β} {drawing drawing' : β → ℝ → Plane}

/-- Replacing a drawing by a pointwise equal parametrization on the graph's own edges preserves
all drawing axioms. -/
theorem isDrawing_congr_of_eqOn (h : G.IsDrawing drawing)
    (heq : ∀ {e : β}, e ∈ E(G) → drawing' e = drawing e) :
    G.IsDrawing drawing' where
  edge_param := by
    intro e he
    rw [heq he]
    exact h.edge_param he
  vertex_mem_edgeArc := by
    intro e x y v hxy hv hve
    rw [edgeArc, heq hxy.edge_mem] at hve
    exact h.vertex_mem_edgeArc hxy hv hve
  edge_inter := by
    intro e f he hf hef p hpe hpf
    rw [edgeArc, heq he] at hpe
    rw [edgeArc, heq hf] at hpf
    exact h.edge_inter he hf hef hpe hpf

/-- Compatible plane drawings whose carriers meet only at common vertices form a plane drawing
on their union. -/
theorem isDrawing_union_of_common_vertices (hG : G.IsDrawing drawing)
    (hH : H.IsDrawing drawing) (hcompat : G.Compatible H)
    (hcross : ∀ {p : Plane}, p ∈ pointSet G drawing → p ∈ pointSet H drawing →
      p ∈ V(G) ∧ p ∈ V(H)) :
    (G.union H).IsDrawing drawing := by
  have hGle : G ≤ G.union H := Graph.left_le_union _ _
  have hHle : H ≤ G.union H := hcompat.right_le_union
  have inc_of_mem (K : Graph Plane β) (hK : K.IsDrawing drawing)
      {e : β} (he : e ∈ E(K)) {p : Plane} (hpV : p ∈ V(K))
      (hpe : p ∈ edgeArc drawing e) : K.Inc e p := by
    obtain ⟨x, y, hxy⟩ := K.exists_isLink_of_mem_edgeSet he
    rcases hK.vertex_mem_edgeArc hxy hpV hpe with rfl | rfl
    · exact hxy.inc_left
    · exact hxy.inc_right
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rcases he with he | he
    · obtain ⟨hc, hi, hlink⟩ := hG.edge_param he
      exact ⟨hc, hi, hGle.isLink_mono hlink⟩
    · obtain ⟨hc, hi, hlink⟩ := hH.edge_param he
      exact ⟨hc, hi, hHle.isLink_mono hlink⟩
  · intro e x y v hxy hv hve
    rcases (hcompat.union_isLink).1 hxy with hxyG | hxyH
    · have hvG : v ∈ V(G) := by
        rcases hv with hvG | hvH
        · exact hvG
        · exact (hcross (Graph.edgeArc_subset_pointSet hxyG.edge_mem hve)
            (Graph.vertexSet_subset_pointSet hvH)).1
      exact hG.vertex_mem_edgeArc hxyG hvG hve
    · have hvH : v ∈ V(H) := by
        rcases hv with hvG | hvH
        · exact (hcross (Graph.vertexSet_subset_pointSet hvG)
            (Graph.edgeArc_subset_pointSet hxyH.edge_mem hve)).2
        · exact hvH
      exact hH.vertex_mem_edgeArc hxyH hvH hve
  · intro e f he hf hef p hpe hpf
    rcases he with heG | heH <;> rcases hf with hfG | hfH
    · obtain ⟨hpV, hpeInc, hpfInc⟩ := hG.edge_inter heG hfG hef hpe hpf
      exact ⟨Or.inl hpV, hpeInc.mono hGle, hpfInc.mono hGle⟩
    · obtain ⟨hpVG, hpVH⟩ := hcross
        (Graph.edgeArc_subset_pointSet heG hpe)
        (Graph.edgeArc_subset_pointSet hfH hpf)
      exact ⟨Or.inl hpVG, (inc_of_mem G hG heG hpVG hpe).mono hGle,
        (inc_of_mem H hH hfH hpVH hpf).mono hHle⟩
    · obtain ⟨hpVG, hpVH⟩ := hcross
        (Graph.edgeArc_subset_pointSet hfG hpf)
        (Graph.edgeArc_subset_pointSet heH hpe)
      exact ⟨Or.inl hpVG, (inc_of_mem H hH heH hpVH hpe).mono hHle,
        (inc_of_mem G hG hfG hpVG hpf).mono hGle⟩
    · obtain ⟨hpV, hpeInc, hpfInc⟩ := hH.edge_inter heH hfH hef hpe hpf
      exact ⟨Or.inr hpV, hpeInc.mono hHle, hpfInc.mono hHle⟩

/-- A nonempty walk in a plane drawing has connected geometric carrier. -/
theorem IsDrawing.isConnected_edgesCover_of_isWalk (h : G.IsDrawing drawing)
    {u v : Plane} {W : List β} (hW : G.IsWalk u W v) (hne : W ≠ []) :
    IsConnected (Graph.edgesCover drawing W) := by
  induction hW with
  | nil => exact (hne rfl).elim
  | @cons u w v e W hlink htail ih =>
      rw [Graph.edgesCover_cons]
      by_cases hWnil : W = []
      · subst W
        rw [Graph.edgesCover_nil, Set.union_empty]
        exact (h.edge_isArcBetween hlink).isArc.isConnected
      · apply IsConnected.union
          (Hs := (h.edge_isArcBetween hlink).isArc.isConnected)
          (Ht := ih hWnil)
        refine ⟨w, h.inc_mem_edgeArc hlink.inc_right, ?_⟩
        rw [← h.pointSet_pathGraphOf htail hWnil]
        apply Graph.vertexSet_subset_pointSet
        rw [Graph.pathGraphOf_vertexSet]
        exact Graph.mem_walkVertices_self

/-- The point set of a connected plane drawing is connected. -/
theorem IsDrawing.isConnected_pointSet (h : G.IsDrawing drawing) (hG : G.Connected) :
    IsConnected (Graph.pointSet G drawing) := by
  obtain ⟨c, hc⟩ := hG.nonempty
  have bridge : ∀ {u : Plane}, u ∈ V(G) →
      ∃ A : Set Plane, A ⊆ Graph.pointSet G drawing ∧ c ∈ A ∧ u ∈ A ∧ IsConnected A := by
    intro u hu
    by_cases hcu : c = u
    · subst u
      exact ⟨{c}, fun z hz => by
        rw [Set.mem_singleton_iff] at hz
        exact hz ▸ Graph.vertexSet_subset_pointSet hc,
        Set.mem_singleton c, Set.mem_singleton c, isConnected_singleton⟩
    · obtain ⟨W, hW⟩ := hG.reaches hc hu
      have hWne : W ≠ [] := by
        intro hnil
        subst W
        exact hcu hW.eq_of_nil
      have hsubset : Graph.edgesCover drawing W ⊆ Graph.pointSet G drawing := by
        intro z hz
        obtain ⟨e, heW, hze⟩ := Graph.mem_edgesCover_iff.1 hz
        exact Graph.edgeArc_subset_pointSet (hW.edge_mem heW) hze
      have hcW : c ∈ Graph.edgesCover drawing W := by
        rw [← h.pointSet_pathGraphOf hW hWne]
        apply Graph.vertexSet_subset_pointSet
        rw [Graph.pathGraphOf_vertexSet]
        exact Graph.mem_walkVertices_self
      have huW : u ∈ Graph.edgesCover drawing W := by
        rw [← h.pointSet_pathGraphOf hW hWne]
        apply Graph.vertexSet_subset_pointSet
        rw [Graph.pathGraphOf_vertexSet]
        exact hW.target_mem_walkVertices
      exact ⟨Graph.edgesCover drawing W, hsubset, hcW, huW,
        Schoenflies.Graph.IsDrawing.isConnected_edgesCover_of_isWalk h hW hWne⟩
  refine ⟨⟨c, Graph.vertexSet_subset_pointSet hc⟩, isPreconnected_of_forall c ?_⟩
  intro y hy
  rcases hy with hyV | hyE
  · obtain ⟨A, hA, hcA, hyA, hAconn⟩ := bridge hyV
    exact ⟨A, hA, hcA, hyA, hAconn.isPreconnected⟩
  · obtain ⟨e, he, hye⟩ := Set.mem_iUnion₂.1 hyE
    obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet he
    obtain ⟨A, hA, hcA, huA, hAconn⟩ := bridge huv.left_mem
    let B := Graph.edgeArc drawing e
    have hBconn : IsConnected B := (h.edge_isArcBetween huv).isArc.isConnected
    have huB : u ∈ B := h.inc_mem_edgeArc huv.inc_left
    refine ⟨A ∪ B, Set.union_subset hA (Graph.edgeArc_subset_pointSet he),
      Or.inl hcA, Or.inr hye, ?_⟩
    exact (IsConnected.union ⟨u, huA, huB⟩ hAconn hBconn).isPreconnected

end Graph

variable {γ : Type*} {S₀ : CellStructure γ}
  {srcOuter srcDom tgtOuter tgtDom : Set Plane}
  {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}

/-- A finite exact straight-segment presentation of the compact nonboundary source skeleton. -/
structure SourceNonboundarySegmentCover
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) where
  /-- The straight segments covering the nonboundary carrier. -/
  pieces : List Piece
  /-- No listed segment is degenerate. -/
  nondeg : ∀ Q ∈ pieces, Q.Nondeg
  /-- The listed segments occupy exactly the compact nonboundary source graph. -/
  cover_eq : cover pieces =
    Graph.pointSet P.sourceNonboundaryGraph P.src.drawing
  /-- Every listed segment came from one old nonouter source edge. -/
  source : ∀ Q ∈ pieces, ∃ e ∈ E(P.str.skel),
    e ∉ E(P.str.outerGraph) ∧ Q.seg ⊆ edgeArc P.src.drawing e

namespace GeneratedPair

/-- Every generated pair has a finite exact segment presentation of its compact polygonal
nonboundary source skeleton. -/
theorem exists_sourceNonboundarySegmentCover
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) :
    Nonempty (SourceNonboundarySegmentCover P) := by
  let G := P.sourceNonboundaryGraph
  have hdraw : G.IsDrawing P.src.drawing :=
    P.src.isDrawing.mono P.sourceNonboundaryGraph_le
  have hincident : ∀ z ∈ V(G), ∃ e, G.Inc e z := by
    intro z hz
    change z ∈ P.sourceNonboundaryVertices at hz
    obtain ⟨e, he, heOuter, hinc⟩ := hz
    obtain ⟨w, hlink⟩ := hinc
    have hz' : z ∈ P.sourceNonboundaryVertices :=
      ⟨e, he, heOuter, ⟨w, hlink⟩⟩
    have hw : w ∈ P.sourceNonboundaryVertices :=
      ⟨e, he, heOuter, hlink.inc_right⟩
    have hdeleted :
        (P.src.graph.deleteEdges E(P.str.outerGraph)).IsLink e z w := by
      rw [← Graph.restrict_edgeSet_sdiff_eq_deleteEdges, Graph.restrict_isLink]
      exact ⟨⟨he, heOuter⟩, hlink⟩
    exact ⟨e, w, hdeleted, hz', hw⟩
  have hpoly : ∀ e ∈ E(G), IsPolygonal (edgeArc P.src.drawing e) := by
    intro e he
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
    have heDeleted : e ∈ E(P.src.graph.deleteEdges E(P.str.outerGraph)) :=
      hxy.1.edge_mem
    obtain ⟨heSrc, heOuter⟩ := Graph.mem_edgeSet_deleteEdges_iff.1 heDeleted
    have heAbstract : e ∈ E(P.str.skel) := by
      rwa [P.src.edgeSet_graph] at heSrc
    exact P.src_isWeaklyAdmissible.isPolygonal heAbstract heOuter
  obtain ⟨pieces, hnd, hcover, hsource⟩ :=
    hdraw.exists_segmentCover hpoly hincident
  refine ⟨⟨pieces, hnd, hcover, ?_⟩⟩
  intro Q hQ
  obtain ⟨e, heG, hsub⟩ := hsource Q hQ
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet heG
  have heDeleted : e ∈ E(P.src.graph.deleteEdges E(P.str.outerGraph)) :=
    hxy.1.edge_mem
  obtain ⟨heSrc, heOuter⟩ := Graph.mem_edgeSet_deleteEdges_iff.1 heDeleted
  exact ⟨e, by rwa [P.src.edgeSet_graph] at heSrc, heOuter, hsub⟩

end GeneratedPair

namespace SourceNonboundarySegmentCover

variable (Q : SourceNonboundarySegmentCover P)

/-- The two finite segment families in the source local-grid overlay. -/
noncomputable def localPieces (p : Plane) (s epsilon : ℝ) : List Piece :=
  Q.pieces ++ localGridEdges p s (localGridCount s epsilon)

/-- The compact old source core overlaid with a fine local grid.  Old nonboundary vertices and
any prescribed attachment points are retained as overlay vertices. -/
noncomputable def localOverlay (p : Plane) (s epsilon : ℝ)
    (extra : List Plane) : Graph Plane Piece :=
  attachGraph (Q.localPieces p s epsilon)
    (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList)

instance localOverlay_finite (p : Plane) (s epsilon : ℝ) (extra : List Plane) :
    (Q.localOverlay p s epsilon extra).Finite := attachGraph_finite _ _

/-- Every source segment of the local overlay is nondegenerate. -/
theorem localPieces_nondeg {p : Plane} {s epsilon : ℝ} (hs : 0 < s) :
    ∀ R ∈ Q.localPieces p s epsilon, R.Nondeg := by
  intro R hR
  rcases List.mem_append.1 hR with hR | hR
  · exact Q.nondeg R hR
  · exact localGridEdges_nondeg hs (one_le_localGridCount s epsilon) R hR

/-- The source local overlay is a finite straight-line plane graph. -/
theorem localOverlay_isDrawing {p : Plane} {s epsilon : ℝ} (hs : 0 < s)
    (extra : List Plane) :
    Graph.IsDrawing (Q.localOverlay p s epsilon extra) segmentDrawing :=
  attachGraph_isDrawing (Q.localPieces_nondeg hs) _

/-- The local overlay occupies exactly the old compact source core together with the grid. -/
theorem localOverlay_pointSet (p : Plane) (s epsilon : ℝ) (extra : List Plane) :
    Graph.pointSet (Q.localOverlay p s epsilon extra) segmentDrawing =
      Graph.pointSet P.sourceNonboundaryGraph P.src.drawing ∪
        cover (localGridEdges p s (localGridCount s epsilon)) := by
  rw [localOverlay, attachGraph_pointSet, localPieces, cover_append, Q.cover_eq]

/-- The whole old compact source core is retained by the local overlay. -/
theorem sourceCore_subset_localOverlay (p : Plane) (s epsilon : ℝ)
    (extra : List Plane) :
    Graph.pointSet P.sourceNonboundaryGraph P.src.drawing ⊆
      Graph.pointSet (Q.localOverlay p s epsilon extra) segmentDrawing := by
  rw [Q.localOverlay_pointSet]
  exact subset_union_left

/-- The whole fine local grid is retained by the source overlay. -/
theorem localGrid_subset_localOverlay (p : Plane) (s epsilon : ℝ)
    (extra : List Plane) :
    cover (localGridEdges p s (localGridCount s epsilon)) ⊆
      Graph.pointSet (Q.localOverlay p s epsilon extra) segmentDrawing := by
  rw [Q.localOverlay_pointSet]
  exact subset_union_right

/-- Every vertex of the raw local grid is retained as a vertex of the combined straight-line
overlay. -/
theorem localGridVertices_subset_localOverlay {p : Plane} {s epsilon : ℝ}
    (hs : 0 < s) (extra : List Plane) :
    V(localGrid p s (localGridCount s epsilon)) ⊆
      V(Q.localOverlay p s epsilon extra) := by
  intro x hx
  rw [localGrid_eq, pieceListGraph_vertexSet] at hx
  simp only [endSet, Set.mem_setOf_eq] at hx
  obtain ⟨R, hR, hxR⟩ := hx
  change x ∈ V(overlayGraph (Q.localPieces p s epsilon)
    (attachPoints (Q.localPieces p s epsilon)
      (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList)))
  apply overlayGraph_mem_vertexSet_of_mem_cover (Q.localPieces_nondeg hs)
  · exact attachPoints_endsAreCut _ _ R
      (List.mem_append_right Q.pieces hR) x hxR
  · exact mem_cover_iff.2 ⟨R, List.mem_append_right Q.pieces hR, by
      rcases hxR with rfl | rfl
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _⟩

/-- Away from overlay vertices, an overlay edge meeting a raw local-grid edge is one of its
subdivision pieces. -/
theorem localOverlay_grid_edge_subset {p : Plane} {s epsilon : ℝ} (hs : 0 < s)
    (extra : List Plane) :
    ∀ {A : Piece}, A ∈ E(localGrid p s (localGridCount s epsilon)) → ∀ {R : Piece},
      R ∈ E(Q.localOverlay p s epsilon extra) →
      (edgeArc segmentDrawing R ∩
        (edgeArc segmentDrawing A \ V(Q.localOverlay p s epsilon extra))).Nonempty →
      edgeArc segmentDrawing R ⊆ edgeArc segmentDrawing A := by
  intro A hA R hR hmeet
  have hAList : A ∈ localGridEdges p s (localGridCount s epsilon) := by
    simpa only [localGrid_eq, pieceListGraph_mem_edgeSet] using hA
  obtain ⟨z, hzR, hzA, hznotOverlay⟩ := hmeet
  obtain ⟨R', hR', hzR', hR'A⟩ :=
    exists_overlayPiece_mem_subset
      (points := attachPoints (Q.localPieces p s epsilon)
        (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList))
      (P₀ := A) (List.mem_append_right Q.pieces hAList)
      (by rwa [edgeArc_segmentDrawing] at hzA)
  have hzR'Arc : z ∈ edgeArc segmentDrawing R' := by
    rwa [edgeArc_segmentDrawing]
  have hRR' : R = R' :=
    (Q.localOverlay_isDrawing hs extra).unique_edge_at
      hR hR' hznotOverlay hzR hzR'Arc
  rw [hRR', edgeArc_segmentDrawing, edgeArc_segmentDrawing]
  exact hR'A

/-- The straight-line local overlay contains a plane subdivision of the raw local grid. -/
theorem localGrid_isPlaneSubdivisionExtension {p : Plane} {s epsilon : ℝ}
    (hs : 0 < s) (extra : List Plane) :
    IsPlaneSubdivisionExtension
      (localGrid p s (localGridCount s epsilon)) segmentDrawing
      (Q.localOverlay p s epsilon extra) segmentDrawing where
  finite := inferInstance
  oldIsDrawing := localGrid_isDrawing hs (one_le_localGridCount s epsilon)
  isDrawing := Q.localOverlay_isDrawing hs extra
  vertexSet_subset := Q.localGridVertices_subset_localOverlay hs extra
  pointSet_subset := by
    rw [localGrid_eq, pieceListGraph_pointSet]
    exact Q.localGrid_subset_localOverlay p s epsilon extra
  edge_subset := by
    intro A hA R hR hmeet
    exact Q.localOverlay_grid_edge_subset hs extra hA hR hmeet

/-- Every edge of the source local overlay is a subsegment either of the old nonboundary
source cover or of the local grid. -/
theorem localOverlay_edge_source {p : Plane} {s epsilon : ℝ} {extra : List Plane}
    {R : Piece} (hR : R ∈ E(Q.localOverlay p s epsilon extra)) :
    (∃ A ∈ Q.pieces, R.seg ⊆ A.seg) ∨
      ∃ A ∈ localGridEdges p s (localGridCount s epsilon), R.seg ⊆ A.seg := by
  change R ∈ overlayPieces (Q.localPieces p s epsilon)
    (attachPoints (Q.localPieces p s epsilon)
      (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList)) at hR
  obtain ⟨R₀, hR₀, rfl⟩ := mem_overlayPieces.1 hR
  obtain ⟨A, hA, hsub, -⟩ := subdivide_subset _ _ R₀ hR₀
  rw [orientPiece_seg]
  rcases List.mem_append.1 hA with hA | hA
  · exact Or.inl ⟨A, hA, hsub⟩
  · exact Or.inr ⟨A, hA, hsub⟩

/-- Every vertex of the compact old source core is explicitly retained as a vertex of the
local overlay. -/
theorem sourceCoreVertices_subset_localOverlay {p : Plane} {s epsilon : ℝ}
    (hs : 0 < s) (extra : List Plane) :
    V(P.sourceNonboundaryGraph) ⊆ V(Q.localOverlay p s epsilon extra) := by
  intro x hx
  change x ∈ V(overlayGraph (Q.localPieces p s epsilon)
    (attachPoints (Q.localPieces p s epsilon)
      (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList)))
  apply overlayGraph_mem_vertexSet_of_mem_cover (Q.localPieces_nondeg hs)
  · apply mem_attachPoints_of_mem
    exact List.mem_append_right extra (by
      rw [Finset.mem_toList, mem_vertexFinset]
      exact hx)
  · rw [localPieces, cover_append, Q.cover_eq]
    exact Or.inl (Graph.vertexSet_subset_pointSet hx)

/-- Every old nonouter edge belongs to the compact source-core graph. -/
theorem sourceNonboundaryGraph_edge_mem {e : γ} (he : e ∈ E(P.str.skel))
    (heOuter : e ∉ E(P.str.outerGraph)) :
    e ∈ E(P.sourceNonboundaryGraph) := by
  obtain ⟨a, b, hab⟩ := P.str.skel.exists_isLink_of_mem_edgeSet he
  have habSrc := hab.map P.src.pos
  have heSrc : e ∈ E(P.src.graph) := by rwa [P.src.edgeSet_graph]
  have hdeleted : (P.src.graph.deleteEdges E(P.str.outerGraph)).IsLink
      e (P.src.pos a) (P.src.pos b) := by
    rw [← Graph.restrict_edgeSet_sdiff_eq_deleteEdges, Graph.restrict_isLink]
    exact ⟨⟨heSrc, heOuter⟩, habSrc⟩
  have ha : P.src.pos a ∈ P.sourceNonboundaryVertices :=
    ⟨e, heSrc, heOuter, habSrc.inc_left⟩
  have hb : P.src.pos b ∈ P.sourceNonboundaryVertices :=
    ⟨e, heSrc, heOuter, habSrc.inc_right⟩
  exact ⟨P.src.pos a, P.src.pos b, hdeleted, ha, hb⟩

/-- Away from overlay vertices, an inner-overlay edge meeting an old open nonboundary edge is
one of that edge's subdivision pieces. -/
theorem localOverlay_edge_subset {p : Plane} {s epsilon : ℝ} (hs : 0 < s)
    (extra : List Plane) :
    ∀ {e : γ}, e ∈ E(P.str.skel) → e ∉ E(P.str.outerGraph) → ∀ {R : Piece},
      R ∈ E(Q.localOverlay p s epsilon extra) →
      (edgeArc segmentDrawing R ∩
        (P.src.cell e \ V(Q.localOverlay p s epsilon extra))).Nonempty →
      edgeArc segmentDrawing R ⊆ edgeArc P.src.drawing e := by
  intro e he heOuter R hR hmeet
  obtain ⟨z, hzR, hzCell, hznotOverlay⟩ := hmeet
  obtain ⟨a, b, hab⟩ := P.str.skel.exists_isLink_of_mem_edgeSet he
  have hzOldArc : z ∈ edgeArc P.src.drawing e := by
    rw [P.src.cell_edge hab] at hzCell
    exact hzCell.1
  have hzCore : z ∈ Graph.pointSet P.sourceNonboundaryGraph P.src.drawing :=
    Graph.edgeArc_subset_pointSet
      (sourceNonboundaryGraph_edge_mem (P := P) he heOuter) hzOldArc
  have hzCover : z ∈ cover Q.pieces := by rwa [Q.cover_eq]
  obtain ⟨A, hA, hzA⟩ := ClosedPolygon.exists_of_mem_cover hzCover
  obtain ⟨g, hg, hgOuter, hAg⟩ := Q.source A hA
  have hzg : z ∈ edgeArc P.src.drawing g := hAg hzA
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
  have hAold : A.seg ⊆ edgeArc P.src.drawing e := by rwa [heg]
  obtain ⟨R', hR', hzR', hR'A⟩ :=
    exists_overlayPiece_mem_subset
      (points := attachPoints (Q.localPieces p s epsilon)
        (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList))
      (P₀ := A) (List.mem_append_left _ hA) hzA
  have hzR'Arc : z ∈ edgeArc segmentDrawing R' := by
    rwa [edgeArc_segmentDrawing]
  have hRR' : R = R' :=
    (Q.localOverlay_isDrawing hs extra).unique_edge_at
      hR hR' hznotOverlay hzR hzR'Arc
  rw [hRR', edgeArc_segmentDrawing]
  exact hR'A.trans hAold

/-! ### Containment in the source domain -/

/-- Every grid point with indices in range lies in the local grid's closed square. -/
theorem localGridPoint_mem_closedSquare {p : Plane} {s : ℝ} {k i j : ℕ}
    (hs : 0 < s) (hk : 1 ≤ k) (hi : i ≤ k) (hj : j ≤ k) :
    gridPt (localGridX p s k) (localGridY p s k) i j ∈ Plane.closedSquare p s := by
  have hxmono := (localGridX_strictMono (p := p) hs hk).monotone
  have hymono := (localGridY_strictMono (p := p) hs hk).monotone
  rw [Plane.closedSquare_eq_inter]
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, gridPt]
  constructor
  · constructor
    · calc
        p 0 - s = localGridX p s k 0 := (localGridX_zero p s k).symm
        _ ≤ localGridX p s k i := hxmono (Nat.zero_le i)
    · calc
        localGridX p s k i ≤ localGridX p s k k := hxmono hi
        _ = p 0 + s := localGridX_last hk
  · constructor
    · calc
        p 1 - s = localGridY p s k 0 := (localGridY_zero p s k).symm
        _ ≤ localGridY p s k j := hymono (Nat.zero_le j)
    · calc
        localGridY p s k j ≤ localGridY p s k k := hymono hj
        _ = p 1 + s := localGridY_last hk

/-- The complete local grid carrier lies in its closed square window. -/
theorem cover_localGridEdges_subset_closedSquare {p : Plane} {s : ℝ} {k : ℕ}
    (hs : 0 < s) (hk : 1 ≤ k) :
    cover (localGridEdges p s k) ⊆ Plane.closedSquare p s := by
  intro z hz
  obtain ⟨R, hR, hzR⟩ := mem_cover_iff.1 hz
  rcases (mem_gridEdges_iff hk hk).1 hR with
      ⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩
  · exact (Plane.convex_closedSquare p s).segment_subset
      (localGridPoint_mem_closedSquare hs hk (by omega) hj)
      (localGridPoint_mem_closedSquare hs hk (by omega) hj) hzR
  · exact (Plane.convex_closedSquare p s).segment_subset
      (localGridPoint_mem_closedSquare hs hk hi (by omega))
      (localGridPoint_mem_closedSquare hs hk hi (by omega)) hzR

/-- If the closed local window lies in the source domain, then so does the complete finite
inner overlay of the old nonboundary source skeleton with that grid. -/
theorem localOverlay_pointSet_subset {p : Plane} {s epsilon : ℝ} (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom) (extra : List Plane) :
    Graph.pointSet (Q.localOverlay p s epsilon extra) segmentDrawing ⊆ srcDom := by
  rw [Q.localOverlay_pointSet]
  apply Set.union_subset
  · exact (Graph.pointSet_mono P.sourceNonboundaryGraph_le).trans
      P.src_isWeaklyAdmissible.skeletonSet_subset
  · exact (cover_localGridEdges_subset_closedSquare hs
      (one_le_localGridCount s epsilon)).trans hwindow

/-- Every edge of the finite inner overlay is polygonal and its nonvertex points lie in the
open source domain.  For an old nonouter edge, weak admissibility puts its open 1-cell in the
interior; if the old arc touches the wild boundary, the touching point is an old core vertex
and hence an overlay vertex.  Grid-sourced edges lie in the chosen interior window. -/
theorem localOverlay_edge_dichotomy {p : Plane} {s epsilon : ℝ} (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) (extra : List Plane) :
    ∀ {R : Piece}, R ∈ E(Q.localOverlay p s epsilon extra) →
      IsPolygonal (edgeArc segmentDrawing R) ∧
        edgeArc segmentDrawing R \ V(Q.localOverlay p s epsilon extra) ⊆
          srcDom \ srcOuter := by
  intro R hR
  refine ⟨by rw [edgeArc_segmentDrawing]; exact isPolygonal_segment _ _, ?_⟩
  intro x hx
  have hxSeg : x ∈ R.seg := by
    rw [← edgeArc_segmentDrawing]
    exact hx.1
  rcases Q.localOverlay_edge_source hR with hOld | hGrid
  · obtain ⟨A, hA, hRA⟩ := hOld
    obtain ⟨e, he, heNotOuter, hAe⟩ := Q.source A hA
    obtain ⟨a, b, hab⟩ := P.str.skel.exists_isLink_of_mem_edgeSet he
    have hxe : x ∈ edgeArc P.src.drawing e := hAe (hRA hxSeg)
    have hxCell : x ∈ P.src.cell e := by
      rw [P.src.cell_edge hab]
      refine ⟨hxe, ?_⟩
      intro hxEnds
      have habSrc := hab.map P.src.pos
      rcases hxEnds with hxa | hxb
      · apply hx.2
        rw [hxa]
        apply Q.sourceCoreVertices_subset_localOverlay hs extra
        exact ⟨e, by rwa [P.src.edgeSet_graph], heNotOuter, habSrc.inc_left⟩
      · apply hx.2
        rw [hxb]
        apply Q.sourceCoreVertices_subset_localOverlay hs extra
        exact ⟨e, by rwa [P.src.edgeSet_graph], heNotOuter, habSrc.inc_right⟩
    exact P.src_isWeaklyAdmissible.cell_subset he heNotOuter hxCell
  · obtain ⟨A, hA, hRA⟩ := hGrid
    exact hwindow (cover_localGridEdges_subset_closedSquare hs
      (one_le_localGridCount s epsilon) (mem_cover_iff.2 ⟨A, hA, hRA hxSeg⟩))

/-- The compact nonboundary source carrier meets the wild outer curve only at vertices common
to the nonboundary and outer source graphs. -/
theorem sourceCore_inter_outer_vertices {x : Plane}
    (hxCore : x ∈ Graph.pointSet P.sourceNonboundaryGraph P.src.drawing)
    (hxOuter : x ∈ srcOuter) :
    x ∈ V(P.sourceNonboundaryGraph) ∧
      x ∈ V(P.str.outerGraph.map P.src.pos) := by
  have hxOuterSet : x ∈ P.src.outerSet := by
    rw [P.src_isWeaklyAdmissible.outerSet_eq]
    exact hxOuter
  change x ∈ Graph.pointSet (P.str.outerGraph.map P.src.pos) P.src.drawing at hxOuterSet
  have hxCoreV : x ∈ V(P.sourceNonboundaryGraph) := by
    rcases hxCore with hxV | hxE
    · exact hxV
    · obtain ⟨e, heCore, hxe⟩ := Set.mem_iUnion₂.1 hxE
      obtain ⟨a, b, habCore⟩ :=
        P.sourceNonboundaryGraph.exists_isLink_of_mem_edgeSet heCore
      have habSrc := P.sourceNonboundaryGraph_le.isLink_mono habCore
      have heDeleted : e ∈ E(P.src.graph.deleteEdges E(P.str.outerGraph)) :=
        habCore.1.edge_mem
      obtain ⟨heSrc, heNotOuter⟩ := Graph.mem_edgeSet_deleteEdges_iff.1 heDeleted
      have hxSrcV : x ∈ V(P.src.graph) := by
        rcases hxOuterSet with hxOuterV | hxOuterE
        · exact (P.str.outerGraph_le.map P.src.pos).vertexSet_mono hxOuterV
        · obtain ⟨f, hfOuterGraph, hxf⟩ := Set.mem_iUnion₂.1 hxOuterE
          have hfOuter : f ∈ E(P.str.outerGraph) := by
            rwa [Graph.edgeSet_map] at hfOuterGraph
          have hfSrc : f ∈ E(P.src.graph) := by
            rw [P.src.edgeSet_graph]
            exact P.str.outerGraph_le.edgeSet_mono hfOuter
          have hef : e ≠ f := fun hef => heNotOuter (hef ▸ hfOuter)
          exact (P.src.isDrawing.edge_inter heSrc hfSrc hef hxe hxf).1
      rcases P.src.isDrawing.vertex_mem_edgeArc habSrc hxSrcV hxe with hxa | hxb
      · exact hxa.symm ▸ habCore.left_mem
      · exact hxb.symm ▸ habCore.right_mem
  refine ⟨hxCoreV, ?_⟩
  rcases hxOuterSet with hxOuterV | hxOuterE
  · exact hxOuterV
  · obtain ⟨f, hfOuter, hxf⟩ := Set.mem_iUnion₂.1 hxOuterE
    obtain ⟨a, b, habOuter⟩ :=
      (P.str.outerGraph.map P.src.pos).exists_isLink_of_mem_edgeSet hfOuter
    have habSrc := (P.str.outerGraph_le.map P.src.pos).isLink_mono habOuter
    have hxSrcV := P.sourceNonboundaryGraph_le.vertexSet_mono hxCoreV
    rcases P.src.isDrawing.vertex_mem_edgeArc habSrc hxSrcV hxf with hxa | hxb
    · exact hxa.symm ▸ habOuter.left_mem
    · exact hxb.symm ▸ habOuter.right_mem

/-! ### Relabelling and adjoining the wild outer graph -/

/-- Fresh abstract edge names for the finite straight-line inner overlay. -/
structure LocalOverlayRelabeling (p : Plane) (s epsilon : ℝ) (extra : List Plane) where
  name : Piece → γ
  name_inj : InjOn name E(Q.localOverlay p s epsilon extra)
  name_fresh : ∀ R ∈ E(Q.localOverlay p s epsilon extra), name R ∉ P.str.cells

/-- An infinite cell-name type supplies a relabelling of the inner overlay disjoint from every
name already used by the current generated structure. -/
theorem exists_localOverlayRelabeling [Infinite γ]
    (p : Plane) (s epsilon : ℝ) (extra : List Plane) :
    Nonempty (Q.LocalOverlayRelabeling p s epsilon extra) := by
  obtain ⟨name, hname, hfresh⟩ := exists_finiteGraph_edgeRelabeling_avoiding γ
    (Q.localOverlay p s epsilon extra) P.str.cells P.str.finite_cells
  exact ⟨⟨name, hname, hfresh⟩⟩

namespace LocalOverlayRelabeling

variable {Q : SourceNonboundarySegmentCover P} {p : Plane} {s epsilon : ℝ}
  {extra : List Plane} (w : Q.LocalOverlayRelabeling p s epsilon extra)

/-- The old outer graph realized on the wild source curve. -/
abbrev outerGraph (_w : Q.LocalOverlayRelabeling p s epsilon extra) : Graph Plane γ :=
  P.str.outerGraph.map P.src.pos

/-- The finite inner overlay after allocation of fresh abstract edge names. -/
noncomputable abbrev innerGraph : Graph Plane γ :=
  (Q.localOverlay p s epsilon extra).relabelEdges w.name w.name_inj

/-- The mixed source extension graph. -/
noncomputable def graph : Graph Plane γ := w.outerGraph.union w.innerGraph

/-- The mixed drawing uses the original parametrizations on the wild outer edges and straight
segments on every freshly named inner edge. -/
noncomputable def drawing : γ → ℝ → Plane := by
  classical
  exact fun e =>
    if e ∈ E(P.str.outerGraph) then P.src.drawing e
    else (Q.localOverlay p s epsilon extra).relabelDrawing w.name segmentDrawing e

/-- The two edge families are disjoint and therefore compatible. -/
theorem compatible : w.outerGraph.Compatible w.innerGraph := by
  apply Graph.Compatible.of_disjoint_edgeSet
  rw [Set.disjoint_left, Graph.edgeSet_map, Graph.edgeSet_relabelEdges]
  intro e heOuter heInner
  obtain ⟨R, hR, hname⟩ := heInner
  rw [← hname] at heOuter
  exact w.name_fresh R hR
    (P.str.mem_cells_of_mem_edgeSet (P.str.outerGraph_le.edgeSet_mono heOuter))

/-- On an old outer edge the mixed drawing is the old source drawing. -/
theorem drawing_of_outer {e : γ} (he : e ∈ E(P.str.outerGraph)) :
    w.drawing e = P.src.drawing e := by simp [drawing, he]

/-- On an inner edge the mixed drawing is the relabelled straight-line drawing. -/
theorem drawing_of_inner {e : γ} (he : e ∈ E(w.innerGraph)) :
    w.drawing e =
      (Q.localOverlay p s epsilon extra).relabelDrawing w.name segmentDrawing e := by
  rw [drawing, if_neg]
  obtain ⟨R, hR, rfl⟩ := he
  exact fun heOuter => w.name_fresh R hR
    (P.str.mem_cells_of_mem_edgeSet (P.str.outerGraph_le.edgeSet_mono heOuter))

/-- The mixed drawing restricts to a plane drawing on the old wild outer graph. -/
theorem outer_isDrawing : w.outerGraph.IsDrawing w.drawing := by
  apply Schoenflies.Graph.isDrawing_congr_of_eqOn
    (P.src.isDrawing.mono (P.str.outerGraph_le.map P.src.pos))
  intro e he
  apply w.drawing_of_outer
  rwa [Graph.edgeSet_map] at he

/-- The mixed drawing restricts to a plane drawing on the straight-line inner overlay. -/
theorem inner_isDrawing (hs : 0 < s) : w.innerGraph.IsDrawing w.drawing := by
  apply Schoenflies.Graph.isDrawing_congr_of_eqOn
    ((Q.localOverlay_isDrawing hs extra).relabelEdges w.name_inj)
  intro e he
  exact w.drawing_of_inner he

/-- The old outer part of the mixed graph occupies exactly the wild source curve. -/
theorem outer_pointSet : Graph.pointSet w.outerGraph w.drawing = srcOuter := by
  calc
    Graph.pointSet w.outerGraph w.drawing =
        Graph.pointSet w.outerGraph P.src.drawing := by
      apply Graph.pointSet_congr
      intro e he
      simpa only [Graph.edgeArc] using congrArg (fun f : ℝ → Plane => f '' unitInterval)
        (w.drawing_of_outer (by rwa [Graph.edgeSet_map] at he))
    _ = P.src.outerSet := rfl
    _ = srcOuter := P.src_isWeaklyAdmissible.outerSet_eq

/-- The inner part occupies exactly the finite straight-line local overlay. -/
theorem inner_pointSet :
    Graph.pointSet w.innerGraph w.drawing =
      Graph.pointSet (Q.localOverlay p s epsilon extra) segmentDrawing := by
  calc
    Graph.pointSet w.innerGraph w.drawing =
        Graph.pointSet w.innerGraph
          ((Q.localOverlay p s epsilon extra).relabelDrawing w.name segmentDrawing) := by
      apply Graph.pointSet_congr
      intro e he
      simpa only [Graph.edgeArc] using congrArg (fun f : ℝ → Plane => f '' unitInterval)
        (w.drawing_of_inner he)
    _ = Graph.pointSet (Q.localOverlay p s epsilon extra) segmentDrawing :=
      Graph.pointSet_relabelEdges w.name_inj

/-- The mixed outer/inner source graph is a plane drawing whenever the local window lies in
the open source domain. -/
theorem graph_isDrawing (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    w.graph.IsDrawing w.drawing := by
  apply Schoenflies.Graph.isDrawing_union_of_common_vertices
    w.outer_isDrawing (w.inner_isDrawing hs) w.compatible
  intro x hxOuter hxInner
  rw [w.outer_pointSet] at hxOuter
  rw [w.inner_pointSet, Q.localOverlay_pointSet] at hxInner
  rcases hxInner with hxCore | hxGrid
  · obtain ⟨hxCoreV, hxOuterV⟩ :=
      sourceCore_inter_outer_vertices (P := P) hxCore hxOuter
    refine ⟨hxOuterV, ?_⟩
    rw [Graph.vertexSet_relabelEdges]
    exact Q.sourceCoreVertices_subset_localOverlay hs extra hxCoreV
  · have hxWindow := cover_localGridEdges_subset_closedSquare hs
      (one_le_localGridCount s epsilon) hxGrid
    exact ((hwindow hxWindow).2 hxOuter).elim

/-- The mixed source graph is finite. -/
theorem graph_finite : w.graph.Finite where
  finite_vertexSet := by
    rw [graph, Graph.vertexSet_union, outerGraph, Graph.vertexSet_map,
      Graph.vertexSet_relabelEdges]
    exact ((P.str.finite_vertexSet.subset P.str.outerGraph_le.vertexSet_mono).image
      P.src.pos).union (Graph.finite_vertexSet (Q.localOverlay p s epsilon extra))
  finite_edgeSet := by
    rw [graph, Graph.edgeSet_union, outerGraph, Graph.edgeSet_map,
      Graph.edgeSet_relabelEdges]
    exact (P.str.finite_edgeSet.subset P.str.outerGraph_le.edgeSet_mono).union
      ((Graph.finite_edgeSet (Q.localOverlay p s epsilon extra)).image w.name)

/-- The mixed source graph occupies the wild outer curve, the old compact nonboundary
carrier, and the complete local grid. -/
theorem graph_pointSet :
    Graph.pointSet w.graph w.drawing =
      srcOuter ∪ (Graph.pointSet P.sourceNonboundaryGraph P.src.drawing ∪
        cover (localGridEdges p s (localGridCount s epsilon))) := by
  rw [graph, Graph.pointSet_union, w.outer_pointSet, w.inner_pointSet,
    Q.localOverlay_pointSet]

/-- The complete old source skeleton is retained by the mixed graph. -/
theorem sourceSkeleton_subset_graph :
    P.src.skeletonSet ⊆ Graph.pointSet w.graph w.drawing := by
  rw [P.skeletonSet_eq_sourceNonboundaryGraph_union, w.graph_pointSet]
  intro x hx
  rcases hx with hxCore | hxOuter
  · exact Or.inr (Or.inl hxCore)
  · exact Or.inl hxOuter

/-- Every old source vertex is explicitly retained as a mixed-graph vertex. -/
theorem sourceVertices_subset_graph (hs : 0 < s) :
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
  · rw [graph, Graph.vertexSet_union]
    exact Or.inl
      (((P.str.outerGraph_le.map P.src.pos).inc_congr
        (by rwa [Graph.edgeSet_map])).2 hinc).vertex_mem
  · have hxCore : x ∈ V(P.sourceNonboundaryGraph) := by
      change x ∈ P.sourceNonboundaryVertices
      exact ⟨e, heSrc, heOuter, hinc⟩
    rw [graph, Graph.vertexSet_union]
    exact Or.inr (by
      rw [Graph.vertexSet_relabelEdges]
      exact Q.sourceCoreVertices_subset_localOverlay hs extra hxCore)

/-- The mixed source graph stays in the closed source domain. -/
theorem graph_pointSet_subset (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    Graph.pointSet w.graph w.drawing ⊆ srcDom := by
  rw [graph, Graph.pointSet_union]
  apply Set.union_subset
  · rw [w.outer_pointSet, ← P.src_isWeaklyAdmissible.outerSet_eq]
    exact (Graph.pointSet_mono (P.str.outerGraph_le.map P.src.pos)).trans
      P.src_isWeaklyAdmissible.skeletonSet_subset
  · rw [w.inner_pointSet]
    exact Q.localOverlay_pointSet_subset hs (hwindow.trans sdiff_subset) extra

/-- Every mixed edge is either an old outer edge on the wild curve or a polygonal inner edge
whose nonvertex points lie in the open source domain. -/
theorem graph_edge_dichotomy (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    ∀ {e : γ}, e ∈ E(w.graph) → edgeArc w.drawing e ⊆ srcOuter ∨
      (IsPolygonal (edgeArc w.drawing e) ∧
        edgeArc w.drawing e \ V(w.graph) ⊆ srcDom \ srcOuter) := by
  intro e he
  rcases he with heOuter | heInner
  · exact Or.inl (by
      intro x hx
      rw [← w.outer_pointSet]
      exact Graph.edgeArc_subset_pointSet heOuter hx)
  · obtain ⟨R, hR, rfl⟩ := heInner
    have hname : w.name R ∈ E(w.innerGraph) := ⟨R, hR, rfl⟩
    have hdrawing := w.drawing_of_inner hname
    have harc : edgeArc w.drawing (w.name R) = edgeArc segmentDrawing R := by
      calc
        edgeArc w.drawing (w.name R) =
            edgeArc ((Q.localOverlay p s epsilon extra).relabelDrawing
              w.name segmentDrawing) (w.name R) := by
          simpa only [Graph.edgeArc] using congrArg
            (fun f : ℝ → Plane => f '' unitInterval) hdrawing
        _ = edgeArc segmentDrawing R :=
          Graph.edgeArc_relabelDrawing w.name_inj hR
    rw [harc]
    obtain ⟨hpoly, hinterior⟩ := Q.localOverlay_edge_dichotomy hs hwindow extra hR
    refine Or.inr ⟨hpoly, ?_⟩
    intro x hx
    apply hinterior
    refine ⟨hx.1, ?_⟩
    intro hxVertex
    apply hx.2
    rw [graph, Graph.vertexSet_union]
    exact Or.inr (by rwa [Graph.vertexSet_relabelEdges])

/-- An edge of the mixed graph meeting an old open source edge away from mixed vertices is one
of that edge's subdivision pieces. -/
theorem graph_edge_subset (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    ∀ {e : γ}, e ∈ E(P.str.skel) → ∀ {f : γ}, f ∈ E(w.graph) →
      (edgeArc w.drawing f ∩ (P.src.cell e \ V(w.graph))).Nonempty →
      edgeArc w.drawing f ⊆ edgeArc P.src.drawing e := by
  intro e he f hf hmeet
  obtain ⟨z, hzf, hzCell, hznotGraph⟩ := hmeet
  obtain ⟨a, b, hab⟩ := P.str.skel.exists_isLink_of_mem_edgeSet he
  have hze : z ∈ edgeArc P.src.drawing e := by
    rw [P.src.cell_edge hab] at hzCell
    exact hzCell.1
  rcases hf with hfOuter | hfInner
  · have hfAbstract : f ∈ E(P.str.outerGraph) := by
      rwa [Graph.edgeSet_map] at hfOuter
    have hzfSrc : z ∈ edgeArc P.src.drawing f := by
      have hdraw := w.drawing_of_outer hfAbstract
      simpa only [Graph.edgeArc] using
        (congrArg (fun g : ℝ → Plane => g '' unitInterval) hdraw ▸ hzf)
    have hznotOld : z ∉ V(P.src.graph) := fun hzOld =>
      hznotGraph (w.sourceVertices_subset_graph hs hzOld)
    have hef : e = f := P.src.isDrawing.unique_edge_at
      (by rw [Graph.edgeSet_map]; exact he)
      (by rw [Graph.edgeSet_map]; exact P.str.outerGraph_le.edgeSet_mono hfAbstract)
      hznotOld hze hzfSrc
    subst f
    have hdraw := w.drawing_of_outer hfAbstract
    rw [Graph.edgeArc, hdraw]
    intro y hy
    exact hy
  · obtain ⟨R, hR, rfl⟩ := hfInner
    have hname : w.name R ∈ E(w.innerGraph) := ⟨R, hR, rfl⟩
    have hdrawing := w.drawing_of_inner hname
    have harc : edgeArc w.drawing (w.name R) = edgeArc segmentDrawing R := by
      calc
        edgeArc w.drawing (w.name R) =
            edgeArc ((Q.localOverlay p s epsilon extra).relabelDrawing
              w.name segmentDrawing) (w.name R) := by
          simpa only [Graph.edgeArc] using congrArg
            (fun g : ℝ → Plane => g '' unitInterval) hdrawing
        _ = edgeArc segmentDrawing R :=
          Graph.edgeArc_relabelDrawing w.name_inj hR
    by_cases heOuter : e ∈ E(P.str.outerGraph)
    · exfalso
      have heMixed : e ∈ E(w.graph) := Or.inl (by
        rw [Graph.edgeSet_map]
        exact heOuter)
      have hne : e ≠ w.name R := fun heq =>
        w.name_fresh R hR (heq ▸ P.str.mem_cells_of_mem_edgeSet he)
      have hzeMixed : z ∈ edgeArc w.drawing e := by
        have hdraw := w.drawing_of_outer heOuter
        simpa only [Graph.edgeArc] using
          (congrArg (fun g : ℝ → Plane => g '' unitInterval) hdraw ▸ hze)
      have hzVertex :=
        (w.graph_isDrawing hs hwindow).edge_inter heMixed (Or.inr hname) hne
          hzeMixed hzf |>.1
      exact hznotGraph hzVertex
    · rw [harc]
      apply Q.localOverlay_edge_subset hs extra he heOuter hR
      refine ⟨z, harc ▸ hzf, hzCell, ?_⟩
      intro hzLocal
      apply hznotGraph
      rw [graph, Graph.vertexSet_union]
      exact Or.inr (by rwa [Graph.vertexSet_relabelEdges])

/-- The mixed graph contains a plane subdivision of the complete old source drawing. -/
theorem source_isPlaneSubdivisionExtension (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    IsPlaneSubdivisionExtension P.src.graph P.src.drawing w.graph w.drawing where
  finite := w.graph_finite
  oldIsDrawing := P.src.isDrawing
  isDrawing := w.graph_isDrawing hs hwindow
  vertexSet_subset := w.sourceVertices_subset_graph hs
  pointSet_subset := w.sourceSkeleton_subset_graph
  edge_subset := by
    intro e he f hf hmeet
    have heAbstract : e ∈ E(P.str.skel) := by
      simpa only [P.src.edgeSet_graph] using he
    obtain ⟨z, hzf, hze, hznot⟩ := hmeet
    obtain ⟨a, b, hab⟩ := P.str.skel.exists_isLink_of_mem_edgeSet heAbstract
    apply w.graph_edge_subset hs hwindow heAbstract hf
    refine ⟨z, hzf, ?_, hznot⟩
    rw [P.src.cell_edge hab]
    refine ⟨hze, ?_⟩
    rintro (rfl | rfl)
    · exact hznot (w.sourceVertices_subset_graph hs (hab.map P.src.pos).left_mem)
    · exact hznot (w.sourceVertices_subset_graph hs (hab.map P.src.pos).right_mem)

/-- The trace of the old source skeleton in the mixed graph remains 2-connected. -/
theorem sourceTrace_isTwoConnected (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    (Graph.traceGraph w.graph w.drawing P.src.skeletonSet).IsTwoConnected :=
  (w.source_isPlaneSubdivisionExtension hs hwindow).trace_isTwoConnected
    P.src_isWeaklyAdmissible.isTwoConnected

/-- Every raw local-grid vertex is retained in the mixed graph. -/
theorem localGridVertices_subset_graph (hs : 0 < s) :
    V(localGrid p s (localGridCount s epsilon)) ⊆ V(w.graph) := by
  intro x hx
  rw [graph, Graph.vertexSet_union]
  exact Or.inr (by
    rw [Graph.vertexSet_relabelEdges]
    exact Q.localGridVertices_subset_localOverlay hs extra hx)

/-- The entire raw local-grid carrier is retained in the mixed graph. -/
theorem localGrid_subset_graph :
    Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing ⊆
      Graph.pointSet w.graph w.drawing := by
  rw [localGrid_eq, pieceListGraph_pointSet, w.graph_pointSet]
  intro x hx
  exact Or.inr (Or.inr hx)

/-- An edge of the mixed graph meeting a raw local-grid edge away from mixed vertices is a
subdivision piece of that grid edge.  An old outer edge cannot meet the grid at all because
the grid window is strictly inside the source domain. -/
theorem graph_grid_edge_subset (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    ∀ {A : Piece}, A ∈ E(localGrid p s (localGridCount s epsilon)) → ∀ {f : γ},
      f ∈ E(w.graph) →
      (edgeArc w.drawing f ∩
        (edgeArc segmentDrawing A \ V(w.graph))).Nonempty →
      edgeArc w.drawing f ⊆ edgeArc segmentDrawing A := by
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
      exact Graph.edgeArc_subset_pointSet hfOuter hzf
    exact (hwindow hzWindow).2 hzOuter
  · obtain ⟨R, hR, rfl⟩ := hfInner
    have hname : w.name R ∈ E(w.innerGraph) := ⟨R, hR, rfl⟩
    have hdrawing := w.drawing_of_inner hname
    have harc : edgeArc w.drawing (w.name R) = edgeArc segmentDrawing R := by
      calc
        edgeArc w.drawing (w.name R) =
            edgeArc ((Q.localOverlay p s epsilon extra).relabelDrawing
              w.name segmentDrawing) (w.name R) := by
          simpa only [Graph.edgeArc] using congrArg
            (fun g : ℝ → Plane => g '' unitInterval) hdrawing
        _ = edgeArc segmentDrawing R :=
          Graph.edgeArc_relabelDrawing w.name_inj hR
    rw [harc]
    apply Q.localOverlay_grid_edge_subset hs extra hA hR
    refine ⟨z, harc ▸ hzf, hzA, ?_⟩
    intro hzLocal
    apply hznotGraph
    rw [graph, Graph.vertexSet_union]
    exact Or.inr (by rwa [Graph.vertexSet_relabelEdges])

/-- The mixed graph also contains a plane subdivision of the raw local grid. -/
theorem localGrid_isPlaneSubdivisionExtension (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    IsPlaneSubdivisionExtension
      (localGrid p s (localGridCount s epsilon)) segmentDrawing
      w.graph w.drawing where
  finite := w.graph_finite
  oldIsDrawing := localGrid_isDrawing hs (one_le_localGridCount s epsilon)
  isDrawing := w.graph_isDrawing hs hwindow
  vertexSet_subset := w.localGridVertices_subset_graph hs
  pointSet_subset := w.localGrid_subset_graph
  edge_subset := by
    intro A hA f hf hmeet
    exact w.graph_grid_edge_subset hs hwindow hA hf hmeet

/-- The local-grid trace inside the mixed graph remains 2-connected. -/
theorem localGridTrace_isTwoConnected (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    (Graph.traceGraph w.graph w.drawing
      (Graph.pointSet (localGrid p s (localGridCount s epsilon))
        segmentDrawing)).IsTwoConnected :=
  (w.localGrid_isPlaneSubdivisionExtension hs hwindow).trace_isTwoConnected
    (localGrid_isTwoConnected hs (one_le_localGridCount s epsilon))

/-- Two distinct mixed vertices lying on both the old source skeleton and the local grid make
the whole mixed graph 2-connected.  The two plane-subdivision traces are 2-connected and
together contain every mixed vertex. -/
theorem graph_isTwoConnected_of_two_common (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    {a b : Plane} (hab : a ≠ b) (haV : a ∈ V(w.graph)) (hbV : b ∈ V(w.graph))
    (haSource : a ∈ P.src.skeletonSet) (hbSource : b ∈ P.src.skeletonSet)
    (haGrid : a ∈ Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing)
    (hbGrid : b ∈ Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing) :
    w.graph.IsTwoConnected := by
  let T := Graph.traceGraph w.graph w.drawing P.src.skeletonSet
  let K := Graph.traceGraph w.graph w.drawing
    (Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing)
  have hT2 : T.IsTwoConnected := w.sourceTrace_isTwoConnected hs hwindow
  have hK2 : K.IsTwoConnected := w.localGridTrace_isTwoConnected hs hwindow
  have haT : a ∈ V(T) := by
    rw [Graph.traceGraph_vertexSet]
    exact ⟨haV, haSource⟩
  have hbT : b ∈ V(T) := by
    rw [Graph.traceGraph_vertexSet]
    exact ⟨hbV, hbSource⟩
  have haK : a ∈ V(K) := by
    rw [Graph.traceGraph_vertexSet]
    exact ⟨haV, haGrid⟩
  have hbK : b ∈ V(K) := by
    rw [Graph.traceGraph_vertexSet]
    exact ⟨hbV, hbGrid⟩
  have hcompat : T.Compatible K :=
    Graph.Compatible.of_le_le (Graph.traceGraph_le _) (Graph.traceGraph_le _)
  have hU2 : (T.union K).IsTwoConnected :=
    hT2.union hcompat hK2 hab haT haK hbT hbK
  apply hU2.of_le_of_vertexSet_subset
    (Graph.union_le (Graph.traceGraph_le _) (Graph.traceGraph_le _))
  intro x hx
  rw [Graph.vertexSet_union]
  have hxPoint : x ∈ Graph.pointSet w.graph w.drawing :=
    Graph.vertexSet_subset_pointSet hx
  rw [w.graph_pointSet] at hxPoint
  rcases hxPoint with hxOuter | hxCore | hxGrid
  · exact Or.inl (by
      rw [Graph.traceGraph_vertexSet]
      exact ⟨hx, by
        rw [P.skeletonSet_eq_sourceNonboundaryGraph_union]
        exact Or.inr hxOuter⟩)
  · exact Or.inl (by
      rw [Graph.traceGraph_vertexSet]
      exact ⟨hx, by
        rw [P.skeletonSet_eq_sourceNonboundaryGraph_union]
        exact Or.inl hxCore⟩)
  · exact Or.inr (by
      rw [Graph.traceGraph_vertexSet, localGrid_eq, pieceListGraph_pointSet]
      exact ⟨hx, hxGrid⟩)

/-- If the old open source skeleton is connected and meets the local grid, then the mixed
carrier remains connected after the wild outer curve is removed. -/
theorem graph_isConnected_diff_of_source_connected (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hsource : IsConnected (P.src.skeletonSet \ srcOuter))
    (hmeet : ((P.src.skeletonSet \ srcOuter) ∩
      Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing).Nonempty) :
    IsConnected (Graph.pointSet w.graph w.drawing \ srcOuter) := by
  let Kset := Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing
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
  have hcarrier : Graph.pointSet w.graph w.drawing \ srcOuter =
      (P.src.skeletonSet \ srcOuter) ∪ Kset := by
    ext x
    rw [Set.mem_sdiff, Set.mem_union, Set.mem_sdiff]
    constructor
    · rintro ⟨hxGraph, hxNotOuter⟩
      rw [w.graph_pointSet] at hxGraph
      rcases hxGraph with hxOuter | hxCore | hxGrid
      · exact (hxNotOuter hxOuter).elim
      · exact Or.inl ⟨by
          rw [P.skeletonSet_eq_sourceNonboundaryGraph_union]
          exact Or.inl hxCore, hxNotOuter⟩
      · exact Or.inr (by
          simpa only [Kset, localGrid_eq, pieceListGraph_pointSet] using hxGrid)
    · rintro (⟨hxSource, hxNotOuter⟩ | hxK)
      · refine ⟨?_, hxNotOuter⟩
        rw [P.skeletonSet_eq_sourceNonboundaryGraph_union] at hxSource
        rw [w.graph_pointSet]
        rcases hxSource with hxCore | hxOuter
        · exact Or.inr (Or.inl hxCore)
        · exact Or.inl hxOuter
      · refine ⟨?_, hKmiss hxK⟩
        rw [w.graph_pointSet]
        exact Or.inr (Or.inr (by
          simpa only [Kset, localGrid_eq, pieceListGraph_pointSet] using hxK))
  rw [hcarrier]
  exact IsConnected.union hmeet hsource hKconn

/-- The mixed graph is a complete source extension once its two global attachment properties
are supplied.  All finiteness, drawing, subdivision, containment, and edge-geometry fields are
automatic from the exact source cover and the interior-window hypothesis. -/
theorem isSourceExtension (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (htwo : w.graph.IsTwoConnected)
    (hconnected : IsConnected (Graph.pointSet w.graph w.drawing \ srcOuter)) :
    IsSourceExtension P.src srcOuter srcDom w.graph w.drawing where
  finite := w.graph_finite
  isDrawing := w.graph_isDrawing hs hwindow
  isTwoConnected := htwo
  vertexSet_subset := w.sourceVertices_subset_graph hs
  skeletonSet_subset := w.sourceSkeleton_subset_graph
  edge_subset := by
    intro e he f hf hmeet
    exact w.graph_edge_subset hs hwindow he hf hmeet
  pointSet_subset := w.graph_pointSet_subset hs hwindow
  edge_dichotomy := by
    intro f hf
    exact w.graph_edge_dichotomy hs hwindow hf
  isConnected := hconnected

/-- With two common source/grid vertices, only connectedness off the wild outer curve remains
to obtain the complete source extension. -/
theorem isSourceExtension_of_two_common (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    {a b : Plane} (hab : a ≠ b) (haV : a ∈ V(w.graph)) (hbV : b ∈ V(w.graph))
    (haSource : a ∈ P.src.skeletonSet) (hbSource : b ∈ P.src.skeletonSet)
    (haGrid : a ∈ Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing)
    (hbGrid : b ∈ Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing)
    (hconnected : IsConnected (Graph.pointSet w.graph w.drawing \ srcOuter)) :
    IsSourceExtension P.src srcOuter srcDom w.graph w.drawing :=
  w.isSourceExtension hs hwindow
    (w.graph_isTwoConnected_of_two_common hs hwindow hab haV hbV
      haSource hbSource haGrid hbGrid)
    hconnected

/-- At an admissible stage, two distinct common source/grid vertices give the complete source
extension.  One common point joins the two connected carriers off the boundary; both common
vertices make their 2-connected subdivision traces glue. -/
theorem isSourceExtension_of_source_connected_two_common (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hsource : IsConnected P.src.nonboundary)
    {a b : Plane} (hab : a ≠ b) (haV : a ∈ V(w.graph)) (hbV : b ∈ V(w.graph))
    (haSource : a ∈ P.src.skeletonSet) (hbSource : b ∈ P.src.skeletonSet)
    (haGrid : a ∈ Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing)
    (hbGrid : b ∈ Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing) :
    IsSourceExtension P.src srcOuter srcDom w.graph w.drawing := by
  have hsource' : IsConnected (P.src.skeletonSet \ srcOuter) := by
    rwa [P.src_nonboundary_eq] at hsource
  have haNotOuter : a ∉ srcOuter := by
    intro haOuter
    have haCover : a ∈ cover (localGridEdges p s (localGridCount s epsilon)) := by
      simpa only [localGrid_eq, pieceListGraph_pointSet] using haGrid
    have haWindow := cover_localGridEdges_subset_closedSquare hs
      (one_le_localGridCount s epsilon) haCover
    exact (hwindow haWindow).2 haOuter
  apply w.isSourceExtension_of_two_common hs hwindow hab haV hbV
    haSource hbSource haGrid hbGrid
  apply w.graph_isConnected_diff_of_source_connected hs hwindow hsource'
  exact ⟨a, ⟨haSource, haNotOuter⟩, haGrid⟩

end LocalOverlayRelabeling

end SourceNonboundarySegmentCover

end Schoenflies

end

