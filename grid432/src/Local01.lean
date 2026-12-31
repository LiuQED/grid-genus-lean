import DualLeaf
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import Results

-- YoungsTop
section


noncomputable section
open Set Topology Function
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 800000

section

open GridGenus.Thin GridGenus.Surface

/-- The Euler deficit is twice the orientable genus in the cellulation
convention. The counts below take place in the actual Hausdorff space. -/
def Tiling.deficit {X S : Type} [TopologicalSpace X] [TopologicalSpace S] {p : Pattern X}
    (t : Tiling p S) : ℤ :=
  2 + ((t.tips 1).ncard : ℤ) - (t.tips 0).ncard - (t.regions 2).ncard

/-- The competitors are actual topological embeddings of G. Only cellular
competitors are needed. Their tile sets, target spaces, parametrizations
and dart names are independent of the original embedding. -/
def NoBetterCellulation {S : Type} [TopologicalSpace S] (G : Set S) (δ : ℤ) : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] {X : Type} [Fintype X]
    [TopologicalSpace X] [DiscreteTopology X] {p : Pattern X} (u : Tiling p Y),
      ClosedSurface Y → p.FourAround → u.Oriented →
      ∀ j : ↥G → Y, IsEmbedding j → range j = u.frame 2 →
        Cellular (range j) → δ ≤ u.deficit

namespace Code
variable {L K es : List Dart} {f : Dart → Dart} {S : Type} [TopologicalSpace S]
  [T2Space S] (c : Code L f) (t : Tiling c.ribbon.pattern S)

theorem count_deficit : t.deficit = eulerDeficit L f := by
  have hv := CellCount.rev_valid c.valid.2 c.rev
  have hcount := CellCount.rev_count hv c.free
  have hmap := (hv.1.map f).trans c.valid.1
  rw [List.map_map] at hmap
  have vf : Valid L (facePerm f) := ⟨hmap,c.valid.2⟩
  rw [Tiling.deficit,CellCount.tips_positive,CellCount.tips_positive,CellCount.regions_positive,
    CellCount.ncard_of_orbits hv _ (fun d e => (t.tip_eq 1 _ _).trans (c.link_one d e)),
    CellCount.ncard_of_orbits c.valid _ (fun d e => (t.tip_eq 0 _ _).trans (c.link_zero d e)),
    CellCount.ncard_of_orbits vf _ (fun d e => (t.same_star 2 _ _).trans (c.link_two d e))]
  unfold eulerDeficit
  omega

omit [TopologicalSpace S] [T2Space S] in
theorem subgraph_fits (hs : K ⊆ L) (hn : K.Nodup) (rev : ∀ d ∈ K, d.swap ∈ K) :
    Skeleton.Fits c.ribbon.pattern (c.restrict hs hn rev).ribbon.vertex
      (c.restrict hs hn rev).ribbon.rev (fun d : Token K => (⟨d.val,hs d.property⟩,true)) := by
  apply Skeleton.Fits.of_positive
  · intro d e h
    exact Subtype.ext (congrArg (fun z : Token L => z.val) (Prod.mk.inj h).1)
  · intro d e
    exact (c.restrict_link hs hn rev d e).symm.trans
      ((c.restrict hs hn rev).ribbon.link_zero d e)
  · intro d e
    rw [c.link_one_iff]
    exact or_congr (show d.val = e.val ↔ d = e from Subtype.ext_iff.symm)
      (show ((c.restrict hs hn rev).ribbon.rev d).val = e.val ↔
        (c.restrict hs hn rev).ribbon.rev d = e from Subtype.ext_iff.symm)
  · intro d; rfl
end Code

end


section

open GridGenus.Thin GridGenus.Surface

namespace Code
variable {L K es : List Dart} {f : Dart → Dart} {S : Type} [TopologicalSpace S]
  [T2Space S] (c : Code L f) (t : Tiling c.ribbon.pattern S)

/-- The *actual subset* selected in the old space, with its subspace
topology, is homeomorphic to the graph of the restricted rotation. -/
def onGraph (hs : K ⊆ L) (hn : K.Nodup) (rev : ∀ d ∈ K, d.swap ∈ K) :
    (c.restrict hs hn rev).ribbon.Graph ≃ₜ ↥(Ribbon.draw t (retained K)) := by
  let fit := c.subgraph_fits hs hn rev
  let i := t.homeo ∘ fit.embed
  have hi : IsEmbedding i := fit.embedding_comp t.homeo.isEmbedding
  have he : range i = Ribbon.draw t (retained K) := by
    rw [show i = _ from rfl, range_comp,fit.range_embed]
    apply Subset.antisymm
    · rintro z ⟨u,⟨d,v,hv,rfl⟩,rfl⟩
      exact ⟨⟨d.val,hs d.property⟩,d.property,v,hv,rfl⟩
    · rintro z ⟨d,hd,v,hv,rfl⟩
      exact ⟨_,⟨⟨d.val,hd⟩,v,hv,rfl⟩,rfl⟩
  exact hi.toHomeomorph.trans (Homeomorph.setCongr he)

/-- Youngs for a connected graph in a finite oriented cut presentation.
The comparison is to topological embeddings of the original subspace.
The conclusion concerns the components of the original complement. -/
theorem youngs_surface [Nonempty (Token K)] (he : L = K ++ slots es)
    (rev : ∀ d ∈ K, d.swap ∈ K) (connectedGraph : Surface.connected K (rtr K f))
    (arcs : Ribbon.Arcs t (retained K))
    (minimal : NoBetterCellulation (Ribbon.draw t (retained K)) t.deficit) :
    es = [] ∧ Cellular (Ribbon.draw t (retained K)) := by
  apply c.youngs_of_bound t he rev arcs
  have hs : K ⊆ L := by rw [he]; exact List.subset_append_left ..
  have hn := c.valid.2.sublist (show K.Sublist L by rw [he]; exact List.sublist_append_left ..)
  let a := c.restrict hs hn rev
  let r := a.ribbon
  let u := r.pattern.canonical
  let b := (c.onGraph t hs hn rev).symm
  let j := r.realize u ∘ b
  have ej : IsEmbedding j := (r.embedded u).comp b.isEmbedding
  have hj : range j = range (r.realize u) := b.surjective.range_comp _
  have cl : Cellular (range j) := by
    rw [hj]
    exact (r.rotation_realization u).2.1
  obtain ⟨surf,orient⟩ := u.surface (a.chambers connectedGraph)
  have bound := minimal u surf r.fourAround orient j ej (hj.trans (r.image_graph u)) cl
  rw [← c.count_deficit t,← a.count_deficit u]
  exact bound

end Code

end


section

open GridGenus.Thin GridGenus.Surface

namespace Code
variable {L : List Dart} {f : Dart → Dart} (c : Code L f)

theorem connected_of_graph [PreconnectedSpace c.ribbon.Graph] : Surface.connected L f := by
  rintro P ⟨a,ha,h₀⟩ rot rev d hd
  let r := c.ribbon
  have constant (b e : Token L) (h : r.vertex b e) : P b.val ↔ P e.val := by
    obtain ⟨n,rfl⟩ := h
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply']
      exact ih.trans (rot _ (r.turn^[n] b).property).symm
  have stable (u v : Token L × Skeleton.Segment)
      (h : Relation.EqvGen (Skeleton.join r.vertex r.rev) u v) : P u.1.val = P v.1.val := by
    induction h with
    | rel u v e =>
      rcases e with ⟨_,_,hv⟩ | ⟨_,_,he⟩
      · exact propext (constant _ _ hv)
      · rw [← he]
        exact propext (rev _ u.1.property)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ig => exact ih.trans ig
  let q := Skeleton.proj r.vertex r.rev
  let A : Set r.Graph := Quotient.lift (fun u : Token L × Skeleton.Segment => P u.1.val) stable
  have cl : IsClopen (q ⁻¹' A) :=
    (isClopen_discrete {b : Token L | P b.val}).preimage continuous_fst
  have hq := Skeleton.quotient r.vertex r.rev
  have cp : IsClopen A := ⟨hq.isClosed_preimage.mp cl.1,hq.isOpen_preimage.mp cl.2⟩
  have un := cp.eq_univ ⟨q (⟨a,ha⟩,GeometryBridge.start),h₀⟩
  change q (⟨d,hd⟩,GeometryBridge.start) ∈ A
  exact un.symm ▸ mem_univ _

end Code

end


section

open GridGenus.Thin GridGenus.Surface

namespace Code
variable {L K es : List Dart} {f : Dart → Dart} {S : Type} [TopologicalSpace S]
  [T2Space S] (c : Code L f) (t : Tiling c.ribbon.pattern S)

/-- No connectedness premise about a permutation occurs here.
The given subspace G must be connected, and the additional edges
must form a system of nonseparating cuts with endpoints on G. -/
theorem youngs_connected {G : Set S} (he : L = K ++ slots es)
    (rev : ∀ d ∈ K, d.swap ∈ K) (image : G = Ribbon.draw t (retained K))
    (conn : IsConnected G) (ends : t.tips 0 ⊆ G)
    (cuts : Nonseparating G (t.frame 2))
    (minimal : NoBetterCellulation G t.deficit) :
    Cellular G := by
  subst G
  have hs : K ⊆ L := by rw [he]; exact List.subset_append_left ..
  have hn := c.valid.2.sublist (show K.Sublist L by rw [he]; exact List.sublist_append_left ..)
  haveI : Nonempty (Token K) := by
    obtain ⟨s,d,hd,_⟩ := conn.nonempty
    exact ⟨⟨d.val,hd⟩⟩
  let a := c.restrict hs hn rev
  let b := (c.onGraph t hs hn rev).symm
  letI := isPreconnected_iff_preconnectedSpace.mp conn.isPreconnected
  letI : PreconnectedSpace a.ribbon.Graph := by
    constructor
    rw [← b.surjective.range_eq]
    exact isPreconnected_range b.continuous
  exact (c.youngs_surface t he rev a.connected_of_graph
    ⟨fun d => ends ⟨(d,true),rfl⟩,cuts⟩ minimal).2

end Code

end

end GridGenus.Top


end
end

-- PatchRegion
section


noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Patch
open scoped Classical
variable {D S : Type} [TopologicalSpace D] [TopologicalSpace S]
  {r : Ribbon D} (t : Tiling r.pattern S)

/-- A denotes the darts of the open edges that are restored to
the regions. Vertices themselves are never restored. -/
def Symmetric (r : Ribbon D) (A : Set D) := ∀ d, r.rev d ∈ A ↔ d ∈ A

def Allowed (A : Set D) (x : D × Bool) (v : Tri) :=
  0 < v.val 2 ∨ (0 < v.val 1 ∧ x.1 ∈ A)

def region (A : Set D) : Set S :=
  {s | ∃ (x : D × Bool) (v : Tri), t.tile (x,v) = s ∧ Allowed A x v}

variable {A : Set D} {x y : D × Bool} {v : Tri}

omit [TopologicalSpace D] in
theorem through (hs : Symmetric r A) (ha : Allowed A x v)
    (tie : r.pattern.Tied v x y) : Allowed A y v := by
  induction tie with
  | refl => exact ha
  | @tail a b _ e ih =>
    obtain ⟨l,hl,rfl⟩ := e
    rcases ih with h|⟨h,ha⟩
    · exact Or.inl h
    fin_cases l
    · exact .inr ⟨h,(hs _).mpr ha⟩
    · exact (h.ne' hl).elim
    · exact .inr ⟨h,ha⟩

theorem member (hs : Symmetric r A) (x : D × Bool) (v : Tri) :
    t.tile (x,v) ∈ region t A ↔ Allowed A x v := by
  refine ⟨?_,fun h => ⟨x,v,rfl,h⟩⟩
  rintro ⟨y,u,e,h⟩
  obtain ⟨hu,hg⟩ := (t.seams _ _).mp e
  change u = v at hu
  subst u
  exact through hs h hg

theorem region_empty : region t ∅ = (t.frame 2)ᶜ := by
  ext s
  obtain ⟨⟨x,v⟩,rfl⟩ := t.onto s
  rw [member t (A:=∅) (by intro d; rfl),t.outside]
  simp [Allowed]

theorem sub (A : Set D) : (t.frame 2)ᶜ ⊆ region t A := by
  intro s h
  obtain ⟨⟨x,v⟩,rfl⟩ := t.onto s
  exact ⟨x,v,rfl,.inl ((t.outside 2 _).mp h)⟩

theorem tip_of_zero (h : v.val 2 = 0) (h' : v.val 1 = 0) : v = tip 0 := by
  apply Subtype.ext
  funext l
  fin_cases l
  · change v.val 0 = (tip 0).val 0
    rw [tip_val]
    linarith [v.property.2]
  · exact h'.trans (tip_other (by decide : (1:Fin 3) ≠ 0)).symm
  · exact h.trans (tip_other (by decide : (2:Fin 3) ≠ 0)).symm

theorem region_draw (hs : Symmetric r A) (ends : t.tips 0 ⊆ Ribbon.draw t Aᶜ) :
    region t A = (Ribbon.draw t Aᶜ)ᶜ := by
  ext s
  constructor
  · rintro h ⟨d,hd,v,hv,rfl⟩
    rcases (member t hs _ _).mp h with h|h
    · exact h.ne' hv
    · exact hd h.2
  · intro h
    obtain ⟨⟨⟨d,b⟩,v⟩,rfl⟩ := t.onto s
    rw [member t hs]
    rcases (Tri.nn v 2).eq_or_lt with z|z
    · right
      refine ⟨?_,?_⟩
      · apply (Tri.nn v 1).lt_of_ne
        intro h1
        rw [tip_of_zero z.symm h1.symm] at h
        exact h (ends ⟨_,rfl⟩)
      · change d ∈ A
        by_contra hd
        refine h ⟨d,hd,v,z.symm,?_⟩
        cases b
        · exact (t.seams _ _).mpr ⟨rfl,r.pattern.seam (l:=2) z.symm (d,true)⟩
        · rfl
    · exact .inl z

variable [Fintype D] [DiscreteTopology D] [T2Space S]

theorem open_region (hs : Symmetric r A) : IsOpen (region t A) := by
  rw [← t.quotient.isOpen_preimage]
  have eq : t.tile ⁻¹' region t A =
      {u : (D × Bool) × Tri | 0 < u.2.val 2} ∪
      ({u | 0 < u.2.val 1} ∩ {u | u.1.1 ∈ A}) := by
    ext u
    exact member t hs _ _
  rw [eq]
  exact (isOpen_lt continuous_const ((Tri.coord 2).comp continuous_snd)).union
    ((isOpen_lt continuous_const ((Tri.coord 1).comp continuous_snd)).inter
      ((isOpen_discrete A).preimage continuous_fst.fst))

end Patch

end GridGenus.Top


end
end

-- SideCompression
section


noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Patch
open scoped Classical
variable {D S : Type} [TopologicalSpace D] [TopologicalSpace S]
  {r : Ribbon D} (t : Tiling r.pattern S)
variable [Fintype D] {d : D} {A B : Set D} {x y : D × Bool} {v w : Tri}

def side (r : Ribbon D) (d : D) (b : Bool) : D × Bool :=
  if b then (r.rev d,true) else (d,false)

def OnEdge (r : Ribbon D) (d : D) (x : D × Bool) : Prop := x.1 = d ∨ x.1 = r.rev d

structure Prune (r : Ribbon D) (A B : Set D) (d : D) : Prop where
  sym : Symmetric r A
  rest : Symmetric r B
  split : ∀ a, a ∈ A ↔ a ∈ B ∨ a = d ∨ a = r.rev d
  diff : ¬r.pattern.link 2 (d,true) (r.rev d,true)
  leaf : ∀ a ∈ B, ¬r.pattern.link 2 (d,true) (a,true)

omit [TopologicalSpace D] in
theorem edge_link :
    OnEdge r d x ↔ r.pattern.link 1 (d,true) x := by
  obtain ⟨a,b⟩ := x
  cases b
  · have h : r.pattern.link 1 (a,true) (a,false) :=
      r.pattern.link_wall (by decide : (2:Fin 3) ≠ 1) (a,true)
    rw [show r.pattern.link 1 (d,true) (a,false) ↔ r.pattern.link 1 (d,true) (a,true) from
      ⟨fun u => r.pattern.link_trans u (r.pattern.link_symm h),fun u => r.pattern.link_trans u h⟩]
    simp [OnEdge,Ribbon.link_one_iff,eq_comm]
  · simp [OnEdge,Ribbon.link_one_iff,eq_comm]

omit [TopologicalSpace D] in
theorem Prune.no_rest (h : Prune r A B d) (hx : x.1 ∈ B) : ¬ r.pattern.link 2 (d,true) x := by
  obtain ⟨a,b⟩ := x
  cases b
  · intro u
    exact h.leaf _ ((h.rest a).mpr hx)
      (r.pattern.link_trans u (r.pattern.link_wall (by decide : (0:Fin 3) ≠ 2) _))
  · exact h.leaf _ hx

omit [TopologicalSpace D] in
theorem Prune.nonleaf (h : Prune r A B d) (b : Bool) : ¬ r.pattern.link 2 (d,true) (side r d b) := by
  cases b
  · intro u
    exact h.diff (r.pattern.link_trans u (r.pattern.link_wall (by decide : (0:Fin 3) ≠ 2) (d,false)))
  · exact h.diff

omit [TopologicalSpace D] in
theorem isSide (he : OnEdge r d x) (hx : ¬r.pattern.link 2 (d,true) x) : ∃ b, x = side r d b := by
  obtain ⟨a,b⟩ := x
  change a = _ ∨ a = _ at he
  rcases he with rfl|rfl <;> cases b
  · exact ⟨false,rfl⟩
  · exact (hx (r.pattern.link_refl _ _)).elim
  · exact (hx (r.pattern.link_wall (by decide : (0:Fin 3) ≠ 2) _)).elim
  · exact ⟨true,rfl⟩

omit [TopologicalSpace D] [Fintype D] in
theorem side_edge (r : Ribbon D) (d : D) (b : Bool) : OnEdge r d (side r d b) := by
  cases b
  · exact .inl rfl
  · exact .inr rfl

omit [TopologicalSpace D] [Fintype D] in
theorem Prune.no_side (h : Prune r A B d) (he : OnEdge r d x) : x.1 ∉ B := by
  intro u
  apply h.leaf d _ (r.pattern.link_refl _ _)
  rcases he with e|e
  · rwa [e] at u
  · rw [e] at u
    exact (h.rest d).mp u

def remain (B : Set D) (d : D) := region t B \ t.star 2 (d,true)

theorem remaining (h : Prune r A B d) (x : D × Bool) (v : Tri) :
    t.tile (x,v) ∈ remain t B d ↔ Allowed B x v ∧ ¬r.pattern.link 2 (d,true) x := by
  rw [remain,mem_diff,member t h.rest,t.star_tile]
  exact ⟨fun ⟨a,b⟩ => ⟨a,fun e => a.elim (fun p => b ⟨e,p⟩)
    (fun p => h.no_rest (x:=x) p.2 e)⟩,fun ⟨a,b⟩ => ⟨a,fun p => b p.1⟩⟩

omit [Fintype D] in
theorem remain_union (B : Set D) (d : D) :
    remain t B d ∪ t.star 2 (d,true) = region t B := by
  have hs := (t.star_out 2 (d,true)).trans (sub t B)
  unfold remain
  exact Set.diff_union_of_subset hs

theorem open_remain [DiscreteTopology D] [T2Space S] (h : Prune r A B d) :
    IsOpen (remain t B d) := by
  rw [← t.quotient.isOpen_preimage]
  have eq : t.tile ⁻¹' remain t B d =
      t.tile ⁻¹' region t B ∩ {u | ¬r.pattern.link 2 (d,true) u.1} := by
    ext ⟨x,v⟩
    simp only [mem_preimage,remaining t h,mem_inter_iff,member t h.rest,mem_setOf_eq]
  rw [eq]
  exact ((open_region t h.rest).preimage t.cont).inter
    ((isOpen_discrete {x | ¬r.pattern.link 2 (d,true) x}).preimage continuous_fst)

end Patch


namespace Patch
open scoped Classical
variable {D S : Type} [TopologicalSpace D] [TopologicalSpace S]
  {r : Ribbon D} (t : Tiling r.pattern S)
variable [Fintype D] {d : D} {A B : Set D} {x y : D × Bool} {v w : Tri}

theorem opposite (d : D) (hv : 0 < v.val 1) :
    t.tile ((d,false),v) = t.tile ((r.rev d,true),v) ↔ v.val 0 = 0 := by
  refine ⟨fun e => ?_,fun e => (t.seams _ _).mpr ⟨rfl,r.pattern.seam (l:=0) e _⟩⟩
  have h : r.pattern.Tied v (d,false) (r.rev d,true) := ((t.seams _ _).mp e).2
  by_contra h0
  have hp := (Tri.nn v 0).lt_of_ne (Ne.symm h0)
  rcases r.pattern.normal.mp h with h|⟨i,h,h'⟩|⟨i,h,-⟩
  · exact r.free d (congrArg Prod.fst h.symm)
  · fin_cases i
    · exact h0 h
    · exact hv.ne' h
    · exact r.free d (congrArg Prod.fst h'.symm)
  · fin_cases i
    · change v.val 0 = 1 at h
      linarith [v.property.2,Tri.nn v 2]
    · change v.val 1 = 1 at h
      linarith [v.property.2,Tri.nn v 2]
    · change v.val 2 = 1 at h
      linarith [v.property.2]

theorem side_eq (d : D) (b c : Bool) (hv : 0 < v.val 1) :
    t.tile (side r d b,v) = t.tile (side r d c,v) ↔ b = c ∨ v.val 0 = 0 := by
  cases b <;> cases c
  · simp
  · simpa [side] using opposite t d hv
  · rw [eq_comm]
    simpa [side] using opposite t d hv
  · simp

def compress (v : Tri) : Tri :=
  ⟨![v.val 0,v.val 1/2,v.val 2 + v.val 1/2],by
    intro i
    fin_cases i
    · exact Tri.nn v 0
    · exact div_nonneg (Tri.nn v 1) (by norm_num : (0:ℝ) ≤ 2)
    · exact add_nonneg (Tri.nn v 2) (div_nonneg (Tri.nn v 1) (by norm_num : (0:ℝ) ≤ 2)), by
    change v.val 0 + v.val 1/2 + (v.val 2 + v.val 1/2) = 1
    linarith [v.property.2]⟩

theorem comp_cont : Continuous compress := by
  apply Continuous.subtype_mk
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact Tri.coord 0
  · exact (Tri.coord 1).div_const _
  · exact (Tri.coord 2).add ((Tri.coord 1).div_const _)

theorem tri_ext (ha : v.val 0 = w.val 0) (hb : v.val 1 = w.val 1) : v = w := by
  apply Subtype.ext
  funext i
  fin_cases i
  · exact ha
  · exact hb
  · change v.val 2 = w.val 2
    linarith [v.property.2,w.property.2]

theorem comp_inj : Injective compress := by
  intro v w h
  have e0 := congrArg (fun t : Tri => t.val 0) h
  refine tri_ext (v:=v) (w:=w) e0 ?_
  have e : v.val 1/2 = w.val 1/2 := congrArg (fun t : Tri => t.val 1) h
  linarith

def move (r : Ribbon D) (d : D) (x : D × Bool) (v : Tri) : Tri :=
  if OnEdge r d x then compress v else v

omit [TopologicalSpace D] [Fintype D] in
theorem fixed (r : Ribbon D) (d : D) (x : D × Bool) (hv : v.val 1 = 0) :
    move r d x v = v := by
  unfold move
  split
  · refine tri_ext rfl ?_
    change v.val 1/2 = v.val 1
    rw [hv,zero_div]
  · rfl

omit [TopologicalSpace D] [Fintype D] in
theorem pos (r : Ribbon D) (d : D) (x : D × Bool) (v : Tri) :
    0 < (move r d x v).val 1 ↔ 0 < v.val 1 := by
  unfold move
  split
  · change 0 < v.val 1 / 2 ↔ _
    constructor <;> intro h <;> linarith
  · rfl

theorem edges (d : D) (e : t.tile (x,v) = t.tile (y,w)) (hv : 0 < v.val 1) :
    OnEdge r d x ↔ OnEdge r d y := by
  have h := r.pattern.link_at ((t.seams _ _).mp e).2 hv
  rw [edge_link,edge_link]
  exact ⟨fun a => r.pattern.link_trans a h,fun a => r.pattern.link_trans a (r.pattern.link_symm h)⟩

end Patch


namespace Patch
open scoped Classical
variable {D S : Type} [TopologicalSpace D] [TopologicalSpace S]
  {r : Ribbon D} (t : Tiling r.pattern S)
variable [Fintype D] {d : D} {A B : Set D} {x y : D × Bool} {v w : Tri}

theorem move_eq (hx : ¬ r.pattern.link 2 (d,true) x) (hy : ¬ r.pattern.link 2 (d,true) y) :
    t.tile (x,v) = t.tile (y,w) ↔
      t.tile (x,move r d x v) = t.tile (y,move r d y w) := by
  have key : (t.tile (x,v) = t.tile (y,w) ∨
      t.tile (x,move r d x v) = t.tile (y,move r d y w)) →
      ((v.val 1 = 0 ∧ w.val 1 = 0) ∨
       (0 < v.val 1 ∧ 0 < w.val 1 ∧ (OnEdge r d x ↔ OnEdge r d y))) := by
    rintro (e|e)
    · have u : v = w := ((t.seams _ _).mp e).1
      subst w
      rcases (Tri.nn v 1).eq_or_lt with h|h
      · exact .inl ⟨h.symm,h.symm⟩
      · exact .inr ⟨h,h,edges t d e h⟩
    · have u : move r d x v = move r d y w := ((t.seams _ _).mp e).1
      have a : 0 < v.val 1 ↔ 0 < w.val 1 := by rw [← pos r d x,← pos r d y w,u]
      by_cases h : 0 < v.val 1
      · exact .inr ⟨h,a.mp h,edges t d e ((pos ..).mpr h)⟩
      · exact .inl ⟨le_antisymm (not_lt.mp h) (Tri.nn v 1),
          le_antisymm (not_lt.mp (mt a.mpr h)) (Tri.nn w 1)⟩
  by_cases hh : t.tile (x,v) = t.tile (y,w) ∨
      t.tile (x,move r d x v) = t.tile (y,move r d y w)
  · rcases key hh with ⟨h,h'⟩|⟨h,_,e⟩
    · rw [fixed r d x h,fixed r d y h']
    by_cases hp : OnEdge r d x
    · have hq := e.mp hp
      simp only [move,if_pos hp,if_pos hq] at hh ⊢
      have ev : v = w := hh.elim (fun z => ((t.seams _ _).mp z).1)
        (fun z => comp_inj ((t.seams _ _).mp z).1)
      subst w
      obtain ⟨b,rfl⟩ := isSide hp hx
      obtain ⟨c,rfl⟩ := isSide hq hy
      have hc : 0 < (compress v).val 1 := div_pos h (by norm_num : (0:ℝ) < 2)
      rw [side_eq t d b c h,side_eq t d b c hc]
      rfl
    · simp only [move,if_neg hp,if_neg (mt e.mpr hp)]
  · exact ⟨fun e => (hh (.inl e)).elim,fun e => (hh (.inr e)).elim⟩

theorem move_member (h : Prune r A B d) (hx : ¬r.pattern.link 2 (d,true) x) (v : Tri) :
    t.tile (x,v) ∈ region t A ↔ t.tile (x,move r d x v) ∈ remain t B d := by
  rw [member t h.sym,remaining t h,and_iff_left hx,Allowed,Allowed,h.split]
  by_cases he : OnEdge r d x
  · rw [move,if_pos he]
    have e := h.no_side he
    change 0 < v.val 2 ∨ 0 < v.val 1 ∧ (x.1 ∈ B ∨ OnEdge r d x) ↔
      0 < v.val 2 + v.val 1/2 ∨ 0 < v.val 1/2 ∧ x.1 ∈ B
    simp only [he,e,or_true,and_true,and_false,or_false]
    constructor
    · rintro (a|a) <;> linarith [Tri.nn v 1,Tri.nn v 2]
    · intro a
      by_cases b : 0 < v.val 1
      · exact .inr b
      · exact .inl (by linarith)
  · rw [move,if_neg he]
    unfold OnEdge at he
    rw [or_iff_left he]

abbrev Out (r : Ribbon D) (d : D) :=
  {x : D × Bool // ¬r.pattern.link 2 (d,true) x} × Tri

def old (d : D) (z : Out r d) := t.tile (z.1.val,z.2)
def after (d : D) (z : Out r d) := t.tile (z.1.val,move r d z.1.val z.2)

omit [Fintype D] in
theorem old_cont [DiscreteTopology D] (d : D) : Continuous (old t d) :=
  t.cont.comp (continuous_fst.subtype_val.prodMk continuous_snd)

omit [Fintype D] in
theorem after_cont [DiscreteTopology D] (d : D) : Continuous (after t d) := by
  rw [continuous_prod_of_discrete_left]
  intro x
  refine t.cont.comp (f:=fun v => (x.val,move r d x.val v)) (continuous_const.prodMk (show Continuous (move r d x.val) from ?_))
  by_cases h : OnEdge r d x.val
  · simpa only [show move r d x.val = compress by ext v; simp [move,h]] using comp_cont
  · rw [show move r d x.val = id by ext v; simp [move,h]]
    exact continuous_id

end Patch

end GridGenus.Top


end
end

-- LocalPeriods
section






noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Periods
variable {S K : Type} [TopologicalSpace S] [TopologicalSpace K]

/-- A local 1-cocycle, in the sense of Alexander and Spanier. Its values
far from the diagonal do not matter. No continuity of F is assumed. -/
def Local (F : S → S → ℝ) : Prop :=
  ∀ x, ∃ U : Set S, IsOpen U ∧ x ∈ U ∧
    ∃ g : S → ℝ, ∀ a ∈ U, ∀ b ∈ U, F a b = g b - g a

def Pr (F : S → S → ℝ) (h : K → S) (g : K → ℝ) : Prop :=
  ∀ a, ∀ᶠ b in 𝓝 a, F (h a) (h b) = g b - g a

def Exact (F : S → S → ℝ) (h : K → S) := ∃ g, Pr F h g

theorem local_const {D : Type} [PreconnectedSpace K]
    (f : K → D) (h : ∀ x, ∀ᶠ y in 𝓝 x, f y = f x) (x y : K) : f y = f x := by
  let A : Set K := {a | f a = f x}
  have cl : IsClopen A := by
    refine ⟨isOpen_compl_iff.mp ?_,?_⟩ <;> apply isOpen_iff_mem_nhds.mpr <;> intro z hz
    · exact (h z).mono (fun _ he h' => hz (he.symm.trans h'))
    · exact (h z).mono (fun _ he => he.trans hz)
  have eq := cl.eq_univ ⟨x,rfl⟩
  exact show y ∈ A from eq.symm ▸ mem_univ _

variable {F : S → S → ℝ} {h : K → S} {f g : K → ℝ}

omit [TopologicalSpace S] in
theorem Pr.diff [PreconnectedSpace K] (hf : Pr F h f) (hg : Pr F h g) (x y : K) :
    f y - f x = g y - g x := by
  have hc : ∀ a, ∀ᶠ b in 𝓝 a, f b - g b = f a - g a := by
    intro a
    filter_upwards [hf a,hg a] with b h₁ h₂
    linarith
  have he := local_const (fun a => f a - g a) hc x y
  linarith

omit [TopologicalSpace S] in
theorem Pr.comp {Y : Type} [TopologicalSpace Y] (hf : Pr F h f) {a : Y → K}
    (ha : Continuous a) : Pr F (h ∘ a) (f ∘ a) :=
  fun x => (ha.tendsto x).eventually (hf (a x))

theorem Local.diag (hF : Local F) (x : S) : F x x = 0 := by
  obtain ⟨U,_,hx,g,hg⟩ := hF x
  rw [hg x hx x hx,sub_self]

def Together (F : S → S → ℝ) (s t : S) : Prop :=
  ∃ U : Set S, IsOpen U ∧ s ∈ U ∧ t ∈ U ∧
    ∃ g : S → ℝ, ∀ a ∈ U, ∀ b ∈ U, F a b = g b - g a

theorem transfer {h' : K → S} (c : Continuous h) (c' : Continuous h')
    (hU : ∀ a, Together F (h a) (h' a)) : Exact F h → Exact F h' := by
  rintro ⟨v,hv⟩
  refine ⟨fun x => v x + F (h x) (h' x),fun a => ?_⟩
  obtain ⟨U,ho,ha,ha',p,hp⟩ := hU a
  filter_upwards [hv a,(c.tendsto a).eventually (ho.eventually_mem ha),
    (c'.tendsto a).eventually (ho.eventually_mem ha')] with b he hb hb'
  rw [hp _ ha _ hb] at he
  rw [hp _ ha' _ hb',hp _ hb _ hb',hp _ ha _ ha']
  linarith

end Periods


namespace Periods
variable {S K : Type} [TopologicalSpace S] [TopologicalSpace K]

variable {F : S → S → ℝ}

theorem homotopy {A : Type} [TopologicalSpace A] [PreconnectedSpace A] [CompactSpace K]
    (hF : Local F) (H : A → K → S) (hc : Continuous (uncurry H)) (a b : A) :
    Exact F (H a) → Exact F (H b) := by
  have ct (u : A) : Continuous (H u) := hc.comp (continuous_const.prodMk continuous_id)
  have con : ∀ x : A, ∀ᶠ y in 𝓝 x, Exact F (H y) = Exact F (H x) := by
    intro x
    let W : Set (A × K) := {w | Together F (H x w.2) (H w.1 w.2)}
    have ho : IsOpen W := by
      refine isOpen_iff_mem_nhds.mpr ?_
      rintro ⟨y,z⟩ ⟨U,hU,hxz,hyz,g,hg⟩
      filter_upwards [((ct x).comp (continuous_snd (X:=A))).continuousAt
          (x := (y,z)) (hU.mem_nhds hxz),hc.continuousAt
          (x := (y,z)) (hU.mem_nhds hyz)] with w hw hw'
      exact ⟨U,hU,hw,hw',g,hg⟩
    have hn : x ∈ (Prod.fst '' Wᶜ)ᶜ := by
      rintro ⟨⟨y,z⟩,hm,rfl⟩
      obtain ⟨U,hU,hz,hg⟩ := hF (H y z)
      exact hm ⟨U,hU,hz,hz,hg⟩
    filter_upwards [(isClosedMap_fst_of_compactSpace _ ho.isClosed_compl).isOpen_compl.mem_nhds hn]
      with y hy
    have ht (z : K) : Together F (H x z) (H y z) := by
      by_contra bad
      exact hy ⟨(y,z),bad,rfl⟩
    refine propext ⟨transfer (ct y) (ct x) ?_,transfer (ct x) (ct y) ht⟩
    intro z
    obtain ⟨U,hU,hz,hz',g⟩ := ht z
    exact ⟨U,hU,hz',hz,g⟩
  exact (local_const (fun x => Exact F (H x)) con a b).mpr

theorem on_triangle (hF : Local F) {q : Tri → S} (hq : Continuous q) : Exact F q := by
  let H : unitInterval → Tri → S := fun a x => q (Tri.segment barycenter x a)
  have hc : Continuous (uncurry H) := by
    apply hq.comp (f := fun z : unitInterval × Tri => Tri.segment barycenter z.2 z.1)
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro i
    exact ((continuous_const.sub continuous_fst.subtype_val).mul continuous_const).add
      (continuous_fst.subtype_val.mul ((Tri.coord i).comp continuous_snd))
  have he : Exact F (H 0) := by
    refine ⟨fun _ => 0,fun a => Eventually.of_forall fun b => ?_⟩
    simp [H,hF.diag]
  simpa [show H 1 = q by funext x; simp [H]] using homotopy hF H hc 0 1 he

end Periods


namespace Periods
open scoped Classical
variable {X : Type} (p : Pattern X)

/-- Each side has one copy in the positive chambers. -/
abbrev Side := Fin 3 × p.Positive

def edge (l : Fin 3) (x : X) : Side p :=
  (l, if h : p.sign x = true then ⟨x,h⟩ else
    ⟨p.wall l x,by simp [p.opposite,h]⟩)

theorem edge_wall (l : Fin 3) (x : X) : edge p l (p.wall l x) = edge p l x := by
  refine Prod.ext (by rfl) ?_
  apply Subtype.ext
  unfold edge
  by_cases h : p.sign x = true
  · have hh : p.sign (p.wall l x) ≠ true := by simp [p.opposite,h]
    simp [h,hh,p.flip]
  · have hh : p.sign (p.wall l x) = true := by simp [p.opposite,h]
    simp [h,hh]

theorem edge_eq (l : Fin 3) (x y : X) : edge p l x = edge p l y ↔
    x = y ∨ p.wall l x = y := by
  refine ⟨fun he => ?_,?_⟩
  · have hh := congrArg (fun e : Side p => e.2.val) he
    unfold edge at hh
    split_ifs at hh with ha hb hc
    · exact .inl hh
    · exact .inr ((congrArg (p.wall l) hh).trans (p.flip l _))
    · exact .inr hh
    · exact .inl (Function.LeftInverse.injective (p.flip l) hh)
  · rintro (rfl | rfl)
    · rfl
    · exact (edge_wall p l _).symm

def ori (x : X) : ℝ := if p.sign x then 1 else -1

theorem ori_wall (l : Fin 3) (x : X) : ori p (p.wall l x) = -ori p x := by
  simp only [ori,p.opposite]
  cases p.sign x <;> norm_num

theorem ori_sq (x : X) : ori p x * ori p x = 1 := by
  unfold ori
  split <;> norm_num

def curl : (Side p → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun w x := ori p x * ∑ i, w (edge p i x)
  map_add' a b := by ext; simp [Finset.sum_add_distrib,mul_add]
  map_smul' r a := by ext; simp [← Finset.mul_sum,mul_left_comm]

abbrev Closed := LinearMap.ker (curl p)

theorem closed_eq (w : Closed p) (x : X) :
    w.val (edge p 0 x) + w.val (edge p 1 x) + w.val (edge p 2 x) = 0 := by
  have h : ori p x * (∑ i, w.val (edge p i x)) = 0 :=
    congrFun (LinearMap.mem_ker.mp w.property) x
  have hn : ori p x ≠ 0 := by unfold ori;split <;> norm_num
  simpa only [Fin.sum_univ_succ,Finset.univ_unique,Finset.sum_singleton,
    show (default : Fin 1) = 0 from rfl,Fin.succ_zero_eq_one,Fin.succ_one_eq_two,add_assoc] using
      (mul_eq_zero.mp h).resolve_left hn

end Periods


namespace Periods
open scoped Classical
variable {X : Type} (p : Pattern X)

def dot (x : X) : X → ℝ := fun y => if y = x then 1 else 0

theorem bond (x : X) (l : Fin 3) :
    dot x - dot (p.wall l x) ∈ LinearMap.range (curl p) := by
  let w : Side p → ℝ := fun e => if e = edge p l x then ori p x else 0
  refine ⟨w,?_⟩
  funext y
  change ori p y * (∑ i, w (edge p i y)) = dot x y - dot (p.wall l x) y
  rw [Finset.sum_eq_single l]
  · unfold w
    simp only [edge_eq]
    by_cases h : y = x
    · subst y
      simp [dot,(p.wall_ne l x).symm,ori_sq]
    by_cases he : y = p.wall l x
    · subst y
      simp [dot,h,p.flip,ori_wall,ori_sq]
    have hn : p.wall l y ≠ x := fun hh => he ((p.flip l y).symm.trans (congrArg _ hh))
    simp [dot,h,he,hn]
  · intro i _ hi
    exact if_neg (fun h => hi (congrArg Prod.fst h))
  · simp

variable [Fintype X]

def total (X : Type) [Fintype X] : (X → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ x, f x
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum]

theorem balanced (w : Side p → ℝ) : total X (curl p w) = 0 := by
  change (∑ x, ori p x * ∑ i, w (edge p i x)) = 0
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  let e : X ≃ X := ⟨p.wall i,p.wall i,p.flip i,p.flip i⟩
  have he := Equiv.sum_comp e (fun x => ori p x * w (edge p i x))
  simp only [show ∀ x, e x = p.wall i x from fun _ => rfl,ori_wall,edge_wall,neg_mul,
    Finset.sum_neg_distrib] at he
  linarith

variable [Nonempty X]

theorem span_curl (hc : ChamberConnected p) :
    LinearMap.range (curl p) = LinearMap.ker (total X) := by
  ext f
  constructor
  · rintro ⟨w,rfl⟩
    exact balanced p w
  · intro h
    let M := LinearMap.range (curl p)
    obtain ⟨a⟩ := ‹Nonempty X›
    have hx : ∀ x, dot x - dot a ∈ M := by
      refine hc (fun x => dot x - dot a ∈ M) ⟨a,by simp⟩ ?_
      intro i x hn
      have hm := M.sub_mem hn (bond p x i)
      rw [sub_sub_sub_cancel_left] at hm
      exact hm
    have eq : f = ∑ x, f x • (dot x - dot a) := by
      have hz : ∑ x, f x = 0 := h
      funext y
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,mul_sub,
        Finset.sum_sub_distrib,← Finset.sum_mul,hz,zero_mul,sub_zero]
      simp [dot]
    rw [eq]
    exact M.sum_mem (fun x _ => M.smul_mem (f x) (hx x))

theorem dim_closed (hc : ChamberConnected p) :
    finrank ℝ (Closed p) + Fintype.card X = 3 * Fintype.card p.Positive + 1 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have surj : Surjective (total X) := by
    intro r
    exact ⟨r • dot x,by simp [total,dot]⟩
  have h := (total X).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,finrank_pi] at h
  simp only [Module.finrank_self] at h
  have w := (curl p).finrank_range_add_finrank_ker
  rw [span_curl p hc,finrank_pi,Fintype.card_prod,Fintype.card_fin] at w
  unfold Closed
  omega

end Periods

end GridGenus.Top


end
end

-- TilePeriods
section


noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Periods
open scoped Classical
variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S] {p : Pattern X} (t : Tiling p S)

/-- Even if two corners have the same graph endpoint, occurrence
indices in a flag are kept until projection to the actual surface. -/
abbrev Vertex := Σ l, ↥(t.tips l)
def corner (x : X) (l : Fin 3) : Vertex t := ⟨l,t.tile (x,tip l),x,rfl⟩

theorem corner_wall (x : X) {l i : Fin 3} (h : i ≠ l) :
    corner t (p.wall l x) i = corner t x i := by
  apply congrArg (Sigma.mk i)
  apply Subtype.ext
  exact ((t.seams (x,tip i) (p.wall l x,tip i)).mpr ⟨rfl,p.seam (tip_other h.symm) x⟩).symm

theorem edge_corner (l : Fin 3) (x : X) {i : Fin 3} (h : i ≠ l) :
    corner t (edge p l x).2.val i = corner t x i := by
  unfold edge
  split
  · rfl
  · exact corner_wall t x h

def gradient : (Vertex t → ℝ) →ₗ[ℝ] (Side p → ℝ) where
  toFun g e := g (corner t e.2.val (k e.1)) - g (corner t e.2.val (j e.1))
  map_add' _ _ := by ext; simp;ring
  map_smul' _ _ := by ext; simp;ring

theorem grad_edge (g : Vertex t → ℝ) (l : Fin 3) (x : X) :
    gradient t g (edge p l x) = g (corner t x (k l)) - g (corner t x (j l)) := by
  change g (corner t (edge p l x).2.val (k l)) - g (corner t (edge p l x).2.val (j l)) = _
  rw [edge_corner t l x (distinct3 l).2.1,edge_corner t l x (distinct3 l).1]

theorem grad_closed (g : Vertex t → ℝ) : gradient t g ∈ Closed p := by
  apply LinearMap.mem_ker.mpr
  funext x
  change ori p x * (∑ l, gradient t g (edge p l x)) = 0
  rw [Fin.sum_univ_three,grad_edge,grad_edge,grad_edge]
  change ori p x * ((g (corner t x 2) - g (corner t x 1)) +
    (g (corner t x 0) - g (corner t x 2)) + (g (corner t x 1) - g (corner t x 0))) = 0
  ring

def grad : (Vertex t → ℝ) →ₗ[ℝ] Closed p :=
  (gradient t).codRestrict _ (grad_closed t)

theorem grad_const (hc : ChamberConnected p) {g : Vertex t → ℝ}
    (hg : grad t g = 0) (a b : Vertex t) : g a = g b := by
  have h (x : X) (i : Fin 3) : g (corner t x (k i)) = g (corner t x (j i)) := by
    apply sub_eq_zero.mp
    rw [← grad_edge]
    exact congrFun (congrArg Subtype.val hg) (edge p i x)
  have same (x : X) (i : Fin 3) : g (corner t x i) = g (corner t x 0) := by
    fin_cases i
    · rfl
    · exact h x 2
    · exact (h x 1).symm
  obtain ⟨i,s,x,rfl⟩ := a
  obtain ⟨l,u,y,rfl⟩ := b
  have all : ∀ y, g (corner t x 0) = g (corner t y 0) := by
    refine hc _ ⟨x,rfl⟩ ?_
    intro m a ha
    refine ha.trans ?_
    rw [← same a (j m),← same (p.wall m a) (j m),corner_wall t a (distinct3 m).1]
  exact (same x i).trans ((all y).trans (same y l).symm)

end Periods


namespace Periods
open scoped Classical
variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S] {p : Pattern X} (t : Tiling p S)

theorem dim_grad [Fintype X] [Nonempty X] (hc : ChamberConnected p) :
    finrank ℝ (LinearMap.range (grad t)) + 1 =
      (t.tips 0).ncard + (t.tips 1).ncard + (t.tips 2).ncard := by
  obtain ⟨x⟩ := ‹Nonempty X›
  letI ft : ∀ i, Fintype ↥(t.tips i) := fun i => (t.tips_finite i).fintype
  let c : ℝ →ₗ[ℝ] (Vertex t → ℝ) := {
    toFun := fun r _ => r
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have inj : Injective c := fun _ _ h => congrFun h (corner t x 0)
  have ke : LinearMap.ker (grad t) = LinearMap.range c := by
    ext g
    constructor
    · intro h
      exact ⟨g (corner t x 0),funext (grad_const t hc (LinearMap.mem_ker.mp h) _)⟩
    · rintro ⟨r,rfl⟩
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      funext e
      exact sub_self r
  have eq := (grad t).finrank_range_add_finrank_ker
  rw [ke,LinearMap.finrank_range_of_inj inj,Module.finrank_self,finrank_pi,
    Fintype.card_sigma,Fin.sum_univ_three] at eq
  simpa only [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] using eq

omit [TopologicalSpace X] in
def value (w : Closed p) (x : X) (i : Fin 3) : ℝ :=
  if i = 0 then 0 else if i = 1 then w.val (edge p 2 x) else -w.val (edge p 1 x)

omit [TopologicalSpace X] in
theorem jump (w : Closed p) (x : X) (i : Fin 3) :
    value w x (k i) - value w x (j i) = w.val (edge p i x) := by
  have h := closed_eq p w x
  fin_cases i
  · change -w.val (edge p 1 x) - w.val (edge p 2 x) = w.val (edge p 0 x)
    linarith
  · change 0 - -w.val (edge p 1 x) = w.val (edge p 1 x)
    ring
  · change w.val (edge p 2 x) - 0 = w.val (edge p 2 x)
    ring

omit [TopologicalSpace X] in
theorem same_jump (w : Closed p) {x y : X} {v : Tri} (h : p.Tied v x y)
    (i l : Fin 3) (hi : 0 < v.val i) (hl : 0 < v.val l) :
    value w x i - value w x l = value w y i - value w y l := by
  induction h with
  | refl => rfl
  | @tail a b _ hs ih =>
    obtain ⟨m,hm,rfl⟩ := hs
    have im : i ≠ m := fun e => hi.ne' (e.symm ▸ hm)
    have lm : l ≠ m := fun e => hl.ne' (e.symm ▸ hm)
    have he := jump w (p.wall m a) m
    rw [edge_wall,← jump] at he
    rw [ih]
    rcases (cases3 m i).resolve_left im with rfl|rfl <;>
      rcases (cases3 m l).resolve_left lm with rfl|rfl <;> linarith

end Periods


namespace Periods
open scoped Classical
variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S] {p : Pattern X} (t : Tiling p S)

def rep (s : S) := (t.onto s).choose
def sheet (s : S) := (rep t s).1
def posn (s : S) := (rep t s).2

theorem at_rep (s : S) : t.tile (sheet t s,posn t s) = s := (t.onto s).choose_spec

theorem posn_eq (x : X) (v : Tri) : posn t (t.tile (x,v)) = v :=
  ((t.seams _ _).mp (at_rep t _)).1

theorem large (v : Tri) : ∃ i, 1/3 ≤ v.val i := by
  by_contra! h
  linarith [h 0,h 1,h 2,v.property.2]

def pick (v : Tri) := (large v).choose

theorem picked (v : Tri) : 0 < v.val (pick v) :=
  lt_of_lt_of_le (by norm_num) (large v).choose_spec

variable [Fintype X] [DiscreteTopology X] [T2Space S]

/-- The finitely many closed triangles that contain a point control its
neighbourhood, even when two of the triangles meet on several sides. -/
theorem descend {s : S} (P : S → Prop)
    (h : ∀ x v, t.tile (x,v) = s → ∀ᶠ w in 𝓝 v, P (t.tile (x,w))) :
    ∀ᶠ u in 𝓝 s, P u := by
  let B := t.tile ⁻¹' {u | P u}
  have good : s ∉ t.tile '' (interior B)ᶜ := by
    rintro ⟨⟨x,v⟩,bad,e⟩
    apply bad
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [((isOpen_discrete {x}).preimage continuous_fst).mem_nhds
      (show (x,v) ∈ Prod.fst ⁻¹' ({x} : Set X) from rfl),
      (continuous_snd.tendsto (x,v)).eventually (h x v e)] with y hy he
    change y.1 = x at hy
    change P (t.tile (x,y.2)) at he
    rwa [← hy] at he
  have cl := t.cont.isClosedMap _ (isOpen_interior (s := B)).isClosed_compl
  filter_upwards [cl.isOpen_compl.mem_nhds good] with z hz
  obtain ⟨u,rfl⟩ := t.onto z
  exact (show u ∈ B from interior_subset
    (by by_contra bad;exact hz ⟨u,bad,rfl⟩))

theorem core (s : S) : ∀ᶠ u in 𝓝 s,
    t.tile (sheet t u,posn t s) = s ∧ 0 < (posn t s).val (pick (posn t u)) := by
  apply descend t
  intro x v hx
  subst s
  rw [posn_eq]
  have lim : ∀ᶠ w in 𝓝 v, ∀ i : Fin 3, v.val i = 0 → w.val i < 1/3 := by
    rw [eventually_all]
    intro i
    by_cases h : v.val i = 0
    · filter_upwards [((Tri.coord i).tendsto v).eventually
        (gt_mem_nhds (show v.val i < 1/3 by rw [h];norm_num))] with w hw _
      exact hw
    · exact Eventually.of_forall fun _ h' => (h h').elim
  have lim' : ∀ᶠ w in 𝓝 v, ∀ i : Fin 3, w.val i = 0 → v.val i = 0 := by
    rw [eventually_all]
    intro i
    by_cases h : v.val i = 0
    · exact Eventually.of_forall fun _ _ => h
    · filter_upwards [((Tri.coord i).tendsto v).eventually
        (lt_mem_nhds ((Tri.nn v i).lt_of_ne (Ne.symm h)))] with w hw hw'
      exact (ne_of_gt hw hw').elim
  filter_upwards [lim,lim'] with w hw hw'
  rw [posn_eq]
  constructor
  · have ht := at_rep t (t.tile (x,w))
    rw [posn_eq] at ht
    apply (t.seams _ _).mpr
    refine ⟨rfl,?_⟩
    have tr : p.Tied w (sheet t (t.tile (x,w))) x := ((t.seams _ _).mp ht).2
    exact Relation.ReflTransGen.mono (by
      rintro a b ⟨i,hi,he⟩
      exact ⟨i,hw' i hi,he⟩) _ _ tr
  · exact (Tri.nn v _).lt_of_ne (fun e => not_lt_of_ge (large w).choose_spec
      (hw _ e.symm))

end Periods


namespace Periods
open scoped Classical
variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S] {p : Pattern X} (t : Tiling p S)

def raw (w : Closed p) (a b : S) : ℝ :=
  value w (sheet t b) (pick (posn t b)) - value w (sheet t b) (pick (posn t a))

def spread : Closed p →ₗ[ℝ] (S → S → ℝ) where
  toFun := raw t
  map_add' c d := by
    funext a b
    simp only [raw,value,Submodule.coe_add,Pi.add_apply]
    split_ifs <;> ring
  map_smul' r c := by
    funext a b
    simp only [raw,value,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split_ifs <;> ring

theorem raw_on (w : Closed p) (x : X) :
    Pr (raw t w) (t.chamber x) (fun v => value w x (pick v)) := by
  intro v
  filter_upwards [((Tri.coord (pick v)).tendsto v).eventually (lt_mem_nhds (picked v))] with u hu
  change raw t w (t.tile (x,v)) (t.tile (x,u)) = _
  unfold raw
  rw [posn_eq,posn_eq]
  have e := at_rep t (t.tile (x,u))
  rw [posn_eq] at e
  have tie : p.Tied u (sheet t (t.tile (x,u))) x := ((t.seams _ _).mp e).2
  exact same_jump w tie _ _ (picked u) hu

variable [Fintype X] [DiscreteTopology X] [T2Space S]

theorem raw_local (w : Closed p) : Local (raw t w) := by
  intro s
  obtain ⟨U,hU,ho,hs⟩ := mem_nhds_iff.mp (core t s)
  refine ⟨U,ho,hs,raw t w s,?_⟩
  intro a ha b hb
  obtain ⟨ea,hp⟩ := hU ha
  have eb := (hU hb).1
  have e : p.Tied (posn t s) (sheet t a) (sheet t b) :=
    ((t.seams _ _).mp (ea.trans eb.symm)).2
  have jmp := same_jump w e _ _ hp (picked (posn t s))
  unfold raw
  linarith

end Periods


namespace Periods
open scoped Classical
variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S] {p : Pattern X} (t : Tiling p S)

variable {F : S → S → ℝ} {f : X → Tri → ℝ}

def HasPrimitives (F : S → S → ℝ) (f : X → Tri → ℝ) :=
  ∀ x, Pr F (t.chamber x) (f x)

theorem side_eq (h : HasPrimitives t F f) (x : X) {l : Fin 3} {u v : Tri}
    (hu : u.val l = 0) (hv : v.val l = 0) :
    f x v - f x u = f (p.wall l x) v - f (p.wall l x) u := by
  have e : t.chamber (p.wall l x) ∘ Tri.segment u v = t.chamber x ∘ Tri.segment u v := by
    funext z
    have hz : (Tri.segment u v z).val l = 0 := by
      change (1-z.val)*u.val l + z.val*v.val l = 0
      rw [hu,hv,mul_zero,mul_zero,add_zero]
    exact ((t.seams (x,_) (p.wall l x,_)).mpr ⟨rfl,p.seam hz x⟩).symm
  have a := (h x).comp (Tri.segment u v).continuous
  have b := (h (p.wall l x)).comp (Tri.segment u v).continuous
  rw [e] at b
  simpa using a.diff b 0 1

def inc (f : X → Tri → ℝ) (x : X) (l : Fin 3) :=
  f x (tip (k l)) - f x (tip (j l))

theorem inc_wall (h : HasPrimitives t F f) (x : X) (l : Fin 3) :
    inc f (p.wall l x) l = inc f x l :=
  (side_eq t h x (tip_other (distinct3 l).1.symm) (tip_other (distinct3 l).2.1.symm)).symm

def takeEdges (f : X → Tri → ℝ) : Side p → ℝ := fun e => inc f e.2.val e.1

theorem take_eq (h : HasPrimitives t F f) (x : X) (l : Fin 3) :
    takeEdges f (edge p l x) = inc f x l := by
  unfold takeEdges edge
  split
  · rfl
  · exact inc_wall t h _ _

theorem take_closed (h : HasPrimitives t F f) : takeEdges (p:=p) f ∈ Closed p := by
  apply LinearMap.mem_ker.mpr
  funext x
  change ori p x * (∑ l, takeEdges f (edge p l x)) = 0
  rw [Fin.sum_univ_three,take_eq t h,take_eq t h,take_eq t h]
  change ori p x * ((f x (tip 2) - f x (tip 1)) +
    (f x (tip 0) - f x (tip 2)) + (f x (tip 1) - f x (tip 0))) = 0
  ring

theorem pick_tip (i : Fin 3) : pick (tip i) = i :=
  Tri.unique _ _ (tip_val i) (picked _)

omit [TopologicalSpace X] in
theorem val_edge (w : Closed p) (x : X) (i : Fin 3) :
    inc (fun a v => value w a (pick v)) x i = w.val (edge p i x) := by
  simp only [inc,pick_tip,jump]

end Periods


namespace Periods
open scoped Classical
variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S] {p : Pattern X} (t : Tiling p S)

variable {F : S → S → ℝ} {f : X → Tri → ℝ}

theorem global_edges (h : HasPrimitives t F f) (ex : Exact F id) :
    ∃ g : Vertex t → ℝ, ∀ x l, inc f x l = gradient t g (edge p l x) := by
  obtain ⟨a,ha⟩ := ex
  refine ⟨fun v => a v.2.val,fun x l => ?_⟩
  rw [grad_edge]
  exact (h x).diff (ha.comp (t.chamber_cont x)) _ _

def adjust (g : Vertex t → ℝ) (f : X → Tri → ℝ) (x : X) (v : Tri) :=
  f x v - f x (tip 0) + g (corner t x 0)

theorem adjust_tip (g : Vertex t → ℝ)
    (he : ∀ x l, inc f x l = gradient t g (edge p l x)) (x : X) (i : Fin 3) :
    adjust t g f x (tip i) = g (corner t x i) := by
  have a := he x 2
  have b := he x 1
  rw [grad_edge] at a b
  change f x (tip 1) - f x (tip 0) = g (corner t x 1) - g (corner t x 0) at a
  change f x (tip 0) - f x (tip 2) = g (corner t x 0) - g (corner t x 2) at b
  unfold adjust
  fin_cases i
  · change f x (tip 0) - _ + _ = g (corner t x 0)
    ring
  · change f x (tip 1) - _ + _ = g (corner t x 1)
    linarith
  · change f x (tip 2) - _ + _ = g (corner t x 2)
    linarith

theorem adjust_eq (h : HasPrimitives t F f) (g : Vertex t → ℝ)
    (he : ∀ x l, inc f x l = gradient t g (edge p l x)) {x y : X} {v : Tri}
    (tie : p.Tied v x y) : adjust t g f x v = adjust t g f y v := by
  induction tie with
  | refl => rfl
  | @tail a b _ edgeh ih =>
    obtain ⟨l,hl,rfl⟩ := edgeh
    have e := side_eq t h a (tip_other (distinct3 l).1.symm) hl
    have h₁ := adjust_tip t g he a (j l)
    have h₂ := adjust_tip t g he (p.wall l a) (j l)
    rw [corner_wall t a (distinct3 l).1] at h₂
    refine ih.trans ?_
    unfold adjust at *
    linarith

variable [Fintype X] [DiscreteTopology X] [T2Space S]
theorem exact_of_edges (h : HasPrimitives t F f) (g : Vertex t → ℝ)
    (he : ∀ x l, inc f x l = gradient t g (edge p l x)) : Exact F id := by
  let a := fun s => adjust t g f (sheet t s) (posn t s)
  have ok (x : X) (v : Tri) : a (t.tile (x,v)) = adjust t g f x v := by
    have e := at_rep t (t.tile (x,v))
    rw [posn_eq] at e
    unfold a
    rw [posn_eq]
    exact adjust_eq t h g he ((t.seams _ _).mp e).2
  refine ⟨a,fun s => ?_⟩
  apply descend t
  intro x v e
  subst s
  filter_upwards [h x v] with u hu
  change F (t.tile (x,v)) (t.tile (x,u)) = a (t.tile (x,u)) - a (t.tile (x,v))
  rw [ok,ok]
  change F (t.tile (x,v)) (t.tile (x,u)) = f x u - f x v at hu
  unfold adjust
  rw [hu]
  ring

end Periods

end GridGenus.Top


end
end

-- EulerInvariant
section


noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Periods
open scoped Classical
variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S] {p : Pattern X} (t : Tiling p S)

def exactSpace (S : Type) [TopologicalSpace S] : Submodule ℝ (S → S → ℝ) where
  carrier := {F | Exact F id}
  zero_mem' := ⟨fun _ => 0,fun _ => Eventually.of_forall (by simp)⟩
  add_mem' := by
    rintro a b ⟨g,hg⟩ ⟨f,hf⟩
    refine ⟨f+g,fun x => ?_⟩
    filter_upwards [hg x,hf x] with y ha hb
    simp only [Pi.add_apply,ha,hb]
    ring
  smul_mem' := by
    rintro a b ⟨f,hf⟩
    refine ⟨a • f,fun x => ?_⟩
    filter_upwards [hf x] with y h
    simp only [Pi.smul_apply,smul_eq_mul,h]
    ring

abbrev GermClass (S : Type) [TopologicalSpace S] := (S → S → ℝ) ⧸ exactSpace S

/-- A subspace defined intrinsically on the topological space. No choice
of triangles, vertices, or embedding enters this definition. -/
def H (S : Type) [TopologicalSpace S] : Submodule ℝ (GermClass S) :=
  Submodule.span ℝ ((exactSpace S).mkQ '' {F | Local F})

def integrate : Closed p →ₗ[ℝ] GermClass S :=
  (exactSpace S).mkQ.comp (spread t)

omit [TopologicalSpace X] in
theorem pos_edge (e : Side p) : edge p e.1 e.2.val = e := by
  unfold edge
  simp [e.2.property]

variable [Fintype X] [DiscreteTopology X] [T2Space S]

theorem ker_integrate : LinearMap.ker (integrate t) = LinearMap.range (grad t) := by
  ext w
  rw [LinearMap.mem_ker]
  change (exactSpace S).mkQ (raw t w) = 0 ↔ _
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  have h : HasPrimitives t (raw t w) (fun x v => value w x (pick v)) := raw_on t w
  constructor
  · intro he
    obtain ⟨g,hg⟩ := global_edges t h he
    refine ⟨g,Subtype.ext (funext fun e => ?_)⟩
    have hw := hg e.2.val e.1
    rw [val_edge,pos_edge] at hw
    exact hw.symm
  · rintro ⟨g,rfl⟩
    exact exact_of_edges t h g (fun x l => val_edge _ x l)

theorem range_integrate : LinearMap.range (integrate t) = H S := by
  apply le_antisymm
  · rintro y ⟨w,rfl⟩
    exact Submodule.subset_span ⟨raw t w,raw_local t w,rfl⟩
  apply Submodule.span_le.mpr
  rintro y ⟨F,hF,rfl⟩
  choose f hf using (fun x => on_triangle hF (t.chamber_cont x))
  have has : HasPrimitives t F f := hf
  let w : Closed p := ⟨takeEdges f,take_closed t has⟩
  refine ⟨w,?_⟩
  change (exactSpace S).mkQ (raw t w) = (exactSpace S).mkQ F
  rw [Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq]
  let d := fun x v => value w x (pick v) - f x v
  have hd : HasPrimitives t (raw t w - F) d := by
    intro x a
    filter_upwards [raw_on t w x a,hf x a] with b hr hp
    simp only [d,Pi.sub_apply,hr,hp]
    ring
  apply exact_of_edges t hd 0
  intro x l
  have hw := val_edge w x l
  change _ = takeEdges f (edge p l x) at hw
  rw [take_eq t has] at hw
  rw [map_zero,Pi.zero_apply]
  dsimp only [inc,d] at hw ⊢
  linarith

end Periods


namespace Periods
open scoped Classical
variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S] {p : Pattern X} (t : Tiling p S)

theorem ranges {A B C : Type} (f : A → B) (g : A → C)
    (h : ∀ a b, f a = f b ↔ g a = g b) : (range f).ncard = (range g).ncard := by
  let u := fun x (hx : x ∈ range f) => g hx.choose
  refine ncard_congr u (fun _ hx => ⟨hx.choose,rfl⟩) ?_ ?_
  · intro x y hx hy eq
    exact hx.choose_spec.symm.trans (((h _ _).mpr eq).trans hy.choose_spec)
  · rintro _ ⟨a,rfl⟩
    have ha : f a ∈ range f := ⟨a,rfl⟩
    exact ⟨_,ha,(h _ _).mp ha.choose_spec⟩

variable [Fintype X]

theorem middle (four : p.FourAround) : Fintype.card X = 4 * (t.tips 1).ncard := by
  letI := (t.tips_finite 1).fintype
  let r : X → ↥(t.tips 1) := fun x => ⟨t.tile (x,tip 1),x,rfl⟩
  have eq (y : ↥(t.tips 1)) : Nat.card {x // r x = y} = 4 := by
    obtain ⟨_,a,rfl⟩ := y
    have e : (fun x => r x = (⟨t.tile (a,tip 1),a,rfl⟩ : ↥(t.tips 1))) =
        fun x => p.link 1 a x := by
      funext x
      exact propext (Subtype.ext_iff.trans (eq_comm.trans (t.tip_eq _ _ _)))
    change Nat.card (Subtype _) = _
    rw [e]
    exact four a
  have h := Nat.card_congr (Equiv.sigmaFiberEquiv r)
  rw [Nat.card_sigma] at h
  simp only [eq,Finset.sum_const,Finset.card_univ,smul_eq_mul,
    ← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at h
  rw [← Nat.card_eq_fintype_card]
  exact h.symm.trans (Nat.mul_comm _ _)

variable [DiscreteTopology X] [T2Space S]

theorem regions_tips (i : Fin 3) : (t.regions i).ncard = (t.tips i).ncard := by
  have e : t.regions i = range (t.star i) := by
    apply Subset.antisymm
    · rintro _ ⟨s,hs,rfl⟩
      obtain ⟨u,rfl⟩ := t.onto s
      exact ⟨u.1,(t.component_star ⟨u,rfl,p.link_refl _ _,(t.outside i u).mp hs⟩).symm⟩
    · rintro _ ⟨x,rfl⟩
      exact ⟨t.tile (x,barycenter),(t.outside i _).mpr (bary_pos i),
        t.component_star ⟨_,rfl,p.link_refl _ _,bary_pos _⟩⟩
  rw [e]
  exact ranges _ (fun x => t.tile (x,tip i))
    (fun a b => (t.same_star i a b).trans (t.tip_eq i a b).symm)

theorem euler_periods [Nonempty X] (hc : ChamberConnected p) (four : p.FourAround) :
    t.deficit = (finrank ℝ (H S) : ℤ) := by
  have h := (integrate t).finrank_range_add_finrank_ker
  rw [range_integrate,ker_integrate] at h
  have c := Fintype.card_congr p.unpair
  rw [Fintype.card_prod,Fintype.card_bool] at c
  have h₁ := dim_grad t hc
  have h₂ := dim_closed p hc
  have h₃ := middle t four
  rw [Tiling.deficit,regions_tips]
  omega

end Periods


namespace Tiling
variable {S T X Y : Type} [TopologicalSpace S] [TopologicalSpace T]
  [TopologicalSpace X] [TopologicalSpace Y] {p : Pattern X} {q : Pattern Y}
  (t : Tiling p S) (u : Tiling q T)

def carry (e : S ≃ₜ T) : Tiling p T where
  tile := e ∘ t.tile
  cont := e.continuous.comp t.cont
  onto := e.surjective.comp t.onto
  seams := fun _ _ => e.injective.eq_iff.trans (t.seams _ _)

theorem carry_tips (e : S ≃ₜ T) (l : Fin 3) :
    ((t.carry e).tips l).ncard = (t.tips l).ncard :=
  Periods.ranges (fun x => e (t.tile (x,tip l))) (fun x => t.tile (x,tip l))
    (fun _ _ => e.injective.eq_iff)

variable [Fintype X] [Fintype Y] [DiscreteTopology X] [DiscreteTopology Y]
  [T2Space S] [T2Space T]

theorem carry_deficit (e : S ≃ₜ T) : (t.carry e).deficit = t.deficit := by
  simp only [deficit,Periods.regions_tips,carry_tips]

/-- A homeomorphism of the underlying spaces suffices. It need not preserve
any vertex, edge, or marking, and no common refinement is assumed. -/
theorem deficit_invariant [Nonempty X] [Nonempty Y] (e : S ≃ₜ T)
    (c : ChamberConnected p) (d : ChamberConnected q)
    (m : p.FourAround) (n : q.FourAround) : t.deficit = u.deficit := by
  rw [← t.carry_deficit e,Periods.euler_periods _ c m,Periods.euler_periods _ d n]

omit [Fintype X] [DiscreteTopology X] [T2Space S] in
theorem euler_iff (g : ℕ) : t.eulerEquation g ↔ t.deficit = 2 * (g : ℤ) := by
  unfold eulerEquation deficit
  omega
end Tiling

end GridGenus.Top


end
end

-- PolygonDisk
section


noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Polygon
open scoped Classical
variable {n : ℕ} [NeZero n]

/-- Number cyclically ordered boundary sides by Fin n. Each paired side
is traversed in the reverse direction. -/
structure Word (n : ℕ) where
  mate : Fin n → Fin n
  twice : ∀ i, mate (mate i) = i
  free : ∀ i, mate i ≠ i

theorem forward (i : Fin n) : (finRotate n i).val = (i.val+1)%n := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    rw [finRotate_succ_apply,Fin.val_add_one]
    split
    · rename_i h
      subst i
      simp
    · rename_i h
      have h' : i.val ≠ m := fun e => h (Fin.ext e)
      rw [Nat.mod_eq_of_lt (by omega)]

namespace Word
variable (w : Word n)

def reversal : Equiv.Perm (Fin n) := ⟨w.mate,w.mate,w.twice,w.twice⟩

def rot : Ribbon (Fin n) where
  rev := w.reversal
  turn := w.reversal.trans (finRotate n)
  flip := w.twice
  free := w.free

abbrev pat := w.rot.pattern
abbrev start (n : ℕ) [NeZero n] : Fin n × Bool := (0,true)

theorem turn (i : Fin n) : (w.rot.turn i).val = ((w.mate i).val + 1)%n :=
  forward _

omit [NeZero n] in
theorem second (i : Fin n) :
    w.pat.step 2 (w.pat.step 2 (i,true)) = (finRotate n i,true) := by
  change (finRotate n (w.mate (w.mate i)),true) = _
  rw [w.twice]

theorem link_pos (i : Fin n) : w.pat.link 2 (start n) (i,true) := by
  obtain ⟨a,ha⟩ := i
  induction a with
  | zero => exact w.pat.link_refl 2 _
  | succ a ih =>
    let d : Fin n := ⟨a,by omega⟩
    have e : (⟨a+1,ha⟩ : Fin n) = finRotate n d := by
      apply Fin.ext
      rw [forward,Nat.mod_eq_of_lt ha]
    rw [e,← w.second]
    exact w.pat.link_trans (ih d.isLt)
      (w.pat.link_trans (w.pat.link_step _ _) (w.pat.link_step _ _))

theorem one_face (x : Fin n × Bool) : w.pat.link 2 (start n) x := by
  obtain ⟨d,hd⟩ := w.rot.to_positive 2 x
  exact w.pat.link_trans (w.link_pos d) (w.pat.link_symm hd)

theorem chambers : ChamberConnected w.pat := by
  rintro P ⟨x,hx⟩ stable y
  have h := w.pat.link_trans (w.pat.link_symm (w.one_face x)) (w.one_face y)
  rw [w.pat.link_iff_chain] at h
  induction h with
  | refl => exact hx
  | tail _ he ih => obtain ⟨l,_,rfl⟩ := he;exact stable l _ ih

def idx (x : Fin n × Bool) : ℕ :=
  if x.2 then 2*x.1.val else 2*(w.mate x.1).val + 1

def fan : Numbering w.pat 2 (start n) where
  n := 2*n
  pos := by have := NeZero.pos n;omega
  id := w.idx
  lt := by
    rintro ⟨i,b⟩
    cases b
    · change 2*(w.mate i).val+1 < 2*n
      omega
    · change 2*i.val < 2*n
      omega
  advance := by
    rintro ⟨i,b⟩ _
    cases b
    · change 2 * (w.rot.turn i).val = (2*(w.mate i).val+1+1)%(2*n)
      rw [turn,← Nat.mul_mod_mul_left]
      congr 1
    · change 2*(w.mate (w.mate i)).val+1 = (2*i.val+1)%(2*n)
      rw [w.twice,Nat.mod_eq_of_lt (by omega)]
  inj := by
    rintro ⟨a,s⟩ _ ⟨b,t⟩ _ h
    cases s <;> cases t <;> simp [idx] at h ⊢
    · have e : w.mate a = w.mate b := Fin.ext (by omega)
      exact (Function.LeftInverse.injective w.twice) e
    · omega
    · omega
    · exact Fin.ext (by omega)
  onto := by
    intro d hd
    let a : Fin n := ⟨d/2,by omega⟩
    by_cases e : d % 2 = 0
    · exact ⟨(a,true),w.one_face _,show 2*(d/2) = d by omega⟩
    · refine ⟨(w.mate a,false),w.one_face _,?_⟩
      change 2*(w.mate (w.mate a)).val+1 = d
      rw [w.twice]
      change 2*(d/2)+1 = d
      omega
end Word

end Polygon


namespace Polygon
open scoped Classical
variable {n : ℕ} [NeZero n]

/-- A closed topological disk with marked arcs. Its boundary is parametrized
by arclength, starting at the northeast corner and running clockwise. -/
abbrev Disk := {z : Plane // ‖z‖ ≤ 1}

instance compactDisk : CompactSpace Disk := by
  have h : {z : Plane | ‖z‖ ≤ 1} = Metric.closedBall (0:Plane) 1 := by
    ext z; simp [Metric.mem_closedBall]
  exact isCompact_iff_compactSpace.mp
    ((congrArg IsCompact h).mpr (isCompact_closedBall _ _))

def arc (n i : ℕ) [NeZero n] (u : unitInterval) : Disk :=
  ⟨ray (2*n) i 1 u.val,le_of_eq (ray_norm (Nat.mul_pos (by decide) (NeZero.pos n)) _
    zero_le_one u.property.1 u.property.2)⟩

namespace Word
variable (w : Word n)

/-- The first half of side i is identified with the second half
of side mate(i), with reversed parameter. The involution handles
the other two halves. Interior points are not paired. -/
def pair (a b : Disk) : Prop :=
  ∃ (i : Fin n) (u : unitInterval),
    a = arc n (2*i.val) u ∧ b = arc n (2*(w.mate i).val+1) (unitInterval.symm u)

abbrev PlaneQuotient := Quotient (Relation.EqvGen.setoid w.pair)

def paint (u : (Fin n × Bool) × Tri) : Disk :=
  ⟨w.fan.plot u,by rw [w.fan.plot_norm,Pattern.rad];linarith [Tri.nn u.2 2]⟩

theorem paint_cont : Continuous w.paint := w.fan.plot_cont.subtype_mk _

theorem paint_onto : Surjective w.paint := by
  intro z
  obtain ⟨u,_,e⟩ := w.fan.plot_onto z.val z.property
  exact ⟨u,Subtype.ext e⟩

theorem paint_fiber {u v : (Fin n × Bool) × Tri} (h : w.paint u = w.paint v) :
    w.pat.proj u = w.pat.proj v :=
  w.fan.plot_inj (w.one_face u.1) (w.one_face v.1) (congrArg Subtype.val h)

def diskMap (z : Disk) : w.pat.Space := w.pat.proj (w.paint_onto z).choose

@[simp] theorem painted (u : (Fin n × Bool) × Tri) :
    w.diskMap (w.paint u) = w.pat.proj u := w.paint_fiber (w.paint_onto _).choose_spec

theorem map_cont : Continuous w.diskMap := by
  have q := w.paint_cont.isClosedMap.isQuotientMap w.paint_cont w.paint_onto
  rw [q.continuous_iff,show w.diskMap ∘ w.paint = w.pat.proj from funext w.painted]
  exact w.pat.quotient.continuous

theorem map_onto : Surjective w.diskMap := by
  intro s
  obtain ⟨u,rfl⟩ := w.pat.onto s
  exact ⟨_,w.painted u⟩

theorem edge_pos (i : Fin n) (u : unitInterval) :
    w.paint ((i,true),Skeleton.seg u) = arc n (2*i.val) u := by
  apply Subtype.ext
  change ray (2*n) (2*i.val) (1-0) u.val = _
  rw [sub_zero]
  rfl

theorem edge_neg (i : Fin n) (u : unitInterval) :
    w.paint ((i,false),Skeleton.seg u) = arc n (2*(w.mate i).val+1) (unitInterval.symm u) := by
  apply Subtype.ext
  change ray (2*n) (2*(w.mate i).val+1) (1-0) (1-u.val) = _
  rw [sub_zero]
  rfl

end Word

end Polygon


namespace Polygon
open scoped Classical
variable {n : ℕ} [NeZero n]

namespace Word
variable (w : Word n)

theorem pair_eq {a b : Disk} (h : w.pair a b) : w.diskMap a = w.diskMap b := by
  obtain ⟨i,u,rfl,rfl⟩ := h
  rw [← w.edge_pos,← w.edge_neg,w.painted,w.painted]
  exact w.pat.proj_eq.mpr ⟨rfl,w.pat.seam (l:=2) (v:=Skeleton.seg u) rfl _⟩

theorem cross (x : Fin n × Bool) (v : Tri) {m : Fin 3} (hm : v.val m = 0) :
    Relation.EqvGen w.pair (w.paint (x,v)) (w.paint (w.pat.wall m x,v)) := by
  by_cases h : m = 2
  · subst m
    obtain ⟨u,rfl⟩ := Skeleton.seg_onto hm
    obtain ⟨i,b⟩ := x
    cases b
    · exact .symm _ _ (.rel _ _ ⟨i,u,w.edge_pos i u,w.edge_neg i u⟩)
    · exact .rel _ _ ⟨i,u,w.edge_pos i u,w.edge_neg i u⟩
  have he : w.paint (x,v) = w.paint (w.pat.wall m x,v) := by
    apply Subtype.ext
    change w.fan.plot _ = w.fan.plot _
    by_cases hr : Pattern.rad 2 v = 0
    · have h0 (s : Fin n × Bool) : w.fan.plot (s,v) = 0 :=
        norm_eq_zero.mp ((w.fan.plot_norm (s,v)).trans hr)
      rw [h0,h0]
    have hp : 0 < Pattern.rad 2 v :=
      lt_of_le_of_ne (sub_nonneg.mpr (Tri.bound v 2)) (Ne.symm hr)
    rcases (w.pat.three (i:=2) (x:=x) m).resolve_left h with rfl|rfl
    · rw [w.pat.walk]
      exact w.fan.plot_step (w.one_face x) hp (by linarith [w.pat.span 2 x v])
    · symm
      have st : w.pat.step 2 (w.pat.wall (w.pat.entrySide 2 x) x) = x := by
        rw [← w.pat.walk,w.pat.before,w.pat.flip]
      have h1 := w.pat.span 2 (w.pat.wall (w.pat.entrySide 2 x) x) v
      rw [w.pat.before,hm,zero_add] at h1
      exact (w.fan.plot_step (w.one_face _) hp h1).trans
        (congrArg (fun b => w.fan.plot (b,v)) st)
  rw [he]
  exact .refl _

end Word

end Polygon


namespace Polygon
open scoped Classical
variable {n : ℕ} [NeZero n]

namespace Word
variable (w : Word n)

theorem fiber_iff (a b : Disk) :
    w.diskMap a = w.diskMap b ↔ Relation.EqvGen w.pair a b := by
  constructor
  · obtain ⟨⟨x,u⟩,rfl⟩ := w.paint_onto a
    obtain ⟨⟨y,v⟩,rfl⟩ := w.paint_onto b
    rw [w.painted,w.painted,w.pat.proj_eq]
    rintro ⟨e,h⟩
    change u = v at e
    subst v
    change w.pat.Tied u x y at h
    induction h with
    | refl => exact .refl _
    | tail _ edge ih =>
      obtain ⟨l,hl,rfl⟩ := edge
      exact .trans _ _ _ ih (w.cross _ u hl)
  · intro h
    induction h with
    | rel a b r => exact w.pair_eq r
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

def descend : w.PlaneQuotient → w.pat.Space :=
  Quotient.lift w.diskMap (fun a b h => (w.fiber_iff a b).mpr h)

theorem descent_bijective : Bijective w.descend := by
  constructor
  · intro a b
    obtain ⟨u,rfl⟩ := Quotient.mk_surjective a
    obtain ⟨v,rfl⟩ := Quotient.mk_surjective b
    exact fun h => Quotient.sound ((w.fiber_iff u v).mp h)
  · intro s
    obtain ⟨z,rfl⟩ := w.map_onto s
    exact ⟨Quotient.mk _ z,rfl⟩

def model : w.PlaneQuotient ≃ₜ w.pat.Space :=
  Continuous.homeoOfEquivCompactToT2
    (f:=Equiv.ofBijective w.descend w.descent_bijective)
    (show Continuous w.descend from
      (isQuotientMap_quotient_mk' (s:=Relation.EqvGen.setoid w.pair)).continuous_iff.mpr w.map_cont)

instance hausdorff : T2Space w.PlaneQuotient := w.model.isEmbedding.t2Space

theorem regions : (w.pat.canonical.tips 2).ncard = 1 := by
  have e : w.pat.canonical.tips 2 =
      {w.pat.canonical.tile (start n,tip 2)} := by
    ext s
    constructor
    · rintro ⟨x,rfl⟩
      exact ((w.pat.canonical.tip_eq 2 _ _).mpr (w.one_face x)).symm
    · rintro rfl
      exact ⟨_,rfl⟩
  rw [e,ncard_singleton]

omit [NeZero n] in
theorem midpoints : 2 * (w.pat.canonical.tips 1).ncard = n := by
  have h := Periods.middle w.pat.canonical w.rot.fourAround
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at h
  omega

end Word

end Polygon

end GridGenus.Top


end
end

-- Rectangle
section


/-!
Parametrize an independent face disk by a closed square, marking the two
successive half-edges of one side. On each inner square the angular
reparametrization is strictly increasing. At the outer radius it may collapse
the three unmarked edges to a point, as required for a monogon.
-/
noncomputable section
open Set Topology Function
namespace GridGenus.Top.Rectangle
open Polygon
set_option autoImplicit false
set_option maxHeartbeats 1200000

abbrev Box := unitInterval × unitInterval

def inside (p : Box) : Prop :=
  0 < p.1.val ∧ p.1.val < 1 ∧ 0 < p.2.val ∧ p.2.val < 1

private def sweep (a t : ℝ) : ℝ :=
  a * min (4*t) 1 + (1-a) * max (4*t-1) 0 / 3

private theorem sweep_lo (a t : ℝ) (h : t ≤ 1/4) : sweep a t = a * (4*t) := by
  rw [sweep,min_eq_left (by linarith),max_eq_right (by linarith)]
  ring

private theorem sweep_hi (a t : ℝ) (h : 1/4 ≤ t) :
    sweep a t = a + (1-a) * (4*t-1) / 3 := by
  rw [sweep,min_eq_right (by linarith),max_eq_left (by linarith),mul_one]

@[simp] private theorem sweep_zero (a : ℝ) : sweep a 0 = 0 := by
  rw [sweep_lo _ _ (by norm_num)]
  ring

@[simp] private theorem sweep_one (a : ℝ) : sweep a 1 = 1 := by
  rw [sweep_hi _ _ (by norm_num)]
  ring

private theorem sweep_mono {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) : Monotone (sweep a) := by
  intro x y h
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (min_le_min_right _ (by linarith)) ha
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (max_le_max_right _ (by linarith)) (sub_nonneg.mpr hb))
      (by norm_num)

private theorem sweep_strict {a : ℝ} (ha : 0 < a) (hb : a < 1) : StrictMono (sweep a) := by
  intro x y h
  by_cases q : y ≤ 1/4
  · rw [sweep_lo _ _ (h.le.trans q),sweep_lo _ _ q]
    exact mul_lt_mul_of_pos_left (by linarith) ha
  have q' := lt_of_not_ge q
  have e : sweep a y > a := by
    rw [sweep_hi _ _ q'.le]
    exact lt_add_of_pos_right _ (div_pos (mul_pos (sub_pos.mpr hb) (by linarith)) (by norm_num))
  by_cases t : x ≤ 1/4
  · apply lt_of_le_of_lt _ e
    rw [sweep_lo _ _ t]
    exact mul_le_of_le_one_right ha.le (by linarith)
  · rw [sweep_hi _ _ (le_of_not_ge t),sweep_hi _ _ q'.le]
    linarith [mul_pos (sub_pos.mpr hb) (sub_pos.mpr h)]

private theorem sweep_cover (a : ℝ) (u : unitInterval) :
    ∃ t : unitInterval, sweep a t.val = u.val := by
  have c : Continuous (sweep a) := by unfold sweep; fun_prop
  have h : u.val ∈ Icc (sweep a 0) (sweep a 1) := by
    rw [sweep_zero,sweep_one]
    exact u.property
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc zero_le_one c.continuousOn h
  exact ⟨⟨x,hx⟩,e⟩

private def share (n : ℕ) (r : unitInterval) := (1-r.val)/4 + r.val * (2/(n:ℝ))

private theorem share_bounds (n : ℕ) (hn : 2 ≤ n) (r : unitInterval) :
    0 ≤ share n r ∧ share n r ≤ 1 := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hi : 2/(n:ℝ) ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hr := unitInterval.nonneg r
  have hu := unitInterval.le_one r
  unfold share
  exact ⟨add_nonneg (by linarith) (mul_nonneg hr (by positivity)),
    by linarith [mul_le_of_le_one_right hr hi]⟩

private theorem share_strict (n : ℕ) (hn : 2 ≤ n) (r : unitInterval) (hr : r.val < 1) :
    0 < share n r ∧ share n r < 1 := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hi : 2/(n:ℝ) ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hu := unitInterval.nonneg r
  unfold share
  exact ⟨add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg hu (by positivity)),
    by linarith [mul_le_of_le_one_right hu hi]⟩

private def spin (n : ℕ) (hn : 2 ≤ n) (r t : unitInterval) : unitInterval :=
  ⟨sweep (share n r) t.val, by
    have m := sweep_mono (share_bounds n hn r).1 (share_bounds n hn r).2
    exact ⟨(sweep_zero _).symm.le.trans (m t.property.1),
      (m t.property.2).trans (sweep_one _).le⟩⟩

private theorem spin_zero (n : ℕ) (hn : 2 ≤ n) (r : unitInterval) : spin n hn r 0 = 0 :=
  Subtype.ext (sweep_zero _)

private theorem spin_one (n : ℕ) (hn : 2 ≤ n) (r : unitInterval) : spin n hn r 1 = 1 :=
  Subtype.ext (sweep_one _)

private theorem spin_inj (n : ℕ) (hn : 2 ≤ n) (r : unitInterval) (hr : r.val < 1) :
    Injective (spin n hn r) := by
  obtain ⟨h,k⟩ := share_strict n hn r hr
  exact fun _ _ e => Subtype.ext ((sweep_strict h k).injective (congrArg Subtype.val e))

private def warp (n : ℕ) (hn : 2 ≤ n) (p : Box) : Box := (p.1,spin n hn p.1 p.2)

private theorem warp_cont (n : ℕ) (hn : 2 ≤ n) : Continuous (warp n hn) := by
  apply continuous_fst.prodMk
  apply continuous_induced_rng.mpr
  change Continuous (fun p : Box => sweep (share n p.1) p.2.val)
  unfold sweep share
  fun_prop

private theorem angular_bounds (r t : unitInterval) :
    0 ≤ r.val * t.val ∧ r.val * t.val ≤ r.val :=
  ⟨mul_nonneg r.property.1 t.property.1,mul_le_of_le_one_right r.property.1 t.property.2⟩

private def polar (p : Box) : Disk :=
  ⟨ray 1 0 p.1.val (p.1.val * p.2.val),by
    rw [ray_norm (by decide) _ p.1.property.1 (angular_bounds _ _).1 (angular_bounds _ _).2]
    exact p.1.property.2⟩

private theorem polar_cont : Continuous polar := by
  apply continuous_induced_rng.mpr
  exact (ray_cont 1 0).comp ((continuous_fst.subtype_val).prodMk
    ((continuous_fst.subtype_val).mul continuous_snd.subtype_val))

private theorem polar_norm (p : Box) : ‖(polar p).val‖ = p.1.val :=
  ray_norm (by decide) _ p.1.property.1 (angular_bounds _ _).1 (angular_bounds _ _).2

private theorem polar_onto : Surjective polar := by
  intro z
  obtain ⟨i,hi,t,ht,ht',e⟩ := ray_cover (n := 1) (by decide) z.val
  obtain rfl : i = 0 := by omega
  let r : unitInterval := ⟨‖z.val‖,norm_nonneg _,z.property⟩
  by_cases h : ‖z.val‖ = 0
  · refine ⟨(r,0),Subtype.ext ?_⟩
    change ray 1 0 ‖z.val‖ (‖z.val‖ * 0) = _
    rwa [show ‖z.val‖ * 0 = t by linarith]
  have hp := (norm_nonneg z.val).lt_of_ne (Ne.symm h)
  have le : t / ‖z.val‖ ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  refine ⟨(r,⟨t / ‖z.val‖,div_nonneg ht hp.le,le⟩),Subtype.ext ?_⟩
  change ray 1 0 ‖z.val‖ (‖z.val‖ * (t / ‖z.val‖)) = _
  rwa [mul_div_cancel₀ _ h]

private theorem polar_eq (r t u : unitInterval) :
    polar (r,t) = polar (r,u) ↔
      r = 0 ∨ t = u ∨ (t = 1 ∧ u = 0) ∨ (u = 1 ∧ t = 0) := by
  by_cases h : r = 0
  · subst r
    have eq (w : unitInterval) : (polar (0,w)).val = 0 := by
      change ray 1 0 0 (0*w.val) = 0
      rw [zero_mul,ray_zero]
    exact iff_of_true (Subtype.ext ((eq t).trans (eq u).symm)) (.inl rfl)
  have hr : 0 < r.val := r.property.1.lt_of_ne (fun e => h (Subtype.ext e.symm))
  have eq₁ (a : unitInterval) : r.val * a.val = r.val ↔ a = 1 := by
    constructor
    · intro e
      apply Subtype.ext
      apply mul_left_cancel₀ hr.ne'
      change _ = _ * (1:ℝ)
      rw [mul_one,e]
    · rintro rfl
      exact mul_one _
  have eq₀ (a : unitInterval) : r.val * a.val = 0 ↔ a = 0 := by
    rw [mul_eq_zero,or_iff_right hr.ne']
    change a.val = (0 : unitInterval).val ↔ _
    rw [Subtype.ext_iff]
  rw [Subtype.ext_iff]
  change ray 1 0 r.val (r.val*t.val) = ray 1 0 r.val (r.val*u.val) ↔ _
  rw [ray_eq (by decide) (by decide) (by decide) hr
    (angular_bounds r t).1 (angular_bounds r t).2 (angular_bounds r u).1 (angular_bounds r u).2,
    eq₁,eq₀,eq₁,eq₀,mul_right_inj' hr.ne',← Subtype.ext_iff]
  simp [h]

private theorem polar_first {r s t u : unitInterval} (e : polar (r,t) = polar (s,u)) :
    r = s := by
  apply Subtype.ext
  exact (polar_norm (r,t)).symm.trans ((congrArg (fun z : Disk => ‖z.val‖) e).trans
    (polar_norm (s,u)))

private theorem warp_eq (n : ℕ) (hn : 2 ≤ n) {a b : Box} (he : polar a = polar b) :
    polar (warp n hn a) = polar (warp n hn b) := by
  obtain ⟨r,t⟩ := a
  obtain ⟨s,u⟩ := b
  obtain rfl := polar_first he
  apply (polar_eq _ _ _).mpr
  rcases (polar_eq _ _ _).mp he with hr|rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl hr
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl ⟨spin_one _ _ _,spin_zero _ _ _⟩))
  · exact .inr (.inr (.inr ⟨spin_one _ _ _,spin_zero _ _ _⟩))

private def changeDisk (n : ℕ) (hn : 2 ≤ n) (z : Disk) := polar (warp n hn (polar_onto z).choose)

private theorem change_polar (n : ℕ) (hn : 2 ≤ n) (a : Box) :
    changeDisk n hn (polar a) = polar (warp n hn a) := warp_eq n hn (polar_onto _).choose_spec

private theorem change_cont (n : ℕ) (hn : 2 ≤ n) : Continuous (changeDisk n hn) := by
  have q := polar_cont.isClosedMap.isQuotientMap polar_cont polar_onto
  rw [q.continuous_iff,show changeDisk n hn ∘ polar = polar ∘ warp n hn from funext (change_polar _ _)]
  exact polar_cont.comp (warp_cont _ _)

private theorem change_norm (n : ℕ) (hn : 2 ≤ n) (z : Disk) :
    ‖(changeDisk n hn z).val‖ = ‖z.val‖ := by
  obtain ⟨a,rfl⟩ := polar_onto z
  rw [change_polar,polar_norm,polar_norm]
  rfl

private theorem change_inj (n : ℕ) (hn : 2 ≤ n) {a b : Disk} (ha : ‖a.val‖ < 1)
    (e : changeDisk n hn a = changeDisk n hn b) : a = b := by
  obtain ⟨⟨r,t⟩,rfl⟩ := polar_onto a
  obtain ⟨⟨s,u⟩,rfl⟩ := polar_onto b
  rw [polar_norm] at ha
  rw [change_polar,change_polar] at e
  change polar (r,spin n hn r t) = polar (s,spin n hn s u) at e
  obtain rfl := polar_first e
  have hi := spin_inj n hn r ha
  rw [polar_eq] at e ⊢
  rcases e with h|h|⟨h,k⟩|⟨h,k⟩
  · exact .inl h
  · exact .inr (.inl (hi h))
  · exact .inr (.inr (.inl ⟨hi (h.trans (spin_one _ _ _).symm),hi (k.trans (spin_zero _ _ _).symm)⟩))
  · exact .inr (.inr (.inr ⟨hi (h.trans (spin_one _ _ _).symm),hi (k.trans (spin_zero _ _ _).symm)⟩))

private theorem change_onto (n : ℕ) (hn : 2 ≤ n) : Surjective (changeDisk n hn) := by
  intro z
  obtain ⟨⟨r,t⟩,rfl⟩ := polar_onto z
  obtain ⟨u,hu⟩ := sweep_cover (share n r) t
  have h : spin n hn r u = t := Subtype.ext hu
  exact ⟨polar (r,u),(change_polar n hn _).trans (congrArg (fun w => polar (r,w)) h)⟩

private def coord (p : Box) : Disk :=
  ⟨(1-2*p.2.val,1-2*p.1.val),by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le,abs_le]
    dsimp only
    have h₀ := unitInterval.nonneg p.1
    have h₁ := unitInterval.le_one p.1
    have h₂ := unitInterval.nonneg p.2
    have h₃ := unitInterval.le_one p.2
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩⟩

private theorem coord_cont : Continuous coord := by unfold coord;fun_prop

private theorem coord_inj : Injective coord := by
  intro a b e
  have he : (1-2*a.2.val,1-2*a.1.val) = (1-2*b.2.val,1-2*b.1.val) := congrArg Subtype.val e
  rw [Prod.mk.injEq] at he
  exact Prod.ext (Subtype.ext (by linarith)) (Subtype.ext (by linarith))

private theorem coord_onto : Surjective coord := by
  rintro ⟨⟨x,y⟩,h⟩
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le,abs_le] at h
  let a : unitInterval := ⟨(1-y)/2,by constructor <;> linarith⟩
  let b : unitInterval := ⟨(1-x)/2,by constructor <;> linarith⟩
  refine ⟨(a,b),Subtype.ext ?_⟩
  change (1-2*((1-x)/2),1-2*((1-y)/2)) = (x,y)
  exact Prod.ext (by dsimp; ring) (by dsimp; ring)

/-- On the first quarter of the perimeter the point travels down the right edge. -/
private theorem polar_low (t : unitInterval) (ht : t.val ≤ 1/4) :
    (polar (1,t)).val = (1,1-8*t.val) := by
  change ray 1 0 1 (1*t.val) = _
  rw [one_mul,ray]
  simp only [Nat.zero_mod,Nat.cast_zero,Nat.cast_one,zero_mul,zero_add,div_one]
  change (min 1 (max (-1) (max (3*1-8*t.val) (8*t.val-7*1))),
    min 1 (max (-1) (max (1-8*t.val) (8*t.val-5*1)))) = _
  have h := unitInterval.nonneg t
  exact Prod.ext (min_eq_left (le_max_iff.mpr (.inr (le_max_iff.mpr (.inl (by linarith))))))
    (by dsimp; rw [max_eq_left (by linarith : 8*t.val-5*1 ≤ 1-8*t.val),
      max_eq_right (by linarith),min_eq_right (by linarith)])

private theorem coord_bottom (u : unitInterval) :
    coord (u,0) = polar (1,⟨u.val/4,by
      have := unitInterval.nonneg u
      have := unitInterval.le_one u
      constructor <;> linarith⟩) := by
  apply Subtype.ext
  rw [polar_low _ (by dsimp; linarith [unitInterval.le_one u])]
  change (1-2*(0:ℝ),1-2*u.val) = (1,1-8*(u.val/4))
  exact Prod.ext (by dsimp; ring) (by dsimp; ring)

def map (n : ℕ) (hn : 2 ≤ n) (p : Box) : Disk := changeDisk n hn (coord p)

theorem continuous (n : ℕ) (hn : 2 ≤ n) : Continuous (map n hn) :=
  (change_cont _ _).comp coord_cont

theorem inside_iff (n : ℕ) (hn : 2 ≤ n) (p : Box) :
    ‖(map n hn p).val‖ < 1 ↔ inside p := by
  rw [map,change_norm,inside]
  change ‖(1-2*p.2.val,1-2*p.1.val)‖ < 1 ↔ _
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff,abs_lt,abs_lt]
  dsimp only
  constructor
  · intro h
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · intro h
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem injective (n : ℕ) (hn : 2 ≤ n) (p q : Box) (hp : inside p)
    (e : map n hn p = map n hn q) : p = q := by
  have h := (inside_iff n hn p).mpr hp
  rw [map,change_norm] at h
  exact coord_inj (change_inj n hn h e)

theorem onto (n : ℕ) (hn : 2 ≤ n) (z : Disk) : ∃ p, map n hn p = z :=
  (change_onto n hn).comp coord_onto z

theorem bottom (n : ℕ) (hn : 2 ≤ n) (u : unitInterval) :
    (map n hn (u,0)).val = ray 1 0 1 (2*u.val/n) := by
  rw [map,coord_bottom,change_polar]
  change ray 1 0 1 (1 * sweep ((1-1)/4+1*(2/(n:ℝ))) (u.val/4)) = _
  rw [sweep_lo _ _ (by linarith [unitInterval.le_one u])]
  congr 1
  ring

private theorem ray_one (n : ℕ) (i : ℕ) (hi : i < n) (t : ℝ) :
    ray n i 1 t = ray 1 0 1 (((i:ℝ)+t)/n) := by
  rw [ray,ray,Nat.mod_eq_of_lt hi]
  congr 1
  simp only [Nat.zero_mod,Nat.cast_zero,Nat.cast_one,zero_mul,zero_add,div_one,mul_one]
  ring

theorem bottom_left (n : ℕ) (hn : 2 ≤ n) (u : unitInterval) (_hu : u.val ≤ 1/2) :
    (map n hn (u,0)).val = ray n 0 1 (2*u.val) := by
  rw [bottom,ray_one n 0 (by omega)]
  simp only [Nat.cast_zero,zero_add]

theorem bottom_right (n : ℕ) (hn : 2 ≤ n) (u : unitInterval) (_hu : 1/2 ≤ u.val) :
    (map n hn (u,0)).val = ray n 1 1 (2*u.val-1) := by
  rw [bottom,ray_one n 1 (by omega)]
  simp only [Nat.cast_one,add_sub_cancel]

theorem rest (n : ℕ) (hn : 2 ≤ n) (p : Box) (hp : ¬ inside p) (hz : p.2.val ≠ 0) :
    ∃ θ : ℝ, 2/(n:ℝ) ≤ θ ∧ θ ≤ 1 ∧ (map n hn p).val = ray 1 0 1 θ := by
  obtain ⟨⟨r,t⟩,e⟩ := polar_onto (coord p)
  have h := mt (inside_iff n hn p).mp hp
  rw [map,change_norm,← e,polar_norm] at h
  have hr : r = 1 := Subtype.ext (le_antisymm r.property.2 (le_of_not_gt h))
  subst r
  have ht : 1/4 ≤ t.val := by
    by_contra! h'
    have he := (polar_low t h'.le).symm.trans (congrArg Subtype.val e)
    change ((1:ℝ),1-8*t.val) = (1-2*p.2.val,1-2*p.1.val) at he
    rw [Prod.mk.injEq] at he
    exact hz (by linarith)
  refine ⟨(spin n hn 1 t).val,?_,(spin n hn 1 t).property.2,?_⟩
  · change 2/(n:ℝ) ≤ sweep (share n 1) t.val
    have upper := (share_bounds n hn 1).2
    have he : share n 1 = 2/(n:ℝ) := by simp [share]
    rw [sweep_hi _ _ ht,← he]
    exact le_add_of_nonneg_right (div_nonneg
      (mul_nonneg (sub_nonneg.mpr upper) (by linarith)) (by norm_num))
  · rw [map,← e,change_polar]
    change ray 1 0 1 (1*(spin n hn 1 t).val) = _
    rw [one_mul]

theorem outside (n : ℕ) (hn : 2 ≤ n) (p : Box) (hp : ¬ inside p) (hz : p.2.val ≠ 0)
    (i : ℕ) (hi : i < 2) (t : ℝ) (_ht : 0 ≤ t) (_hle : t ≤ 1)
    (hu : 0 < (i:ℝ)+t) (hu' : (i:ℝ)+t < 2) :
    (map n hn p).val ≠ ray n i 1 t := by
  obtain ⟨θ,h₀,h₁,e⟩ := rest n hn p hp hz
  rw [e,ray_one n i (by omega)]
  have a : (2:ℝ) ≤ n := by exact_mod_cast hn
  have b : (0:ℝ) < n := by linarith
  have c := div_pos hu b
  have d := div_lt_div_of_pos_right hu' b
  have f : ((i:ℝ)+t)/n < θ := d.trans_le h₀
  intro he
  rcases (ray_eq (by decide) (by decide) (by decide) zero_lt_one
    (c.le.trans f.le) h₁ c.le (f.le.trans h₁)).mp he with e|e|e
  all_goals linarith

theorem monogon (p : Box) (hp : ¬ inside p) (hz : p.2.val ≠ 0) :
    (map 2 le_rfl p).val = ray 1 0 1 1 := by
  obtain ⟨θ,ha,hb,e⟩ := rest 2 le_rfl p hp hz
  norm_num at ha
  rwa [le_antisymm hb ha] at e

#print axioms continuous
#print axioms inside_iff
#print axioms injective
#print axioms onto
#print axioms bottom_left
#print axioms bottom_right
#print axioms outside
#print axioms monogon
end GridGenus.Top.Rectangle
end

end

-- LeafChart
section


/-!
One closed parametrizing square for a face with a specified occurrence
of a boundary edge. The map into the surface is injective over its open
face. No embeddedness of the whole face closure is assumed.
-/
noncomputable section
open Set Topology Function
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {D S : Type} [TopologicalSpace D] [TopologicalSpace S] {r : Ribbon D}

structure LeafChart (t : Tiling r.pattern S) (d : D) where
  Q : Rectangle.Box → S
  continuous : Continuous Q
  bottom_left : ∀ (u : unitInterval), u.val ≤ 1/2 → ∀ (v : Tri),
    v.val 0 = 1-2*u.val → v.val 2 = 0 → Q (u,0) = t.tile ((d,true),v)
  bottom_right : ∀ (u : unitInterval), 1/2 ≤ u.val → ∀ (v : Tri),
    v.val 0 = 2*u.val-1 → v.val 2 = 0 → Q (u,0) = t.tile ((r.rev d,false),v)
  coverage : ∀ s : S, s ∈ t.star 2 (d,true) → ∃ p, Q p = s
  inside_iff : ∀ p, Q p ∈ t.star 2 (d,true) ↔ Rectangle.inside p
  injective : ∀ p q, Rectangle.inside p → Q p = Q q → p = q
  outside : ∀ p, ¬ Rectangle.inside p → p.2.val ≠ 0 →
    ∃ x v, Q p = t.tile (x,v) ∧ r.pattern.link 2 (d,true) x ∧ v.val 2 = 0 ∧
      (v.val 1 = 0 ∨ (x ≠ (d,true) ∧ x ≠ (r.rev d,false)))

namespace LeafChart
open Polygon

/-- Rotate a numbering so that the specified sector begins at the
initial corner of the parametrizing square. -/
theorem anchored {X : Type} [Fintype X] (p : Pattern X) (i : Fin 3) (a : X) :
    ∃ N : Numbering p i a, N.id a = 0 := by
  obtain ⟨M⟩ := numbering p i a
  let k := M.n - M.id a
  have hk : M.id a + k = M.n := Nat.add_sub_of_le (M.lt a).le
  let num := fun x => (M.id x + k) % M.n
  refine ⟨⟨M.n,M.pos,num,fun _ => Nat.mod_lt _ M.pos,?_,?_,?_⟩,?_⟩
  · intro x hx
    unfold num
    rw [M.advance x hx,Nat.mod_add_mod,Nat.mod_add_mod,Nat.add_right_comm]
  · intro x hx y hy he
    apply M.inj x hx y hy
    have e : M.id x ≡ M.id y [MOD M.n] :=
      Nat.ModEq.add_right_cancel (Nat.ModEq.refl k) he
    unfold Nat.ModEq at e
    exact (Nat.mod_eq_of_lt (M.lt x)).symm.trans (e.trans (Nat.mod_eq_of_lt (M.lt y)))
  · intro j hj
    refine ⟨(p.step i)^[j] a,⟨j,rfl⟩,?_⟩
    unfold num
    rw [M.advance_iter,Nat.mod_add_mod,Nat.add_right_comm,hk,Nat.add_mod_left,Nat.mod_eq_of_lt hj]
  · change (M.id a + k) % M.n = 0
    rw [hk,Nat.mod_self]

/-- The closed disk maps onto the face closure. On the outer boundary
only the forward implication of the fibre comparison is needed. -/
theorem fan {X : Type} [TopologicalSpace X] [Fintype X] [DiscreteTopology X]
    {p : Pattern X} {i : Fin 3} {a : X} (t : Tiling p S) (N : Numbering p i a) :
    ∃ F : Disk → S, Continuous F ∧
      ∀ (z : Disk) (x : X) (v : Tri), p.link i a x → N.plot (x,v) = z.val →
        F z = t.tile (x,v) := by
  let K : Set (X × Tri) := {u | p.link i a u.1}
  have hK : IsClosed K := (isClosed_discrete {x | p.link i a x}).preimage continuous_fst
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let π : K → Disk := fun u => ⟨N.plot u.val,by
    rw [N.plot_norm,Pattern.rad]
    linarith [Tri.nn u.val.2 i]⟩
  have hc : Continuous π := (N.plot_cont.comp continuous_subtype_val).subtype_mk _
  have hs : Surjective π := by
    intro z
    obtain ⟨u,hu,e⟩ := N.plot_onto z.val z.property
    exact ⟨⟨u,hu⟩,Subtype.ext e⟩
  let F : Disk → S := fun z => t.tile (hs z).choose.val
  have h (z : Disk) (u : X × Tri) (hu : p.link i a u.1) (e : N.plot u = z.val) :
      F z = t.tile u := by
    have eq : N.plot (hs z).choose.val = N.plot u :=
      (congrArg Subtype.val (hs z).choose_spec).trans e.symm
    exact (t.seams _ _).mpr (p.proj_eq.mp (N.plot_inj (hs z).choose.property hu eq))
  refine ⟨F,?_,fun z x v => h z (x,v)⟩
  have q := hc.isClosedMap.isQuotientMap hc hs
  have he : F ∘ π = t.tile ∘ Subtype.val := funext fun u => h _ u.val u.property rfl
  rw [q.continuous_iff,he]
  exact t.cont.comp continuous_subtype_val

end LeafChart

theorem leafChart [Fintype D] [DiscreteTopology D] (t : Tiling r.pattern S) (d : D) :
    Nonempty (LeafChart t d) := by
  obtain ⟨N,hN⟩ := LeafChart.anchored r.pattern 2 (d,true)
  obtain ⟨F,hF,eq⟩ := LeafChart.fan t N
  have step : r.pattern.step 2 (d,true) = (r.rev d,false) := rfl
  have hL := r.pattern.link_refl 2 (d,true)
  have hR : r.pattern.link 2 (d,true) (r.rev d,false) := r.pattern.link_step _ _
  have hN' : N.id (r.rev d,false) = 1 := by
    rw [← step,N.advance _ hL,hN,Nat.mod_eq_of_lt (show 0+1 < N.n from N.two_le)]
  let w := Rectangle.map N.n N.two_le
  let Q := F ∘ w
  have rep (p : Rectangle.Box) : ∃ x v, r.pattern.link 2 (d,true) x ∧
      N.plot (x,v) = (w p).val ∧ Q p = t.tile (x,v) := by
    obtain ⟨⟨x,v⟩,hx,e⟩ := N.plot_onto (w p).val (w p).property
    exact ⟨x,v,hx,e,eq _ _ _ hx e⟩
  have pos (p : Rectangle.Box) (x : D × Bool) (v : Tri) (e : N.plot (x,v) = (w p).val) :
      0 < v.val 2 ↔ Rectangle.inside p := by
    rw [← Rectangle.inside_iff N.n N.two_le]
    change _ ↔ ‖(w p).val‖ < 1
    rw [← e,N.plot_norm,Pattern.rad]
    change 0 < v.val 2 ↔ 1-v.val 2 < 1
    constructor <;> intro h <;> linarith
  refine ⟨⟨Q,hF.comp (Rectangle.continuous _ _),?_,?_,?_,?_,?_,?_⟩⟩
  · intro u hu v h₀ h₂
    apply eq _ _ _ hL
    rw [Numbering.plot,hN,Rectangle.bottom_left N.n N.two_le u hu]
    change ray N.n 0 (1-v.val 2) (v.val 1) = _
    rw [h₂,sub_zero,show v.val 1 = 2*u.val by linarith [v.property.2]]
  · intro u hu v h₀ h₂
    apply eq _ _ _ hR
    rw [Numbering.plot,hN',Rectangle.bottom_right N.n N.two_le u hu]
    change ray N.n 1 (1-v.val 2) (v.val 0) = _
    rw [h₂,sub_zero,h₀]
  · rintro s ⟨⟨x,v⟩,rfl,hx,_⟩
    have h : ‖N.plot (x,v)‖ ≤ 1 := by
      rw [N.plot_norm]
      exact sub_le_self _ (Tri.nn v 2)
    let z : Polygon.Disk := ⟨N.plot (x,v),h⟩
    obtain ⟨p,e⟩ := Rectangle.onto N.n N.two_le z
    exact ⟨p,eq _ _ _ hx (congrArg Subtype.val e.symm)⟩
  · intro p
    obtain ⟨x,v,hx,e,h⟩ := rep p
    rw [h,t.star_tile]
    exact (and_iff_right hx).trans (pos p x v e)
  · intro p q hp he
    obtain ⟨x,v,hx,e,h⟩ := rep p
    obtain ⟨y,u,hy,k,j⟩ := rep q
    have ht := h.symm.trans (he.trans j)
    have hplot := (N.interior_eq hx hy ((pos p x v e).mpr hp)).mp
      (r.pattern.proj_eq.mpr ((t.seams _ _).mp ht))
    exact Rectangle.injective N.n N.two_le p q hp (Subtype.ext (e.symm.trans (hplot.trans k)))
  · intro p hp hz
    obtain ⟨x,v,hx,e,h⟩ := rep p
    have h₂ := le_antisymm (le_of_not_gt (mt (pos p x v e).mp hp)) (Tri.nn v 2)
    refine ⟨x,v,h,hx,h₂,?_⟩
    rcases (Tri.nn v 1).eq_or_lt with he|hv
    · exact .inl he.symm
    right
    have h₀ : v.val 0 < 1 := by linarith [v.property.2]
    have out := Rectangle.outside N.n N.two_le p hp hz
    rw [Numbering.plot] at e
    change ray N.n (N.id x) (1-v.val 2) _ = _ at e
    rw [h₂,sub_zero] at e
    constructor
    · intro he
      subst x
      rw [hN] at e
      exact out 0 (by decide) (v.val 1) hv.le (Tri.bound v 1)
        (by simp [hv]) (by norm_num; linarith [Tri.bound v 1]) e.symm
    · intro he
      subst x
      rw [hN'] at e
      exact out 1 (by decide) (v.val 0) (Tri.nn v 0) (Tri.bound v 0)
        (by norm_num; linarith [Tri.nn v 0]) (by norm_num; linarith) e.symm

#print axioms leafChart
end GridGenus.Top
end


end

-- RegionTransport
section


noncomputable section
open Set Topology Function
namespace GridGenus.Top
set_option autoImplicit false

variable {S : Type} [TopologicalSpace S] {U V W : Set S}

/-- The component viewed in an open subset has the same induced topology
as its image in the ambient space. -/
private def flattenComponent (a : U) :
    (connectedComponent a) ≃ₜ (connectedComponentIn U a.val) := by
  have h : IsEmbedding ((Subtype.val : U → S) ∘
      (Subtype.val : connectedComponent a → U)) :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  refine h.toHomeomorph.trans (Homeomorph.setCongr ?_)
  rw [range_comp, Subtype.range_val, connectedComponentIn_eq_image a.property]

private theorem relativeComponents (ou : IsOpen U) :
    Cellular Uᶜ ↔ ∀ a : U, IsOpen (connectedComponent a) ∧
      Nonempty (connectedComponent a ≃ₜ roundDisk) := by
  unfold Cellular
  rw [compl_compl]
  constructor
  · intro h a
    obtain ⟨ho,⟨f⟩⟩ := h a a.property
    rw [connectedComponentIn_eq_image a.property] at ho
    exact ⟨ou.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen.mpr ho,
      ⟨(flattenComponent a).trans f⟩⟩
  · intro h x hx
    obtain ⟨ho,⟨f⟩⟩ := h ⟨x,hx⟩
    refine ⟨?_,⟨(flattenComponent (U := U) ⟨x,hx⟩).symm.trans f⟩⟩
    rw [connectedComponentIn_eq_image hx]
    exact ou.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen.mp ho

/-- A homeomorphism of the open parts alone suffices. It need not extend
to the boundaries or to the ambient space. -/
theorem transport_cellular (ou : IsOpen U) (ov : IsOpen V) (e : U ≃ₜ V)
    (h : Cellular Vᶜ) : Cellular Uᶜ := by
  apply (relativeComponents ou).mpr
  intro a
  have eq : e '' connectedComponent a = connectedComponent (e a) := by
    refine Subset.antisymm (e.continuous.image_connectedComponent_subset a) ?_
    intro b hb
    refine ⟨e.symm b,?_,e.apply_symm_apply b⟩
    have h' := e.symm.continuous.image_connectedComponent_subset (e a)
    rw [e.symm_apply_apply] at h'
    exact h' ⟨b,hb,rfl⟩
  obtain ⟨ho,⟨f⟩⟩ := (relativeComponents ov).mp h (e a)
  rw [← eq] at ho
  exact ⟨e.isOpen_image.mp ho,⟨(e.image _).trans ((Homeomorph.setCongr eq).trans f)⟩⟩

/-- Deleting a disjoint open part does not change the connected components
of the remaining open part. -/
theorem delete_cellular (ov : IsOpen V) (ow : IsOpen W) (hd : Disjoint V W)
    (h : Cellular (V ∪ W)ᶜ) : Cellular Vᶜ := by
  unfold Cellular at h ⊢
  rw [compl_compl] at h ⊢
  intro x hx
  have hx' : x ∈ V ∪ W := .inl hx
  have sub : connectedComponentIn (V ∪ W) x ⊆ V :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union ov ow hd
      (connectedComponentIn_subset _ _) ⟨x,mem_connectedComponentIn hx',hx⟩
  have eq : connectedComponentIn V x = connectedComponentIn (V ∪ W) x :=
    Subset.antisymm (connectedComponentIn_mono x subset_union_left)
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hx') sub)
  rw [eq]
  exact h x hx'

end GridGenus.Top

end
end

-- LeafAbsorption
section




noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Patch
open scoped Classical
variable {D S : Type} [TopologicalSpace D] [TopologicalSpace S]
  {r : Ribbon D} (t : Tiling r.pattern S)
variable [Fintype D] {d : D} {A B : Set D} {x y : D × Bool} {v w : Tri}
variable {b c : Bool} {a a' y' z : unitInterval}

abbrev Panel := Bool × unitInterval × unitInterval

def edgePoint (a : unitInterval) : Tri :=
  ⟨![a.val,1-a.val,0],by
    intro i
    fin_cases i
    · exact a.property.1
    · exact sub_nonneg.mpr a.property.2
    · exact le_rfl,by simp⟩

def strip (a z : unitInterval) : Tri :=
  ⟨![a.val,(1-a.val)*((1+z.val)/2),(1-a.val)*((1-z.val)/2)],by
    intro i
    fin_cases i
    · exact a.property.1
    · exact mul_nonneg (sub_nonneg.mpr a.property.2)
        (div_nonneg (add_nonneg zero_le_one z.property.1) (by norm_num : (0:ℝ) ≤ 2))
    · exact mul_nonneg (sub_nonneg.mpr a.property.2)
        (div_nonneg (sub_nonneg.mpr z.property.2) (by norm_num : (0:ℝ) ≤ 2)),by
    change a.val + (1-a.val)*((1+z.val)/2) + (1-a.val)*((1-z.val)/2) = 1
    ring⟩

theorem strip_cont : Continuous (fun p : unitInterval × unitInterval => strip p.1 p.2) := by
  apply Continuous.subtype_mk
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact continuous_fst.subtype_val
  · exact (continuous_const.sub continuous_fst.subtype_val).mul
      ((continuous_const.add continuous_snd.subtype_val).div_const _)
  · exact (continuous_const.sub continuous_fst.subtype_val).mul
      ((continuous_const.sub continuous_snd.subtype_val).div_const _)

theorem strip_pos (h : a.val < 1) (z : unitInterval) : 0 < (strip a z).val 1 :=
  mul_pos (sub_pos.mpr h)
    (div_pos (add_pos_of_pos_of_nonneg zero_lt_one z.property.1) (by norm_num : (0:ℝ) < 2))

theorem strip_inj (h : a.val < 1) (e : strip a z = strip a' y') : a = a' ∧ z = y' := by
  have hh := congrArg (fun v : Tri => v.val 0) e
  have he : a = a' := Subtype.ext hh
  subst a'
  refine ⟨rfl,Subtype.ext ?_⟩
  have eq : (1-a.val)*((1+z.val)/2) = (1-a.val)*((1+y'.val)/2) :=
    congrArg (fun v : Tri => v.val 1) e
  have := mul_left_cancel₀ (sub_pos.mpr h).ne' eq
  linarith

def panel (d : D) (p : Panel) : S := t.tile (side r d p.1,strip p.2.1 p.2.2)

omit [Fintype D] in
theorem panel_cont (d : D) : Continuous (panel t d) := by
  rw [continuous_prod_of_discrete_left]
  intro b
  exact t.cont.comp (f:=fun u : unitInterval × unitInterval => (side r d b,strip u.1 u.2))
    (continuous_const.prodMk strip_cont)

def Good (p : Panel) := p.2.1.val < 1 ∧ p.2.2.val < 1

theorem panel_member (h : Prune r A B d) (p : Panel) :
    panel t d p ∈ remain t B d ↔ Good p := by
  obtain ⟨b,a,z⟩ := p
  unfold panel
  rw [remaining t h,and_iff_left (h.nonleaf b),Allowed,
    or_iff_left (fun u => h.no_side (side_edge r d b) u.2)]
  change 0 < (1-a.val)*((1-z.val)/2) ↔ a.val < 1 ∧ z.val < 1
  rw [mul_pos_iff,or_iff_left (fun u => not_lt.mpr (sub_nonneg.mpr a.property.2) u.1),
    sub_pos,div_pos_iff_of_pos_right (by norm_num),sub_pos]

end Patch


namespace Patch
open scoped Classical
variable {D S : Type} [TopologicalSpace D] [TopologicalSpace S]
  {r : Ribbon D} (t : Tiling r.pattern S)
variable [Fintype D] {d : D} {A B : Set D} {x y : D × Bool} {v w : Tri}
variable {b c : Bool} {a a' y' z : unitInterval}

def horiz (b : Bool) (a : unitInterval) : unitInterval :=
  if b then ⟨(1+a.val)/2,by constructor <;> linarith [a.property.1,a.property.2]⟩
  else ⟨(1-a.val)/2,by constructor <;> linarith [a.property.1,a.property.2]⟩

theorem horiz_cont (b : Bool) : Continuous (horiz b) := by
  cases b
  · exact ((continuous_const.sub continuous_subtype_val).div_const _).subtype_mk _
  · exact ((continuous_const.add continuous_subtype_val).div_const _).subtype_mk _

theorem horiz_iff (b : Bool) (a : unitInterval) :
    0 < (horiz b a).val ∧ (horiz b a).val < 1 ↔ a.val < 1 := by
  cases b <;> simp only [horiz,Bool.false_eq_true,↓reduceIte] <;> constructor
  all_goals intro h
  all_goals first | constructor <;> linarith [a.property.1] | linarith [a.property.1]

theorem horiz_eq (b c : Bool) (a a' : unitInterval) :
    horiz b a = horiz c a' ↔ a = a' ∧ (b = c ∨ a.val = 0) := by
  rw [Subtype.ext_iff]
  cases b <;> cases c <;>
    simp only [horiz,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,
      true_or,false_or,and_true,Subtype.ext_iff]
  all_goals constructor <;> intro h
  all_goals first | constructor <;> linarith [a.property.1,a'.property.1] | linarith

theorem horiz_surj (u : unitInterval) : ∃ b a, horiz b a = u := by
  rcases le_total u.val (1/2) with h|h
  · refine ⟨false,⟨1-2*u.val,by constructor <;> linarith [u.property.1]⟩,Subtype.ext ?_⟩
    change (1-(1-2*u.val))/2 = u.val
    ring
  · refine ⟨true,⟨2*u.val-1,by constructor <;> linarith [u.property.2]⟩,Subtype.ext ?_⟩
    change (1+(2*u.val-1))/2 = u.val
    ring

variable (j : LeafChart t d)

def front (p : Panel) := j.Q (horiz p.1 p.2.1,p.2.2)

omit [Fintype D] in
theorem front_cont : Continuous (front t j) := by
  rw [continuous_prod_of_discrete_left]
  intro b
  exact j.continuous.comp (f:=fun p : unitInterval × unitInterval => (horiz b p.1,p.2))
    (((horiz_cont b).comp continuous_fst).prodMk continuous_snd)

omit [Fintype D] in
theorem bottom (b : Bool) (a : unitInterval) :
    front t j (b,a,0) = t.tile (side r d b,edgePoint a) := by
  cases b
  · refine (j.bottom_left (horiz false a) ?_ (edgePoint a) ?_ rfl).trans
      ((t.seams _ _).mpr ⟨rfl,r.pattern.seam (l:=2) (v:=edgePoint a) rfl (d,true)⟩)
    · change (1-a.val)/2 ≤ 1/2
      linarith [a.property.1]
    · change a.val = 1-2*((1-a.val)/2)
      ring
  · refine (j.bottom_right (horiz true a) ?_ (edgePoint a) ?_ rfl).trans
      ((t.seams _ _).mpr ⟨rfl,r.pattern.seam (l:=2) (v:=edgePoint a) rfl (r.rev d,false)⟩)
    · change 1/2 ≤ (1+a.val)/2
      linarith [a.property.1]
    · change a.val = 2*((1+a.val)/2)-1
      ring

omit [Fintype D] in
theorem inside_front (b : Bool) (a z : unitInterval) :
    front t j (b,a,z) ∈ t.star 2 (d,true) ↔ a.val < 1 ∧ 0 < z.val ∧ z.val < 1 := by
  rw [front,j.inside_iff,Rectangle.inside,← and_assoc,← and_assoc]
  change ((0 < (horiz b a).val ∧ (horiz b a).val < 1) ∧ 0 < z.val) ∧ z.val < 1 ↔ _
  rw [horiz_iff,and_assoc]

end Patch


namespace Patch
open scoped Classical
variable {D S : Type} [TopologicalSpace D] [TopologicalSpace S]
  {r : Ribbon D} (t : Tiling r.pattern S)
variable [Fintype D] {d : D} {A B : Set D} {x y : D × Bool} {v w : Tri}
variable {b c : Bool} {a a' y' z : unitInterval}
variable (j : LeafChart t d)

omit [TopologicalSpace D] in
theorem Prune.leaf_point (h : Prune r A B d)
    (hx : r.pattern.link 2 (d,true) x) (ha : x.1 ∈ A) :
    x = (d,true) ∨ x = (r.rev d,false) := by
  have e := ((h.split x.1).mp ha).resolve_left (fun hb => h.no_rest (x:=x) hb hx)
  obtain ⟨a,b⟩ := x
  change a = _ ∨ a = _ at e
  rcases e with e|e <;> subst a <;> cases b
  · exact (h.nonleaf false hx).elim
  · exact .inl rfl
  · exact .inr rfl
  · exact (h.nonleaf true hx).elim

theorem front_member (h : Prune r A B d) (p : Panel) :
    front t j p ∈ region t A ↔ Good p := by
  obtain ⟨b,a,z⟩ := p
  by_cases e : z = 0
  · subst z
    rw [bottom,member t h.sym,Allowed]
    have w := (h.split (side r d b).1).mpr (.inr (side_edge r d b))
    change 0 < (0:ℝ) ∨ 0 < 1-a.val ∧ _ ↔ a.val < 1 ∧ (0:ℝ) < 1
    simp [w]
  have hz : z.val ≠ 0 := fun u => e (Subtype.ext u)
  have hh : front t j (b,a,z) ∈ t.star 2 (d,true) ↔ Good (b,a,z) := by
    rw [inside_front,and_iff_right ((z.property.1).lt_of_ne hz.symm)]
    rfl
  refine ⟨fun hm => hh.mp ?_,fun hg => sub t A (t.star_out _ _ (hh.mpr hg))⟩
  by_contra hn
  obtain ⟨x,v,he,hx,hv,hb⟩ := j.outside (horiz b a,z) (mt (j.inside_iff _).mpr hn) hz
  rw [front,he,member t h.sym] at hm
  rcases hm with hp|⟨hp,ha⟩
  · exact hp.ne' hv
  exact (h.leaf_point hx ha).elim (hb.resolve_left hp.ne').1 (hb.resolve_left hp.ne').2

theorem front_eq (hp : Good (b,a,z)) (hq : Good (c,a',y')) :
    front t j (b,a,z) = front t j (c,a',y') ↔
      a = a' ∧ z = y' ∧ (b = c ∨ a.val = 0) := by
  have hb : front t j (b,a,z) ∈ t.star 2 (d,true) ↔ 0 < z.val := by
    rw [inside_front,and_iff_right hp.1,and_iff_left hp.2]
  have hc : front t j (c,a',y') ∈ t.star 2 (d,true) ↔ 0 < y'.val := by
    rw [inside_front,and_iff_right hq.1,and_iff_left hq.2]
  refine ⟨fun e => ?_,?_⟩
  · by_cases hz : 0 < z.val
    · have u := j.injective (horiz b a,z) (horiz c a',y') ((j.inside_iff _).mp (hb.mpr hz)) e
      obtain ⟨h₁,h₂⟩ := (horiz_eq ..).mp (congrArg Prod.fst u)
      exact ⟨h₁,congrArg Prod.snd u,h₂⟩
    · have hn : ¬ 0 < y'.val := fun u => hz (hb.mp (e.symm ▸ hc.mpr u))
      have hz0 : z = 0 := Subtype.ext (le_antisymm (not_lt.mp hz) z.property.1)
      have hy0 : y' = 0 := Subtype.ext (le_antisymm (not_lt.mp hn) y'.property.1)
      subst z y'
      rw [bottom,bottom] at e
      have u : edgePoint a = edgePoint a' := ((t.seams _ _).mp e).1
      have u0 := congrArg (fun v : Tri => v.val 0) u
      have he : a = a' := Subtype.ext u0
      subst a'
      exact ⟨rfl,rfl,(side_eq t d b c (v:=edgePoint a) (sub_pos.mpr hp.1)).mp e⟩
  · rintro ⟨rfl,rfl,h⟩
    exact congrArg (fun u => j.Q (u,z)) ((horiz_eq ..).mpr ⟨rfl,h⟩)

theorem front_panel (hp : Good (b,a,z)) (hq : Good (c,a',y')) :
    front t j (b,a,z) = front t j (c,a',y') ↔
      panel t d (b,a,z) = panel t d (c,a',y') := by
  rw [front_eq t j hp hq]
  constructor
  · rintro ⟨rfl,rfl,h⟩
    exact (side_eq t d b c (strip_pos hp.1 z)).mpr h
  · intro e
    have u : strip a z = strip a' y' := ((t.seams _ _).mp e).1
    obtain ⟨rfl,rfl⟩ := strip_inj hp.1 u
    exact ⟨rfl,rfl,(side_eq t d b c (strip_pos hp.1 z)).mp e⟩

end Patch


namespace Patch
open scoped Classical
variable {D S : Type} [TopologicalSpace D] [TopologicalSpace S]
  {r : Ribbon D} (t : Tiling r.pattern S)
variable [Fintype D] {d : D} {A B : Set D} {x y : D × Bool} {v w : Tri}
variable {b c : Bool} {a a' y' z : unitInterval}
variable (j : LeafChart t d)

theorem strip_bottom (a : unitInterval) : strip a 0 = compress (edgePoint a) := by
  refine tri_ext rfl ?_
  change (1-a.val)*((1+(0:ℝ))/2) = (1-a.val)/2
  ring

theorem mixed (h : Prune r A B d) (hp : Good (b,a,z))
    (hx : ¬r.pattern.link 2 (d,true) x) :
    front t j (b,a,z) = t.tile (x,v) ↔ panel t d (b,a,z) = t.tile (x,move r d x v) := by
  by_cases hz : z = 0
  · subst z
    rw [bottom,move_eq t (h.nonleaf b) hx]
    change t.tile (_,move r d (side r d b) (edgePoint a)) = _ ↔
      t.tile (side r d b,strip a 0) = _
    have e : move r d (side r d b) (edgePoint a) = compress (edgePoint a) :=
      if_pos (side_edge r d b)
    rw [e,strip_bottom]
  have hpz : 0 < z.val := z.property.1.lt_of_ne (fun e => hz (Subtype.ext e.symm))
  have h₁ : front t j (b,a,z) ≠ t.tile (x,v) := by
    intro e
    have u := (inside_front t j b a z).mpr ⟨hp.1,hpz,hp.2⟩
    rw [e,t.star_tile] at u
    exact hx u.1
  have h₂ : t.tile (side r d b,strip a z) ≠ t.tile (x,move r d x v) := by
    intro e
    have he := (edges t d e (strip_pos hp.1 z)).mp (side_edge r d b)
    have hc : strip a z = move r d x v := ((t.seams _ _).mp e).1
    rw [move,if_pos he] at hc
    have ht : (strip a z).val 1 ≤ (strip a z).val 2 := by
      rw [hc]
      exact le_add_of_nonneg_left (Tri.nn v 2)
    change (1-a.val)*((1+z.val)/2) ≤ (1-a.val)*((1-z.val)/2) at ht
    exact (not_lt.mpr ht) (mul_lt_mul_of_pos_left (by linarith) (sub_pos.mpr hp.1))
  exact iff_of_false h₁ h₂

theorem recover (hv : v.val 1 ≤ v.val 2) : ∃ w, compress w = v := by
  let w : Tri := ⟨![v.val 0,2*v.val 1,v.val 2-v.val 1],by
    intro i
    fin_cases i
    · exact Tri.nn v 0
    · exact mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Tri.nn v 1)
    · exact sub_nonneg.mpr hv,by
    change v.val 0 + 2*v.val 1 + (v.val 2-v.val 1) = 1
    linarith [v.property.2]⟩
  refine ⟨w,tri_ext rfl ?_⟩
  change 2*v.val 1/2 = v.val 1
  ring

theorem fill_strip (hv : v.val 2 < v.val 1) : ∃ a z, strip a z = v := by
  have e : 1-v.val 0 = v.val 1 + v.val 2 := by linarith [v.property.2]
  have h : 0 < 1-v.val 0 := by linarith [Tri.nn v 2]
  let a : unitInterval := ⟨v.val 0,Tri.nn _ _,Tri.bound _ _⟩
  let z : unitInterval := ⟨(v.val 1-v.val 2)/(1-v.val 0),by
    exact ⟨div_nonneg (sub_nonneg.mpr hv.le) h.le,(div_le_one h).mpr (by linarith [Tri.nn v 2])⟩⟩
  refine ⟨a,z,tri_ext rfl ?_⟩
  change (1-v.val 0)*((1+(v.val 1-v.val 2)/(1-v.val 0))/2) = v.val 1
  rw [mul_div_assoc',mul_add,mul_div_cancel₀ _ h.ne']
  linarith

end Patch


namespace Patch
open scoped Classical
variable {D S : Type} [TopologicalSpace D] [TopologicalSpace S]
  {r : Ribbon D} (t : Tiling r.pattern S)
variable [Fintype D] {d : D} {A B : Set D} {x y : D × Bool} {v w : Tri}
variable {b c : Bool} {a a' y' z : unitInterval}
variable (j : LeafChart t d)

theorem before_cover (h : Prune r A B d) :
    region t A ⊆ range (Sum.elim (front t j) (old t d)) := by
  rintro s ⟨x,v,rfl,ha⟩
  by_cases hx : r.pattern.link 2 (d,true) x
  · rcases (Tri.nn v 2).eq_or_lt with h0|h0
    · obtain ⟨_,u⟩ := ha.resolve_left (not_lt.mpr h0.ge)
      have e : ¬r.pattern.link 2 (d,true) (r.pattern.wall 2 x) := by
        rcases h.leaf_point hx u with rfl|rfl
        · exact h.nonleaf false
        · exact h.nonleaf true
      exact ⟨.inr (⟨_,e⟩,v),((t.seams (x,v) (r.pattern.wall 2 x,v)).mpr
        ⟨rfl,r.pattern.seam (l:=2) h0.symm x⟩).symm⟩
    · obtain ⟨⟨w,z⟩,hu⟩ := j.coverage _ ((t.star_tile 2 (d,true) (x,v)).mpr ⟨hx,h0⟩)
      obtain ⟨b,a,rfl⟩ := horiz_surj w
      exact ⟨.inl (b,a,z),hu⟩
  · exact ⟨.inr (⟨x,hx⟩,v),rfl⟩

theorem after_cover (h : Prune r A B d) :
    remain t B d ⊆ range (Sum.elim (panel t d) (after t d)) := by
  intro s hs
  obtain ⟨⟨x,v⟩,rfl⟩ := t.onto s
  have hx := ((remaining t h x v).mp hs).2
  by_cases hp : OnEdge r d x
  · rcases le_or_gt (v.val 1) (v.val 2) with u|u
    · obtain ⟨w,hw⟩ := recover u
      refine ⟨.inr (⟨x,hx⟩,w),?_⟩
      change t.tile (x,move r d x w) = _
      rw [move,if_pos hp,hw]
    · obtain ⟨b,rfl⟩ := isSide hp hx
      obtain ⟨a,z,rfl⟩ := fill_strip u
      exact ⟨.inl (b,a,z),rfl⟩
  · refine ⟨.inr (⟨x,hx⟩,v),?_⟩
    change t.tile (x,move r d x v) = _
    rw [move,if_neg hp]

include j in
theorem absorb [DiscreteTopology D] [T2Space S] (h : Prune r A B d) :
    Nonempty (region t A ≃ₜ remain t B d) := by
  obtain ⟨e,-⟩ := fan_homeo_spec _ _ ((front_cont t j).sumElim (old_cont t d))
    ((panel_cont t d).sumElim (after_cont t d))
    (region t A) (remain t B d) (before_cover t j h) (after_cover t h) (by
      rintro (p|⟨⟨x,hx⟩,v⟩)
      · exact (front_member t j h p).trans (panel_member t h p).symm
      · exact move_member t h hx v) (by
      rintro (⟨b,a,z⟩|⟨⟨x,hx⟩,v⟩) (⟨c,u,w⟩|⟨⟨y,hy⟩,s⟩) hp hq
      · exact front_panel t j ((panel_member t h _).mp hp) ((panel_member t h _).mp hq)
      · exact mixed t j h ((panel_member t h _).mp hp) hy
      · exact eq_comm.trans ((mixed t j h ((panel_member t h _).mp hq) hx).trans eq_comm)
      · exact move_eq t hx hy)
  exact ⟨e⟩

theorem absorb_disk [DiscreteTopology D] [T2Space S] (h : Prune r A B d)
    (hc : Cellular (region t B)ᶜ) : Cellular (region t A)ᶜ := by
  obtain ⟨f⟩ := leafChart t d
  obtain ⟨e⟩ := absorb t f h
  apply transport_cellular (open_region t h.sym) (open_remain t h) e
  apply delete_cellular (open_remain t h) (t.open_star 2 (d,true))
  · exact disjoint_left.mpr fun _ hu hv => hu.2 hv
  · rwa [remain_union]

end Patch

end GridGenus.Top


end
end

-- ForestReach
section



/-!
Restoring the interiors of the edges of a spanning dual forest preserves
the components obtained by restoring all marked edge interiors. Vertices
are excluded throughout. No regularity of the closures of faces is used.
-/
noncomputable section
open Set Topology Function
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace Patch

variable {D S : Type} [TopologicalSpace D] [TopologicalSpace S]
    {r : Ribbon D} (t : Tiling r.pattern S)
    {A B : Set D} {x y : D × Bool} {v : Tri}

/-- From any allowed point, slide to the face center within its tile.
    At every positive time the path is off the full graph. -/
theorem component_tip (ha : Allowed A x v) :
    connectedComponentIn (region t A) (t.tile (x,v)) =
      connectedComponentIn (region t A) (t.tile (x,tip 2)) := by
  let path : unitInterval → S := fun a => t.tile (x,Tri.segment v (tip 2) a)
  have hp : Continuous path := t.cont.comp
    (continuous_const.prodMk (Tri.segment _ _).continuous)
  have start : path 0 = t.tile (x,v) := by simp [path]
  have stop : path 1 = t.tile (x,tip 2) := by simp [path]
  have hin : range path ⊆ region t A := by
    rintro _ ⟨a,rfl⟩
    by_cases h : a.val = 0
    · have e : a = 0 := Subtype.ext h
      rw [e,start]
      exact ⟨x,v,rfl,ha⟩
    refine ⟨x,Tri.segment v (tip 2) a,rfl,Or.inl ?_⟩
    change 0 < (1-a.val)*v.val 2 + a.val*(tip 2).val 2
    rw [tip_val,mul_one]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr a.property.2) (Tri.nn _ _))
      ((unitInterval.nonneg a).lt_of_ne (Ne.symm h))
  exact connectedComponentIn_eq
    ((isPreconnected_range hp).subset_connectedComponentIn ⟨0,start⟩ hin ⟨1,stop⟩)

variable [Fintype D]

/-- Face centres on the two sides of one restored open edge meet
    through a common interior point, even if the edge is a loop. -/
theorem component_cross {d : D} (hd : d ∈ A) :
    connectedComponentIn (region t A) (t.tile ((d,true),tip 2)) =
      connectedComponentIn (region t A) (t.tile ((r.rev d,true),tip 2)) := by
  have pos : 0 < (midpoint 2).val 1 := by
    rw [mid_other (by decide : (1:Fin 3) ≠ 2)]
    norm_num
  have mid : t.tile ((d,true),midpoint 2) = t.tile ((d,false),midpoint 2) :=
    (t.wall_eq _ _ _).mpr (.inr rfl)
  have face : t.tile ((d,false),tip 2) = t.tile ((r.rev d,true),tip 2) :=
    (t.tip_eq _ _ _).mpr (r.pattern.link_wall (i:=2) (l:=0) (by decide) (d,false))
  rw [← component_tip t (A:=A) (x:=(d,true)) (v:=midpoint 2) (.inr ⟨pos,hd⟩),mid,
    component_tip t (A:=A) (x:=(d,false)) (v:=midpoint 2) (.inr ⟨pos,hd⟩),face]

private def stable (r : Ribbon D) (A : Set D) (P : D × Bool → Prop) : Prop :=
  ∀ x v, Allowed A x v → ∀ y, r.pattern.Tied v x y → (P x ↔ P y)

variable {P : D × Bool → Prop}

omit [TopologicalSpace D] in
private theorem stable_of_walls (ha : Symmetric r A)
    (face : ∀ x y, r.pattern.link 2 x y → (P x ↔ P y))
    (cross : ∀ d ∈ A, P (d,true) ↔ P (r.rev d,true)) :
    stable r A P := by
  intro x v h y tie
  induction tie with
  | refl => exact Iff.rfl
  | @tail a b p e ih =>
    obtain ⟨l,hl,rfl⟩ := e
    refine ih.trans ?_
    by_cases el : l = 2
    · subst l
      have h₁ := through ha h p
      rcases h₁ with h₁|⟨_,h₁⟩
      · exact (h₁.ne' hl).elim
      obtain ⟨d,b⟩ := a
      have k : P (d,true) ↔ P (d,false) := (cross d h₁).trans
        (face (d,false) (r.rev d,true) (r.pattern.link_wall (l:=0) (by decide) _)).symm
      cases b
      · exact k.symm
      · exact k
    · exact face _ _ (r.pattern.link_wall el a)

private def part (A : Set D) (P : D × Bool → Prop) : Set S :=
  {s | ∃ x v, t.tile (x,v) = s ∧ Allowed A x v ∧ P x}

omit [Fintype D] in
private theorem part_iff (ha : Symmetric r A) (st : stable r A P) (x : D × Bool) (v : Tri) :
    t.tile (x,v) ∈ part t A P ↔ t.tile (x,v) ∈ region t A ∧ P x := by
  constructor
  · rintro ⟨y,u,e,h,k⟩
    obtain ⟨eq,tie⟩ := (t.seams _ _).mp e
    change u = v at eq
    subst u
    exact ⟨⟨y,v,e,h⟩,(st y v h x tie).mp k⟩
  · exact fun h => ⟨x,v,rfl,(member t ha _ _).mp h.1,h.2⟩

variable [DiscreteTopology D] [T2Space S]

private theorem open_part (ha : Symmetric r A) (st : stable r A P) : IsOpen (part t A P) := by
  rw [← t.quotient.isOpen_preimage]
  have eq : t.tile ⁻¹' part t A P = t.tile ⁻¹' region t A ∩ {u | P u.1} := by
    ext u
    exact part_iff t ha st _ _
  rw [eq]
  exact ((open_region t ha).preimage t.cont).inter
    ((isOpen_discrete {x | P x}).preimage continuous_fst)

private theorem component_part (ha : Symmetric r A) (st : stable r A P)
    {s u : S} (hsa : s ∈ region t A) (start : s ∈ part t A P)
    (hsu : u ∈ connectedComponentIn (region t A) s) : u ∈ part t A P := by
  have neg : stable r A (fun x => ¬P x) :=
    fun x v h y k => not_congr (st x v h y k)
  have dis : Disjoint (part t A P) (part t A (fun x => ¬P x)) := by
    apply disjoint_left.mpr
    intro y h k
    obtain ⟨⟨x,v⟩,rfl⟩ := t.onto y
    exact ((part_iff t ha neg x v).mp k).2 ((part_iff t ha st x v).mp h).2
  have cover : region t A ⊆ part t A P ∪ part t A (fun x => ¬P x) := by
    rintro _ ⟨x,v,rfl,h⟩
    by_cases k : P x
    · exact .inl ⟨x,v,rfl,h,k⟩
    · exact .inr ⟨x,v,rfl,h,k⟩
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union
    (open_part t ha st) (open_part t ha neg) dis ((connectedComponentIn_subset _ _).trans cover)
    ⟨s,mem_connectedComponentIn hsa,start⟩ hsu

/-- For any two systems of restored edge interiors, if the face centres
    across every A-edge already belong to one B-component, cutting from
    the first system to the second never separates two surviving points. -/
theorem nonseparating_of_reach (ha : Symmetric r A) (hb : Symmetric r B)
    (bridge : ∀ d ∈ A, connectedComponentIn (region t B) (t.tile ((d,true),tip 2)) =
      connectedComponentIn (region t B) (t.tile ((r.rev d,true),tip 2))) :
    Nonseparating (region t A)ᶜ (region t B)ᶜ := by
  unfold Nonseparating
  rw [compl_compl,compl_compl]
  intro s hs u hu hsu
  let P (x : D × Bool) := connectedComponentIn (region t B) (t.tile (x,tip 2)) =
    connectedComponentIn (region t B) s
  have st : stable r A P := by
    refine stable_of_walls ha ?_ ?_
    · intro x y h
      unfold P
      rw [(t.tip_eq _ _ _).mpr h]
    · intro d hd
      unfold P
      rw [bridge d hd]
  have hsa : s ∈ region t A := by
    by_contra k
    rw [connectedComponentIn_eq_empty k] at hsu
    contradiction
  have start : s ∈ part t A P := by
    obtain ⟨⟨x,v⟩,e⟩ := t.onto s
    refine ⟨x,v,e,(member t ha x v).mp (e.symm ▸ hsa),?_⟩
    have a := (member t hb x v).mp (e.symm ▸ hs)
    exact (component_tip t a).symm.trans (congrArg (connectedComponentIn (region t B)) e)
  have good := component_part t ha st hsa start hsu
  obtain ⟨x,v,e,_,k⟩ := good
  have a := (member t hb x v).mp (e.symm ▸ hu)
  have eq : connectedComponentIn (region t B) u = connectedComponentIn (region t B) s :=
    (congrArg (connectedComponentIn (region t B)) e.symm).trans ((component_tip t a).trans k)
  rw [← eq]
  exact mem_connectedComponentIn hu

end Patch
open GridGenus.Thin GridGenus.Surface

variable {L es ts : List Dart} {f : Dart → Dart} {S : Type} [TopologicalSpace S]

/-- Open edge interiors to be added to the face interiors. -/
def active {L : List Dart} (es : List Dart) : Set (Token L) :=
  {d | d.val ∈ slots es}

theorem active_symmetric (c : Code L f) (es : List Dart) :
    Patch.Symmetric c.ribbon (active es) := by
  intro d
  change d.val.swap ∈ slots es ↔ d.val ∈ slots es
  exact ⟨fun h => by simpa only [Prod.swap_swap] using slots_swap h,slots_swap⟩

theorem code_face_valid (c : Code L f) : Valid L (facePerm f) := by
  have hv := CellCount.rev_valid c.valid.2 c.rev
  have h := (hv.1.map f).trans c.valid.1
  rw [List.map_map] at h
  exact ⟨h,c.valid.2⟩

/-- Every dual path yields equality of genuine connected components
    of the indicated open subset of the target space. -/
theorem dual_component_eq (c : Code L f) (t : Tiling c.ribbon.pattern S)
    (hs : slots es ⊆ L) {x y : Dart} (p : DualPath (facePerm f) es x y)
    (hx : x ∈ L) (hy : y ∈ L) :
    connectedComponentIn (Patch.region t (active es)) (t.tile ((⟨x,hx⟩,true),tip 2)) =
    connectedComponentIn (Patch.region t (active es)) (t.tile ((⟨y,hy⟩,true),tip 2)) := by
  induction p with
  | @face a b h =>
    rw [(t.tip_eq _ _ _).mpr ((c.link_two ⟨a,hx⟩ ⟨b,hy⟩).mpr h)]
  | @across d h =>
    exact Patch.component_cross t (A:=active es) (d:=⟨d,hx⟩)
      (List.mem_flatMap.mpr ⟨d,h,by simp⟩)
  | @back d h =>
    exact (Patch.component_cross t (A:=active es) (d:=⟨d,hy⟩)
      (List.mem_flatMap.mpr ⟨d,h,by simp⟩)).symm
  | join p _ a b =>
    have hm := p.mem (code_face_valid c) hs hx
    exact (a hx hm).trans (b hm hy)

variable [T2Space S]

theorem forest_nonseparating (c : Code L f) (t : Tiling c.ribbon.pattern S)
    (hs : slots es ⊆ L) (ht : slots ts ⊆ L)
    (reach : ∀ e ∈ es, DualPath (facePerm f) ts e e.swap) :
    Nonseparating (Patch.region t (active es))ᶜ (Patch.region t (active ts))ᶜ := by
  apply Patch.nonseparating_of_reach t (active_symmetric c es) (active_symmetric c ts)
  intro d hd
  have path : DualPath (facePerm f) es d.val d.val.swap := .cross_marked hd
  exact dual_component_eq c t ht (path.reroute (code_face_valid c) ht hs reach)
    d.property (c.rev _ d.property)

/-- Split all marked edges into a spanning dual forest and complementary
    cutting arcs. Cutting along the latter preserves each component on
    the surviving points. -/
theorem cutting_nonseparating (c : Code L f) (t : Tiling c.ribbon.pattern S)
    (hs : slots es ⊆ L) :
    ∃ ts us, es.Perm (ts ++ us) ∧ ¬DualCycle (facePerm f) ts ∧
      Nonseparating (Patch.region t (active es))ᶜ (Patch.region t (active ts))ᶜ := by
  obtain ⟨ts,us,hp,forest,reach⟩ := cutting_forest (code_face_valid c) hs
  have ht : slots ts ⊆ L := by
    intro d h
    obtain ⟨e,he,e'⟩ := List.mem_flatMap.mp h
    exact hs (List.mem_flatMap.mpr ⟨e,hp.symm.subset (List.mem_append.mpr (.inl he)),e'⟩)
  exact ⟨ts,us,hp,forest,forest_nonseparating c t hs ht reach⟩

/-- Exact correspondence, including the converse. A connected component
    cannot join two face centres that fail the finite dual-path test. -/
theorem dual_component_iff (c : Code L f) (t : Tiling c.ribbon.pattern S)
    (hs : slots es ⊆ L) (d e : Token L) :
    t.tile ((e,true),tip 2) ∈ connectedComponentIn (Patch.region t (active es))
      (t.tile ((d,true),tip 2)) ↔ DualPath (facePerm f) es d.val e.val := by
  let pos (x : Token L × Bool) : Token L := if x.2 then x.1 else c.ribbon.rev x.1
  let P (x : Token L × Bool) := DualPath (facePerm f) es d.val (pos x).val
  have centre (x : Token L × Bool) :
      t.tile ((pos x,true),tip 2) = t.tile (x,tip 2) := by
    obtain ⟨b,q⟩ := x
    cases q
    · exact ((t.tip_eq 2 _ _).mpr
        (c.ribbon.pattern.link_wall (i:=2) (l:=0) (by decide) (b,false))).symm
    · rfl
  have ht (b : Token L) : Patch.Allowed (active es) (b,true) (tip 2) :=
    .inl (by rw [tip_val]; norm_num)
  have valid := code_face_valid c
  have symm := active_symmetric c es
  constructor
  · intro h
    have st : Patch.stable c.ribbon (active es) P := by
      refine Patch.stable_of_walls symm ?_ ?_
      · intro x y same
        have equal := (centre x).trans (((t.tip_eq 2 _ _).mpr same).trans (centre y).symm)
        have orb := (c.link_two (pos x) (pos y)).mp ((t.tip_eq 2 _ _).mp equal)
        exact ⟨fun p => p.join (.face orb),fun p =>
          p.join (.face (orbit_symm valid (pos x).property orb))⟩
      · intro b hb
        have path : DualPath (facePerm f) es b.val b.val.swap := .cross_marked hb
        exact ⟨fun p => p.join path,fun p => p.join (path.symm valid hs b.property)⟩
    have start : t.tile ((d,true),tip 2) ∈ Patch.part t (active es) P :=
      ⟨_,_,rfl,ht d,DualPath.face (orbit_refl ..)⟩
    have goal := Patch.component_part t symm st ⟨_,_,rfl,ht d⟩ start h
    exact ((Patch.part_iff t symm st _ _).mp goal).2
  · intro path
    rw [dual_component_eq c t hs path d.property e.property]
    exact mem_connectedComponentIn ⟨_,_,rfl,ht e⟩

theorem forest_nonseparating_iff (c : Code L f) (t : Tiling c.ribbon.pattern S)
    (hs : slots es ⊆ L) (ht : slots ts ⊆ L) :
    Nonseparating (Patch.region t (active es))ᶜ (Patch.region t (active ts))ᶜ ↔
      ∀ e ∈ es, DualPath (facePerm f) ts e e.swap := by
  refine ⟨?_,forest_nonseparating c t hs ht⟩
  intro cuts e he
  have m : e ∈ slots es := List.mem_flatMap.mpr ⟨e,he,by simp⟩
  let a : Token L := ⟨e,hs m⟩
  let b := c.ribbon.rev a
  have ok (d : Token L) : t.tile ((d,true),tip 2) ∈ Patch.region t (active ts) :=
    ⟨_,_,rfl,.inl (by rw [tip_val]; norm_num)⟩
  unfold Nonseparating at cuts
  rw [compl_compl,compl_compl] at cuts
  apply (dual_component_iff c t ht a b).mp
  exact cuts _ (ok a) _ (ok b) ((dual_component_iff c t hs a b).mpr (.across he))

end GridGenus.Top

end
end

-- PolygonGenus
section


noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Polygon
open scoped Classical

/-- For genus zero take the bigon with word a a⁻¹. For g>0 use the
4g successive sides of the word ∏ᵢ aᵢ bᵢ aᵢ⁻¹ bᵢ⁻¹. -/
def sides (g : ℕ) := if g = 0 then 2 else 4*g

instance (g : ℕ) : NeZero (sides g) := ⟨by unfold sides; split <;> omega⟩

def paired (g : ℕ) (i : Fin (sides g)) : Fin (sides g) :=
  ⟨if g = 0 then 1-i.val else if i.val%4 < 2 then i.val+2 else i.val-2, by
    have h := i.isLt
    unfold sides at h ⊢
    by_cases hg : g = 0
    · simp only [if_pos hg] at h ⊢;omega
    · simp only [if_neg hg] at h ⊢
      split <;> omega⟩

theorem pair_pair (g : ℕ) (i : Fin (sides g)) : paired g (paired g i) = i := by
  apply Fin.ext
  have h := i.isLt
  unfold sides at h
  dsimp only [paired]
  split_ifs at h ⊢ <;> omega

def standard (g : ℕ) : Word (sides g) where
  mate := paired g
  twice := pair_pair g
  free := by
    intro i e
    have he := congrArg Fin.val e
    dsimp only [paired] at he
    split_ifs at he <;> omega

/-- Classical oriented polygon model, defined as a quotient of a
closed ball by boundary identifications alone, without Euler data. -/
abbrev Surface (g : ℕ) := (standard g).PlaneQuotient

theorem zero_turn : ⇑(standard 0).rot.turn = id := by
  funext i
  apply Fin.ext
  rw [Word.turn]
  have h : i.val < 2 := i.isLt
  change (1-i.val+1)%2 = i.val
  omega

theorem bigon_vertices : ((standard 0).pat.canonical.tips 0).ncard = 2 := by
  let w := standard 0
  let f : Fin (sides 0) → ↥(w.pat.canonical.tips 0) :=
    fun i => ⟨w.pat.canonical.tile ((i,true),tip 0),(i,true),rfl⟩
  have hf : Bijective f := by
    constructor
    · intro i j e
      have h := (w.pat.canonical.tip_eq 0 (i,true) (j,true)).mp (congrArg Subtype.val e)
      obtain ⟨k,hk⟩ := (w.rot.link_zero _ _).mp h
      change (⇑(standard 0).rot.turn)^[k] i = j at hk
      simpa [zero_turn] using hk
    · rintro ⟨_,x,rfl⟩
      obtain ⟨i,hi⟩ := w.rot.to_positive 0 x
      exact ⟨i,Subtype.ext ((w.pat.canonical.tip_eq _ _ _).mpr hi).symm⟩
  rw [← Nat.card_coe_set_eq,← Nat.card_congr (Equiv.ofBijective f hf),Nat.card_eq_fintype_card,Fintype.card_fin]
  rfl

end Polygon


namespace Polygon
open scoped Classical

theorem positive_vertices (g : ℕ) (hg : 0 < g) :
    ((standard g).pat.canonical.tips 0).ncard = 1 := by
  let w := standard g
  have hn : sides g = 4*g := if_neg hg.ne'
  let pt : ℕ → w.pat.Space := fun i =>
    w.pat.proj ((⟨i%(sides g),Nat.mod_lt _ (NeZero.pos _)⟩,true),tip 0)
  have move (i j : ℕ) (hi : i < 4*g) (hj : j < 4*g)
      (e : (if i%4 < 2 then i+2 else i-2) + 1 = j) : pt i = pt j := by
    let a : Fin (sides g) := ⟨i,by omega⟩
    let b : Fin (sides g) := ⟨j,by omega⟩
    have h : w.rot.turn a = b := by
      apply Fin.ext
      rw [Word.turn]
      change ((if g = 0 then 1-i else if i%4 < 2 then i+2 else i-2)+1)%(sides g) = j
      rw [if_neg hg.ne',e,Nat.mod_eq_of_lt b.isLt]
    have t : w.pat.link 0 (a,true) (b,true) := (w.rot.link_zero a b).mpr ⟨1,h⟩
    unfold pt
    simp only [Nat.mod_eq_of_lt (show i < sides g by omega),Nat.mod_eq_of_lt (show j < sides g by omega)]
    exact (w.pat.canonical.tip_eq _ _ _).mpr t
  have step (i : ℕ) (hi : i+1 < 4*g) : pt i = pt (i+1) := by
    by_cases h : i%4=0
    · exact (move i (i+3) (by omega) (by omega) (by rw [if_pos (by omega)])).trans
        ((move (i+3) (i+2) (by omega) (by omega) (by rw [if_neg (by omega)];omega)).trans
          (move (i+2) (i+1) (by omega) (by omega) (by rw [if_neg (by omega)];omega)))
    by_cases h' : i%4=3
    · exact (move i (i-1) (by omega) (by omega) (by rw [if_neg (by omega)];omega)).trans
        ((move (i-1) (i-2) (by omega) (by omega) (by rw [if_neg (by omega)];omega)).trans
          (move (i-2) (i+1) (by omega) (by omega) (by rw [if_pos (by omega)];omega)))
    exact (move (i+1) i hi (by omega) (by rw [if_neg (by omega)];omega)).symm
  have all (i : ℕ) (h : i < 4*g) : pt i = pt 0 := by
    induction i with
    | zero => rfl
    | succ i ih => exact (step _ h).symm.trans (ih (by omega))
  have e : w.pat.canonical.tips 0 = {pt 0} := by
    rw [CellCount.tips_positive]
    ext s
    constructor
    · rintro ⟨i,rfl⟩
      have h := all i.val (by omega)
      dsimp only [pt] at h
      simp only [Nat.mod_eq_of_lt i.isLt,Fin.eta] at h
      exact h
    · rintro rfl
      exact ⟨⟨0%sides g,Nat.mod_lt _ (NeZero.pos _)⟩,rfl⟩
  exact (congrArg Set.ncard e).trans (ncard_singleton _)

end Polygon


namespace Polygon
open scoped Classical

theorem standard_deficit (g : ℕ) : (standard g).pat.canonical.deficit = 2 * (g : ℤ) := by
  have m := (standard g).midpoints
  rw [Tiling.deficit,Periods.regions_tips,Word.regions]
  by_cases h : g = 0
  · subst g
    rw [bigon_vertices]
    change 2 * _ = 2 at m
    omega
  · rw [positive_vertices g (Nat.pos_of_ne_zero h)]
    have hn : sides g = 4*g := if_neg h
    omega

def tiles (g : ℕ) : Tiling (standard g).pat (Surface g) :=
  (standard g).pat.canonical.carry (standard g).model.symm

theorem surface (g : ℕ) : ClosedSurface (Surface g) ∧ (tiles g).Oriented :=
  (tiles g).surface (standard g).chambers

theorem polygon_euler (g : ℕ) : (tiles g).eulerEquation g := by
  rw [Tiling.euler_iff,tiles,Tiling.carry_deficit,standard_deficit]

/-- Genus is specified exclusively by homeomorphism to the ordinary
orientable polygon word. This definition does not count cells. -/
def HasGenus (S : Type) [TopologicalSpace S] (g : ℕ) := Nonempty (S ≃ₜ Surface g)

theorem model_genus (g : ℕ) : HasGenus (Surface g) g := ⟨Homeomorph.refl _⟩

theorem genus_unique {S : Type} [TopologicalSpace S] {g h : ℕ}
    (a : HasGenus S g) (b : HasGenus S h) : g = h := by
  obtain ⟨e⟩ := a
  obtain ⟨d⟩ := b
  have eq := (tiles g).deficit_invariant (tiles h) (e.symm.trans d)
    (standard g).chambers (standard h).chambers
    (standard g).rot.fourAround (standard h).rot.fourAround
  rw [(Tiling.euler_iff _ _).mp (polygon_euler g),
    (Tiling.euler_iff _ _).mp (polygon_euler h)] at eq
  omega

theorem classified_iff (g h : ℕ) : Nonempty (Surface g ≃ₜ Surface h) ↔ g = h := by
  refine ⟨fun e => genus_unique (model_genus g) e,?_⟩
  rintro rfl
  exact model_genus g

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X]
  [Fintype X] [DiscreteTopology X] [T2Space S] {p : Pattern X} {g : ℕ}

theorem HasGenus.tiled (hg : HasGenus S g) :
    ∃ t : Tiling (standard g).pat S, t.eulerEquation g ∧ t.Oriented ∧ ClosedSurface S := by
  obtain ⟨e⟩ := hg
  let t := (tiles g).carry e.symm
  obtain ⟨s,o⟩ := t.surface (standard g).chambers
  refine ⟨t,?_,o,s⟩
  rw [Tiling.euler_iff,show t = (tiles g).carry e.symm from rfl,Tiling.carry_deficit]
  exact (Tiling.euler_iff _ _).mp (polygon_euler g)

/-- Every finite signed tiling of the given surface with four triangles
at edge midpoints has its Euler parameter equal to the polygon genus.
No relation to the standard polygon's triangles is required. -/
theorem HasGenus.euler (hg : HasGenus S g) (t : Tiling p S) (four : p.FourAround) :
    t.eulerEquation g := by
  obtain ⟨u,eu,-,c⟩ := hg.tiled
  letI := c.2.2.1
  obtain ⟨s⟩ := (inferInstance : Nonempty S)
  obtain ⟨x,_⟩ := t.onto s
  letI : Nonempty X := ⟨x.1⟩
  have eq := t.deficit_invariant u (Homeomorph.refl _) t.chambers_of_preconnected
    (standard g).chambers four (standard g).rot.fourAround
  exact (t.euler_iff g).mpr (eq.trans ((u.euler_iff g).mp eu))

theorem euler_genus_iff (hg : HasGenus S g) (t : Tiling p S) (four : p.FourAround)
    (k : ℕ) : t.eulerEquation k ↔ k = g := by
  have v := hg.euler t four
  rw [Tiling.euler_iff] at v ⊢
  omega

end Polygon

end GridGenus.Top


end
end

-- RankMinimum
section


noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000

open GridGenus.Surface GridGenus.Thin
variable {S : Type} [TopologicalSpace S]

/-- An orientable closed surface given without any relation between its
finite atlas of signed triangles and the graph under consideration. -/
def OrientableSurface (S : Type) [TopologicalSpace S] : Prop :=
  ClosedSurface S ∧ ∃ (X : Type) (_ : Fintype X) (_ : TopologicalSpace X)
    (_ : DiscreteTopology X) (p : Pattern X), p.FourAround ∧ ∃ t : Tiling p S, t.Oriented

/-- Topological lower bound for all embeddings of the actual subspace.
The compared embeddings are arbitrary maps satisfying IsEmbedding. -/
def MinimalRank (G : Set S) : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y], OrientableSurface Y →
    ∀ m : ↥G → Y, IsEmbedding m →
      finrank ℝ (Periods.H S) ≤ finrank ℝ (Periods.H Y)

theorem Polygon.HasGenus.rank {g : ℕ} (h : Polygon.HasGenus S g) [T2Space S] :
    finrank ℝ (Periods.H S) = 2*g := by
  obtain ⟨t,ht,-,-⟩ := h.tiled
  rw [Tiling.euler_iff,Periods.euler_periods t (Polygon.standard g).chambers
    (Polygon.standard g).rot.fourAround] at ht
  omega

theorem Polygon.HasGenus.orientable {g : ℕ} (h : Polygon.HasGenus S g) [T2Space S] :
    OrientableSurface S := by
  obtain ⟨t,-,o,c⟩ := h.tiled
  exact ⟨c,_,inferInstance,inferInstance,inferInstance,_,
    (Polygon.standard g).rot.fourAround,t,o⟩

theorem MinimalRank.compare [T2Space S] {G : Set S} (minim : MinimalRank G)
    {Y : Type} [TopologicalSpace Y] [T2Space Y] {g k : ℕ}
    (hs : Polygon.HasGenus S g) (hy : Polygon.HasGenus Y k)
    (m : ↥G → Y) (hm : IsEmbedding m) : g ≤ k := by
  have b := minim hy.orientable m hm
  rw [hs.rank,hy.rank] at b
  omega

variable {X : Type} [TopologicalSpace X] [Fintype X] [DiscreteTopology X]
  [T2Space S] [ConnectedSpace S] {p : Pattern X}

theorem MinimalRank.no_better {G : Set S} (minim : MinimalRank G)
    (t : Tiling p S) (m : p.FourAround) : NoBetterCellulation G t.deficit := by
  intro Y tY hY Z fZ tZ dZ q u surf four orient j hj _ _
  have b := minim (Y:=Y) ⟨surf,Z,fZ,tZ,dZ,q,four,u,orient⟩ j hj
  obtain ⟨x,_⟩ := t.onto (Classical.arbitrary S)
  letI : Nonempty X := ⟨x.1⟩
  letI := surf.2.2.1
  obtain ⟨z,_⟩ := u.onto (Classical.arbitrary Y)
  letI : Nonempty Z := ⟨z.1⟩
  rw [Periods.euler_periods t t.chambers_of_preconnected m,
    Periods.euler_periods u u.chambers_of_preconnected four]
  exact_mod_cast b

theorem youngs_rank {L K es : List Dart} {f : Dart → Dart} (c : Code L f)
    (t : Tiling c.ribbon.pattern S) {G : Set S} (he : L = K ++ slots es)
    (rev : ∀ d ∈ K, d.swap ∈ K) (image : G = Ribbon.draw t (Code.retained K))
    (conn : IsConnected G) (ends : t.tips 0 ⊆ G)
    (cuts : Nonseparating G (t.frame 2)) (minimal : MinimalRank G) :
    Cellular G :=
  c.youngs_connected t he rev image conn ends cuts (minimal.no_better t c.ribbon.fourAround)

end GridGenus.Top


end
end

