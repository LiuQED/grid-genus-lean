import Atlas
import Skeleton
import Flag

noncomputable section
open Set Topology Function
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- The open cells are the actual connected components in the ambient
space. The definition does not choose a decomposition or a rotation. -/
def Cellular {S : Type} [TopologicalSpace S] (G : Set S) : Prop :=
  ∀ s ∈ Gᶜ, IsOpen (connectedComponentIn Gᶜ s) ∧
    Nonempty ((connectedComponentIn Gᶜ s) ≃ₜ roundDisk)

namespace Tiling
variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
  {p : Pattern X} (t : Tiling p S)
variable {i : Fin 3} {a b : X}
variable [Fintype X] [DiscreteTopology X] [T2Space S]

theorem star_preconnected (i : Fin 3) (a : X) : IsPreconnected (t.star i a) := by
  obtain ⟨u⟩ := t.star_disk i a
  rw [isPreconnected_iff_preconnectedSpace]
  constructor
  haveI := isPreconnected_iff_preconnectedSpace.mp preconnected_disk
  simpa only [preimage_univ] using u.isPreconnected_preimage.mpr
    (isPreconnected_univ (α := (disk : Type)))

theorem component_star {s : S} (hs : s ∈ t.star i a) :
    connectedComponentIn (t.frame i)ᶜ s = t.star i a := by
  have hp := t.star_out i a hs
  let V := ⋃ b : {b // ¬p.link i a b}, t.star i b.val
  have ho : IsOpen V := isOpen_iUnion fun b => t.open_star i b.val
  have hd : Disjoint (t.star i a) V := by
    apply disjoint_left.mpr
    intro y h₁ h₂
    obtain ⟨b,hb⟩ := mem_iUnion.mp h₂
    exact b.property (t.overlap h₁ hb)
  have hc : (t.frame i)ᶜ ⊆ t.star i a ∪ V := by
    intro y hy
    obtain ⟨u,rfl⟩ := t.onto y
    have hu := (t.outside i u).mp hy
    by_cases h : p.link i a u.1
    · exact .inl ((t.star_tile i a u).mpr ⟨h,hu⟩)
    · exact .inr (mem_iUnion.mpr ⟨⟨u.1,h⟩,u,rfl,p.link_refl _ _,hu⟩)
  exact Subset.antisymm (isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (t.open_star i a) ho hd ((connectedComponentIn_subset _ _).trans hc)
      ⟨s,mem_connectedComponentIn hp,hs⟩)
    ((t.star_preconnected i a).subset_connectedComponentIn hs (t.star_out i a))

theorem component_iff {u v : X × Tri} (hu : 0 < u.2.val i) (hv : 0 < v.2.val i) :
    t.tile v ∈ connectedComponentIn (t.frame i)ᶜ (t.tile u) ↔ p.link i u.1 v.1 := by
  rw [t.component_star (a:=u.1) ⟨u,rfl,p.link_refl i _,hu⟩,t.star_tile]
  exact and_iff_left hv

theorem cellular (i : Fin 3) : Cellular (t.frame i) := by
  intro s hs
  obtain ⟨u,rfl⟩ := t.onto s
  have hu := (t.outside i u).mp hs
  rw [t.component_star (a:=u.1) ⟨u,rfl,p.link_refl i _,hu⟩]
  obtain ⟨h⟩ := t.star_disk i u.1
  exact ⟨t.open_star _ _,⟨h.trans diskToRound⟩⟩

end Tiling


/-- The i-th labelled corner. -/
def tip (i : Fin 3) : Tri := (Tri.mk i 0 0 (by norm_num) le_rfl le_rfl).choose

theorem tip_val (i : Fin 3) : (tip i).val i = 1 := by
  exact (Tri.mk i 0 0 (by norm_num) le_rfl le_rfl).choose_spec.1.trans (sub_zero _)

theorem tip_other {l i : Fin 3} (h : l ≠ i) : (tip i).val l = 0 :=
  Tri.other_zero _ _ (tip_val i) h

def barycenter : Tri := ⟨fun _ => 1 / 3,fun _ => by norm_num,by norm_num⟩

theorem bary_pos (i : Fin 3) : 0 < barycenter.val i := by
  change (0:ℝ) < 1/3
  norm_num

/-- Midpoint of the wall opposite vertex i. -/
def midpoint (i : Fin 3) : Tri := (Tri.mk i 1 (1/2) le_rfl (by norm_num) (by norm_num)).choose

theorem mid (i : Fin 3) : (midpoint i).val i = 0 :=
  (Tri.mk i 1 (1/2) le_rfl (by norm_num) (by norm_num)).choose_spec.1.trans (sub_self _)

theorem mid_other {i l : Fin 3} (h : l ≠ i) : (midpoint i).val l = 1/2 := by
  obtain ⟨-,a,b⟩ := (Tri.mk i 1 (1/2) le_rfl (by norm_num) (by norm_num)).choose_spec
  rcases (cases3 i l).resolve_left h with rfl|rfl
  · exact a.trans (by norm_num)
  · exact b

namespace Tiling
variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
  {p : Pattern X} (t : Tiling p S)
variable {i : Fin 3} {a b : X}

theorem tip_eq [Fintype X] (i : Fin 3) (a b : X) :
    t.tile (a,tip i) = t.tile (b,tip i) ↔ p.link i a b := by
  rw [t.seams]
  exact ⟨fun h => p.link_at h.2 (by simp [tip_val]),fun h =>
    ⟨rfl,p.tied_corner (tip_val i) h⟩⟩

theorem wall_eq [Fintype X] (i : Fin 3) (a b : X) :
    t.tile (a,midpoint i) = t.tile (b,midpoint i) ↔ a = b ∨ p.wall i a = b := by
  rw [t.seams]
  constructor
  · rintro ⟨_,h⟩
    change p.Tied (midpoint i) a b at h
    rcases p.normal.mp h with h|⟨l,hl,h⟩|⟨l,hl,_⟩
    · exact .inl h
    · by_cases e : l = i
      · exact .inr (e ▸ h)
      linarith [mid_other e]
    · by_cases e : l = i
      · subst l
        linarith [mid i]
      linarith [mid_other e]
  · rintro (rfl|rfl)
    · exact ⟨rfl,.refl⟩
    · exact ⟨rfl,p.seam (mid i) a⟩

end Tiling


namespace Tiling
variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
  {p : Pattern X} (t : Tiling p S)
variable {i : Fin 3} {a b : X}
variable [Fintype X] [T2Space S]

theorem frame_homeo (i : Fin 3) :
    t.homeo '' {s | p.weight i s = 0} = t.frame i := by
  ext s
  obtain ⟨u,rfl⟩ := t.onto s
  rw [t.frame_tile,← t.homeo_proj, t.homeo.injective.mem_set_image]
  exact Iff.rfl

theorem range_frame {Y : Type} {f : Y → p.Space} (i : Fin 3)
    (hf : range f = {s | p.weight i s = 0}) :
    range (t.homeo ∘ f) = t.frame i := by
  rw [range_comp,hf,t.frame_homeo]

end Tiling

namespace Ribbon
variable {D S T : Type} [Fintype D] [TopologicalSpace D]
  [TopologicalSpace S] [TopologicalSpace T] [T2Space S] [T2Space T]
  {r r' : Ribbon D}

/-- Equality of marked surfaces asks a homeomorphism to preserve
the parametrized triangles, including their orientation and dart labels. -/
def SameMarking (t : Tiling r.pattern S) (u : Tiling r'.pattern T) :=
  ∃ h : S ≃ₜ T, ∀ z, h (t.tile z) = u.tile z

theorem rotation_unique (t : Tiling r.pattern S) (u : Tiling r'.pattern T) :
    SameMarking t u ↔ r = r' := by
  constructor
  · rintro ⟨h,hh⟩
    have wall (i : Fin 3) (x : D × Bool) :
        r.pattern.wall i x = r'.pattern.wall i x := by
      have e : u.tile (x,midpoint i) = u.tile (r.pattern.wall i x,midpoint i) := by
        rw [← hh,← hh,h.injective.eq_iff,t.wall_eq]
        exact .inr rfl
      rcases (u.wall_eq _ _ _).mp e with he|he
      · have hs := r.pattern.opposite i x
        rw [← he] at hs
        cases h' : r.pattern.sign x <;> simp [h'] at hs
      · exact he.symm
    have et : r.turn = r'.turn := Equiv.ext (fun d =>
      congrArg Prod.fst (wall 1 (d,false)))
    have er : r.rev = r'.rev := Equiv.ext (fun d =>
      congrArg Prod.fst (wall 0 (d,true)))
    cases r
    cases r'
    simp_all only [mk.injEq]
  · rintro rfl
    refine ⟨t.homeo.symm.trans u.homeo,fun z => ?_⟩
    rw [Homeomorph.trans_apply,← t.homeo_proj,t.homeo.symm_apply_apply,u.homeo_proj]

end Ribbon


namespace Ribbon
variable {D S : Type} [Fintype D] [TopologicalSpace D] [DiscreteTopology D]
  [TopologicalSpace S] [T2Space S] (r : Ribbon D)

def vertex (d e : D) : Prop := ∃ n : ℕ, (⇑r.turn)^[n] d = e

abbrev Graph := Skeleton.Space r.vertex r.rev

omit [TopologicalSpace D] [DiscreteTopology D] in
theorem fits : Skeleton.Fits r.pattern r.vertex r.rev (fun d => (d,true)) :=
  Skeleton.Fits.of_positive (fun _ _ h => (Prod.mk.inj h).1)
    r.link_zero r.link_one_iff (fun _ => rfl)

def realize (t : Tiling r.pattern S) : r.Graph → S :=
  t.homeo ∘ r.fits.embed

theorem embedded (t : Tiling r.pattern S) : IsEmbedding (r.realize t) :=
  r.fits.embedding_comp t.homeo.isEmbedding

omit [DiscreteTopology D] in
theorem image_graph (t : Tiling r.pattern S) : range (r.realize t) = t.frame 2 := by
  apply t.range_frame 2
  apply r.fits.range_all
  rintro ⟨d,s⟩
  cases s
  · exact ⟨d,.inr rfl⟩
  · exact ⟨d,.inl rfl⟩

def face (t : Tiling r.pattern S) (d : D) : Set S :=
  connectedComponentIn (range (r.realize t))ᶜ (t.tile ((d,true),barycenter))

theorem face_star (t : Tiling r.pattern S) (d : D) :
    r.face t d = t.star 2 (d,true) := by
  rw [face,r.image_graph]
  exact t.component_star ⟨_,rfl,r.pattern.link_refl _ _,bary_pos 2⟩

theorem face_iff (t : Tiling r.pattern S) (d e : D) :
    r.face t d = r.face t e ↔ ∃ n : ℕ, (r.turn ∘ r.rev)^[n] d = e := by
  rw [r.face_star,r.face_star,← r.link_two]
  refine ⟨?_,t.star_eq⟩
  intro he
  apply t.overlap (s := t.tile ((e,true),barycenter))
  · rw [he]
    exact ⟨_,rfl,r.pattern.link_refl _ _,bary_pos _⟩
  · exact ⟨_,rfl,r.pattern.link_refl _ _,bary_pos _⟩

theorem face_onto (t : Tiling r.pattern S) {s : S} (hs : s ∈ (range (r.realize t))ᶜ) :
    ∃ d, r.face t d = connectedComponentIn (range (r.realize t))ᶜ s := by
  rw [r.image_graph] at hs ⊢
  obtain ⟨u,rfl⟩ := t.onto s
  obtain ⟨d,hd⟩ := r.to_positive 2 u.1
  refine ⟨d,?_⟩
  rw [r.face_star]
  exact (t.component_star ⟨u,rfl,r.pattern.link_symm hd,(t.outside 2 u).mp hs⟩).symm

theorem rotation_realization (t : Tiling r.pattern S) :
    IsEmbedding (r.realize t) ∧ Cellular (range (r.realize t)) ∧
    (∀ d e : D, t.tile ((d,true),tip 0) = t.tile ((e,true),tip 0) ↔ r.vertex d e) ∧
    (∀ d e : D, t.tile ((d,true),tip 1) = t.tile ((e,true),tip 1) ↔ d = e ∨ r.rev d = e) ∧
    (∀ d e : D, r.face t d = r.face t e ↔ ∃ n : ℕ, (r.turn ∘ r.rev)^[n] d = e) ∧
    ∀ s ∈ (range (r.realize t))ᶜ, ∃ d, r.face t d = connectedComponentIn
      (range (r.realize t))ᶜ s :=
  ⟨r.embedded t,by rw [r.image_graph];exact t.cellular 2,
    fun d e => (t.tip_eq _ _ _).trans (r.link_zero d e),
    fun d e => (t.tip_eq _ _ _).trans (r.link_one_iff d e),r.face_iff t,
    fun _ hs => r.face_onto t hs⟩

end Ribbon

end GridGenus.Top

