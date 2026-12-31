import Wedge
import FanHomeo
import OpenDisk

noncomputable section
open Set Topology Function
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Raw triangular maps into an *existing* space. No chart, disk or
connected-component conclusion is part of this input. -/
structure Tiling {X : Type} [TopologicalSpace X] (p : Pattern X) (S : Type)
    [TopologicalSpace S] where
  tile : X × Tri → S
  cont : Continuous tile
  onto : Surjective tile
  seams : ∀ u v, tile u = tile v ↔ u.2 = v.2 ∧ p.Tied u.2 u.1 v.1

def Pattern.canonical {X : Type} [TopologicalSpace X] (p : Pattern X) :
    Tiling p p.Space where
  tile := p.proj
  cont := p.quotient.continuous
  onto := p.onto
  seams := fun _ _ => p.proj_eq

namespace Tiling
variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
  {p : Pattern X} (t : Tiling p S)

def down : p.Space → S := Quotient.lift t.tile (by
  intro u v h
  exact (t.seams u v).mpr h)

@[simp] theorem down_proj (u : X × Tri) : t.down (p.proj u) = t.tile u := rfl

theorem injective : Injective t.down := by
  intro a b
  obtain ⟨u,rfl⟩ := p.onto a
  obtain ⟨v,rfl⟩ := p.onto b
  exact fun h => p.proj_eq.mpr ((t.seams u v).mp h)

theorem surjective : Surjective t.down := by
  intro s
  obtain ⟨u,rfl⟩ := t.onto s
  exact ⟨p.proj u,rfl⟩

theorem continuous : Continuous t.down := p.quotient.continuous_iff.mpr t.cont

variable [Fintype X] [T2Space S]

def homeo : p.Space ≃ₜ S :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective t.down ⟨t.injective,t.surjective⟩) t.continuous

@[simp] theorem homeo_proj (u : X × Tri) : t.homeo (p.proj u) = t.tile u := rfl

theorem quotient : IsQuotientMap t.tile :=
  t.cont.isClosedMap.isQuotientMap t.cont t.onto

end Tiling


namespace Tiling
variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
  {p : Pattern X} (t : Tiling p S)
variable {i : Fin 3} {a b : X}

def star (i : Fin 3) (a : X) : Set S :=
  {s | ∃ u : X × Tri, t.tile u = s ∧ p.link i a u.1 ∧ 0 < u.2.val i}

def frame (i : Fin 3) : Set S := {s | ∃ u : X × Tri, t.tile u = s ∧ u.2.val i = 0}

theorem frame_tile (i : Fin 3) (u : X × Tri) : t.tile u ∈ t.frame i ↔ u.2.val i = 0 := by
  refine ⟨?_,fun h => ⟨u,rfl,h⟩⟩
  rintro ⟨w,he,hw⟩
  rw [← ((t.seams w u).mp he).1]
  exact hw

theorem outside (i : Fin 3) (u : X × Tri) : t.tile u ∈ (t.frame i)ᶜ ↔ 0 < u.2.val i := by
  rw [mem_compl_iff,t.frame_tile]
  exact ⟨fun h => (Tri.nn u.2 i).lt_of_ne (Ne.symm h),fun h => h.ne'⟩

variable [Fintype X]

theorem star_tile (i : Fin 3) (a : X) (u : X × Tri) :
    t.tile u ∈ t.star i a ↔ p.link i a u.1 ∧ 0 < u.2.val i := by
  refine ⟨?_,fun h => ⟨u,rfl,h⟩⟩
  rintro ⟨w,he,hw,hp⟩
  obtain ⟨e,s⟩ := (t.seams w u).mp he
  exact ⟨p.link_trans hw (p.link_at s hp),by rw [← e];exact hp⟩

theorem overlap {s : S} (ha : s ∈ t.star i a) (hb : s ∈ t.star i b) : p.link i a b := by
  obtain ⟨u,rfl⟩ := t.onto s
  exact p.link_trans ((t.star_tile i a u).mp ha).1
    (p.link_symm ((t.star_tile i b u).mp hb).1)

theorem star_eq (h : p.link i a b) : t.star i a = t.star i b := by
  ext s
  obtain ⟨u,rfl⟩ := t.onto s
  rw [t.star_tile,t.star_tile]
  exact and_congr_left' ⟨p.link_trans (p.link_symm h),p.link_trans h⟩

omit [Fintype X] in
theorem around (s : S) : ∃ l x, s ∈ t.star l x := by
  obtain ⟨u,rfl⟩ := t.onto s
  obtain ⟨l,hl⟩ := Tri.pos u.2
  exact ⟨l,u.1,u,rfl,p.link_refl _ _,hl⟩

omit [Fintype X] in
theorem star_out (i : Fin 3) (a : X) : t.star i a ⊆ (t.frame i)ᶜ := by
  rintro s ⟨u,rfl,_,hp⟩
  exact (t.outside i u).mpr hp

variable [DiscreteTopology X] [T2Space S]

theorem open_star (i : Fin 3) (a : X) : IsOpen (t.star i a) := by
  rw [← t.quotient.isOpen_preimage]
  have he : t.tile ⁻¹' t.star i a =
      Prod.fst ⁻¹' {x | p.link i a x} ∩ Prod.snd ⁻¹' {v : Tri | 0 < v.val i} := by
    ext u
    exact t.star_tile _ _ _
  rw [he]
  exact ((isOpen_discrete _).preimage continuous_fst).inter
    ((isOpen_lt continuous_const (Tri.coord i)).preimage continuous_snd)

end Tiling


namespace Tiling
variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
  {p : Pattern X} (t : Tiling p S)
variable {i : Fin 3} {a b : X}
variable [Fintype X] [DiscreteTopology X] [T2Space S]

open Pattern

theorem coordinates (N : Numbering p i a) :
    ∃ h : t.star i a ≃ₜ disk, ∀ u : X × Tri, ∀ hu : t.tile u ∈ t.star i a,
       (h ⟨t.tile u,hu⟩).val = N.plot u := by
  let K : Set (X × Tri) := {u | p.link i a u.1}
  have hK : IsClosed K := (isClosed_discrete {x | p.link i a x}).preimage continuous_fst
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let q : K → S := fun u => t.tile u.val
  let f : K → Plane := fun u => N.plot u.val
  have su : t.star i a ⊆ range q := by
    rintro s ⟨u,rfl,h,_⟩
    exact ⟨⟨u,h⟩,rfl⟩
  have sv : disk ⊆ range f := by
    intro z hz
    obtain ⟨u,hu,e⟩ := N.plot_onto z ((disk_mem z).mp hz).le
    exact ⟨⟨u,hu⟩,e⟩
  have side (u : K) : f u ∈ disk ↔ 0 < u.val.2.val i := by
    rw [disk_mem,show f u = N.plot u.val from rfl,N.plot_norm,rad]
    constructor <;> intro h <;> linarith
  have hm (u : K) : q u ∈ t.star i a ↔ f u ∈ disk :=
    (t.star_tile i a u.val).trans ((and_iff_right u.property).trans (side u).symm)
  have he (x y : K) (hx : f x ∈ disk) (_ : f y ∈ disk) : q x = q y ↔ f x = f y := by
    exact (t.seams x.val y.val).trans (p.proj_eq.symm.trans
      (N.interior_eq x.property y.property ((side x).mp hx)))
  obtain ⟨h,spec⟩ := fan_homeo_spec q f (t.cont.comp continuous_subtype_val)
    (N.plot_cont.comp continuous_subtype_val) _ _ su sv hm he
  exact ⟨h,fun u hu => spec ⟨u,((t.star_tile _ _ _).mp hu).1⟩ hu⟩

theorem star_disk (i : Fin 3) (a : X) : Nonempty (t.star i a ≃ₜ disk) := by
  obtain ⟨N⟩ := numbering p i a
  exact ⟨(t.coordinates N).choose⟩

end Tiling


namespace Tiling
variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
  {p : Pattern X} (t : Tiling p S)
variable {i : Fin 3} {a b : X}
variable [Fintype X] [DiscreteTopology X] [T2Space S]

include t in
theorem chart (s : S) : ∃ e : OpenPartialHomeomorph S Plane, s ∈ e.source := by
  obtain ⟨l,x,hs⟩ := t.around s
  obtain ⟨u⟩ := t.star_disk l x
  let f : disk → S := Subtype.val ∘ u.symm
  have hf : IsOpenEmbedding f :=
    (t.open_star l x).isOpenEmbedding_subtypeVal.comp u.symm.isOpenEmbedding
  letI : Nonempty (disk : Type) := nonempty_disk.to_subtype
  refine ⟨(hf.toOpenPartialHomeomorph f).symm.trans
    (isOpen_disk.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _),?_⟩
  rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target,
    IsOpenEmbedding.toOpenPartialHomeomorph_source]
  refine ⟨⟨u ⟨s,hs⟩,?_⟩,mem_univ _⟩
  simp [f]

@[implicit_reducible] def atlas : ChartedSpace Plane S where
  chartAt s := (t.chart s).choose
  mem_chart_source s := (t.chart s).choose_spec
  atlas := range (fun s => (t.chart s).choose)
  chart_mem_atlas s := ⟨s,rfl⟩

end Tiling

end GridGenus.Top

