import Correspondence
import Connected

noncomputable section
open Set Topology Function
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- The punctured regions remain connected on cutting along the additional
arcs. F is the entire skeleton and G is the graph before cutting. -/
def Nonseparating {S : Type} [TopologicalSpace S] (G F : Set S) : Prop :=
  ∀ x ∈ Fᶜ, ∀ y ∈ Fᶜ, y ∈ connectedComponentIn Gᶜ x →
    y ∈ connectedComponentIn Fᶜ x

namespace Ribbon
variable {D S : Type} [Fintype D] [TopologicalSpace D] [DiscreteTopology D]
  [TopologicalSpace S] [T2Space S] {r : Ribbon D} (t : Tiling r.pattern S)
  (P : Set D)

def draw : Set S :=
  {s | ∃ (d : D), d ∈ P ∧ ∃ v : Tri, v.val 2 = 0 ∧ t.tile ((d,true),v) = s}

def Arcs : Prop :=
  (∀ d, t.tile ((d,true),tip 0) ∈ draw t P) ∧
  Nonseparating (draw t P) (t.frame 2)

omit [Fintype D] [DiscreteTopology D] [T2Space S] in
theorem drawn : draw t P ⊆ t.frame 2 := by
  rintro s ⟨d,_,v,hv,rfl⟩
  exact ⟨_,rfl,hv⟩

omit [Fintype D] [DiscreteTopology D] [T2Space S] in
theorem full (h : ∀ d, d ∈ P) : draw t P = t.frame 2 := by
  refine Subset.antisymm (drawn t P) ?_
  rintro s ⟨⟨⟨d,b⟩,v⟩,rfl,hv⟩
  refine ⟨d,h d,v,hv,?_⟩
  cases b
  · exact (t.seams _ _).mpr ⟨rfl,r.pattern.seam (l:=2) (v:=v) hv (d,true)⟩
  · rfl

omit [DiscreteTopology D] [T2Space S] in
theorem arc_ends (h : Arcs t P) (d : D) :
    ∃ e ∈ P, r.pattern.link 0 (d,true) (e,true) := by
  obtain ⟨e,he,v,_,eq⟩ := h.1 d
  refine ⟨e,he,?_⟩
  obtain ⟨-,g⟩ := (t.seams _ _).mp eq.symm
  exact r.pattern.link_at g (by simp [tip_val])

omit [DiscreteTopology D] [T2Space S] in
theorem midpoint_out {d : D} (hd : d ∉ P) :
    t.tile ((d,true),midpoint 2) ∈ (draw t P)ᶜ := by
  rintro ⟨e,he,v,_,eq⟩
  have ev : v = midpoint 2 := ((t.seams _ _).mp eq).1
  subst v
  rcases (t.wall_eq 2 _ _).mp eq with f|f
  · exact hd ((Prod.mk.inj f).1 ▸ he)
  · simp at f

end Ribbon


namespace Ribbon
variable {D S : Type} [Fintype D] [TopologicalSpace D] [DiscreteTopology D]
  [TopologicalSpace S] [T2Space S] {r : Ribbon D} (t : Tiling r.pattern S)
  (P : Set D)

omit [Fintype D] [DiscreteTopology D] [T2Space S] in
theorem reaches (x : D × Bool) (h : t.tile (x,midpoint 2) ∈ (draw t P)ᶜ) :
    t.tile (x,barycenter) ∈ connectedComponentIn (draw t P)ᶜ (t.tile (x,midpoint 2)) := by
  let path : unitInterval → S := fun a => t.tile (x,Tri.segment (midpoint 2) barycenter a)
  have hp : Continuous path := t.cont.comp
    (continuous_const.prodMk (Tri.segment _ _).continuous)
  have start : path 0 = t.tile (x,midpoint 2) := by simp [path]
  have stop : path 1 = t.tile (x,barycenter) := by simp [path]
  have hin : range path ⊆ (draw t P)ᶜ := by
    rintro z ⟨a,rfl⟩
    by_cases ha : a.val = 0
    · have he : a = 0 := Subtype.ext ha
      rwa [he,start]
    apply compl_subset_compl.mpr (drawn t P)
    apply (t.outside 2 _).mpr
    change 0 < (1-a.val)*(midpoint 2).val 2 + a.val*barycenter.val 2
    rw [mid,mul_zero,zero_add]
    exact mul_pos ((unitInterval.nonneg a).lt_of_ne (Ne.symm ha)) (bary_pos 2)
  exact (isPreconnected_range hp).subset_connectedComponentIn ⟨0,start⟩ hin ⟨1,stop⟩

theorem arc_sides (h : Arcs t P) {d : D} (hd : d ∉ P) :
    r.pattern.link 2 (d,true) (r.rev d,true) := by
  have m := midpoint_out t P hd
  have he : t.tile ((d,true),midpoint 2) = t.tile ((d,false),midpoint 2) :=
    (t.wall_eq _ _ _).mpr (.inr rfl)
  have left := reaches t P (d,true) m
  rw [he] at m left
  have right := reaches t P (d,false) m
  rw [connectedComponentIn_eq left] at right
  have cross := h.2 _ ((t.outside 2 _).mpr (bary_pos _)) _
    ((t.outside 2 _).mpr (bary_pos _)) right
  exact r.pattern.link_trans ((t.component_iff (bary_pos 2) (bary_pos 2)).mp cross)
    (r.pattern.link_wall (i:=2) (l:=0) (by decide) (d,false))

end Ribbon

end GridGenus.Top

