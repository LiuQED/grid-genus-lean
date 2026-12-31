import Correspondence
import GridGraph
import Mathlib.Data.Set.Card

/-!
For a specified tiling, count actual corner points and connected
components of the complement of its graph. This is a result about each
marked decomposition, not yet invariance under changes of decomposition.
-/
noncomputable section
namespace GridGenus.Top
open GridGenus.Thin GridGenus.Surface Topology
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Tiling
variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
    {p : Pattern X} (t : Tiling p S)

def tips (i : Fin 3) : Set S := Set.range (fun a => t.tile (a,tip i))

def regions (i : Fin 3) : Set (Set S) :=
  (fun s => connectedComponentIn (t.frame i)ᶜ s) '' (t.frame i)ᶜ

def eulerEquation (g : ℕ) : Prop :=
  2*g + (t.tips 0).ncard + (t.regions 2).ncard = 2 + (t.tips 1).ncard

theorem tips_finite [Fintype X] (i : Fin 3) : (t.tips i).Finite := Set.finite_range _

theorem same_star [Fintype X] (i : Fin 3) (a b : X) :
    t.star i a = t.star i b ↔ p.link i a b := by
  refine ⟨?_,t.star_eq⟩
  intro eq
  have hb : t.tile (b,barycenter) ∈ t.star i b :=
    ⟨_,rfl,p.link_refl _ _,bary_pos i⟩
  exact t.overlap (by rw [eq]; exact hb) hb

end Tiling

namespace CellCount
variable {S D : Type} [TopologicalSpace S] [TopologicalSpace D] [Fintype D]
    {r : Ribbon D} (t : Tiling r.pattern S)

theorem tips_positive (i : Fin 3) :
    t.tips i = Set.range (fun d => t.tile ((d,true),tip i)) := by
  ext s
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨d,h⟩ := r.to_positive i x
    exact ⟨d,((t.tip_eq i x (d,true)).mpr h).symm⟩
  · rintro ⟨d,rfl⟩
    exact ⟨(d,true),rfl⟩

theorem regions_positive [T2Space S] [DiscreteTopology D] (i : Fin 3) :
    t.regions i = Set.range (fun d => t.star i (d,true)) := by
  ext U
  constructor
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨u,rfl⟩ := t.onto s
    obtain ⟨d,hd⟩ := r.to_positive i u.1
    exact ⟨d,(t.component_star ⟨u,rfl,r.pattern.link_symm hd,(t.outside i u).mp hs⟩).symm⟩
  · rintro ⟨d,rfl⟩
    let a := ((d,true),barycenter)
    exact ⟨t.tile a,(t.outside i a).mpr (bary_pos i),
      t.component_star ⟨a,rfl,r.pattern.link_refl _ _,bary_pos i⟩⟩

theorem regions_finite [T2Space S] [DiscreteTopology D] (i : Fin 3) :
    (t.regions i).Finite := by rw [regions_positive]; exact Set.finite_range _

/-- Exactly one point of the range for each orbit of the finite permutation. -/
theorem ncard_of_orbits {L : List Dart} {f : Dart → Dart} {Y : Type}
    (hv : Valid L f) (u : {x // x ∈ L} → Y)
    (he : ∀ d e, u d = u e ↔ orbit f d.val e.val) :
    (Set.range u).ncard = cycles L f := by
  obtain ⟨R,sep,cov⟩ := representatives hv
  have cnt := cycles_eq hv sep.sub sep.nd sep.sep cov
  have size : {x : Dart | x ∈ R}.ncard = R.length := by
    have e : {x : Dart | x ∈ R} = (R.toFinset : Set Dart) := by ext; simp
    rw [e,Set.ncard_coe_finset,List.toFinset_card_of_nodup sep.nd]
  rw [cnt,← size]
  symm
  refine Set.ncard_congr (fun x hx => u ⟨x,sep.sub hx⟩) ?_ ?_ ?_
  · exact fun x hx => ⟨⟨x,sep.sub hx⟩,rfl⟩
  · intro x y hx hy eq
    exact sep.sep x hx y hy ((he _ _).mp eq)
  · rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy,o⟩ := cov x.val x.property
    exact ⟨y,hy,(he _ _).mpr o⟩

theorem rev_valid {L : List Dart} (hn : L.Nodup) (rev : ∀ d ∈ L, d.swap ∈ L) :
    Valid L Prod.swap := by
  refine ⟨self_perm (ndmap hn ?_) (by simp) ?_,hn⟩
  · exact fun _ _ _ _ h => Prod.swap_inj.mp h
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hd
    exact rev _ hx

private theorem rev_pair {x y : Dart} (h : orbit Prod.swap x y) :
    x = y ∨ x.swap = y := by
  obtain ⟨n,rfl⟩ := h
  induction n with
  | zero => exact .inl rfl
  | succ n ih =>
    rw [Upper.iterate]
    rcases ih with u|u
    · exact .inr (congrArg Prod.swap u)
    · exact .inl ((Prod.swap_swap x).symm.trans (congrArg Prod.swap u))

theorem rev_count {L : List Dart} (hv : Valid L Prod.swap) (ne : ∀ d ∈ L, d.swap ≠ d) :
    2 * cycles L Prod.swap = L.length := by
  obtain ⟨R,sep,cov⟩ := representatives hv
  have off : ∀ d ∈ R, d.swap ∉ R :=
    fun d h k => ne d (sep.sub h) (sep.sep d h _ k (orbit_step ..)).symm
  have nd : (slots R).Nodup := by
    refine ndflat sep.nd ?_ ?_
    · intro d hd; simp [Ne.symm (ne d (sep.sub hd))]
    · intro x hx y hy z hz hz'
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz hz'
      rcases hz with rfl|rfl <;> rcases hz' with e|e
      · exact e
      · exact False.elim (off y hy (e ▸ hx))
      · exact False.elim (off x hx (e.symm ▸ hy))
      · exact Prod.swap_inj.mp e
  have p : (slots R).Perm L := by
    apply same_list nd hv.2
    intro x
    constructor
    · intro hx
      obtain ⟨a,ha,he⟩ := List.mem_flatMap.mp hx
      simp at he
      rcases he with rfl|rfl
      · exact sep.sub ha
      · exact valid_mem hv (sep.sub ha)
    · intro hx
      obtain ⟨a,ha,ho⟩ := cov x hx
      exact List.mem_flatMap.mpr ⟨a,ha,by rcases rev_pair ho with rfl|rfl <;> simp⟩
  rw [cycles_eq hv sep.sub sep.nd sep.sep cov,← slots_length,p.length_eq]

end CellCount

variable {A B C : ℕ} {es : List Dart} {f : Dart → Dart}
    {S : Type} [TopologicalSpace S] (h : Carries A B C es f)
    (t : Tiling (flagRibbon h).pattern S)

theorem vertex_count : (t.tips 0).ncard = cycles (flags A B C es) f := by
  rw [CellCount.tips_positive]
  apply CellCount.ncard_of_orbits h.valid
  intro d e
  exact (t.tip_eq 0 _ _).trans (flag_link_zero h d e)

theorem edge_count (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C) :
    (t.tips 1).ncard = edges A B C + es.length := by
  have hv := CellCount.rev_valid h.valid.2 (fun _ hd => (h.reversal hd).1)
  have count := CellCount.rev_count hv (fun _ hd => (h.reversal hd).2)
  rw [flags,List.length_append,dart_count ha hb hc,slots_length] at count
  rw [CellCount.tips_positive, CellCount.ncard_of_orbits hv _ (fun d e =>
    (t.tip_eq 1 _ _).trans (flag_link_one h d e))]
  unfold flags
  omega

variable [T2Space S]

theorem face_count : (t.regions 2).ncard = cycles (flags A B C es) (facePerm f) := by
  have v := CellCount.rev_valid h.valid.2 (fun _ hd => (h.reversal hd).1)
  have m := (v.1.map f).trans h.valid.1
  rw [List.map_map] at m
  have vf : Valid (flags A B C es) (facePerm f) := ⟨m,h.valid.2⟩
  rw [CellCount.regions_positive]
  apply CellCount.ncard_of_orbits vf
  intro d e
  exact (t.same_star 2 _ _).trans (flag_link_two h d e)

theorem tiling_euler_iff (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C) (g : ℕ) :
    t.eulerEquation g ↔ 2*g + cycles (flags A B C es) f +
        cycles (flags A B C es) (facePerm f) = 2 + edges A B C + es.length := by
  rw [Tiling.eulerEquation, vertex_count h t, face_count h t, edge_count h t ha hb hc,
    Nat.add_assoc 2 (edges A B C)]

end GridGenus.Top
end

