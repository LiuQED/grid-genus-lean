import GeometricInput

noncomputable section
open Set Topology Function
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 800000

section

namespace Ribbon
variable {D E S T : Type} [TopologicalSpace D] [TopologicalSpace E]
  [Fintype D] [Fintype E] [DiscreteTopology D] [DiscreteTopology E]
  [TopologicalSpace S] [TopologicalSpace T] [T2Space S] [T2Space T]
  {r : Ribbon D} {s : Ribbon E} (t : Tiling r.pattern S) (u : Tiling s.pattern T)

def reindex (b : D ≃ E) : (D × Bool) ≃ (E × Bool) := b.prodCongr (Equiv.refl _)

/-- Conjugacy of both dart permutations, allowing a change of names. -/
def intertwines (r : Ribbon D) (s : Ribbon E) (b : D ≃ E) : Prop :=
  (∀ d, b (r.turn d) = s.turn (b d)) ∧ (∀ d, b (r.rev d) = s.rev (b d))

omit [TopologicalSpace D] [TopologicalSpace E] [Fintype D] [Fintype E]
  [DiscreteTopology D] [DiscreteTopology E] in
theorem rename_wall {b : D ≃ E} (h : r.intertwines s b) (l : Fin 3) (x : D × Bool) :
    reindex b (r.pattern.wall l x) = s.pattern.wall l (reindex b x) := by
  obtain ⟨d,c⟩ := x
  fin_cases l
  · exact Prod.ext (h.2 d) rfl
  · cases c
    · exact Prod.ext (h.1 d) rfl
    · have e := h.1 (r.turn.symm d)
      rw [Equiv.apply_symm_apply] at e
      exact Prod.ext (s.turn.eq_symm_apply.mpr e.symm) rfl
  · rfl

omit [TopologicalSpace D] [TopologicalSpace E] [Fintype D] [Fintype E]
  [DiscreteTopology D] [DiscreteTopology E] in
theorem rename_tied {b : D ≃ E} (h : r.intertwines s b) (v : Tri) (x y : D × Bool) :
    r.pattern.Tied v x y → s.pattern.Tied v (reindex b x) (reindex b y) := by
  intro path
  induction path with
  | refl => exact .refl
  | tail _ edge ih =>
    obtain ⟨l,hl,rfl⟩ := edge
    exact .tail ih ⟨l,hl,(rename_wall h _ _).symm⟩

omit [TopologicalSpace D] [TopologicalSpace E] [Fintype D] [Fintype E]
  [DiscreteTopology D] [DiscreteTopology E] in
theorem rename_back {b : D ≃ E} (h : r.intertwines s b) : s.intertwines r b.symm := by
  constructor
  · intro d
    apply b.injective
    rw [Equiv.apply_symm_apply,h.1,Equiv.apply_symm_apply]
  · intro d
    apply b.injective
    rw [Equiv.apply_symm_apply,h.2,Equiv.apply_symm_apply]

def pull {b : D ≃ E} (h : r.intertwines s b) : Tiling r.pattern T where
  tile z := u.tile (reindex b z.1,z.2)
  cont := u.cont.comp
    ((continuous_of_discreteTopology (f := reindex b) |>.comp continuous_fst).prodMk continuous_snd)
  onto := by
    intro y
    obtain ⟨⟨x,v⟩,rfl⟩ := u.onto y
    obtain ⟨a,rfl⟩ := (reindex b).surjective x
    exact ⟨(a,v),rfl⟩
  seams := by
    intro x y
    rw [u.seams]
    refine and_congr_right fun _ => ⟨fun ht => ?_,rename_tied h _ _ _⟩
    have he := rename_tied (rename_back h) _ _ _ ht
    change r.pattern.Tied x.2 ((reindex b).symm (reindex b x.1))
      ((reindex b).symm (reindex b y.1)) at he
    simpa only [Equiv.symm_apply_apply] using he

omit [DiscreteTopology E] in
/-- A change of labels is realized by an actual homeomorphism of the
marked surfaces precisely when it conjugates rotation and reversal. -/
theorem classification (b : D ≃ E) :
    (∃ k : S ≃ₜ T, ∀ x v, k (t.tile (x,v)) = u.tile (reindex b x,v)) ↔
      r.intertwines s b := by
  constructor
  · rintro ⟨k,hk⟩
    have side (l : Fin 3) (x : D × Bool) :
        reindex b (r.pattern.wall l x) = s.pattern.wall l (reindex b x) := by
      have e : u.tile (reindex b x,midpoint l) =
          u.tile (reindex b (r.pattern.wall l x),midpoint l) := by
        rw [← hk,← hk,k.injective.eq_iff,t.wall_eq]
        exact .inr rfl
      rcases (u.wall_eq _ _ _).mp e with h|h
      · exact (r.pattern.wall_ne l x ((reindex b).injective h).symm).elim
      · exact h.symm
    exact ⟨fun d => congrArg Prod.fst (side 1 (d,false)),
      fun d => congrArg Prod.fst (side 0 (d,true))⟩
  · intro h
    obtain ⟨k,hk⟩ := (rotation_unique t (pull u h)).mpr rfl
    exact ⟨k,fun x v => hk (x,v)⟩

end Ribbon

end

end GridGenus.Top

