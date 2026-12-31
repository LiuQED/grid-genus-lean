import BlockCost
import Strips
import FaceCycles
namespace GridGenus
open List
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {α β : Type} {A B C : Nat}

namespace Thin
variable {L : List Dart} {f : Dart → Dart} {es : List Dart} {R : Rotation A B C}

def Held (A B C : Nat) (vs : List Point) (es : List Dart) :=
  (slots es).Nodup ∧ slots es ⊆ darts A B C ∧
    ∀ d ∈ slots es, d.1 ∈ vs ∧ d.2 ∈ vs

variable {vs : List Point} {k : Nat}

theorem free_of_held (R : Rotation A B C) (h : Held A B C vs es)
    {p : Point} (hp : p ∉ vs) : clean R (turn (vert R) es) p := by
  intro d e
  apply turn_off
  intro hd
  exact hp (e ▸ (h.2.2 d hd).2)

theorem build_cost (R : Rotation A B C) (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C)
    (h : Build k vs) (hi : ∀ p ∈ vs, inside A B C p) :
    ∃ es, Held A B C vs es ∧
      cycles (darts A B C) (turn (vert R) es) + 2*vs.length + 2*k ≤
        (points A B C).length + es.length + 2 := by
  induction h with
  | root p =>
    refine ⟨[],⟨by simp [slots],by simp [slots],by simp [slots]⟩,?_⟩
    simp [turn,vertex_cycles R ha hb hc]
  | @twig p v vs k h hv hp st ih =>
    obtain ⟨es,old,cost⟩ := ih (fun x hx => hi x (mem_cons_of_mem _ hx))
    have vp := hi p (by simp)
    have vv := hi v (by simp [hv])
    have h₁ := mem_darts.mpr ⟨vp,vv,st⟩
    have h₂ := mem_darts.mpr ⟨vv,vp,step_rev st⟩
    have e : p ≠ v := by intro eq; subst p; contradiction
    have valid := turn_valid (vertex_valid R) old.2.1
    have sep : ¬orbit (turn (vert R) es) (v,p) (p,v) := by
      rw [at_clean h₂ h₁ (free_of_held R old hp)]
      exact e
    have c := cycles_merge valid h₂ h₁ sep
    refine ⟨es ++ [(v,p)], ?_, ?_⟩
    · unfold Held
      rw [slots_cat]
      change (slots es ++ [(v,p),(p,v)]).Nodup ∧
        slots es ++ [(v,p),(p,v)] ⊆ darts A B C ∧ _
      refine ⟨ndcat old.1 (by simp [e,Ne.symm e]) ?_,?_,?_⟩
      · intro x hx hx'
        have info := old.2.2 x hx
        simp at hx'
        rcases hx' with rfl|rfl
        · exact hp info.2
        · exact hp info.1
      · intro d hd
        rcases mem_append.mp hd with h'|h'
        · exact old.2.1 h'
        · simp at h'; rcases h' with rfl|rfl <;> assumption
      · intro d hd
        rcases mem_append.mp hd with h'|h'
        · have h'' := old.2.2 d h'
          simp [h''.1,h''.2]
        · change d ∈ [(v,p),(p,v)] at h'
          simp at h'; rcases h' with rfl|rfl <;> simp [hv]
    · rw [turn_cat, length_append,length_singleton,length_cons]
      change cycles (darts A B C) (swapF (turn (vert R) es) (v,p) (p,v)) + _ + _ ≤ _
      omega
  | @block k vs b h ho ih =>
    obtain ⟨es,old,cost⟩ := ih (fun x hx => hi x (mem_append.mpr (.inr hx)))
    obtain ⟨nd,sub,mem⟩ := links_ok ho hi
    have avoid : ∀ p ∈ b.fresh, p ∉ vs :=
      fun p hp h' => (pairwise_append.mp ho.1).2.2 p hp p h' rfl
    have free := fun p hp => free_of_held R old (avoid p hp)
    have inv : ∀ P : List Point, P ⊆ b.fresh →
        ∀ x, (turn (vert R) es x).2 ∈ P ↔ x.2 ∈ P := by
      intro P sub' x
      by_cases hx : x ∈ slots es
      · rw [turn_on old.1 hx]
        have i := old.2.2 x hx
        exact iff_of_false (fun h' => avoid x.1 (sub' h') i.1) (fun h' => avoid x.2 (sub' h') i.2)
      · rw [turn_off hx]; rfl
    have c := block_cost ho (turn_valid (vertex_valid R) old.2.1) free inv sub
    refine ⟨es ++ b.links, ?_, ?_⟩
    · unfold Held
      rw [slots_cat]
      refine ⟨ndcat old.1 nd ?_,?_,?_⟩
      · intro d hd h'
        have info := old.2.2 d hd
        rcases (mem d h').2.2 with k|k
        · exact avoid _ k info.1
        · exact avoid _ k info.2
      · intro d hd; exact (mem_append.mp hd).elim (fun h => old.2.1 h) (fun h => sub h)
      · intro d hd
        rcases mem_append.mp hd with h'|h'
        · exact ⟨mem_append.mpr (.inr (old.2.2 d h').1),mem_append.mpr (.inr (old.2.2 d h').2)⟩
        · exact ⟨(mem d h').1,(mem d h').2.1⟩
    · rw [turn_cat,length_append,length_append]
      have e : b.links.length = 12 := rfl
      have z : b.fresh.length = 8 := rfl
      omega

theorem points_len (A B C : Nat) : (points A B C).length = A*B*C := by
  have h := box_product A B C (fun _ => 1) (fun _ => 1) (fun _ => 1)
  simpa [sum_const] using h

theorem thin_bound {a b : Nat} {R : Rotation (2*a+1) (2*b+1) 2} {fs : List (List Corner)}
    (hf : Faces R fs) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    2*(a*b) + (2*a+1)*(2*b+1)*2 + fs.length ≤ 2 + edges (2*a+1) (2*b+1) 2 := by
  obtain ⟨vs,build,perm⟩ := strips a b ha hb
  have hi : ∀ p ∈ vs, inside (2*a+1) (2*b+1) 2 p := fun _ hp => mem_points.mp (perm.subset hp)
  obtain ⟨es,held,bound⟩ := build_cost R (by omega) (by omega) (by decide) build hi
  have sat := saturation R es held.2.1 held.1 (by omega) (by omega) (by decide)
  change cycles (darts (2*a+1) (2*b+1) 2) (full R) + es.length ≤ _ at sat
  rw [faces_cycles hf (faces_valid hf)] at sat
  rw [perm.length_eq, points_len] at bound
  omega

end Thin

end GridGenus

