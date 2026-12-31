import UpperSquare
/-!
All darts in both directions are in four-step faces, with at most one
exceptional dart per undirected edge on the outside rim.
-/
namespace GridGenus.Upper
open Dir
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {A B C : Nat} {v p : Point} {i : Dir} {b : Bool}

theorem long_turn_on_rim (hv : Inside A B C v) (hi : active A B C v i = true)
    (h₁ : active A B C v (shift b i) = false)
    (h₂ : active A B C v (shift b (shift b i)) = false) : Rim A B C (go i v) v := by
  have s := (back hv hi).2.1
  cases b <;> cases i <;>
    simp only [shift,active,p_missing hv.1,p_missing hv.2.1,p_missing hv.2.2,
       n_missing hv.1,n_missing hv.2.1,n_missing hv.2.2] at h₁ h₂ <;>
    simp [Step,close,go,Rim,Border] at s ⊢ <;>
    first | exact ⟨by omega, .inl ⟨h₁,h₂⟩⟩ | exact ⟨by omega, .inr ⟨h₁,h₂⟩⟩ |
      exact ⟨by omega, .inl ⟨h₂,h₁⟩⟩ | exact ⟨by omega, .inr ⟨h₂,h₁⟩⟩

theorem opposite_slot (hA : 2 ≤ A) (hB : 2 ≤ B) (hC : 2 ≤ C)
    (hv : Inside A B C v) (h₂ : active A B C v (shift b (shift b i)) = false) :
    active A B C v (shift (!b) i) = true := by
  have hx := at_least_one hA hv.1
  have hy := at_least_one hB hv.2.1
  have hz := at_least_one hC hv.2.2
  cases b <;> cases i <;> simp only [shift,active,Bool.not_false,Bool.not_true] at h₂ ⊢ <;>
    simp [h₂] at hx hy hz <;> assumption

theorem short_or_rim (hA : 2 ≤ A) (hB : 2 ≤ B) (hC : 2 ≤ C)
    (hp : Inside A B C p) (hv : Inside A B C v) (s : Step p v) :
    Four A B C p v ∨ (Rim A B C p v ∧ Four A B C v p) := by
  obtain ⟨hi,ei⟩ := decode hp hv s
  let i := idx p v
  by_cases quick : active A B C v (shift (phase v) i) = true ∨
      active A B C v (shift (phase v) (shift (phase v) i)) = true
  · left
    have h := quick_square hv hi quick
    rw [ei] at h
    exact h
  · right
    simp only [not_or,Bool.not_eq_true] at quick
    obtain ⟨h₁,h₂⟩ := quick
    have rim := long_turn_on_rim hv hi h₁ h₂
    rw [ei] at rim
    refine ⟨rim,?_⟩
    obtain ⟨_,_,hi',ei'⟩ := back hv hi
    rw [ei] at hi' ei'
    have h₃ : active A B C p (shift (phase p) i) = true := by
      rw [phase_step s]
      have h := stable (A:=A) (B:=B) (C:=C) (shift_axis (!(phase v)) i) v
      change active A B C (go (idx p v) v) _ = _ at h
      rw [ei] at h
      exact h.trans (opposite_slot hA hB hC hv h₂)
    have h := quick_square hp hi' (.inl h₃)
    rw [ei'] at h
    exact h

end GridGenus.Upper

