import UpperLocal
/-!
A turn of one or two slots forces a square. In a two-slot turn the
skipped slot belongs to the third axis and stays missing throughout.
-/
namespace GridGenus.Upper
open Dir
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {A B C : Nat} {v p q : Point} {i j : Dir}

theorem shift_axis : ∀ b d, axis (shift b d) ≠ axis d := by decide
theorem two_shift_axis : ∀ b d, axis (shift b (shift b d)) ≠ axis d := by decide
theorem shift_inv : ∀ b d, shift (!b) (shift b d) = d := by decide

theorem go_comm (h : axis i ≠ axis j) (v : Point) :
    go i (go j v) = go j (go i v) := by
  cases i <;> cases j <;> first | rfl | exact False.elim (h rfl)

theorem stable (h : axis i ≠ axis j) (v : Point) :
    active A B C (go j v) i = active A B C v i := by
  cases i <;> cases j <;> first | rfl | exact False.elim (h rfl)

def Turn (A B C : Nat) (v : Point) (i j : Dir) : Prop :=
  j = shift (phase v) i ∨
  (active A B C v (shift (phase v) i) = false ∧ j = shift (phase v) (shift (phase v) i))

theorem apart (h : Turn A B C v i j) : axis i ≠ axis j := by
  rcases h with rfl | ⟨_,rfl⟩
  · exact Ne.symm (shift_axis _ _)
  · exact Ne.symm (two_shift_axis _ _)

theorem reverse_turn (h : Turn A B C v i j) (s : Step (go j v) v) :
    Turn A B C (go j v) j i := by
  unfold Turn
  rw [phase_step s]
  rcases h with rfl | ⟨hm,rfl⟩
  · exact .inl (shift_inv _ _).symm
  · right
    rw [shift_inv, shift_inv, stable (Ne.symm (shift_axis _ _))]
    exact ⟨hm,rfl⟩

theorem take_turn (h : Turn A B C v i j)
    (hi : active A B C v i = true) (hj : active A B C v j = true)
    (ei : go i v = p) (ej : go j v = q) : nxt A B C p v = q := by
  subst p q
  unfold nxt
  rw [identify hi]
  rcases h with rfl | ⟨hm,rfl⟩
  · simp [slot, hj]
  · simp [slot, hm, hj]

theorem turn_square (hv : Inside A B C v)
    (hi : active A B C v i = true) (hj : active A B C v j = true)
    (h : Turn A B C v i j) : Four A B C (go i v) v := by
  have a := apart h
  let u := go i v
  let w := go j v
  let r := go i w
  obtain ⟨hu,_,hui,eui⟩ := back hv hi
  obtain ⟨hw,sw,hwj,ewj⟩ := back hv hj
  have hwi : active A B C w i = true := (stable a v).trans hi
  have huj : active A B C u j = true := (stable a.symm v).trans hj
  have eur : go j u = r := go_comm a.symm v
  obtain ⟨hr,sr,hri,eri⟩ := back hw hwi
  obtain ⟨_,_,hrj,erj⟩ := back hu huj
  rw [eur] at hrj erj
  have h₁ : Turn A B C w j i := reverse_turn h sw
  have h₂ : Turn A B C r i j := reverse_turn h₁ sr
  have h₃ : Turn A B C u j i := by
    have ht := reverse_turn h₂ (back hr hrj).2.1
    rw [erj] at ht
    exact ht
  have n₁ : nxt A B C u v = w := take_turn h hi hj rfl rfl
  have n₂ : nxt A B C v w = r := take_turn h₁ hwj hwi ewj rfl
  have n₃ : nxt A B C w r = u := take_turn h₂ hri hrj eri erj
  have n₄ : nxt A B C r u = v := take_turn h₃ huj hui eur eui
  change Four A B C u v
  simp only [Four, advance, n₁, n₂, n₃, n₄]

theorem quick_square (hv : Inside A B C v) (hi : active A B C v i = true)
    (h : active A B C v (shift (phase v) i) = true ∨
      active A B C v (shift (phase v) (shift (phase v) i)) = true) :
    Four A B C (go i v) v := by
  cases h₁ : active A B C v (shift (phase v) i) with
  | true => exact turn_square hv hi h₁ (.inl rfl)
  | false =>
    have h₂ := h.resolve_left (by simp [h₁])
    exact turn_square hv hi h₂ (.inr ⟨h₁,rfl⟩)

end GridGenus.Upper

