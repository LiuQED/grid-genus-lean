import ThetaGap
/-!
An orbit containing exactly three marked slots visits them in one
of the two cyclic orders. No list of the unmarked slots is needed.
-/
namespace GridGenus.Thin
open List
set_option autoImplicit false
set_option grind.warning false
set_option maxHeartbeats 1000000

variable {L M : List Dart} {f : Dart → Dart} {a b c : Dart}

def Triangle (f : Dart → Dart) (M : List Dart) (a b c : Dart) :=
  Gap f M a b ∧ Gap f M b c ∧ Gap f M c a

theorem first_triangle (hv : Valid L f) (ha : a ∈ L)
    (na : a ∈ M) (nb : b ∈ M) (nc : c ∈ M)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ob : orbit f a b) (oc : orbit f a c)
    (h : ∀ x, x ∈ M → orbit f a x → x = a ∨ x = b ∨ x = c) :
    Triangle f M a b c ∨ Triangle f M a c b := by
  have ba := orbit_symm hv ha ob
  have ca := orbit_symm hv ha oc
  obtain ⟨x,hx,nx,gx⟩ := first_gap nb ab ob
  obtain ⟨y,hy,ny,gy⟩ := first_gap na ab.symm ba
  obtain ⟨z,hz,nz,gz⟩ := first_gap na ac.symm ca
  have e₁ : x = b ∨ x = c := (h x hx gx.orbit).resolve_left nx.symm
  have e₂ : y = a ∨ y = c := by
    rcases h y hy (orbit_trans ob gy.orbit) with h|h|h
    · exact .inl h
    · exact False.elim (ny h.symm)
    · exact .inr h
  have e₃ : z = a ∨ z = b := by
    rcases h z hz (orbit_trans oc gz.orbit) with h|h|h
    · exact .inl h
    · exact .inr h
    · exact False.elim (nz h.symm)
  rcases e₁ with rfl | rfl
  · rcases e₂ with rfl | rfl
    · exact False.elim ((gap_two gx gy nc oc).elim ac.symm bc.symm)
    · rcases e₃ with rfl | rfl
      · exact .inl ⟨gx,gy,gz⟩
      · exact False.elim ((gap_two gy gz na ba).elim ab ac)
  · rcases e₃ with rfl | rfl
    · exact False.elim ((gap_two gx gz nb ob).elim ab.symm bc)
    · rcases e₂ with rfl | rfl
      · exact .inr ⟨gx,gz,gy⟩
      · exact False.elim ((gap_two gy gz na ba).elim ab ac)

variable {d₀ d₁ d₂ r₀ r₁ r₂ : Dart}

theorem two_triangles
    (hv : Valid L f) (hnd : [d₀,d₁,d₂,r₀,r₁,r₂].Nodup)
    (hm : [d₀,d₁,d₂,r₀,r₁,r₂] ⊆ L)
    (hd₁ : orbit f d₀ d₁) (hd₂ : orbit f d₀ d₂)
    (hr₁ : orbit f r₀ r₁) (hr₂ : orbit f r₀ r₂) (hs : ¬orbit f d₀ r₀) :
    let M := [d₀,d₁,d₂,r₀,r₁,r₂]
    (Triangle f M d₀ d₁ d₂ ∨ Triangle f M d₀ d₂ d₁) ∧
    (Triangle f M r₀ r₁ r₂ ∨ Triangle f M r₀ r₂ r₁) := by
  have hd : d₀ ∈ L := hm (by simp)
  have hr : r₀ ∈ L := hm (by simp)
  simp at hnd
  constructor
  · refine first_triangle hv hd (by simp) (by simp) (by simp)
      (by grind) (by grind) (by grind) hd₁ hd₂ ?_
    intro x hx ho
    simp only [mem_cons, not_mem_nil,or_false] at hx
    rcases hx with e | e | e | rfl | rfl | rfl
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr e)
    · exact False.elim (hs ho)
    · exact False.elim (hs (orbit_trans ho (orbit_symm hv hr hr₁)))
    · exact False.elim (hs (orbit_trans ho (orbit_symm hv hr hr₂)))
  · refine first_triangle hv hr (by simp) (by simp) (by simp)
      (by grind) (by grind) (by grind) hr₁ hr₂ ?_
    intro x hx ho
    simp only [mem_cons, not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | e | e | e
    · exact False.elim (hs (orbit_symm hv hr ho))
    · exact False.elim (hs (orbit_trans hd₁ (orbit_symm hv hr ho)))
    · exact False.elim (hs (orbit_trans hd₂ (orbit_symm hv hr ho)))
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr e)

def firstTwo (f : Dart → Dart) (d₀ r₀ d₁ r₁ : Dart) :=
  swapF (swapF f d₀ r₀) d₁ r₁

def allThree (f : Dart → Dart) (d₀ r₀ d₁ r₁ d₂ r₂ : Dart) :=
  swapF (firstTwo f d₀ r₀ d₁ r₁) d₂ r₂

theorem first_two_images (f : Dart → Dart) (hnd : [d₀,d₁,d₂,r₀,r₁,r₂].Nodup) :
    let F := firstTwo f d₀ r₀ d₁ r₁
    F d₀ = f r₀ ∧ F d₁ = f r₁ ∧ F d₂ = f d₂ ∧
    F r₀ = f d₀ ∧ F r₁ = f d₁ ∧ F r₂ = f r₂ ∧
    ∀ z, z ∉ [d₀,d₁,d₂,r₀,r₁,r₂] → F z = f z := by
  simp [firstTwo,swapF] at hnd ⊢
  grind

theorem all_three_images (f : Dart → Dart) (hnd : [d₀,d₁,d₂,r₀,r₁,r₂].Nodup) :
    let G := allThree f d₀ r₀ d₁ r₁ d₂ r₂
    G d₀ = f r₀ ∧ G d₁ = f r₁ ∧ G d₂ = f r₂ ∧
    G r₀ = f d₀ ∧ G r₁ = f d₁ ∧ G r₂ = f d₂ ∧
    ∀ z, z ∉ [d₀,d₁,d₂,r₀,r₁,r₂] → G z = f z := by
  simp [allThree,firstTwo,swapF] at hnd ⊢
  grind

end GridGenus.Thin

