import ThetaTri
/-!
Three parallel arms, with three marked slots on each of two orbits.
If the cyclic orders agree, after the first two swaps the last pair are
on distinct orbits. For opposite orders the last permutation has three
disjoint pairs in its marked restriction. Each unused left slot belongs
to the orbit of its own d or r, so they cannot all be on one orbit.
-/
namespace GridGenus.Thin
open List
set_option autoImplicit false
set_option grind.warning false
set_option maxHeartbeats 2000000

variable {L M : List Dart} {f g : Dart → Dart}

private theorem arm_orbit {l d r : Dart} (hv : Valid L g) (hr : r ∈ L)
    (h : l ∉ M) (hl : Gap f M l d ∨ Gap f M d l)
    (s : g r = f d) (off : ∀ z, z ∉ M → g z = f z) :
    orbit g l d ∨ orbit g l r := by
  rcases hl with hl|hl
  · exact .inl (hl.rewire (off _ h) off).orbit
  · exact .inr (orbit_symm hv hr (hl.rewire s off).orbit)

private theorem avoid_arms {x y a b d r : Dart} (hv : Valid L g)
    (hx : x ∈ L) (ha : orbit g x a) (hy : orbit g y d ∨ orbit g y r)
    (hab : Gap g M a b) (hba : Gap g M b a)
    (hd : d ∈ M) (hr : r ∈ M) (hne : d ≠ a ∧ d ≠ b ∧ r ≠ a ∧ r ≠ b) :
    ¬ orbit g x y := by
  intro eq
  have ay := orbit_trans (orbit_symm hv hx ha) eq
  obtain ⟨e₁,e₂,e₃,e₄⟩ := hne
  rcases hy with hy|hy
  · exact (gap_two hab hba hd (orbit_trans ay hy)).elim e₁ e₂
  · exact (gap_two hab hba hr (orbit_trans ay hy)).elim e₃ e₄

theorem theta {d₀ d₁ d₂ r₀ r₁ r₂ l₀ l₁ l₂ : Dart} (hv : Valid L f)
    (hnd : [d₀,d₁,d₂,r₀,r₁,r₂].Nodup) (hm : [d₀,d₁,d₂,r₀,r₁,r₂] ⊆ L)
    (hd₁ : orbit f d₀ d₁) (hd₂ : orbit f d₀ d₂)
    (hr₁ : orbit f r₀ r₁) (hr₂ : orbit f r₀ r₂) (hs : ¬orbit f d₀ r₀)
    (hl₀ : let M := [d₀,d₁,d₂,r₀,r₁,r₂];
            l₀ ∈ L ∧ l₀ ∉ M ∧ (Gap f M l₀ d₀ ∨ Gap f M d₀ l₀))
    (hl₁ : let M := [d₀,d₁,d₂,r₀,r₁,r₂];
            l₁ ∈ L ∧ l₁ ∉ M ∧ (Gap f M l₁ d₁ ∨ Gap f M d₁ l₁))
    (hl₂ : let M := [d₀,d₁,d₂,r₀,r₁,r₂];
            l₂ ∈ L ∧ l₂ ∉ M ∧ (Gap f M l₂ d₂ ∨ Gap f M d₂ l₂)) :
    let F := swapF (swapF f d₀ r₀) d₁ r₁
    let G := swapF F d₂ r₂
    ¬orbit F d₂ r₂ ∨ ¬(orbit G l₀ l₁ ∧ orbit G l₀ l₂) := by
  let M := [d₀,d₁,d₂,r₀,r₁,r₂]
  let G := allThree f d₀ r₀ d₁ r₁ d₂ r₂
  have md₀ : d₀ ∈ L := hm (by simp)
  have md₁ : d₁ ∈ L := hm (by simp)
  have md₂ : d₂ ∈ L := hm (by simp)
  have mr₀ : r₀ ∈ L := hm (by simp)
  have mr₁ : r₁ ∈ L := hm (by simp)
  have mr₂ : r₂ ∈ L := hm (by simp)
  have hg : Valid L G := valid_swap (valid_swap (valid_swap hv md₀ mr₀) md₁ mr₁) md₂ mr₂
  obtain ⟨u₀,u₁,u₂,v₀,v₁,_,off⟩ := first_two_images f hnd
  obtain ⟨e₀,e₁,e₂,s₀,s₁,s₂,out⟩ := all_three_images f hnd
  have a₀ := arm_orbit hg mr₀ hl₀.2.1 hl₀.2.2 s₀ out
  have a₁ := arm_orbit hg mr₁ hl₁.2.1 hl₁.2.2 s₁ out
  have a₂ := arm_orbit hg mr₂ hl₂.2.1 hl₂.2.2 s₂ out
  obtain ⟨t,u⟩ := two_triangles hv hnd hm hd₁ hd₂ hr₁ hr₂ hs
  simp at hnd
  rcases t with ⟨x,y,z⟩|⟨x,y,z⟩ <;> rcases u with ⟨i,j,k⟩|⟨i,j,k⟩
  · -- d₂ → d₀ → r₁ → d₂ before the last swap.
    left
    intro bad
    have e := gap_three (z.rewire u₂ off) (i.rewire u₀ off) (y.rewire v₁ off)
      (show r₂ ∈ M by simp [M]) bad
    grind
  · -- d₀ ↔ r₂ and r₀ ↔ d₁ after the last swap.
    right
    rintro ⟨h₁,h₂⟩
    rcases a₀ with ha|ha
    · exact avoid_arms hg hl₀.1 ha a₁ (i.rewire e₀ out) (z.rewire s₂ out)
        (by simp) (by simp) (by grind) h₁
    · exact avoid_arms hg hl₀.1 ha a₂ (x.rewire s₀ out)
        (k.rewire e₁ out)
        (by simp) (by simp) (by grind) h₂
  · -- d₀ ↔ r₁ and r₀ ↔ d₂ after the last swap.
    right
    rintro ⟨h₁,h₂⟩
    rcases a₀ with ha|ha
    · exact avoid_arms hg hl₀.1 ha a₂ (i.rewire e₀ out) (z.rewire s₁ out)
        (by simp) (by simp) (by grind) h₂
    · exact avoid_arms hg hl₀.1 ha a₁ (x.rewire s₀ out)
        (k.rewire e₂ out)
        (by simp) (by simp) (by grind) h₁
  · -- d₂ → d₁ → r₀ → d₂ before the last swap.
    left
    intro bad
    have e := gap_three (y.rewire u₂ off) (k.rewire u₁ off) (x.rewire v₀ off)
      (show r₂ ∈ M by simp [M]) bad
    grind

end GridGenus.Thin

