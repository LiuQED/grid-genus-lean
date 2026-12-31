import Theta
/-!
Count merges for a block with three edges to the old part. The old
endpoints can lie in arbitrary orbits. All we use is a cut invariant
before those edges are activated.
-/
namespace GridGenus.Thin
open List
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {L : List Dart} {f : Dart → Dart} {a b x y : Dart} {P : Dart → Prop}

private theorem inside_orbit (hv : Valid L f) (ha : a ∈ L)
    (inv : ∀ x ∈ L, P (f x) ↔ P x) (pa : P a) (ho : orbit f a b) : P b := by
  obtain ⟨n,rfl⟩ := ho
  induction n with
  | zero => exact pa
  | succ n ih =>
    exact (inv _ (orbit_mem hv ha ⟨n,rfl⟩)).mpr ih

private theorem swap_inside (inv : ∀ x ∈ L, P (f x) ↔ P x)
    (ha : a ∈ L) (hb : b ∈ L) (pa : P a) (pb : P b) :
    ∀ x ∈ L, P (swapF f a b x) ↔ P x := by
  intro x hx
  unfold swapF
  split
  · subst x; exact iff_of_true ((inv b hb).mpr pb) pa
  · split
    · subst x; exact iff_of_true ((inv a ha).mpr pa) pb
    · exact inv x hx

/-- An orbit which misses both swapped slots is unchanged. -/
private theorem miss_swap (ha : ¬orbit f x a) (hb : ¬orbit f x b)
    (h : orbit (swapF f a b) x y) : orbit f x y := by
  obtain ⟨n,rfl⟩ := h
  induction n with
  | zero => exact orbit_refl ..
  | succ n ih =>
    rw [Upper.iterate]
    generalize Upper.iterate (swapF f a b) n x = z at ih ⊢
    have ne : z ≠ a := fun e => ha (e ▸ ih)
    have nf : z ≠ b := fun e => hb (e ▸ ih)
    rw [swapF, if_neg ne, if_neg nf]
    exact orbit_trans ih (orbit_step f z)

private theorem left_alternative {l₀ l₁ l₂ w₀ w₁ w₂ : Dart} (hv : Valid L f)
    (ml₁ : l₁ ∈ L) (ml₂ : l₂ ∈ L)
    (inv : ∀ x ∈ L, P (f x) ↔ P x)
    (hl : P l₀ ∧ P l₁ ∧ P l₂) (hw : ¬P w₀ ∧ ¬P w₁ ∧ ¬P w₂)
    (h : ¬ (orbit f l₀ l₁ ∧ orbit f l₀ l₂)) :
    ¬ orbit (swapF f l₀ w₀) l₁ w₁ ∨
    ¬ orbit (swapF (swapF f l₀ w₀) l₁ w₁) l₂ w₂ := by
  by_cases h₁ : orbit f l₀ l₁
  · right
    have na : ¬orbit f l₂ l₀ := fun e => h ⟨h₁,orbit_symm hv ml₂ e⟩
    have nb : ¬orbit f l₂ l₁ := fun e => h ⟨h₁,orbit_trans h₁ (orbit_symm hv ml₂ e)⟩
    have nw : ¬orbit f l₂ w₀ := fun e => hw.1 (inside_orbit hv ml₂ inv hl.2.2 e)
    have ja : ¬orbit (swapF f l₀ w₀) l₂ l₁ := fun e => nb (miss_swap na nw e)
    have jb : ¬orbit (swapF f l₀ w₀) l₂ w₁ := fun e =>
      hw.2.1 (inside_orbit hv ml₂ inv hl.2.2 (miss_swap na nw e))
    intro e
    exact hw.2.2 (inside_orbit hv ml₂ inv hl.2.2 (miss_swap na nw (miss_swap ja jb e)))
  · left
    have na : ¬orbit f l₁ l₀ := fun e => h₁ (orbit_symm hv ml₁ e)
    have nw : ¬orbit f l₁ w₀ := fun e => hw.1 (inside_orbit hv ml₁ inv hl.2.1 e)
    intro e
    exact hw.2.1 (inside_orbit hv ml₁ inv hl.2.1 (miss_swap na nw e))

theorem theta_count {d₀ d₁ d₂ r₀ r₁ r₂ l₀ l₁ l₂ w₀ w₁ w₂ : Dart} (hv : Valid L f)
    (hnd : [d₀,d₁,d₂,r₀,r₁,r₂].Nodup) (hm : [d₀,d₁,d₂,r₀,r₁,r₂] ⊆ L)
    (hd₁ : orbit f d₀ d₁) (hd₂ : orbit f d₀ d₂)
    (hr₁ : orbit f r₀ r₁) (hr₂ : orbit f r₀ r₂) (hs : ¬orbit f d₀ r₀)
    (hl₀ : let M := [d₀,d₁,d₂,r₀,r₁,r₂];
            l₀ ∈ L ∧ l₀ ∉ M ∧ (Gap f M l₀ d₀ ∨ Gap f M d₀ l₀))
    (hl₁ : let M := [d₀,d₁,d₂,r₀,r₁,r₂];
            l₁ ∈ L ∧ l₁ ∉ M ∧ (Gap f M l₁ d₁ ∨ Gap f M d₁ l₁))
    (hl₂ : let M := [d₀,d₁,d₂,r₀,r₁,r₂];
            l₂ ∈ L ∧ l₂ ∉ M ∧ (Gap f M l₂ d₂ ∨ Gap f M d₂ l₂))
    (hs₀ : w₀ ∈ L) (hs₁ : w₁ ∈ L) (hs₂ : w₂ ∈ L)
    (P : Dart → Prop) (inv : ∀ x ∈ L, P (f x) ↔ P x)
    (hd : P d₀) (hr : P r₀)
    (hl : P l₀ ∧ P l₁ ∧ P l₂) (hw : ¬P w₀ ∧ ¬P w₁ ∧ ¬P w₂) :
    let G := swapF (swapF (swapF f d₀ r₀) d₁ r₁) d₂ r₂
    cycles L (swapF (swapF (swapF G l₀ w₀) l₁ w₁) l₂ w₂) ≤ cycles L f := by
  have md₀ : d₀ ∈ L := hm (by simp)
  have md₁ : d₁ ∈ L := hm (by simp)
  have md₂ : d₂ ∈ L := hm (by simp)
  have mr₀ : r₀ ∈ L := hm (by simp)
  have mr₁ : r₁ ∈ L := hm (by simp)
  have mr₂ : r₂ ∈ L := hm (by simp)
  have v₁ := valid_swap hv md₀ mr₀
  have v₂ := valid_swap v₁ md₁ mr₁
  have v₃ := valid_swap v₂ md₂ mr₂
  have v₄ := valid_swap v₃ hl₀.1 hs₀
  have v₅ := valid_swap v₄ hl₁.1 hs₁
  have p₁ := swap_inside inv md₀ mr₀ hd hr
  have p₂ := swap_inside p₁ md₁ mr₁
    (inside_orbit hv md₀ inv hd hd₁) (inside_orbit hv mr₀ inv hr hr₁)
  have p₃ := swap_inside p₂ md₂ mr₂
    (inside_orbit hv md₀ inv hd hd₂) (inside_orbit hv mr₀ inv hr hr₂)
  have c₁ := cycles_merge hv md₀ mr₀ hs
  have c₂ := cycles_swap_le v₁ md₁ mr₁
  have c₃ := cycles_swap_le v₂ md₂ mr₂
  have c₄ := cycles_merge v₃ hl₀.1 hs₀ (fun e => hw.1 (inside_orbit v₃ hl₀.1 p₃ hl.1 e))
  have c₅ := cycles_swap_le v₄ hl₁.1 hs₁
  have c₆ := cycles_swap_le v₅ hl₂.1 hs₂
  rcases theta hv hnd hm hd₁ hd₂ hr₁ hr₂ hs hl₀ hl₁ hl₂ with e|e
  · have merge := cycles_merge v₂ md₂ mr₂ e
    omega
  · rcases left_alternative v₃ hl₁.1 hl₂.1 p₃ hl hw e with e|e
    · have merge := cycles_merge v₄ hl₁.1 hs₁ e
      omega
    · have merge := cycles_merge v₅ hl₂.1 hs₂ e
      omega

end GridGenus.Thin

