import Activate

/-!
Every exchange of distinct darts changes the cycle count by exactly one.
Activating each edge exactly once then gives the parity of the Euler count.
-/

namespace GridGenus.Thin
open List Upper
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {L : List Dart} {f : Dart → Dart} {a b : Dart} {A B C : Nat}

/-- A path to b which avoids a, including the initial point. -/
private inductive Before (f : Dart → Dart) (a b : Dart) : Dart → Prop where
  | stop : Before f a b b
  | step {x : Dart} : x ≠ a → Before f a b (f x) → Before f a b x

private theorem before_ne {x : Dart} (hne : a ≠ b) (h : Before f a b x) : x ≠ a := by
  cases h with
  | stop => exact Ne.symm hne
  | step e _ => exact e

/-- Cut the path immediately after the last visit to a, if it has one. -/
private theorem suffix {x : Dart} (h : orbit f x b) :
    Before f a b x ∨ Before f a b (f a) := by
  obtain ⟨n,he⟩ := h
  induction n generalizing x with
  | zero =>
    change x = b at he
    subst x
    exact Or.inl .stop
  | succ n ih =>
    rw [iter_start] at he
    rcases ih he with e | e
    · by_cases ha : x = a
      · subst x; exact Or.inr e
      · exact Or.inl (.step ha e)
    · exact Or.inr e

/-- After an exchange on one cycle, the arc from f(a) to b closes on itself.
No forward iterate starting on this arc can reach a. -/
theorem orbit_split (hv : Valid L f) (ha : a ∈ L) (hb : b ∈ L) (hne : a ≠ b)
    (hab : orbit f a b) : ¬ orbit (swapF f a b) a b := by
  have arc : Before f a b (f a) := (suffix (a := a) hab).resolve_left
    (fun h => before_ne hne h rfl)
  have inv : ∀ x, Before f a b x → Before f a b (swapF f a b x) := by
    intro x hx
    by_cases e : x = b
    · subst x
      simpa [swapF,Ne.symm hne] using arc
    cases hx with
    | stop => contradiction
    | step h h' => simpa [swapF,h,e] using h'
  intro h
  obtain ⟨n,hn⟩ := orbit_symm (valid_swap hv ha hb) ha h
  have stuck : ∀ k, Before f a b (iterate (swapF f a b) k b) := by
    intro k
    induction k with
    | zero => exact .stop
    | succ k ih => exact inv _ ih
  exact before_ne hne (stuck n) hn

theorem swap_twice (f : Dart → Dart) (a b : Dart) :
    swapF (swapF f a b) a b = f := by
  funext x
  by_cases e : x = a
  · subst x
    by_cases h : b = a <;> simp [swapF,h]
  by_cases e' : x = b
  · subst x
    simp [swapF,e]
  simp [swapF,e,e']

theorem cycles_change (hv : Valid L f) (ha : a ∈ L) (hb : b ∈ L) (hne : a ≠ b) :
    cycles L (swapF f a b) = cycles L f + 1 ∨
      cycles L (swapF f a b) + 1 = cycles L f := by
  have hs := valid_swap hv ha hb
  by_cases h : orbit f a b
  · have bound := cycles_swap_le hv ha hb
    have rev := cycles_merge hs ha hb (orbit_split hv ha hb hne h)
    rw [swap_twice] at rev
    omega
  · have bound := cycles_merge hv ha hb h
    have rev := cycles_swap_le hs ha hb
    rw [swap_twice] at rev
    omega

theorem turn_parity {es : List Dart} (hv : Valid L f) (hs : slots es ⊆ L)
    (hn : (slots es).Nodup) :
    cycles L (turn f es) % 2 = (cycles L f + es.length) % 2 := by
  induction es generalizing f with
  | nil => rfl
  | cons d es ih =>
    have hd := hs (show d ∈ slots (d::es) by simp [slots_cons])
    have hr := hs (show d.swap ∈ slots (d::es) by simp [slots_cons])
    have sub : slots es ⊆ L := fun _ h => hs (by simp [slots_cons,h])
    simp only [slots_cons,nodup_cons,mem_cons,not_or] at hn
    have step := cycles_change hv hd hr hn.1.1
    rw [turn_cons,ih (valid_swap hv hd hr) sub hn.2.2,length_cons]
    omega

/-- Orient every edge from its even-coloured end. -/
private def half (A B C : Nat) := (darts A B C).filter (fun d => phase d.1)

private theorem rev_phase {d : Dart} (hd : d ∈ darts A B C) :
    phase d.swap.1 = !phase d.1 := by
  obtain ⟨p,v⟩ := d
  exact phase_step (GridGenus.step_rev (mem_darts.mp hd).2.2)

private theorem no_reverse {d : Dart} (hd : d ∈ half A B C) : d.swap ∉ half A B C := by
  obtain ⟨hm,he⟩ := mem_filter.mp hd
  intro h
  have eq := (mem_filter.mp h).2
  change phase d.swap.1 = true at eq
  change phase d.1 = true at he
  rw [rev_phase hm,he] at eq
  contradiction

private theorem half_perm (A B C : Nat) : (slots (half A B C)).Perm (darts A B C) := by
  have hn : (half A B C).Nodup := Pairwise.filter _ (nd_darts ..)
  have nd : (slots (half A B C)).Nodup := by
    refine ndflat hn ?_ ?_
    · intro d hd
      have ne : d ≠ d.swap := fun eq => no_reverse hd (eq ▸ hd)
      simp [ne]
    · intro x hx y hy z hz hz'
      simp only [mem_cons,not_mem_nil,or_false] at hz hz'
      rcases hz with rfl | rfl
      · rcases hz' with eq | eq
        · exact eq
        · exact False.elim (no_reverse hy (eq ▸ hx))
      · rcases hz' with eq | eq
        · exact False.elim (no_reverse hx (eq.symm ▸ hy))
        · exact Prod.swap_inj.mp eq
  apply same_list nd (nd_darts ..)
  intro d
  constructor
  · intro hd
    obtain ⟨x,hx,he⟩ := mem_flatMap.mp hd
    have hm := (mem_filter.mp hx).1
    simp only [mem_cons,not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · exact hm
    · exact (rev_perm A B C).subset (mem_map_of_mem hm)
  · intro hd
    by_cases h : phase d.1 = true
    · exact mem_flatMap.mpr ⟨d,mem_filter.mpr ⟨hd,h⟩,by simp⟩
    · have hr : d.swap ∈ darts A B C := (rev_perm A B C).subset (mem_map_of_mem hd)
      have he : phase d.swap.1 = true := by rw [rev_phase hd]; simp_all
      exact mem_flatMap.mpr ⟨d.swap,mem_filter.mpr ⟨hr,he⟩,by simp⟩

theorem euler_parity (R : Rotation A B C) (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C) :
    (cycles (darts A B C) (fun d => vert R d.swap) + (points A B C).length) % 2 =
      edges A B C % 2 := by
  have hp := half_perm A B C
  have nd := hp.nodup_iff.mpr (nd_darts ..)
  have len := hp.length_eq
  rw [slots_length,dart_count ha hb hc] at len
  have parity := turn_parity (vertex_valid R) hp.subset nd
  have eq := cycles_agree (g := fun d => vert R d.swap)
    (turn_valid (vertex_valid R) hp.subset) (fun _ hd => turn_on nd (hp.symm.subset hd))
  rw [eq,vertex_cycles R ha hb hc] at parity
  omega

#print axioms cycles_change
#print axioms euler_parity
end GridGenus.Thin
