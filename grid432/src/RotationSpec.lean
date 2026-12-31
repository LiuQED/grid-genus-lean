import Orbits
/-!
A local cyclic order may be given just by a successor that sends neighbours
to neighbours and has a single orbit. The two other rotation conditions
(injectivity on neighbours and no fixed neighbour) are consequences.
-/
namespace GridGenus
open Upper
set_option autoImplicit false
namespace Orders
variable {A B C : Nat} {p v q : Point}

private def across (i : Nat) := if i=0 then 1 else i-1

private theorem across_ok {i n : Nat} (h : 2 ≤ n) (hi : i<n) :
    across i < n ∧ close (across i) i ∧ across i ≠ i := by
  unfold across close
  split <;> omega

/-- One x-neighbour and one y-neighbour are always different.
    In particular one of them is different from the incoming point. -/
theorem alternative (ha : 2 ≤ A) (hb : 2 ≤ B) (hv : inside A B C v) (p : Point) :
    ∃ q, inside A B C q ∧ Step q v ∧ p ≠ q := by
  obtain ⟨hx,hy,hz⟩ := hv
  obtain ⟨ax,sx,nx⟩ := across_ok ha hx
  obtain ⟨ay,sy,_⟩ := across_ok hb hy
  by_cases e : p.x = across v.x
  · refine ⟨⟨v.x,across v.y,v.z⟩,⟨hx,ay,hz⟩,Or.inr (Or.inl ⟨sy,rfl,rfl⟩),?_⟩
    intro eq
    have tx := congrArg Point.x eq
    exact nx (e.symm.trans tx)
  · exact ⟨⟨across v.x,v.y,v.z⟩,⟨ax,hy,hz⟩,Or.inl ⟨sx,rfl,rfl⟩,
      fun eq => e (congrArg Point.x eq)⟩

private theorem iter_add (g : Point → Point) (n m : Nat) (p : Point) :
    iterate g (n+m) p = iterate g m (iterate g n p) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.add_succ,iterate,ih];rfl

private theorem iter_same (g : Point → Point) (he : g p=g q)
    {n : Nat} (hn : 0 < n) : iterate g n p = iterate g n q := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact he
    | succ k =>
      rw [iterate,iterate]
      exact congrArg g (ih (by omega))

/-- Two points that reach each other share a common positive return time,
    unless they were equal already. -/
theorem injective (g : Point → Point)
    (h₁ : ∃ n, iterate g n p = q) (h₂ : ∃ m, iterate g m q = p)
    (he : g p=g q) : p=q := by
  obtain ⟨n,hn⟩ := h₁
  obtain ⟨m,hm⟩ := h₂
  by_cases h : n=0
  · subst n;exact hn
  have ep : iterate g (n+m) p = p := by rw [iter_add,hn,hm]
  have eq : iterate g (n+m) q = q := by rw [Nat.add_comm,iter_add,hm,hn]
  exact ep.symm.trans ((iter_same g he (n:=n+m) (by omega)).trans eq)

theorem no_fix (g : Point → Point) (ne : p ≠ q)
    (h : ∃ n, iterate g n p = q) : p ≠ g p := by
  intro eq
  obtain ⟨n,hn⟩ := h
  have fixed : ∀ m, iterate g m p = p := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [iterate,ih,← eq]
  exact ne ((fixed n).symm.trans hn)
end Orders

theorem of_cyclic_orders (A B C : Nat) (ha : 2 ≤ A) (hb : 2 ≤ B) (_hc : 2 ≤ C)
    (f : Point → Point → Point)
    (pres : ∀ {p v}, inside A B C p → inside A B C v → Step p v →
      inside A B C (f p v) ∧ Step v (f p v))
    (one : ∀ {p v q}, inside A B C p → inside A B C v → Step p v →
      inside A B C q → Step q v → ∃ n, Upper.iterate (fun x => f x v) n p = q) :
    ∃ R : Rotation A B C, R.next = f := by
  -- Two nontrivial directions already give the two distinct neighbours.
  refine ⟨⟨f,?_,?_,one⟩,rfl⟩
  · intro p v hp hv hs
    obtain ⟨q,hq,sq,ne⟩ := Orders.alternative ha hb hv p
    obtain ⟨hi,st⟩ := pres hp hv hs
    exact ⟨hi,st,Orders.no_fix (fun x => f x v) ne (one hp hv hs hq sq)⟩
  · intro p v q hp hv sp hq sq eq
    exact Orders.injective (fun x => f x v) (one hp hv sp hq sq) (one hq hv sq hp sp) eq

#print axioms of_cyclic_orders
end GridGenus
