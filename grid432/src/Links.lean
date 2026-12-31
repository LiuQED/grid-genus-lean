import Pattern
/-!
The oriented link is a finite orbit. At each triangle the two non-opposite
walls are exactly the forward and backward junctions. Parallel junctions
are allowed, including the two-sector circle.
-/
namespace GridGenus.Top
open Function
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {X : Type}

namespace Pattern
variable (p : Pattern X) {i l : Fin 3} {x y z : X}

def back (i : Fin 3) (x : X) : X :=
  if p.sign x then p.wall (k i) x else p.wall (j i) x

theorem sign_step (i : Fin 3) (x : X) :
    p.sign (p.step i x) = !p.sign x := by
  unfold step
  split <;> exact p.opposite _ x

theorem step_ne (i : Fin 3) (x : X) : p.step i x ≠ x := by
  intro eq
  have h := p.sign_step i x
  rw [eq] at h
  exact (Bool.not_eq_self (p.sign x)).mp h.symm

theorem back_step (i : Fin 3) (x : X) : p.back i (p.step i x) = x := by
  cases h : p.sign x <;> simp [back,step,p.opposite,p.flip,h]

theorem step_back (i : Fin 3) (x : X) : p.step i (p.back i x) = x := by
  cases h : p.sign x <;> simp [back,step,p.opposite,p.flip,h]

theorem step_injective (i : Fin 3) : Injective (p.step i) :=
  LeftInverse.injective (g := p.back i) (p.back_step i)

theorem link_refl (i : Fin 3) (x : X) : p.link i x x := ⟨0,rfl⟩

theorem link_step (i : Fin 3) (x : X) : p.link i x (p.step i x) := ⟨1,rfl⟩

theorem link_trans (h₁ : p.link i x y) (h₂ : p.link i y z) : p.link i x z := by
  obtain ⟨n,rfl⟩ := h₁
  obtain ⟨m,rfl⟩ := h₂
  exact ⟨m+n,iterate_add_apply _ _ _ _⟩

theorem wall_step_or_back (h : l ≠ i) (x : X) :
    p.wall l x = p.step i x ∨ p.wall l x = p.back i x := by
  have choices : ∀ u v : Fin 3, v ≠ u → v = j u ∨ v = k u := by decide
  rcases choices i l h with rfl|rfl <;>
    cases h' : p.sign x <;> simp [step,back,h']

variable [Fintype X]

theorem period_pos (i : Fin 3) (x : X) :
    0 < minimalPeriod (p.step i) x :=
  minimalPeriod_pos_of_mem_periodicPts ((p.step_injective i).mem_periodicPts x)

theorem link_symm (h : p.link i x y) : p.link i y x := by
  obtain ⟨n,rfl⟩ := h
  let N := minimalPeriod (p.step i) x
  have hN : n % N < N := Nat.mod_lt _ (p.period_pos i x)
  refine ⟨N - n%N,?_⟩
  calc
    (p.step i)^[N - n%N] ((p.step i)^[n] x) =
        (p.step i)^[N - n%N] ((p.step i)^[n%N] x) :=
      congrArg ((p.step i)^[N - n%N]) iterate_mod_minimalPeriod_eq.symm
    _ = (p.step i)^[N] x := by
      rw [← iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt hN)]
    _ = x := iterate_minimalPeriod

theorem link_wall (h : l ≠ i) (x : X) : p.link i x (p.wall l x) := by
  rcases p.wall_step_or_back h x with eq|eq
  · rw [eq];exact p.link_step i x
  · rw [eq]
    exact p.link_symm ⟨1, p.step_back i x⟩

theorem link_equivalence (i : Fin 3) : Equivalence (p.link i) :=
  ⟨p.link_refl i, fun h => p.link_symm h, fun h g => p.link_trans h g⟩

/-- A sector belongs to the link precisely when it can be reached by a
    sequence of arbitrary gluings along walls containing the chosen vertex. -/
theorem link_iff_chain (i : Fin 3) (x y : X) :
    p.link i x y ↔ Relation.ReflTransGen (fun s t => ∃ l, l ≠ i ∧ p.wall l s = t) x y := by
  constructor
  · rintro ⟨n,rfl⟩
    induction n with
    | zero => exact .refl
    | succ n ih =>
      rw [iterate_succ_apply']
      refine .tail ih ?_
      unfold step
      have side : ∀ u : Fin 3, j u ≠ u ∧ k u ≠ u := by decide
      split
      · exact ⟨j i,(side i).1,rfl⟩
      · exact ⟨k i,(side i).2,rfl⟩
  · intro h
    induction h with
    | refl => exact p.link_refl i x
    | tail _ step ih =>
      obtain ⟨l,hne,rfl⟩ := step
      exact p.link_trans ih (p.link_wall hne _)

end Pattern

/-- One complete turn is indexed by residues modulo the least return time.
    Points outside the selected link may receive arbitrary in-range indices. -/
theorem numbering [Fintype X] (p : Pattern X) (i : Fin 3) (a : X) :
    Nonempty (Numbering p i a) := by
  classical
  let N := minimalPeriod (p.step i) a
  have pos : 0 < N := p.period_pos i a
  have pick : ∀ x, ∃ d : ℕ, d < N ∧ (p.link i a x → (p.step i)^[d] a = x) := by
    intro x
    by_cases h : p.link i a x
    · obtain ⟨n,rfl⟩ := h
      exact ⟨n%N,Nat.mod_lt _ pos,fun _ => iterate_mod_minimalPeriod_eq⟩
    · exact ⟨0,pos,fun h' => (h h').elim⟩
  let index := fun x => Classical.choose (pick x)
  have lt (x : X) : index x < N := (Classical.choose_spec (pick x)).1
  have val (x : X) (hx : p.link i a x) :
      (p.step i)^[index x] a = x := (Classical.choose_spec (pick x)).2 hx
  refine ⟨⟨N,pos,index,lt,?_,?_,?_⟩⟩
  · intro x hx
    apply (iterate_eq_iterate_iff_of_lt_minimalPeriod (lt (p.step i x))
      (Nat.mod_lt (index x+1) pos)).mp
    rw [val _ (p.link_trans hx (p.link_step i x)),iterate_mod_minimalPeriod_eq,
      iterate_succ_apply',val _ hx]
  · intro x hx y hy eq
    exact (val x hx).symm.trans ((congrArg (fun d => (p.step i)^[d] a) eq).trans (val y hy))
  · intro d hd
    have linked : p.link i a ((p.step i)^[d] a) := ⟨d,rfl⟩
    exact ⟨_,linked,(iterate_eq_iterate_iff_of_lt_minimalPeriod (lt _) hd).mp (val _ linked)⟩


namespace Numbering
variable {p : Pattern X} {i : Fin 3} {a : X} (q : Numbering p i a)

/-- Any cyclic numbering labels repeated forward steps by addition modulo n. -/
theorem advance_iter (d : ℕ) :
    q.id ((p.step i)^[d] a) = (q.id a + d) % q.n := by
  induction d with
  | zero => simp [Nat.mod_eq_of_lt (q.lt a)]
  | succ d ih =>
    rw [iterate_succ_apply',q.advance _ ⟨d,rfl⟩,ih,Nat.mod_add_mod,Nat.add_assoc]

theorem returns : (p.step i)^[q.n] a = a := by
  apply q.inj _ ⟨q.n,rfl⟩ _ (p.link_refl i a)
  rw [q.advance_iter,Nat.add_mod_right,Nat.mod_eq_of_lt (q.lt a)]

theorem cycle_length [Fintype X] : q.n = minimalPeriod (p.step i) a := by
  have periodic : IsPeriodicPt (p.step i) q.n a := q.returns
  refine Nat.le_antisymm ?_ (periodic.minimalPeriod_le q.pos)
  have e := q.advance_iter (minimalPeriod (p.step i) a)
  rw [iterate_minimalPeriod] at e
  have he : q.id a + minimalPeriod (p.step i) a ≡ q.id a + 0 [MOD q.n] := by
    unfold Nat.ModEq
    rw [Nat.add_zero,Nat.mod_eq_of_lt (q.lt a),← e]
  have dvd := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) he)
  exact Nat.le_of_dvd (p.period_pos i a) dvd

theorem successor_iff {x y : X} (hx : p.link i a x) (hy : p.link i a y) :
    q.id y = (q.id x+1)%q.n ↔ y = p.step i x := by
  rw [← q.advance x hx]
  exact ⟨q.inj y hy _ (p.link_trans hx (p.link_step i x)),congrArg q.id⟩

theorem mod_two : q.n % 2 = 0 := by
  have parity : ∀ d : ℕ, p.sign ((p.step i)^[d] a) =
      if d%2=0 then p.sign a else !p.sign a := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [iterate_succ_apply',p.sign_step,ih]
      by_cases h : d%2=0
      · rw [if_pos h,if_neg (by omega)]
      · rw [if_neg h,if_pos (by omega),Bool.not_not]
  have e := parity q.n
  rw [q.returns] at e
  by_cases h : q.n%2=0
  · exact h
  · rw [if_neg h] at e
    exact ((Bool.not_eq_self (p.sign a)).mp e.symm).elim

theorem even : Even q.n := ⟨q.n/2, by have := q.mod_two;omega⟩

theorem two_le : 2 ≤ q.n := by
  have := q.pos
  have := q.mod_two
  omega

/-- A two-sector link is allowed. In that case the two distinct boundary
    rays lead to one and the same adjacent triangle. -/
theorem two_step (h : q.n = 2) : p.step i (p.step i a) = a := by
  have e := q.returns
  rw [h] at e
  exact e

end Numbering
#print axioms numbering
#print axioms Pattern.link_equivalence
#print axioms Pattern.link_wall
#print axioms Pattern.link_iff_chain
#print axioms Numbering.cycle_length
#print axioms Numbering.two_le
end GridGenus.Top
