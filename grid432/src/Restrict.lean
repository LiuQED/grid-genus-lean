import RotationSpec
import FaceCycles
import VertexCycles

/-!
A permutation of the grid darts with one cycle at each terminal vertex
determines a local rotation. Connectivity is proved independently by reducing
the coordinate sum of the terminal vertex.
-/
namespace GridGenus.Surface
open Thin Upper
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {A B C : Nat}

theorem restrict_rotation (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C)
    (ρ : Dart → Dart) (hv : Valid (darts A B C) ρ)
    (ho : ∀ x ∈ darts A B C, ∀ y ∈ darts A B C, orbit ρ x y ↔ x.2 = y.2) :
    ∃ R : Rotation A B C, ∀ x ∈ darts A B C, ρ x = vert R x := by
  let f := fun p v : Point => (ρ (p,v)).1
  have step : ∀ {p v}, (p,v) ∈ darts A B C → ρ (p,v) = (f p v,v) := by
    intro p v hd
    have e := (ho _ hd _ (valid_mem hv hd)).mp (orbit_step ρ _)
    exact Prod.ext rfl e.symm
  have pres : ∀ {p v}, inside A B C p → inside A B C v → Step p v →
      inside A B C (f p v) ∧ Step v (f p v) := by
    intro p v hp hv' hs
    have hd : (p,v) ∈ darts A B C := mem_darts.mpr ⟨hp,hv',hs⟩
    have h := valid_mem hv hd
    rw [step hd] at h
    obtain ⟨h₁,_,h₂⟩ := mem_darts.mp h
    exact ⟨h₁,step_rev h₂⟩
  have travel : ∀ {p v}, (p,v) ∈ darts A B C → ∀ n,
      iterate ρ n (p,v) = (iterate (fun x => f x v) n p,v) := by
    intro p v hd n
    induction n with
    | zero => rfl
    | succ n ih =>
      have h : iterate ρ n (p,v) ∈ darts A B C := orbit_mem hv hd ⟨n,rfl⟩
      rw [ih] at h
      rw [iterate,ih,step h]
      rfl
  have one : ∀ {p v q}, inside A B C p → inside A B C v → Step p v →
      inside A B C q → Step q v → ∃ n, iterate (fun x => f x v) n p = q := by
    intro p v q hp hv' sp hq sq
    have hd : (p,v) ∈ darts A B C := mem_darts.mpr ⟨hp,hv',sp⟩
    have he : (q,v) ∈ darts A B C := mem_darts.mpr ⟨hq,hv',sq⟩
    obtain ⟨n,hn⟩ := (ho _ hd _ he).mpr rfl
    rw [travel hd n] at hn
    exact ⟨n,(Prod.mk.inj hn).1⟩
  obtain ⟨R,hR⟩ := of_cyclic_orders A B C ha hb hc f pres one
  refine ⟨R,?_⟩
  rintro ⟨p,v⟩ hd
  rw [step hd,vert,hR]

private def zero : Point := ⟨0,0,0⟩

private theorem closer (v : Point) (hv : inside A B C v) (hn : v ≠ zero) :
    ∃ q, inside A B C q ∧ Step v q ∧ q.x+q.y+q.z < v.x+v.y+v.z := by
  cases v with
  | mk x y z =>
    simp only [inside] at hv
    by_cases hx : 0 < x
    · refine ⟨⟨x-1,y,z⟩,?_⟩
      simp [inside,Step,close] <;> omega
    by_cases hy : 0 < y
    · refine ⟨⟨x,y-1,z⟩,?_⟩
      simp [inside,Step,close] <;> omega
    have hz : 0 < z := by
      apply Nat.pos_of_ne_zero
      intro he
      exact hn (by rw [show x=0 by omega,show y=0 by omega,he];rfl)
    refine ⟨⟨x,y,z-1⟩,?_⟩
    simp [inside,Step,close] <;> omega

private theorem same_terminal (R : Rotation A B C) (P : Dart → Prop)
    (turn : ∀ x ∈ darts A B C, P (vert R x) ↔ P x)
    {d e : Dart} (hd : d ∈ darts A B C) (he : e ∈ darts A B C)
    (same : d.2=e.2) : P d ↔ P e := by
  have h : ∀ n, P d ↔ P (iterate (vert R) n d) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate]
      exact ih.trans (turn _ (orbit_mem (vertex_valid R) hd ⟨n,rfl⟩)).symm
  obtain ⟨n,rfl⟩ := (vert_orbit R hd he).mpr same
  exact h n

private theorem to_origin (R : Rotation A B C) (P : Dart → Prop)
    (turn : ∀ x ∈ darts A B C, P (vert R x) ↔ P x)
    (flip : ∀ x ∈ darts A B C, P x ↔ P x.swap)
    (r : Dart) (hr : r ∈ darts A B C) (hn : r.2=zero)
    (d : Dart) (hd : d ∈ darts A B C) : P d ↔ P r := by
  by_cases eq : d.2=zero
  · exact same_terminal R P turn hd hr (eq.trans hn.symm)
  have hv := (mem_darts.mp hd).2.1
  obtain ⟨q,hq,st,smaller⟩ := closer d.2 hv eq
  have e : (q,d.2) ∈ darts A B C := mem_darts.mpr ⟨hq,hv,step_rev st⟩
  have e' : (d.2,q) ∈ darts A B C := mem_darts.mpr ⟨hv,hq,st⟩
  exact (same_terminal R P turn hd e rfl).trans
    ((flip _ e).trans (to_origin R P turn flip r hr hn (d.2,q) e'))
termination_by d.2.x+d.2.y+d.2.z
decreasing_by exact smaller

theorem grid_connected (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C)
    (R : Rotation A B C) :
    ∀ P : Dart → Prop, (∃ x ∈ darts A B C, P x) →
      (∀ x ∈ darts A B C, P (vert R x) ↔ P x) →
      (∀ x ∈ darts A B C, P x ↔ P x.swap) → ∀ x ∈ darts A B C, P x := by
  rintro P ⟨d,hd,hp⟩ turn flip x hx
  let r : Dart := (⟨1,0,0⟩,zero)
  have hr : r ∈ darts A B C := by
    simp [r,zero,inside,Step,close] <;> omega
  exact (to_origin R P turn flip r hr rfl x hx).mpr
    ((to_origin R P turn flip r hr rfl d hd).mp hp)

#print axioms restrict_rotation
#print axioms grid_connected
end GridGenus.Surface
