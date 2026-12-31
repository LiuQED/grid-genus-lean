import Links
/-!
Recovering the dart rotation, edge reversal and face permutation from signed
triangles. At a type-0 corner the positive two-step is the INVERSE rotation.
Finiteness is used explicitly to identify its orbit with the forward one.
-/
namespace GridGenus.Top
open Function
set_option autoImplicit false
set_option maxHeartbeats 1300000

structure Ribbon (D : Type) where
  turn : Equiv.Perm D
  rev : Equiv.Perm D
  flip : ∀ d, rev (rev d)=d
  free : ∀ d, rev d ≠ d

variable {D : Type}
namespace Ribbon
variable (r : Ribbon D)

def wall (l : Fin 3) (x : D × Bool) : D × Bool :=
  if l = 0 then (r.rev x.1,!x.2)
  else if l = 1 then
    (if x.2 then r.turn.symm x.1 else r.turn x.1,!x.2)
  else (x.1,!x.2)

def pattern : Pattern (D × Bool) where
  wall := r.wall
  flip := by
    rintro i ⟨d,s⟩
    fin_cases i <;> cases s <;> simp [wall,r.flip]
  sign := Prod.snd
  opposite := by
    rintro i ⟨d,s⟩
    unfold wall
    split <;> first | rfl | split <;> rfl

@[simp] theorem wall_zero (d : D) (s : Bool) :
    r.pattern.wall 0 (d,s) = (r.rev d,!s) := rfl
@[simp] theorem wall_one_pos (d : D) :
    r.pattern.wall 1 (d,true) = (r.turn.symm d,false) := rfl
@[simp] theorem wall_one_neg (d : D) :
    r.pattern.wall 1 (d,false) = (r.turn d,true) := rfl
@[simp] theorem wall_two (d : D) (s : Bool) :
    r.pattern.wall 2 (d,s) = (d,!s) := rfl

def jump (i : Fin 3) (d : D) :=
  if i=0 then r.turn.symm d else if i=1 then r.rev d else r.turn (r.rev d)

theorem double (i : Fin 3) (d : D) :
    r.pattern.step i (r.pattern.step i (d,true)) = (r.jump i d,true) := by
  fin_cases i <;> rfl

theorem to_positive (i : Fin 3) (x : D × Bool) :
    ∃ d, r.pattern.link i x (d,true) := by
  obtain ⟨d,s⟩ := x
  cases s with
  | true => exact ⟨d,r.pattern.link_refl _ _⟩
  | false =>
    refine ⟨(r.pattern.step i (d,false)).1,1,?_⟩
    have h : (r.pattern.step i (d,false)).2 = true := r.pattern.sign_step i (d,false)
    exact Prod.ext rfl h

private theorem even_steps (i : Fin 3) (d : D) (n : ℕ) :
    (r.pattern.step i)^[2*n] (d,true) = ((r.jump i)^[n] d,true) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,iterate_succ_apply',iterate_succ_apply',ih,r.double,iterate_succ_apply']

theorem positive_link (i : Fin 3) (d e : D) :
    r.pattern.link i (d,true) (e,true) ↔ ∃ n : ℕ, (r.jump i)^[n] d = e := by
  constructor
  · rintro ⟨n,hn⟩
    rcases Nat.even_or_odd n with ⟨m,hm⟩|⟨m,hm⟩
    · rw [hm,← Nat.two_mul,r.even_steps] at hn
      exact ⟨m,(Prod.mk.inj hn).1⟩
    · rw [hm,← Nat.succ_eq_add_one,iterate_succ_apply',r.even_steps] at hn
      have neg := r.pattern.sign_step i ((r.jump i)^[m] d,true)
      rw [hn] at neg
      cases neg
  · rintro ⟨n,rfl⟩
    exact ⟨2*n,r.even_steps i d n⟩

theorem link_one (d e : D) :
    r.pattern.link 1 (d,true) (e,true) ↔ ∃ n : ℕ, (⇑r.rev)^[n] d = e :=
  r.positive_link 1 d e

theorem link_one_iff (d e : D) :
    r.pattern.link 1 (d,true) (e,true) ↔ d=e ∨ r.rev d=e := by
  rw [r.link_one]
  constructor
  · rintro ⟨n,rfl⟩
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [iterate_succ_apply']
      rcases ih with h|h
      · exact Or.inr (congrArg r.rev h)
      · exact Or.inl ((r.flip d).symm.trans (congrArg r.rev h))
  · rintro (h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩

theorem link_two (d e : D) :
    r.pattern.link 2 (d,true) (e,true) ↔ ∃ n : ℕ, (r.turn ∘ r.rev)^[n] d = e :=
  r.positive_link 2 d e

theorem link_zero [Fintype D] (d e : D) :
    r.pattern.link 0 (d,true) (e,true) ↔ ∃ n : ℕ, (⇑r.turn)^[n] d = e := by
  have h : r.pattern.link 0 (d,true) (e,true) ↔ r.pattern.link 0 (e,true) (d,true) :=
    ⟨r.pattern.link_symm,r.pattern.link_symm⟩
  rw [h,r.positive_link]
  change (∃ n : ℕ, (⇑r.turn.symm)^[n] e = d) ↔ _
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨n,(show LeftInverse (⇑r.turn) (⇑r.turn.symm) from r.turn.apply_symm_apply).iterate n e⟩
  · rintro ⟨n,rfl⟩
    exact ⟨n,(show LeftInverse (⇑r.turn.symm) (⇑r.turn) from r.turn.symm_apply_apply).iterate n d⟩
end Ribbon


/-- Normalized chamber data. Matching the signs along wall 2 names the
    two halves of each dart. Wall 0 must then encode a fixed-point-free
    reversal independent of which half represents the dart. -/
structure Standard (p : Pattern (D × Bool)) : Prop where
  signs : ∀ x, p.sign x = x.2
  halves : ∀ d s, p.wall 2 (d,s) = (d,!s)
  same : ∀ d, (p.wall 0 (d,false)).1 = (p.wall 0 (d,true)).1
  distinct : ∀ d, (p.wall 0 (d,true)).1 ≠ d

theorem Ribbon.standard (r : Ribbon D) : Standard r.pattern :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl, r.free⟩

namespace Standard
variable {p : Pattern (D × Bool)} (h : Standard p)
include h

theorem form (l : Fin 3) (d : D) (s : Bool) :
    p.wall l (d,s) = ((p.wall l (d,s)).1,!s) := by
  have hop := p.opposite l (d,s)
  rw [h.signs,h.signs] at hop
  exact Prod.ext rfl hop

theorem undo (l : Fin 3) (d : D) (s : Bool) :
    (p.wall l ((p.wall l (d,s)).1,!s)).1=d := by
  rw [← h.form,p.flip]

def recover : Ribbon D where
  turn := {
    toFun := fun d => (p.wall 1 (d,false)).1
    invFun := fun d => (p.wall 1 (d,true)).1
    left_inv := fun d => h.undo 1 d false
    right_inv := fun d => h.undo 1 d true }
  rev := {
    toFun := fun d => (p.wall 0 (d,true)).1
    invFun := fun d => (p.wall 0 (d,false)).1
    left_inv := fun d => h.undo 0 d true
    right_inv := fun d => h.undo 0 d false }
  flip := by
    intro d
    change (p.wall 0 ((p.wall 0 (d,true)).1,true)).1 = d
    rw [← h.same]
    exact h.undo 0 d true
  free := h.distinct

theorem recover_wall (l : Fin 3) (x : D × Bool) : h.recover.pattern.wall l x = p.wall l x := by
  obtain ⟨d,s⟩ := x
  fin_cases l
  · change h.recover.pattern.wall 0 (d,s) = p.wall 0 (d,s)
    cases s
    · rw [h.form 0 d false,h.same];rfl
    · exact (h.form 0 d true).symm
  · cases s
    · exact (h.form 1 d false).symm
    · exact (h.form 1 d true).symm
  · exact (h.halves d s).symm

theorem recover_pattern : h.recover.pattern = p := by
  have e₁ : h.recover.pattern.wall = p.wall := funext fun l => funext (h.recover_wall l)
  have e₂ : h.recover.pattern.sign = p.sign := funext fun x => (h.signs x).symm
  generalize h.recover.pattern = q at e₁ e₂ ⊢
  cases q;cases p;cases e₁;cases e₂;rfl
end Standard

theorem Ribbon.pattern_recover (r : Ribbon D) : r.standard.recover = r := by
  have et : r.standard.recover.turn = r.turn := Equiv.ext (fun _ => rfl)
  have er : r.standard.recover.rev = r.rev := Equiv.ext (fun _ => rfl)
  generalize r.standard.recover = q at et er ⊢
  cases q;cases r;cases et;cases er;rfl


/-- Connectedness in the signed chamber model, with no preferred seed. -/
def ChamberConnected {X : Type} (p : Pattern X) : Prop :=
  ∀ P : X → Prop, (∃ x, P x) → (∀ l x, P x → P (p.wall l x)) → ∀ x, P x

theorem Ribbon.chamber_connected (r : Ribbon D)
    (transitive : ∀ P : D → Prop, (∃ d, P d) → (∀ d, P (r.turn d) ↔ P d) →
      (∀ d, P d ↔ P (r.rev d)) → ∀ d, P d) : ChamberConnected r.pattern := by
  rintro P ⟨⟨a,s⟩,ha⟩ stable
  have rev (d : D) (h : P (d,true)) : P (r.rev d,true) :=
    stable 2 _ (stable 0 _ h)
  have all : ∀ d, P (d,true) := by
    apply transitive (fun d => P (d,true))
    · cases s
      · exact ⟨a,stable 2 _ ha⟩
      · exact ⟨a,ha⟩
    · intro d
      constructor
      · intro h
        have he : P (r.turn.symm (r.turn d),true) := stable 2 _ (stable 1 _ h)
        rwa [Equiv.symm_apply_apply] at he
      · intro h
        exact stable 1 _ (stable 2 _ h)
    · intro d
      exact ⟨rev d,fun h => by simpa only [r.flip] using rev (r.rev d) h⟩
  rintro ⟨d,t⟩
  cases t
  · exact stable 2 _ (all d)
  · exact all d

open Surface Thin
variable {A B C : ℕ} {es : List Dart} {f : Dart → Dart}

abbrev Flag (A B C : ℕ) (es : List Dart) := {d // d ∈ flags A B C es}

private def onFlags (h : Carries A B C es f) (d : Flag A B C es) : Flag A B C es :=
  ⟨f d.val,valid_mem h.valid d.property⟩

private theorem onFlags_bijective (h : Carries A B C es f) : Bijective (onFlags h) := by
  have surj : Surjective (onFlags h) := by
    rintro ⟨x,hx⟩
    obtain ⟨d,hd,eq⟩ := List.mem_map.mp (h.valid.1.symm.subset hx)
    exact ⟨⟨d,hd⟩,Subtype.ext eq⟩
  exact ⟨Finite.injective_iff_surjective.mpr surj,surj⟩

private def reverseFlag (h : Carries A B C es f) (d : Flag A B C es) : Flag A B C es :=
  ⟨d.val.swap,(h.reversal d.property).1⟩

private theorem reverse_twice (h : Carries A B C es f) (d : Flag A B C es) :
    reverseFlag h (reverseFlag h d) = d := by
  exact Subtype.ext (Prod.swap_swap d.val)

noncomputable def flagRibbon (h : Carries A B C es f) : Ribbon (Flag A B C es) where
  turn := Equiv.ofBijective (onFlags h) (onFlags_bijective h)
  rev := ⟨reverseFlag h,reverseFlag h,reverse_twice h,reverse_twice h⟩
  flip := reverse_twice h
  free := fun d e => (h.reversal d.property).2 (congrArg Subtype.val e)

@[simp] theorem flag_turn (h : Carries A B C es f) (d : Flag A B C es) :
    ((flagRibbon h).turn d).val = f d.val := rfl

@[simp] theorem flag_rev (h : Carries A B C es f) (d : Flag A B C es) :
    ((flagRibbon h).rev d).val = d.val.swap := rfl

private theorem flag_orbit (g : Flag A B C es → Flag A B C es) (u : Dart → Dart)
    (comm : ∀ d, (g d).val = u d.val) (d e : Flag A B C es) :
    (∃ n : ℕ, g^[n] d = e) ↔ orbit u d.val e.val := by
  have act (n : ℕ) : (g^[n] d).val = Upper.iterate u n d.val := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',comm,ih]; rfl
  constructor
  · rintro ⟨n,rfl⟩;exact ⟨n,(act n).symm⟩
  · rintro ⟨n,hn⟩;exact ⟨n,Subtype.ext ((act n).trans hn)⟩

theorem flag_link_zero (h : Carries A B C es f) (d e : Flag A B C es) :
    (flagRibbon h).pattern.link 0 (d,true) (e,true) ↔ orbit f d.val e.val := by
  rw [Ribbon.link_zero]
  exact flag_orbit _ _ (flag_turn h) d e

theorem flag_link_one (h : Carries A B C es f) (d e : Flag A B C es) :
    (flagRibbon h).pattern.link 1 (d,true) (e,true) ↔ orbit Prod.swap d.val e.val := by
  rw [Ribbon.link_one]
  exact flag_orbit _ _ (flag_rev h) d e

theorem flag_link_two (h : Carries A B C es f) (d e : Flag A B C es) :
    (flagRibbon h).pattern.link 2 (d,true) (e,true) ↔ orbit (facePerm f) d.val e.val := by
  rw [Ribbon.link_two]
  exact flag_orbit _ _ (fun _ => rfl) d e

theorem flag_connected (h : Carries A B C es f) :
    ChamberConnected (flagRibbon h).pattern := by
  apply Ribbon.chamber_connected
  rintro P ⟨a,ha⟩ ht hr
  let Q := fun d : Dart => ∃ hd : d ∈ flags A B C es, P ⟨d,hd⟩
  have eq (d : Flag A B C es) : Q d.val ↔ P d :=
    ⟨fun ⟨_,hp⟩ => hp,fun hp => ⟨d.property,hp⟩⟩
  have all : ∀ x ∈ flags A B C es, Q x := by
    refine h.transitive Q ⟨a.val,a.property,(eq a).mpr ha⟩ ?_ ?_
    · intro x hx
      exact (eq ((flagRibbon h).turn ⟨x,hx⟩)).trans ((ht _).trans (eq ⟨x,hx⟩).symm)
    · intro x hx
      exact (eq ⟨x,hx⟩).trans ((hr _).trans (eq ((flagRibbon h).rev ⟨x,hx⟩)).symm)
  exact fun d => (eq d).mp (all d.val d.property)

#print axioms flag_link_zero
#print axioms flag_link_one
#print axioms flag_link_two
#print axioms flag_connected
#print axioms Standard.recover_pattern
#print axioms Ribbon.pattern_recover
end GridGenus.Top
