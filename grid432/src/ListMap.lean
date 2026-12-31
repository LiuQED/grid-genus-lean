import Flag
/-!
Oriented finite maps on an arbitrary swap-closed dart list.
Only the dart names come from the Point × Point type. Incidence is
determined by the orbits of the vertex permutation, not by the names.
-/
noncomputable section
namespace GridGenus.Top
open Function Thin Surface
set_option autoImplicit false
set_option maxHeartbeats 1200000

structure Code (L : List Dart) (f : Dart → Dart) : Prop where
  valid : Thin.Valid L f
  rev : ∀ d ∈ L, d.swap ∈ L
  free : ∀ d ∈ L, d.swap ≠ d

abbrev Token (L : List Dart) := {d // d ∈ L}

variable {L K : List Dart} {f : Dart → Dart}
namespace Code
variable (c : Code L f)

private def advance (d : Token L) : Token L :=
  ⟨f d.val,valid_mem c.valid d.property⟩

private theorem bijective : Bijective c.advance := by
  have surj : Surjective c.advance := by
    rintro ⟨x,hx⟩
    obtain ⟨d,hd,eq⟩ := List.mem_map.mp (c.valid.1.symm.subset hx)
    exact ⟨⟨d,hd⟩,Subtype.ext eq⟩
  exact ⟨Finite.injective_iff_surjective.mpr surj,surj⟩

private def reverse (d : Token L) : Token L :=
  ⟨d.val.swap,c.rev _ d.property⟩

private theorem twice (d : Token L) : c.reverse (c.reverse d) = d :=
  Subtype.ext (Prod.swap_swap d.val)

def ribbon : Ribbon (Token L) where
  turn := Equiv.ofBijective c.advance c.bijective
  rev := ⟨c.reverse,c.reverse,c.twice,c.twice⟩
  flip := c.twice
  free := fun d eq => c.free _ d.property (congrArg Subtype.val eq)

@[simp] theorem turn_val (d : Token L) : (c.ribbon.turn d).val = f d.val := rfl
@[simp] theorem rev_val (d : Token L) : (c.ribbon.rev d).val = d.val.swap := rfl

private theorem transfer (g : Token L → Token L) (u : Dart → Dart)
    (comm : ∀ d, (g d).val = u d.val) (d e : Token L) :
    (∃ n : ℕ, g^[n] d = e) ↔ orbit u d.val e.val := by
  have act (n : ℕ) : (g^[n] d).val = Upper.iterate u n d.val := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',comm,ih];rfl
  constructor
  · rintro ⟨n,rfl⟩;exact ⟨n,(act n).symm⟩
  · rintro ⟨n,hn⟩;exact ⟨n,Subtype.ext ((act n).trans hn)⟩

theorem link_zero (d e : Token L) :
    c.ribbon.pattern.link 0 (d,true) (e,true) ↔ orbit f d.val e.val := by
  rw [Ribbon.link_zero];exact transfer _ _ c.turn_val d e

theorem link_one (d e : Token L) :
    c.ribbon.pattern.link 1 (d,true) (e,true) ↔ orbit Prod.swap d.val e.val := by
  rw [Ribbon.link_one];exact transfer _ _ c.rev_val d e

theorem link_one_iff (d e : Token L) :
    c.ribbon.pattern.link 1 (d,true) (e,true) ↔ d.val=e.val ∨ d.val.swap=e.val := by
  rw [Ribbon.link_one_iff]
  exact or_congr Subtype.ext_iff Subtype.ext_iff

theorem link_two (d e : Token L) :
    c.ribbon.pattern.link 2 (d,true) (e,true) ↔ orbit (facePerm f) d.val e.val := by
  rw [Ribbon.link_two];exact transfer _ _ (fun _ => rfl) d e

/-- Restrict a rotation to the retained darts by their first return. -/
def restrict (hs : K ⊆ L) (hn : K.Nodup) (rev : ∀ d ∈ K, d.swap ∈ K) :
    Code K (Surface.rtr K f) where
  valid := return_valid c.valid hs hn
  rev := rev
  free := fun d hd => c.free d (hs hd)

include c in
theorem restrict_orbit (hs : K ⊆ L) {x y : Dart} (hx : x ∈ K) (hy : y ∈ K) :
    orbit (Surface.rtr K f) x y ↔ orbit f x y := return_orbit c.valid hs hx hy

theorem restrict_link (hs : K ⊆ L) (hn : K.Nodup) (rev : ∀ d ∈ K, d.swap ∈ K)
    (d e : Token K) :
    (c.restrict hs hn rev).ribbon.pattern.link 0 (d,true) (e,true) ↔
      c.ribbon.pattern.link 0 (⟨d.val,hs d.property⟩,true) (⟨e.val,hs e.property⟩,true) := by
  rw [link_zero,link_zero]
  exact c.restrict_orbit hs d.property e.property

theorem chambers (con : Surface.connected L f) : ChamberConnected c.ribbon.pattern := by
  apply Ribbon.chamber_connected
  rintro P ⟨a,ha⟩ ht hr
  let Q := fun d : Dart => ∃ hd : d ∈ L, P ⟨d,hd⟩
  have eq (d : Token L) : Q d.val ↔ P d :=
    ⟨fun ⟨_,hp⟩ => hp,fun hp => ⟨d.property,hp⟩⟩
  have all : ∀ x ∈ L, Q x := by
    refine con Q ⟨a.val,a.property,(eq a).mpr ha⟩ ?_ ?_
    · intro x hx
      exact (eq (c.ribbon.turn ⟨x,hx⟩)).trans ((ht _).trans (eq ⟨x,hx⟩).symm)
    · intro x hx
      exact (eq ⟨x,hx⟩).trans ((hr _).trans (eq (c.ribbon.rev ⟨x,hx⟩)).symm)
  exact fun d => (eq d).mp (all d.val d.property)
end Code

variable {A B C : ℕ} {es : List Dart}

def gridCode (h : Carries A B C es f) : Code (flags A B C es) f where
  valid := h.valid
  rev := fun _ hd => (h.reversal hd).1
  free := fun _ hd => (h.reversal hd).2

@[simp] theorem gridCode_ribbon (h : Carries A B C es f) :
    (gridCode h).ribbon = flagRibbon h := rfl

#print axioms Code.link_zero
#print axioms Code.link_two
#print axioms Code.restrict_link
#print axioms Code.chambers
#print axioms gridCode_ribbon
end GridGenus.Top
end
