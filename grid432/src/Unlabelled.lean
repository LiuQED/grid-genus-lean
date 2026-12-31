import Flag
import Atlas

/-!
Normalization of signed triangles without any prior dart labels.
Exactly four chambers at each edge midpoint imply the commutation and
freeness properties of edge reversal. Wall 2 then pairs the two halves
of each dart. Relabelling preserves all triangle coordinates and seams.
-/
noncomputable section
namespace GridGenus.Top
open Function
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {X : Type}

namespace Pattern
variable (p : Pattern X)

def FourAround : Prop := ∀ x, Nat.card {y // p.link 1 x y} = 4

def EdgeRule : Prop := ∀ x, p.wall 0 (p.wall 2 x) = p.wall 2 (p.wall 0 x) ∧
    p.wall 0 x ≠ p.wall 2 x

theorem link_size {i : Fin 3} {x : X} (N : Numbering p i x) :
    Nat.card {y // p.link i x y} = N.n := by
  let f : {y // p.link i x y} → Fin N.n := fun y => ⟨N.id y.val,N.lt y.val⟩
  have bij : Bijective f := by
    constructor
    · intro y z eq
      exact Subtype.ext (N.inj _ y.property _ z.property (congrArg Fin.val eq))
    · intro d
      obtain ⟨y,hy,he⟩ := N.onto d.val d.isLt
      exact ⟨⟨y,hy⟩,Fin.ext he⟩
  rw [Nat.card_congr (Equiv.ofBijective f bij),Nat.card_eq_fintype_card,Fintype.card_fin]

private theorem two_steps (x : X) :
    (p.step 1)^[2] x =
      if p.sign x then p.wall 0 (p.wall 2 x) else p.wall 2 (p.wall 0 x) := by
  change p.step 1 (p.step 1 x) = _
  cases h : p.sign x <;>
    simp [step,h,p.opposite,show j 1 = 2 by rfl,show k 1 = 0 by rfl]

private theorem cancel (i : Fin 3) (x y : X) :
    p.wall i x = y ↔ x = p.wall i y :=
  ⟨fun he => by rw [← he,p.flip],fun he => by rw [he,p.flip]⟩

theorem period_two (x : X) :
    (p.step 1)^[2] x = x ↔ p.wall 0 x = p.wall 2 x := by
  rw [p.two_steps]
  split
  · rw [p.cancel,eq_comm]
  · rw [p.cancel]

theorem period_four (x : X) :
    (p.step 1)^[4] x = x ↔ p.wall 0 (p.wall 2 x) = p.wall 2 (p.wall 0 x) := by
  have sign : p.sign ((p.step 1)^[2] x) = p.sign x := by
    change p.sign (p.step 1 (p.step 1 x)) = _
    rw [p.sign_step,p.sign_step,Bool.not_not]
  rw [show 4=2+2 by rfl,iterate_add_apply,p.two_steps,sign,p.two_steps]
  split
  · rw [p.cancel,p.cancel 2]
  · rw [p.cancel,p.cancel 0,eq_comm]

theorem four_iff_rule [Fintype X] : p.FourAround ↔ p.EdgeRule := by
  unfold FourAround EdgeRule
  apply forall_congr'
  intro x
  obtain ⟨N⟩ := numbering p 1 x
  rw [p.link_size N,← p.period_four,ne_eq,← p.period_two]
  constructor
  · intro he
    have ret := N.returns
    rw [he] at ret
    refine ⟨ret,?_⟩
    intro h
    have hp : IsPeriodicPt (p.step 1) 2 x := h
    have le := hp.minimalPeriod_le (by decide)
    rw [← N.cycle_length] at le
    omega
  · rintro ⟨h,hn⟩
    have hp : IsPeriodicPt (p.step 1) 4 x := h
    have le := hp.minimalPeriod_le (by decide)
    rw [← N.cycle_length] at le
    have ne : N.n ≠ 2 := fun eq => hn (N.two_step eq)
    have := N.mod_two
    have := N.two_le
    omega

abbrev Positive := {x // p.sign x = true}

def unpair : (p.Positive × Bool) ≃ X where
  toFun z := if z.2 then z.1.val else p.wall 2 z.1.val
  invFun x := (⟨if p.sign x then x else p.wall 2 x,by
    cases h : p.sign x <;> simp [h,p.opposite]⟩,p.sign x)
  left_inv := by
    rintro ⟨⟨x,hx⟩,s⟩
    cases s <;> simp [hx,p.opposite,p.flip]
  right_inv := by
    intro x
    cases h : p.sign x <;> simp [h,p.flip]

@[simp] theorem unpair_pos (d : p.Positive) : p.unpair (d,true) = d.val := rfl
@[simp] theorem unpair_neg (d : p.Positive) : p.unpair (d,false) = p.wall 2 d.val := rfl

@[simp] theorem unpair_sign (x : p.Positive × Bool) : p.sign (p.unpair x) = x.2 := by
  obtain ⟨d,s⟩ := x
  cases s <;> simp [p.opposite,d.property]

def normalized : Pattern (p.Positive × Bool) where
  wall l x := p.unpair.symm (p.wall l (p.unpair x))
  flip := by intro l x; simp [p.flip]
  sign := Prod.snd
  opposite := by
    intro l x
    rw [← p.unpair_sign,Equiv.apply_symm_apply,p.opposite,p.unpair_sign]

theorem normalized_wall (l : Fin 3) (x : p.Positive × Bool) :
    p.unpair (p.normalized.wall l x) = p.wall l (p.unpair x) :=
  p.unpair.apply_symm_apply _

theorem normalized_halves (d : p.Positive) (s : Bool) :
    p.normalized.wall 2 (d,s) = (d,!s) := by
  apply p.unpair.injective
  rw [p.normalized_wall]
  cases s <;> simp [p.flip]


theorem normalized_standard (rule : p.EdgeRule) : Standard p.normalized := by
  refine ⟨fun _ => rfl,p.normalized_halves,?_,?_⟩
  · intro d
    have he : p.normalized.wall 0 (d,false) =
        p.normalized.wall 2 (p.normalized.wall 0 (d,true)) := by
      apply p.unpair.injective
      rw [p.normalized_wall,p.normalized_wall,p.normalized_wall,p.unpair_pos,p.unpair_neg]
      exact (rule d.val).1
    rw [he]
    generalize p.normalized.wall 0 (d,true) = t
    obtain ⟨e,b⟩ := t
    rw [p.normalized_halves]
  · intro d he
    have hs : (p.normalized.wall 0 (d,true)).2 = false :=
      p.normalized.opposite 0 (d,true)
    have hd : p.normalized.wall 0 (d,true) = (d,false) := Prod.ext he hs
    have e := congrArg p.unpair hd
    rw [p.normalized_wall,p.unpair_pos,p.unpair_neg] at e
    exact (rule d.val).2 e

namespace FourAround
variable {p : Pattern X} [Fintype X] (h : p.FourAround)

/-- The recovered dart data use the positive chambers as the dart type. -/
def ribbon : Ribbon p.Positive := (p.normalized_standard (p.four_iff_rule.mp h)).recover

theorem pattern : h.ribbon.pattern = p.normalized :=
  (p.normalized_standard (p.four_iff_rule.mp h)).recover_pattern

theorem wall (l : Fin 3) (x : p.Positive × Bool) :
    p.unpair (h.ribbon.pattern.wall l x) = p.wall l (p.unpair x) := by
  rw [h.pattern,p.normalized_wall]

theorem wall_inv (l : Fin 3) (x : X) :
    p.unpair.symm (p.wall l x) = h.ribbon.pattern.wall l (p.unpair.symm x) := by
  apply p.unpair.injective
  rw [Equiv.apply_symm_apply,h.wall,Equiv.apply_symm_apply]

theorem tied (v : Tri) (x y : p.Positive × Bool) :
    h.ribbon.pattern.Tied v x y ↔ p.Tied v (p.unpair x) (p.unpair y) := by
  constructor
  · intro ht
    refine Relation.ReflTransGen.lift p.unpair ?_ _ _ ht
    rintro a b ⟨l,hl,rfl⟩
    exact ⟨l,hl,(h.wall l a).symm⟩
  · intro ht
    have aux : h.ribbon.pattern.Tied v (p.unpair.symm (p.unpair x))
        (p.unpair.symm (p.unpair y)) := by
      refine Relation.ReflTransGen.lift p.unpair.symm ?_ _ _ ht
      rintro a b ⟨l,hl,rfl⟩
      exact ⟨l,hl,(h.wall_inv l a).symm⟩
    simpa only [Equiv.symm_apply_apply] using aux

theorem step (i : Fin 3) (x : p.Positive × Bool) :
    p.unpair (h.ribbon.pattern.step i x) = p.step i (p.unpair x) := by
  unfold Pattern.step
  rw [p.unpair_sign]
  have e : h.ribbon.pattern.sign x = x.2 := rfl
  rw [e]
  split <;> exact h.wall _ _

theorem link (i : Fin 3) (x y : p.Positive × Bool) :
    h.ribbon.pattern.link i x y ↔ p.link i (p.unpair x) (p.unpair y) := by
  have he (n : ℕ) :
      p.unpair ((h.ribbon.pattern.step i)^[n] x) = (p.step i)^[n] (p.unpair x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',h.step,ih,iterate_succ_apply']
  unfold Pattern.link
  apply exists_congr
  intro n
  rw [← he,p.unpair.injective.eq_iff]

end FourAround
end Pattern

theorem Ribbon.fourAround {D : Type} [Fintype D] (r : Ribbon D) :
    r.pattern.FourAround := by
  rw [r.pattern.four_iff_rule]
  rintro ⟨d,s⟩
  exact ⟨rfl,fun e => r.free d (congrArg Prod.fst e)⟩

namespace Tiling
variable {S : Type} [TopologicalSpace X] [DiscreteTopology X] [TopologicalSpace S]
variable {p : Pattern X} [Fintype X] (t : Tiling p S) (h : p.FourAround)

/-- Keep the given ambient space and triangular maps. Only the indexing
    changes, with all barycentric coordinates preserved. -/
def normalize : Tiling h.ribbon.pattern S where
  tile u := t.tile (p.unpair u.1,u.2)
  cont := t.cont.comp ((continuous_of_discreteTopology (f:=p.unpair)).comp
    continuous_fst |>.prodMk continuous_snd)
  onto := by
    intro s
    obtain ⟨⟨x,v⟩,rfl⟩ := t.onto s
    exact ⟨(p.unpair.symm x,v),by simp⟩
  seams := by
    rintro ⟨x,v⟩ ⟨y,w⟩
    exact (t.seams (p.unpair x,v) (p.unpair y,w)).trans
      (and_congr_right' (h.tied v x y).symm)

@[simp] theorem normalize_tile (u : (p.Positive × Bool) × Tri) :
    (t.normalize h).tile u = t.tile (p.unpair u.1,u.2) := rfl

theorem normalize_star (i : Fin 3) (d : p.Positive × Bool) :
    (t.normalize h).star i d = t.star i (p.unpair d) := by
  ext s
  obtain ⟨u,rfl⟩ := (t.normalize h).onto s
  rw [(t.normalize h).star_tile,normalize_tile,t.star_tile,h.link]

theorem normalize_frame (i : Fin 3) : (t.normalize h).frame i = t.frame i := by
  ext s
  obtain ⟨u,rfl⟩ := (t.normalize h).onto s
  rw [(t.normalize h).frame_tile,normalize_tile,t.frame_tile]
end Tiling

#print axioms Pattern.four_iff_rule
#print axioms Ribbon.fourAround
#print axioms Pattern.FourAround.wall
#print axioms Pattern.FourAround.link
#print axioms Tiling.normalize
#print axioms Tiling.normalize_star
#print axioms Tiling.normalize_frame
end GridGenus.Top
end
