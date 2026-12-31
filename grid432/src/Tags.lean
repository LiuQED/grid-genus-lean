import LongFaces
namespace GridGenus
open List
set_option autoImplicit false
set_option grind.warning false
set_option maxHeartbeats 1000000
variable {α β : Type} {A B C : Nat}

inductive Tag where
  | row (z y : Nat)
  | col (z x : Nat)
  | side (y z : Nat)
deriving DecidableEq

abbrev Key (ts : List Tag) := Option {x // x ∈ ts}
scoped instance (priority := high) keyBEq (ts : List Tag) : BEq (Key ts) :=
  instBEqOfDecidableEq

def pack (ts : List Tag) (x : Tag) : Key ts :=
  if h : x ∈ ts then some ⟨x,h⟩ else none

theorem pack_eq {ts : List Tag} {x : Tag} {a : {t // t ∈ ts}} :
    pack ts x = some a ↔ x = a.val := by
  unfold pack; split
  · simp [Subtype.ext_iff]
  · next h => simp; intro e; exact h (e.symm ▸ a.property)

def tagsU (ts : List Tag) (hn : ts.Nodup) : UniverseOf (Key ts) where
  keys := none :: ts.attach.map some
  uniq := by
    refine nodup_cons.mpr ⟨by simp, ndmap ?_ (by simp)⟩
    have h : (ts.attach.map (fun t => t.val)).Nodup := by simpa
    exact Pairwise.imp (fun h e => h (congrArg Subtype.val e)) (pairwise_map.mp h)
  all := by intro x; cases x <;> simp

theorem tags_demand {ts : List Tag} (hn : ts.Nodup) (w : List (Key ts))
    (hp : ∀ t : {i // i ∈ ts}, w.count (some t) % 2 = 1) :
    ts.length ≤ odd (tagsU ts hn) w := by
  have d := demand (tagsU ts hn) w Option.isSome (by
    intro x h; cases x with
    | none => contradiction
    | some t => exact hp t)
  have e : (ts.attach.map some).filter Option.isSome = ts.attach.map some := by
    apply filter_eq_self.mpr; intro a ha; obtain ⟨x,_,rfl⟩ := mem_map.mp ha; rfl
  simpa [tagsU,e] using d

def pairTags (f : Nat → Nat → Tag) (n first size : Nat) :=
  ((range size).map (fun i => f 0 (i+first))) ++
  ((range size).map (fun i => f (n-1) (i+first)))

def needs (A B C : Nat) : List Tag :=
  pairTags Tag.row C 1 (B-2) ++
  pairTags Tag.col C 1 (if B%2=1 then A-2 else 0) ++
  pairTags Tag.side B 2 (C-4)

theorem pair_unique {f : Nat → Nat → Tag} {n i m : Nat} (hn : 2 ≤ n)
    (hf : ∀ a b c d, f a b = f c d → a = c ∧ b = d) : (pairTags f n i m).Nodup := by
  unfold pairTags
  apply ndcat (ndmap nodup_range ?_) (ndmap nodup_range ?_)
  · intro x hx he
    obtain ⟨a,_,rfl⟩ := mem_map.mp hx
    obtain ⟨b,_,eq⟩ := mem_map.mp he
    have := (hf _ _ _ _ eq).1; omega
  all_goals intro a _ b _ eq; have := (hf _ _ _ _ eq).2; omega

theorem needs_nd (hb : 2 ≤ B) (hc : 2 ≤ C) : (needs A B C).Nodup := by
  unfold needs
  refine ndcat (ndcat (pair_unique hc (by simp)) (pair_unique hc (by simp)) ?_)
    (pair_unique hb (by simp)) ?_
  all_goals intro x; cases x <;> simp [pairTags]

def quota (A B C : Nat) := 2*(B-2) + 2*(if B%2=1 then A-2 else 0) + 2*(C-4)
@[simp] theorem needs_length (A B C : Nat) : (needs A B C).length = quota A B C := by
  simp [needs, pairTags, quota]; omega

def samplesOf (B C : Nat) (ts : List Tag) :=
  stamps B C (fun z y => pack ts (.row z y)) (fun z x => pack ts (.col z x))
    (fun y z => pack ts (.side y z))

def marked (B C : Nat) (t : Tag) (d : Corner) : Nat :=
  match t with
  | .row z y => if ((d.v.z = 0 ∨ d.v.z+1=C) ∧ d.p.z=d.v.z ∧ d.v.z=d.q.z) ∧
      d.v.z = z ∧ d.v.y = y then 1 else 0
  | .col z x => if ((d.v.z = 0 ∨ d.v.z+1=C) ∧ d.p.z=d.v.z ∧ d.v.z=d.q.z) ∧
      d.v.z = z ∧ d.v.x = x then 1 else 0
  | .side y z => if onSide B C d.p d.v d.q ∧ d.v.y = y ∧ d.v.z = z then 1 else 0

theorem sample_count (B C : Nat) (ts : List Tag) (a : {t // t ∈ ts}) (d : Corner) :
    (samplesOf B C ts d).count (some a) = marked B C a.val d := by
  have no : ((d.v.z = 0 ∨ d.v.z+1=C) ∧ d.p.z=d.v.z ∧ d.v.z=d.q.z) →
      onSide B C d.p d.v d.q = false := by simp [onSide]; omega
  unfold samplesOf stamps
  obtain ⟨t,h⟩ := a
  cases t <;> simp only [marked] <;>
    split <;> (try split) <;>
    simp [count_cons, beq_iff_eq, pack_eq, *] <;> (try grind)

end GridGenus

