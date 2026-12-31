import GridGenus
/-!
A rotation system on the actual vertices of a finite rectangular grid.
Each axis has two slots: P joins pairs starting at an even coordinate,
N joins pairs starting at an odd coordinate. Omit slots going out of bounds.
-/
namespace GridGenus.Upper
set_option autoImplicit false
set_option maxHeartbeats 2000000

def Inside (A B C : Nat) (v : Point) : Prop := v.x < A ∧ v.y < B ∧ v.z < C

def ordinary (n t : Nat) : Prop := t = 0 ∨ (t+1 = n ∧ t%2 = 1)
def leftover (n t : Nat) : Prop := t+1 = n ∧ t%2 = 0
def Border (n t m s : Nat) : Prop :=
  (ordinary n t ∧ leftover m s) ∨ (leftover n t ∧ ordinary m s)
def Rim (A B C : Nat) (p v : Point) : Prop :=
  (p.x ≠ v.x ∧ Border B v.y C v.z) ∨
  (p.y ≠ v.y ∧ Border A v.x C v.z) ∨
  (p.z ≠ v.z ∧ Border A v.x B v.y)

inductive Dir where
  | px | nz | py | nx | pz | ny
  deriving DecidableEq, Repr
open Dir

instance allDirDecidable (P : Dir → Prop) [DecidablePred P] : Decidable (∀ i, P i) :=
  decidable_of_iff (P px ∧ P nz ∧ P py ∧ P nx ∧ P pz ∧ P ny)
    ⟨fun ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ d => by cases d <;> assumption,
      fun h => ⟨h px,h nz,h py,h nx,h pz,h ny⟩⟩

def axis : Dir → Nat
| px | nx => 0
| py | ny => 1
| pz | nz => 2

def shift : Bool → Dir → Dir
| true, px | false, py => nz
| true, nz | false, nx => py
| true, py | false, pz => nx
| true, nx | false, ny => pz
| true, pz | false, px => ny
| true, ny | false, nz => px

def phase (v : Point) : Bool := decide ((v.x + v.y + v.z)%2 = 0)

def ok (n t k : Nat) : Bool :=
  if t%2 = k then decide (t+1 < n) else decide (0 < t)
def mate (t k : Nat) : Nat := if t%2 = k then t+1 else t-1

def active (A B C : Nat) (v : Point) : Dir → Bool
| px => ok A v.x 0
| nx => ok A v.x 1
| py => ok B v.y 0
| ny => ok B v.y 1
| pz => ok C v.z 0
| nz => ok C v.z 1

def go (d : Dir) (v : Point) : Point :=
  match d with
  | px => {v with x := mate v.x 0}
  | nx => {v with x := mate v.x 1}
  | py => {v with y := mate v.y 0}
  | ny => {v with y := mate v.y 1}
  | pz => {v with z := mate v.z 0}
  | nz => {v with z := mate v.z 1}

def idx (p v : Point) : Dir :=
  if p.x ≠ v.x then (if (min p.x v.x)%2 = 0 then px else nx)
  else if p.y ≠ v.y then (if (min p.y v.y)%2 = 0 then py else ny)
  else (if (min p.z v.z)%2 = 0 then pz else nz)

/-- Look up to four places ahead. At most three slots can be absent. -/
def slot (m : Dir → Bool) (b : Bool) (i : Dir) : Dir :=
  let j := shift b i
  let k := shift b j
  let l := shift b k
  if m j then j else if m k then k else if m l then l else shift b l

def nxt (A B C : Nat) (p v : Point) : Point :=
  go (slot (active A B C v) (phase v) (idx p v)) v
def advance (A B C : Nat) (e : Point × Point) : Point × Point :=
  (e.2, nxt A B C e.1 e.2)
def Four (A B C : Nat) (p v : Point) : Prop :=
  let f := advance A B C
  f (f (f (f (p,v)))) = (p,v)
def iterate {α : Type} (f : α → α) : Nat → α → α
| 0, x => x
| n+1, x => f (iterate f n x)

variable {A B C n t k : Nat} {p v : Point} {d : Dir}

theorem p_missing (ht : t < n) : ok n t 0 = false ↔ leftover n t := by
  simp only [ok, leftover]
  split <;> simp <;> omega

theorem n_missing (ht : t < n) : ok n t 1 = false ↔ ordinary n t := by
  simp only [ok, ordinary]
  split <;> simp <;> omega

theorem at_least_one (hn : 2 ≤ n) (ht : t < n) : ok n t 0 = true ∨ ok n t 1 = true := by
  simp only [ok]
  split <;> split <;> simp <;> omega

theorem back_one (ht : t < n) (hk : k ≤ 1) (h : ok n t k = true) :
    mate t k < n ∧ close (mate t k) t ∧ ok n (mate t k) k = true ∧ mate (mate t k) k = t := by
  unfold ok mate at *
  unfold close
  split at h <;> simp_all <;> (try split) <;> omega

theorem back (hv : Inside A B C v) (h : active A B C v d = true) :
    Inside A B C (go d v) ∧ Step (go d v) v ∧ active A B C (go d v) d = true ∧
      go d (go d v) = v := by
  obtain ⟨x,y,z⟩ := v
  obtain ⟨hx,hy,hz⟩ := hv
  cases d <;> simp only [active, go, Inside, Step, Point.mk.injEq] at *
  · obtain ⟨ht,hc,ha,hb⟩ := back_one hx (by decide) h
    exact ⟨⟨ht,hy,hz⟩, .inl ⟨hc,trivial,trivial⟩, ha,hb,trivial,trivial⟩
  · obtain ⟨ht,hc,ha,hb⟩ := back_one hz (by decide) h
    exact ⟨⟨hx,hy,ht⟩, .inr (.inr ⟨hc,trivial,trivial⟩), ha,trivial,trivial,hb⟩
  · obtain ⟨ht,hc,ha,hb⟩ := back_one hy (by decide) h
    exact ⟨⟨hx,ht,hz⟩, .inr (.inl ⟨hc,trivial,trivial⟩), ha,trivial,hb,trivial⟩
  · obtain ⟨ht,hc,ha,hb⟩ := back_one hx (by decide) h
    exact ⟨⟨ht,hy,hz⟩, .inl ⟨hc,trivial,trivial⟩, ha,hb,trivial,trivial⟩
  · obtain ⟨ht,hc,ha,hb⟩ := back_one hz (by decide) h
    exact ⟨⟨hx,hy,ht⟩, .inr (.inr ⟨hc,trivial,trivial⟩), ha,trivial,trivial,hb⟩
  · obtain ⟨ht,hc,ha,hb⟩ := back_one hy (by decide) h
    exact ⟨⟨hx,ht,hz⟩, .inr (.inl ⟨hc,trivial,trivial⟩), ha,trivial,hb,trivial⟩

theorem identify (h : active A B C v d = true) : idx (go d v) v = d := by
  cases d <;> simp [active, go, idx, mate, ok] at * <;>
    split at h <;> simp_all <;> (try split) <;> (try split) <;> first | rfl | omega

theorem decode (hp : Inside A B C p) (hv : Inside A B C v) (s : Step p v) :
    active A B C v (idx p v) = true ∧ go (idx p v) v = p := by
  obtain ⟨a,b,c⟩ := p
  obtain ⟨x,y,z⟩ := v
  simp only [Inside, Step, close] at hp hv s
  rcases s with ⟨h,rfl,rfl⟩ | ⟨h,rfl,rfl⟩ | ⟨h,rfl,rfl⟩ <;>
    simp [idx] <;> (try split) <;> (try omega) <;> (try split) <;>
    simp [active, go, ok, mate] <;> (try split) <;> (try simp) <;> (try split) <;> omega

theorem phase_step (s : Step p v) : phase p = !(phase v) := by
  apply Bool.eq_iff_iff.mpr
  simp [phase, Step, close] at *
  omega

theorem step_rev (s : Step p v) : Step v p := by
  unfold Step close at *
  omega

end GridGenus.Upper

