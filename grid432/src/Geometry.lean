import GridGenus
namespace GridGenus
structure Corner where
  p : Point
  v : Point
  q : Point
deriving DecidableEq
def inside (A B C : Nat) (v : Point) : Prop := v.x < A ∧ v.y < B ∧ v.z < C
def good (A B C : Nat) (d : Corner) : Prop :=
  inside A B C d.p ∧ inside A B C d.v ∧ inside A B C d.q ∧
    Step d.p d.v ∧ Step d.v d.q ∧ d.p ≠ d.q
def joins (d e : Corner) : Prop := d.v = e.p ∧ d.q = e.v
def cyc (w : List Corner) : Prop :=
  ∀ l d r, w = l ++ d::r → ∀ e t, r ++ l ++ [d] = e::t → joins d e
def FaceOK (A B C : Nat) (w : List Corner) : Prop :=
  (∀d∈w, good A B C d) ∧ cyc w ∧ 4 ≤ w.length ∧ w.length%2=0
def stamps {α : Type} (B C : Nat) (row col side : Nat → Nat → α) (d : Corner) : List α :=
  if (d.v.z = 0 ∨ d.v.z+1=C) ∧ d.p.z=d.v.z ∧ d.v.z=d.q.z then
    [row d.v.z d.v.y,col d.v.z d.v.x]
  else if onSide B C d.p d.v d.q then [side d.v.y d.v.z] else []
end GridGenus

