import TopoImports

/-!
Finite families of labelled triangular sectors. Wall i is the edge opposite
vertex i. Paired walls reverse orientation. The two other walls determine
the successor around a corner of type i.
-/
namespace GridGenus.Top
set_option autoImplicit false

structure Pattern (X : Type) where
  wall : Fin 3 → X → X
  flip : ∀ i x, wall i (wall i x) = x
  sign : X → Bool
  opposite : ∀ i x, sign (wall i x) = !sign x

def j (i : Fin 3) : Fin 3 := i+1
def k (i : Fin 3) : Fin 3 := i+2

variable {X : Type}

def Pattern.step (p : Pattern X) (i : Fin 3) (x : X) : X :=
  if p.sign x then p.wall (j i) x else p.wall (k i) x

def Pattern.link (p : Pattern X) (i : Fin 3) (x y : X) :=
  ∃ n : ℕ, ((p.step i)^[n]) x = y

structure Numbering (p : Pattern X) (i : Fin 3) (a : X) where
  n : ℕ
  pos : 0 < n
  id : X → ℕ
  lt : ∀ x, id x < n
  advance : ∀ x, p.link i a x → id (p.step i x) = (id x + 1) % n
  inj : ∀ x, p.link i a x → ∀ y, p.link i a y → id x = id y → x=y
  onto : ∀ d < n, ∃ x, p.link i a x ∧ id x=d

end GridGenus.Top
