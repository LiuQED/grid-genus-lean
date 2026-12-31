import Orbits

namespace GridGenus.Thin
set_option autoImplicit false

/-- The two new stars and the three attachment points in the previous section. -/
structure Block where
  m : Point
  r : Point
  u : Fin 3 → Point
  v : Fin 3 → Point
  l : Fin 3 → Point

def Block.fresh (b : Block) : List Point :=
  [b.m,b.u 0,b.u 1,b.u 2,b.r,b.v 0,b.v 1,b.v 2]

def Block.ok (b : Block) (vs : List Point) : Prop :=
  (b.fresh ++ vs).Nodup ∧ (∀ i, b.l i ∈ vs) ∧
    (∀ i, Step b.m (b.u i) ∧ Step b.r (b.v i) ∧
      Step (b.u i) (b.v i) ∧ Step (b.u i) (b.l i))

inductive Build : Nat → List Point → Prop where
  | root (p : Point) : Build 0 [p]
  | twig {p v : Point} {vs : List Point} {k : Nat} :
      Build k vs → v ∈ vs → p ∉ vs → Step p v → Build k (p::vs)
  | block {k : Nat} {vs : List Point} (b : Block) :
      Build k vs → b.ok vs → Build (k+1) (b.fresh ++ vs)

end GridGenus.Thin
