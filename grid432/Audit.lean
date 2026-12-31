import MinimumEmbedding

/-!
Acceptance tests independent of the intermediate proofs. In particular, a
closed proof of a weakened alias will not pass these type checks.
-/
open Set Topology Function
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 900000

example : ∀ c : {z : ℝ × ℝ // ‖z‖ = 1} → ℝ × ℝ,
    IsEmbedding c → ∃ e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), ∀ z, e z.val = c z :=
  DiskStar.planeSchoenflies

example : ∀ {D : Type} [TopologicalSpace D] [Fintype D] [DiscreteTopology D]
    (r : Ribbon D), ChamberConnected r.pattern →
      ∀ A : Set D, Patch.Symmetric r A →
        ∀ a : unitInterval → r.pattern.Space, Insertion (r.skeletonPart A) a →
          LinearCover (r.skeletonPart A ∪ range a) → Filled (r.skeletonPart A ∪ range a) :=
  insertLinear

example : ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] {k : ℕ},
    Nonempty (Y ≃ₜ Polygon.Surface k) → ∀ A : Set Y, IsConnected A → ArcNetwork A →
      ∃ (X : Type) (_ : Fintype X) (_ : TopologicalSpace X) (_ : DiscreteTopology X)
        (q : Pattern X), q.FourAround ∧ ∃ u : Tiling q Y, u.Subcomplex A :=
  relativeTriangulation

example : ∀ {Y : Type} [TopologicalSpace Y], OrientableSurface Y →
    ∃ k, Nonempty (Y ≃ₜ Polygon.Surface k) :=
  polygonClassification

-- The original quantifiers, the single vertex, arbitrary topological
-- competitors, the actual connected components and the round open disk.
example : ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] {g : ℕ},
    Nonempty (Y ≃ₜ Polygon.Surface g) → ∀ A : Set Y, IsConnected A →
    ((∃ (D : Type) (_ : Fintype D) (_ : TopologicalSpace D) (_ : DiscreteTopology D)
        (R : D → D → Prop) (rev : D → D), Equivalence R ∧ Involutive rev ∧
        (∀ d, rev d ≠ d) ∧ ∃ f : Skeleton.Space R rev → Y, IsEmbedding f ∧ range f = A)
        ∨ ∃ p, A = {p}) →
    (∀ {Z : Type} [TopologicalSpace Z] [T2Space Z] {k : ℕ},
      Nonempty (Z ≃ₜ Polygon.Surface k) → ∀ f : ↥A → Z, IsEmbedding f → g ≤ k) →
    ∀ s ∈ Aᶜ, IsOpen (connectedComponentIn Aᶜ s) ∧
      Nonempty (↥(connectedComponentIn Aᶜ s) ≃ₜ ↥{z : ℝ × ℝ | z.1^2 + z.2^2 < 1}) :=
  fullYoungs

#check DiskStar.planeSchoenflies
#check insertLinear
#check relativeTriangulation
#check polygonClassification
#check fullYoungs
#check youngsEmbedding
#print axioms Schoenflies.jordan_schoenflies_of_homeomorph
#print axioms DiskStar.planeSchoenflies
#print axioms insertLinear
#print axioms insertRadial
#print axioms relativeTriangulation
#print axioms insertOne
#print axioms polygonClassification
#print axioms fullYoungs
#print axioms youngsVerified
#print axioms classicalYoungs
#print axioms finiteGraphTriangulation
#print axioms classicalYoungsCuts
#print axioms lowerFiniteGraph
#print axioms youngsEmbedding

-- Check the outer quantifiers independently of the proof.
example {A B C k : ℕ} (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C)
    {Y : Type} [TopologicalSpace Y] (hg : Nonempty (Y ≃ₜ Polygon.Surface k))
    (m : ↥(gridLines A B C) → Y) (hm : IsEmbedding m) :
    genus A B C ≤ k := grid_lower ha hb hc hg m hm

example {A B C k : ℕ} (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C)
    {Y : Type} [TopologicalSpace Y] [T2Space Y] (hg : Nonempty (Y ≃ₜ Polygon.Surface k))
    (m : ↥(gridLines A B C) → Y) (hm : IsEmbedding m) :
    ∃ (R : Rotation A B C) (fs : List (List Corner)) (j : ℕ),
      Suppression.Induced hm R ∧ Faces R fs ∧ 2*j + A*B*C + fs.length = 2 + edges A B C ∧
        genus A B C ≤ j ∧ j ≤ k :=
  Suppression.recover_embedding ha hb hc hm hg

-- Freeze the meaning of gamma, including the vertex vs. path-length convention.
noncomputable def Audit.paperGamma (x y z : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ m : ↥(gridLines (x+1) (y+1) (z+1)) → Polygon.Surface k, IsEmbedding m}

example : MillichapSalinas.gamma = Audit.paperGamma := rfl

open Audit
section
variable {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
include hx hy hz
example : IsLeast {k : ℕ | ∃ m : ↥(gridLines (x+1) (y+1) (z+1)) → Polygon.Surface k,
    IsEmbedding m} (paperGamma x y z) := MillichapSalinas.least hx hy hz

example (a : x%2 = 1) (b : y%2 = 1) (c : z%2 = 0) :
    4 * (paperGamma x y z + 1) = 4 * paperGamma x y (z-1) + (x+1)*(y+1) :=
  MillichapSalinas.one_even hx hy hz a b c

example (a : x%2 = 1) (b : y%2 = 0) (c : z%2 = 0) :
    4 * (paperGamma x y z + 1) = 4 * paperGamma x (y-1) (z-1) + (x+1)*(y+z) :=
  MillichapSalinas.two_even hx hy hz a b c

example (a : x%2 = 0) (b : y%2 = 0) (c : z%2 = 0) :
    4 * (paperGamma x y z + 1) = 4 * paperGamma (x-1) (y-1) (z-1) + (x*y+x*z+y*z) :=
  MillichapSalinas.three_even hx hy hz a b c

example (e : x%2=0 ∨ y%2=0 ∨ z%2=0) :
    4 * paperGamma x y z +
      (if y%2=1 ∧ z%2=1 then x else if x%2=1 ∧ z%2=1 then y else
        if x%2=1 ∧ y%2=1 then z else 0) = x*y*z :=
  MillichapSalinas.all_orders hx hy hz e
end

-- Check the ambient grid as the union of all, and only, unit lattice edges.
example (p : Point) : xyz p = fun i => ((![p.x,p.y,p.z] i : ℕ) : ℝ) := rfl

example (A B C : ℕ) :
    gridLines A B C = {u : Fin 3 → ℝ | ∃ p v : Point,
      (p.x < A ∧ p.y < B ∧ p.z < C) ∧ (v.x < A ∧ v.y < B ∧ v.z < C) ∧
      (((p.x+1=v.x ∨ v.x+1=p.x) ∧ p.y=v.y ∧ p.z=v.z) ∨
       ((p.y+1=v.y ∨ v.y+1=p.y) ∧ p.x=v.x ∧ p.z=v.z) ∨
       ((p.z+1=v.z ∨ v.z+1=p.z) ∧ p.x=v.x ∧ p.y=v.y)) ∧
      ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ (fun i => (1-r)*xyz v i + r*xyz p i) = u} := rfl

example (k : ℕ) : Polygon.Surface k = (Polygon.standard k).PlaneQuotient := rfl

example (x y z : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (e : x%2=0 ∨ y%2=0 ∨ z%2=0) :
    IsLeast {k : ℕ | ∃ f : ↥(gridLines (x+1) (y+1) (z+1)) → (Polygon.standard k).PlaneQuotient,
      Continuous f ∧ Injective f}
      ((x*y*z - (if y%2=1 ∧ z%2=1 then x else if x%2=1 ∧ z%2=1 then y else
        if x%2=1 ∧ y%2=1 then z else 0))/4) :=
  MillichapSalinas.sharp x y z hx hy hz e

end GridGenus.Top

#print GridGenus.Top.Suppression.Induced
#check GridGenus.Top.Suppression.recover_embedding
#check GridGenus.Top.grid_end_to_end
#print GridGenus.Top.attainableGenera
#print GridGenus.Top.MillichapSalinas.gamma
#check GridGenus.Top.MillichapSalinas.least
#check GridGenus.Top.MillichapSalinas.conjecture_one
#check GridGenus.Top.MillichapSalinas.all_orders
#print axioms GridGenus.Top.Suppression.branch
#print axioms GridGenus.Top.Suppression.chain
#print axioms GridGenus.Top.Suppression.Chain.faces
#print axioms GridGenus.Top.Suppression.Chain.counts
#print axioms GridGenus.Top.Suppression.suppress_counts
#print axioms GridGenus.Top.Suppression.suppress_deficit
#print axioms GridGenus.Top.Suppression.restriction_le
#print axioms GridGenus.Top.Suppression.recover
#print axioms GridGenus.Top.Suppression.recover_embedding
#print axioms GridGenus.Top.grid_lower
#print axioms GridGenus.Top.grid_attained
#print axioms GridGenus.Top.grid_least
#print axioms GridGenus.Top.grid_minimum_cellular
#print axioms GridGenus.Top.grid_end_to_end
#print axioms GridGenus.Top.MillichapSalinas.evaluate
#print axioms GridGenus.Top.MillichapSalinas.least
#print axioms GridGenus.Top.MillichapSalinas.one_even
#print axioms GridGenus.Top.MillichapSalinas.two_even
#print axioms GridGenus.Top.MillichapSalinas.three_even
#print axioms GridGenus.Top.MillichapSalinas.conjecture_one
#print axioms GridGenus.Top.MillichapSalinas.axes
#print axioms GridGenus.Top.MillichapSalinas.all_orders

set_option pp.funBinderTypes true in
#check GridGenus.Top.MillichapSalinas.sharp
#check GridGenus.Top.MillichapSalinas.optimal
#print axioms GridGenus.Top.MillichapSalinas.continuous_embedding
#print axioms GridGenus.Top.MillichapSalinas.sharp
#print axioms GridGenus.Top.MillichapSalinas.optimal
