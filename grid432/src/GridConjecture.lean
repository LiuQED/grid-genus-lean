import GridRecovery

noncomputable section
namespace GridGenus.Top
open Set Topology Function Suppression
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- The grid is the ordinary union of closed unit lattice segments in
real 3-space. Only the topological embedding into the polygon surface
is requested. In particular no rotation or cellularity is an input. -/
def attainableGenera (A B C : ℕ) : Set ℕ :=
  {k | ∃ m : ↥(gridLines A B C) → Polygon.Surface k, IsEmbedding m}

variable {A B C : ℕ}
variable (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C)

include ha hb hc in
theorem grid_lower {Y : Type} [TopologicalSpace Y] {k : ℕ}
    (hg : Polygon.HasGenus Y k) (m : ↥(gridLines A B C) → Y) (hm : IsEmbedding m) :
    genus A B C ≤ k := by
  letI := (Polygon.surface k).1.1
  letI : T2Space Y := (Classical.choice hg).isEmbedding.t2Space
  obtain ⟨_,_,_,_,_,_,lo,hi⟩ := recover_embedding ha hb hc hm hg
  exact lo.trans hi

include ha hb hc in
theorem grid_attained : genus A B C ∈ attainableGenera A B C := by
  obtain ⟨f,c,s,_,emb,_,eu,_⟩ := upper_continuous ha hb hc
  let t := (flagRibbon c).pattern.canonical
  letI := s.1
  letI := s.2.2.1
  obtain ⟨k,hk⟩ := t.exists_genus
  have eq := (Polygon.euler_genus_iff hk t (flagRibbon c).fourAround _).mp eu
  obtain ⟨e⟩ := hk
  rw [eq]
  exact ⟨e ∘ gridLinesEmbed c,e.isEmbedding.comp emb⟩

include ha hb hc in
theorem grid_least : IsLeast (attainableGenera A B C) (genus A B C) := by
  refine ⟨grid_attained ha hb hc,?_⟩
  rintro k ⟨m,hm⟩
  exact grid_lower ha hb hc (Polygon.model_genus k) m hm

include ha hb hc in
theorem grid_minimum_cellular {Y : Type} [TopologicalSpace Y]
    (hg : Polygon.HasGenus Y (genus A B C))
    (m : ↥(gridLines A B C) → Y) (hm : IsEmbedding m) :
    Cellular (range m) ∧ DiskCuts (range m) := by
  letI := (Polygon.surface (genus A B C)).1.1
  letI : T2Space Y := (Classical.choice hg).isEmbedding.t2Space
  letI := lines_connected ha hb hc
  refine classicalYoungsCuts hg (isConnected_range hm.continuous) (finite_grid hm) ?_
  intro Z tz hz k hk f hf
  exact grid_lower ha hb hc hk (f ∘ hm.toHomeomorph) (hf.comp hm.toHomeomorph.isEmbedding)

/-- A single theorem for the value, existence, universal lower bound and
the original complement of every minimizer. Here A, B, C count vertices. -/
theorem grid_end_to_end (A B C : ℕ) (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C) :
    4 * (genus A B C : ℤ) = fourGenus A B C ∧
    (∃ m : ↥(gridLines A B C) → Polygon.Surface (genus A B C), IsEmbedding m) ∧
    (∀ {Y : Type} [TopologicalSpace Y] {k : ℕ}, Nonempty (Y ≃ₜ Polygon.Surface k) →
      ∀ m : ↥(gridLines A B C) → Y, IsEmbedding m → genus A B C ≤ k) ∧
    (∀ {Y : Type} [TopologicalSpace Y], Nonempty (Y ≃ₜ Polygon.Surface (genus A B C)) →
      ∀ m : ↥(gridLines A B C) → Y, IsEmbedding m → Cellular (range m) ∧ DiskCuts (range m)) :=
  ⟨(grid_genus A B C ha hb hc).1,grid_attained ha hb hc,
    fun {_} _ {_} => grid_lower ha hb hc,fun {_} _ => grid_minimum_cellular ha hb hc⟩

end GridGenus.Top
end

noncomputable section
namespace GridGenus.Top
open Set Topology Function Suppression
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace MillichapSalinas

/-- Path lengths are now numbers of edges as in the paper. The value is
defined from continuous embeddings alone. `least` below also proves that
this set is nonempty and the infimum is attained. -/
def gamma (x y z : ℕ) : ℕ := sInf (attainableGenera (x+1) (y+1) (z+1))

variable {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
include hx hy hz

theorem evaluate : gamma x y z = genus (x+1) (y+1) (z+1) :=
  (grid_least (A:=x+1) (B:=y+1) (C:=z+1) (by omega) (by omega) (by omega)).csInf_eq

theorem least : IsLeast (attainableGenera (x+1) (y+1) (z+1)) (gamma x y z) := by
  rw [evaluate hx hy hz]
  exact grid_least (by omega) (by omega) (by omega)

/-- The three sharp cases in Proposition 3, with denominators cleared.
This version proves exact divisibility without truncated division. -/
theorem one_even (px : x%2 = 1) (py : y%2 = 1) (pz : z%2 = 0) :
    4 * (gamma x y z + 1) =
    4 * gamma x y (z-1) + (x+1)*(y+1) := by
  rw [evaluate hx hy hz,evaluate hx hy (show 1 ≤ z-1 by omega),Nat.sub_add_cancel hz]
  exact GridGenus.Surface.prop3_one x y z hx hy hz px py pz

theorem two_even (px : x%2 = 1) (py : y%2 = 0) (pz : z%2 = 0) :
    4 * (gamma x y z + 1) =
    4 * gamma x (y-1) (z-1) + (x+1)*(y+z) := by
  rw [evaluate hx hy hz,evaluate hx (show 1 ≤ y-1 by omega) (show 1 ≤ z-1 by omega),
    Nat.sub_add_cancel hy,Nat.sub_add_cancel hz]
  exact GridGenus.Surface.prop3_two x y z hx hy hz px py pz

theorem three_even (px : x%2 = 0) (py : y%2 = 0) (pz : z%2 = 0) :
    4 * (gamma x y z + 1) =
    4 * gamma (x-1) (y-1) (z-1) + (x*y + x*z + y*z) := by
  rw [evaluate hx hy hz,evaluate (show 1 ≤ x-1 by omega) (show 1 ≤ y-1 by omega)
    (show 1 ≤ z-1 by omega),Nat.sub_add_cancel hx,Nat.sub_add_cancel hy,Nat.sub_add_cancel hz]
  exact GridGenus.Surface.prop3_three x y z hx hy hz px py pz

/-- Conjecture 1, in the axis order of Proposition 3. -/
theorem conjecture_one :
    (x%2 = 1 → y%2 = 1 → z%2 = 0 →
      gamma x y z = gamma x y (z-1) + (x+1)*(y+1)/4 - 1) ∧
    (x%2 = 1 → y%2 = 0 → z%2 = 0 →
      gamma x y z = gamma x (y-1) (z-1) + (x+1)*(y+z)/4 - 1) ∧
    (x%2 = 0 → y%2 = 0 → z%2 = 0 →
      gamma x y z = gamma (x-1) (y-1) (z-1) + (x*y+x*z+y*z)/4 - 1) := by
  refine ⟨?_,?_,?_⟩
  · intro a b c
    have h := one_even hx hy hz a b c
    omega
  · intro a b c
    have h := two_even hx hy hz a b c
    omega
  · intro a b c
    have h := three_even hx hy hz a b c
    omega

end MillichapSalinas

end GridGenus.Top
end

noncomputable section
namespace GridGenus.Top
open Set Topology Function Suppression
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace MillichapSalinas
variable {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
include hx hy hz

/-- Permuting axes is valid for the topological minimum. -/
theorem axes :
    gamma x y z = gamma y x z ∧ gamma x y z = gamma x z y := by
  rw [evaluate hx hy hz,evaluate hy hx hz,evaluate hx hz hy]
  have a := (grid_genus (x+1) (y+1) (z+1) (by omega) (by omega) (by omega)).2
  have b := (grid_genus (y+1) (x+1) (z+1) (by omega) (by omega) (by omega)).2
  have c := (grid_genus (x+1) (z+1) (y+1) (by omega) (by omega) (by omega)).2
  exact ⟨le_antisymm (a.2 _ ((swapAB ..).mpr b.1)) (b.2 _ ((swapAB ..).mp a.1)),
    le_antisymm (a.2 _ ((swapBC ..).mpr c.1)) (c.2 _ ((swapBC ..).mp a.1))⟩

/-- The case of one even path length. There is no division or
subtraction in this form. -/
theorem one_value (px : x%2 = 1) (py : y%2 = 1) (pz : z%2 = 0) :
    4 * gamma x y z + z = x*y*z := by
  rw [evaluate hx hy hz]
  have k := (grid_genus (x+1) (y+1) (z+1) (by omega) (by omega) (by omega)).1
  have a : (x+1)%2 = 0 := by omega
  have b : (y+1)%2 = 0 := by omega
  have c : (z+1)%2 = 1 := by omega
  have w : 4 * (genus (x+1) (y+1) (z+1) : ℤ) + z = (x:ℤ)*y*z := by
    rw [k]
    simp [fourGenus,answer,a,b,c]
    ring
  exact_mod_cast w

/-- The case of at least two even path lengths. -/
theorem at_least_two (py : y%2 = 0) (pz : z%2 = 0) :
    4 * gamma x y z = x*y*z := by
  rw [evaluate hx hy hz]
  have k := (grid_genus (x+1) (y+1) (z+1) (by omega) (by omega) (by omega)).1
  have b : (y+1)%2 = 1 := by omega
  have c : (z+1)%2 = 1 := by omega
  have w : 4 * (genus (x+1) (y+1) (z+1) : ℤ) = (x:ℤ)*y*z := by
    rw [k]
    rcases (show (x+1)%2 = 0 ∨ (x+1)%2 = 1 by omega) with a|a <;>
      simp [fourGenus,answer,a,b,c]
    all_goals ring
  exact_mod_cast w

/-- All orders of the axes, with only the positive-length and parity
hypotheses of Conjecture 1. The correction is the unique even length
if there is one, and zero if two or more lengths are even. -/
theorem all_orders (someEven : x%2=0 ∨ y%2=0 ∨ z%2=0) :
    4 * gamma x y z +
      (if y%2=1 ∧ z%2=1 then x else if x%2=1 ∧ z%2=1 then y else
        if x%2=1 ∧ y%2=1 then z else 0) = x*y*z := by
  rcases (show x%2=0 ∨ x%2=1 by omega) with a|a <;>
    rcases (show y%2=0 ∨ y%2=1 by omega) with b|b <;>
    rcases (show z%2=0 ∨ z%2=1 by omega) with c|c <;> simp [a,b,c]
  · exact at_least_two hx hy hz b c
  · rw [(axes hx hy hz).2,(axes hx hz hy).1,at_least_two hz hx hy a b]
    ring
  · rw [(axes hx hy hz).1,at_least_two hy hx hz a c]
    ring
  · rw [(axes hx hy hz).1,(axes hy hx hz).2,one_value hy hz hx b c a]
    ring
  · exact at_least_two hx hy hz b c
  · rw [(axes hx hy hz).2,one_value hx hz hy a c b]
    ring
  · exact one_value hx hy hz a b c
  · omega

end MillichapSalinas

end GridGenus.Top
end

#print GridGenus.Top.Suppression.Induced
#check GridGenus.Top.Suppression.recover_embedding
#check GridGenus.Top.grid_end_to_end
#print GridGenus.Top.attainableGenera
#print GridGenus.Top.MillichapSalinas.gamma
#check GridGenus.Top.MillichapSalinas.least
#check GridGenus.Top.MillichapSalinas.conjecture_one
#check GridGenus.Top.MillichapSalinas.all_orders
#print axioms Schoenflies.jordan_schoenflies_of_homeomorph
#print axioms GridGenus.Top.DiskStar.planeSchoenflies
#print axioms GridGenus.Top.insertLinear
#print axioms GridGenus.Top.insertRadial
#print axioms GridGenus.Top.relativeTriangulation
#print axioms GridGenus.Top.insertOne
#print axioms GridGenus.Top.polygonClassification
#print axioms GridGenus.Top.fullYoungs
#print axioms GridGenus.Top.youngsVerified
#print axioms GridGenus.Top.classicalYoungs
#print axioms GridGenus.Top.finiteGraphTriangulation
#print axioms GridGenus.Top.classicalYoungsCuts
#print axioms GridGenus.Top.lowerFiniteGraph
#print axioms GridGenus.Top.youngsEmbedding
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
