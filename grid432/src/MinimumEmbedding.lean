import GridConjecture

/-!
This file states the result directly for continuous injective maps.
The parameters are the three positive path lengths (numbers of edges).
-/
noncomputable section
namespace GridGenus.Top.MillichapSalinas
open Set Topology Function
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem continuous_embedding {A B C k : ℕ} {Y : Type} [TopologicalSpace Y]
    (hg : Nonempty (Y ≃ₜ Polygon.Surface k)) {m : ↥(gridLines A B C) → Y}
    (hm : Continuous m) (hi : Injective m) : IsEmbedding m := by
  letI := (Polygon.surface k).1.1
  letI : T2Space Y := (Classical.choice hg).isEmbedding.t2Space
  haveI : CompactSpace ↥(gridLines A B C) := by
    apply isCompact_iff_compactSpace.mp
    rw [← Straight.realization_range]
    exact isCompact_range (Straight.realization_continuous A B C)
  exact (hm.isClosedEmbedding hi).isEmbedding

/-- A direct statement of the exact minimum. No auxiliary rotation,
Euler characteristic or graph genus function occurs in its statement. -/
theorem sharp (x y z : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (even : x%2=0 ∨ y%2=0 ∨ z%2=0) :
    IsLeast {k : ℕ | ∃ m : ↥(gridLines (x+1) (y+1) (z+1)) → Polygon.Surface k,
      Continuous m ∧ Injective m}
      ((x*y*z - (if y%2=1 ∧ z%2=1 then x else if x%2=1 ∧ z%2=1 then y else
        if x%2=1 ∧ y%2=1 then z else 0))/4) := by
  have eq := all_orders hx hy hz even
  have val : (x*y*z - (if y%2=1 ∧ z%2=1 then x else if x%2=1 ∧ z%2=1 then y else
        if x%2=1 ∧ y%2=1 then z else 0))/4 = gamma x y z := by omega
  rw [val]
  have h := least hx hy hz
  obtain ⟨m,hm⟩ := h.1
  refine ⟨⟨m,hm.continuous,hm.injective⟩,?_⟩
  rintro k ⟨f,hf,hi⟩
  exact h.2 ⟨f,continuous_embedding (Polygon.model_genus k) hf hi⟩

/-- Every embedding at the stated value is minimal among all continuous
injections into all homeomorphic models. Its own complementary regions
are disks and it admits the finite cutting decomposition. -/
theorem optimal {x y z k : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (even : x%2=0 ∨ y%2=0 ∨ z%2=0)
    (value : 4*k + (if y%2=1 ∧ z%2=1 then x else if x%2=1 ∧ z%2=1 then y else
        if x%2=1 ∧ y%2=1 then z else 0) = x*y*z)
    {Y : Type} [TopologicalSpace Y] (hg : Nonempty (Y ≃ₜ Polygon.Surface k))
    (m : ↥(gridLines (x+1) (y+1) (z+1)) → Y) (hm : Continuous m) (hi : Injective m) :
    Cellular (range m) ∧ DiskCuts (range m) ∧
    ∀ {Z : Type} [TopologicalSpace Z] {j : ℕ}, Nonempty (Z ≃ₜ Polygon.Surface j) →
      ∀ f : ↥(gridLines (x+1) (y+1) (z+1)) → Z, Continuous f → Injective f → k ≤ j := by
  have eq : k = genus (x+1) (y+1) (z+1) := by
    rw [← evaluate hx hy hz]
    have h := all_orders hx hy hz even
    omega
  subst k
  obtain ⟨cell,cuts⟩ := grid_minimum_cellular (by omega) (by omega) (by omega) hg m
    (continuous_embedding hg hm hi)
  refine ⟨cell,cuts,?_⟩
  intro Z tz j hj f hf fi
  exact grid_lower (by omega) (by omega) (by omega) hj f (continuous_embedding hj hf fi)

#check sharp
#check optimal
#print axioms continuous_embedding
#print axioms sharp
#print axioms optimal
end GridGenus.Top.MillichapSalinas
end
