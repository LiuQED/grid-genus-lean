import TopoImports

/-!
Two continuous maps from the same compact parametrizing space give
homeomorphic pieces whenever they have the same fibres on these pieces.
No local Euclidean assumption, and in fact no openness, is required here.
-/

namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
variable {K S E : Type} [TopologicalSpace K] [CompactSpace K]
  [TopologicalSpace S] [T2Space S] [TopologicalSpace E]

/-- Compute preimages of closed sets in E by taking their closed preimages
in the *whole* compact parameter space, then projecting to S. This avoids
incorrectly assuming that the parameters of the selected piece are compact. -/
private theorem fan_continuous (q : K → S) (f : K → E) (hq : Continuous q)
    (hf : Continuous f) (U : Set S) (V : Set E) (su : U ⊆ Set.range q)
    (g : U → V) (spec : ∀ (x : K) (hx : q x ∈ U), (g ⟨q x,hx⟩).val = f x) :
    Continuous g := by
  apply continuous_induced_rng.mpr
  rw [continuous_iff_isClosed]
  intro C hC
  have hc : IsClosed (q '' (f ⁻¹' C)) := ((hC.preimage hf).isCompact.image hq).isClosed
  have eq : (Subtype.val ∘ g) ⁻¹' C = (Subtype.val : U → S) ⁻¹' (q '' (f ⁻¹' C)) := by
    ext u
    constructor
    · intro h
      obtain ⟨x,e⟩ := su u.property
      have hx : q x ∈ U := e.symm ▸ u.property
      have hu : (⟨q x,hx⟩ : U) = u := Subtype.ext e
      refine ⟨x,?_,e⟩
      change f x ∈ C
      rw [← spec x hx,hu]
      exact h
    · rintro ⟨x,hx,e⟩
      have hu : q x ∈ U := e.symm ▸ u.property
      have eq : (⟨q x,hu⟩ : U) = u := Subtype.ext e
      change (g u).val ∈ C
      rw [← eq,spec]
      exact hx
  rw [eq]
  exact hc.preimage continuous_subtype_val

private theorem fan_coordinate (q : K → S) (f : K → E) (hq : Continuous q)
    (hf : Continuous f) (U : Set S) (V : Set E) (su : U ⊆ Set.range q)
    (hm : ∀ x, q x ∈ U → f x ∈ V)
    (he : ∀ x y, q x ∈ U → q y ∈ U → q x = q y → f x = f y) :
    ∃ g : U → V, Continuous g ∧ ∀ (x : K) (hx : q x ∈ U), (g ⟨q x,hx⟩).val = f x := by
  let s (u : U) : K := Classical.choose (su u.property)
  have hs (u : U) : q (s u) = u.val := Classical.choose_spec (su u.property)
  have inside (u : U) : q (s u) ∈ U := (hs u).symm ▸ u.property
  let g (u : U) : V := ⟨f (s u),hm _ (inside u)⟩
  have spec (x : K) (hx : q x ∈ U) : (g ⟨q x,hx⟩).val = f x :=
    he _ x (inside ⟨q x,hx⟩) hx (hs ⟨q x,hx⟩)
  exact ⟨g,fan_continuous q f hq hf U V su g spec,spec⟩

end

private theorem fan_inverse {K S E : Type} (q : K → S) (f : K → E)
    (U : Set S) (V : Set E) (su : U ⊆ Set.range q)
    (g : U → V) (j : V → U)
    (hg : ∀ (x : K) (hx : q x ∈ U), (g ⟨q x,hx⟩).val = f x)
    (hj : ∀ (x : K) (hx : f x ∈ V), (j ⟨f x,hx⟩).val = q x) :
    Function.LeftInverse j g := by
  intro u
  obtain ⟨x,e⟩ := su u.property
  have hx : q x ∈ U := e.symm ▸ u.property
  have eu : (⟨q x,hx⟩ : U) = u := Subtype.ext e
  have v := hg x hx
  rw [eu] at v
  have hy : f x ∈ V := v ▸ (g u).property
  have ev : g u = ⟨f x,hy⟩ := Subtype.ext v
  apply Subtype.ext
  rw [ev,hj,e]

/-- A chart with the prescribed value on each parametrized point. -/
theorem fan_homeo_spec {K S E : Type} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace S] [T2Space S] [TopologicalSpace E] [T2Space E]
    (q : K → S) (f : K → E) (hq : Continuous q) (hf : Continuous f)
    (U : Set S) (V : Set E) (su : U ⊆ Set.range q) (sv : V ⊆ Set.range f)
    (hm : ∀ x, q x ∈ U ↔ f x ∈ V)
    (he : ∀ x y, f x ∈ V → f y ∈ V → (q x = q y ↔ f x = f y)) :
    ∃ h : U ≃ₜ V, ∀ (x : K) (hx : q x ∈ U), (h ⟨q x,hx⟩).val = f x := by
  obtain ⟨g,cg,hg⟩ := fan_coordinate q f hq hf U V su (fun x => (hm x).mp)
    (fun x y hx hy => (he x y ((hm x).mp hx) ((hm y).mp hy)).mp)
  obtain ⟨j,cj,hj⟩ := fan_coordinate f q hf hq V U sv (fun x => (hm x).mpr)
    (fun x y hx hy => (he x y hx hy).mpr)
  exact ⟨⟨⟨g,j,fan_inverse q f U V su g j hg hj,fan_inverse f q V U sv j g hj hg⟩,cg,cj⟩,hg⟩

theorem fan_homeo {K S E : Type} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace S] [T2Space S] [TopologicalSpace E] [T2Space E]
    (q : K → S) (f : K → E) (hq : Continuous q) (hf : Continuous f)
    (U : Set S) (V : Set E) (_hU : IsOpen U) (_hV : IsOpen V)
    (su : U ⊆ Set.range q) (sv : V ⊆ Set.range f)
    (hm : ∀ x, q x ∈ U ↔ f x ∈ V)
    (he : ∀ x y, f x ∈ V → f y ∈ V → (q x = q y ↔ f x = f y)) :
    Nonempty (U ≃ₜ V) := by
  obtain ⟨h,_⟩ := fan_homeo_spec q f hq hf U V su sv hm he
  exact ⟨h⟩

#print axioms fan_homeo_spec
#print axioms fan_homeo
end GridGenus.Top
