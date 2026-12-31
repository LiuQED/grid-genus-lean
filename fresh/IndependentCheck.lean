import MinimumEmbedding

/-!
Read-only downstream test. The source distribution is left unchanged.
We spell out the polygon pairing by index arithmetic and form the quotient
ourselves. The grid is the union of segments in three real coordinates.
The hypotheses and final arithmetic use edge counts. No project definition
of the numerical answer occurs in the statement of 'minimum'.
-/
noncomputable section
open GridGenus GridGenus.Top Set Function
namespace IndependentCheck
set_option autoImplicit false
set_option maxHeartbeats 2200000

def sides (k : ℕ) := if k=0 then 2 else 4*k
instance nz (k : ℕ) : NeZero (sides k) := by
  constructor
  unfold sides
  split <;> omega

def partner (k i : ℕ) :=
  if k=0 then 1-i else if i%4 < 2 then i+2 else i-2

abbrev Disk := {z : ℝ × ℝ // ‖z‖ ≤ 1}
def pair (k : ℕ) (a b : Disk) : Prop :=
  ∃ (i : Fin (sides k)) (t : unitInterval),
    a = Polygon.arc (sides k) (2*i.val) t ∧
    b = Polygon.arc (sides k) (2 * partner k i.val + 1) (unitInterval.symm t)

abbrev Surface (k : ℕ) := Quotient (Relation.EqvGen.setoid (pair k))
example (k : ℕ) : Surface k = Polygon.Surface k := rfl
example (k : ℕ) : (inferInstance : TopologicalSpace (Surface k)) =
    (inferInstance : TopologicalSpace (Polygon.Surface k)) := rfl

def G (x y z : ℕ) : Set (Fin 3 → ℝ) :=
  {u | ∃ p v : Point,
    (p.x < x+1 ∧ p.y < y+1 ∧ p.z < z+1) ∧ (v.x < x+1 ∧ v.y < y+1 ∧ v.z < z+1) ∧
    (((p.x+1 = v.x ∨ v.x+1 = p.x) ∧ p.y=v.y ∧ p.z=v.z) ∨
     ((p.y+1 = v.y ∨ v.y+1 = p.y) ∧ p.x=v.x ∧ p.z=v.z) ∨
     ((p.z+1 = v.z ∨ v.z+1 = p.z) ∧ p.x=v.x ∧ p.y=v.y)) ∧
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧
      (fun i => (1-r)*((![v.x,v.y,v.z] i : ℕ) : ℝ) +
        r*((![p.x,p.y,p.z] i : ℕ) : ℝ)) = u}

example (x y z : ℕ) : G x y z = gridLines (x+1) (y+1) (z+1) := rfl
def reaches (x y z : ℕ) : Set ℕ :=
  {k | ∃ f : ↥(G x y z) → Surface k, Continuous f ∧ Injective f}

def corr (x y z : ℕ) :=
  if y%2=1 ∧ z%2=1 then x else if x%2=1 ∧ z%2=1 then y else
    if x%2=1 ∧ y%2=1 then z else 0

theorem minimum (x y z : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (ev : x%2=0 ∨ y%2=0 ∨ z%2=0) :
    ∃ g, IsLeast (reaches x y z) g ∧ 4*g + corr x y z = x*y*z := by
  have h : IsLeast (reaches x y z) ((x*y*z - corr x y z)/4) :=
    MillichapSalinas.sharp x y z hx hy hz ev
  have a : 4 * MillichapSalinas.gamma x y z + corr x y z = x*y*z :=
    MillichapSalinas.all_orders hx hy hz ev
  exact ⟨_,h,by omega⟩

/-- A single function attaining the three recurrences from Proposition 3.
The argument of IsLeast is the set of actual continuous injections. -/
theorem recurrences :
    ∃ g : ℕ → ℕ → ℕ → ℕ, ∀ x y z, 1 ≤ x → 1 ≤ y → 1 ≤ z →
      IsLeast (reaches x y z) (g x y z) ∧
      (x%2=1 → y%2=1 → z%2=0 →
        4*(g x y z+1) = 4*g x y (z-1) + (x+1)*(y+1)) ∧
      (x%2=1 → y%2=0 → z%2=0 →
        4*(g x y z+1) = 4*g x (y-1) (z-1) + (x+1)*(y+z)) ∧
      (x%2=0 → y%2=0 → z%2=0 →
        4*(g x y z+1) = 4*g (x-1) (y-1) (z-1) + (x*y+x*z+y*z)) := by
  refine ⟨MillichapSalinas.gamma, ?_⟩
  intro x y z hx hy hz
  refine ⟨?_, MillichapSalinas.one_even hx hy hz, MillichapSalinas.two_even hx hy hz,
    MillichapSalinas.three_even hx hy hz⟩
  have h := MillichapSalinas.least hx hy hz
  obtain ⟨m,hm⟩ := h.1
  refine ⟨⟨m,hm.continuous,hm.injective⟩,?_⟩
  rintro k ⟨f,hf,hi⟩
  exact h.2 ⟨f,MillichapSalinas.continuous_embedding (Polygon.model_genus k) hf hi⟩

theorem caseCheck (x y z g : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (ev : x%2=0 ∨ y%2=0 ∨ z%2=0) (val : 4*g + corr x y z = x*y*z) :
    IsLeast (reaches x y z) g := by
  obtain ⟨j,h,e⟩ := minimum x y z hx hy hz ev
  have eq : j = g := by omega
  rw [← eq]
  exact h

theorem caseOne : IsLeast (reaches 3 5 4) 14 :=
  caseCheck _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
theorem permuted : IsLeast (reaches 4 3 5) 14 :=
  caseCheck _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
theorem caseTwo : IsLeast (reaches 3 4 6) 18 :=
  caseCheck _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
theorem caseThree : IsLeast (reaches 2 4 6) 12 :=
  caseCheck _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
theorem thinBox : IsLeast (reaches 2 2 1) 1 :=
  caseCheck _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
theorem thinWitness : IsLeast (reaches 2 4 1) 2 :=
  caseCheck _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
theorem smallPlanar : IsLeast (reaches 1 1 2) 0 :=
  caseCheck _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
theorem box778 : IsLeast (reaches 6 6 7) 63 :=
  caseCheck _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem excludes62 : ¬ ∃ f : ↥(G 6 6 7) → Surface 62, Continuous f ∧ Injective f := by
  intro h
  exact (by decide : ¬ (63 : ℕ) ≤ 62) (box778.2 (show 62 ∈ reaches 6 6 7 from h))

#check minimum
#check recurrences
#print axioms minimum
#print axioms recurrences
#print axioms thinWitness
#print axioms caseOne
#print axioms permuted
#print axioms caseTwo
#print axioms caseThree
#print axioms thinBox
#print axioms smallPlanar
#print axioms box778
#print axioms excludes62
end IndependentCheck
end
