import BoundaryStatement
import Polar
import Schoenflies.Curve
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.ProjIcc

/-!
Jordan curves for Lean / Mathlib 4.32.2.

The imported theorem extends a *specified* homeomorphism of Jordan
curves pointwise. The source module for that result is
`Schoenflies/JordanSchoenflies.lean`. The separate Comparator challenge
file declares the same name with a placeholder and must stay outside
this import graph.

The square rim is parametrized in the project's own max norm. The only
change of ambient space is an explicit homeomorphism. No assertion of
equality between the max norm and the Euclidean norm is used.
-/

noncomputable section
open Set Topology Function
namespace GridGenus.Top.DiskStar.RelativePlane
set_option autoImplicit false
set_option maxHeartbeats 1000000

def ambient : Plane ≃ₜ Schoenflies.Plane :=
  (Homeomorph.finTwoArrow (X := ℝ)).symm.trans
    (EuclideanSpace.equiv (ι := Fin 2) (𝕜 := ℝ)).toHomeomorph.symm

private def traverse (u : unitInterval) : SquareRim :=
  ⟨ray 1 0 1 u.val, ray_norm (by decide) 0 zero_le_one u.property.1 u.property.2⟩

private theorem traverse_cont : Continuous traverse :=
  ((ray_cont 1 0).comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _

private theorem traverse_onto : Surjective traverse := by
  intro z
  obtain ⟨i,hi,t,ht,ht',e⟩ := ray_cover (n := 1) (by decide) z.val
  obtain rfl : i = 0 := by omega
  rw [z.property] at ht' e
  exact ⟨⟨t,ht,ht'⟩,Subtype.ext e⟩

/-- The external definition uses a real parameter, continuity on the
closed interval and injectivity on the half-open interval. -/
theorem embedded_rim {c : SquareRim → Schoenflies.Plane} (hc : IsEmbedding c) :
    Schoenflies.IsJordanCurve (range c) := by
  let f : ℝ → Schoenflies.Plane :=
    c ∘ traverse ∘ Set.projIcc (0 : ℝ) 1 zero_le_one
  have cf : Continuous f :=
    hc.continuous.comp (traverse_cont.comp continuous_projIcc)
  have point (u : ℝ) (hu : u ∈ unitInterval) : f u = c (traverse ⟨u,hu⟩) :=
    congrArg (c ∘ traverse) (Set.projIcc_of_mem zero_le_one hu)
  refine ⟨f,⟨cf.continuousOn,?_,?_⟩,?_⟩
  · rw [point 0 ⟨le_rfl,zero_le_one⟩,point 1 ⟨zero_le_one,le_rfl⟩]
    exact congrArg c (Subtype.ext ((ray_eq (n := 1) (i := 0) (j := 0) (r := 1)
      (t := 0) (u := 1) (by decide) (by decide) (by decide)
      zero_lt_one le_rfl zero_le_one zero_le_one le_rfl).mpr (.inr (.inr ⟨rfl,rfl,rfl⟩))))
  · intro s hs t ht eq
    rw [point s ⟨hs.1,hs.2.le⟩,point t ⟨ht.1,ht.2.le⟩] at eq
    have r : ray 1 0 1 s = ray 1 0 1 t := congrArg Subtype.val (hc.injective eq)
    rcases (ray_eq (n := 1) (i := 0) (j := 0) (by decide) (by decide) (by decide)
        zero_lt_one hs.1 hs.2.le ht.1 ht.2.le).mp r with ⟨_,h⟩ | ⟨h,_,_⟩ | ⟨h,_,_⟩
    · exact h
    · exact (hs.2.ne h).elim
    · exact (ht.2.ne h).elim
  · ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨traverse ⟨u,hu⟩,(point u hu).symm⟩
    · rintro ⟨w,rfl⟩
      obtain ⟨u,rfl⟩ := traverse_onto w
      exact ⟨u.val,u.property,point u.val u.property⟩

end GridGenus.Top.DiskStar.RelativePlane
end
