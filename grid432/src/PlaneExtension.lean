import PlaneCurve
import Schoenflies.JordanSchoenflies

noncomputable section
open Set Topology Function
namespace GridGenus.Top.DiskStar
open RelativePlane
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The actual relative extension on the original plane. The map
between the two ranges is induced by the identity on SquareRim, so no
reparametrization is introduced. -/
theorem planeSchoenflies : PlaneSchoenflies := by
  intro c hc
  let a : SquareRim → Schoenflies.Plane := ambient ∘ Subtype.val
  let b : SquareRim → Schoenflies.Plane := ambient ∘ c
  have ha : IsEmbedding a := ambient.isEmbedding.comp IsEmbedding.subtypeVal
  have hb : IsEmbedding b := ambient.isEmbedding.comp hc
  let matchRims : ↥(range a) ≃ₜ ↥(range b) :=
    ha.toHomeomorph.symm.trans hb.toHomeomorph
  obtain ⟨F,extendsOn⟩ := Schoenflies.jordan_schoenflies_of_homeomorph
    (embedded_rim ha) (embedded_rim hb) matchRims
  refine ⟨ambient.trans (F.trans ambient.symm),fun z => ?_⟩
  have hz := extendsOn (ha.toHomeomorph z)
  change F (a z) =
    (hb.toHomeomorph (ha.toHomeomorph.symm (ha.toHomeomorph z))).val at hz
  rw [ha.toHomeomorph.symm_apply_apply] at hz
  have eq : F (ambient z.val) = ambient (c z) := hz
  exact (congrArg ambient.symm eq).trans (ambient.symm_apply_apply (c z))

#print axioms Schoenflies.jordan_schoenflies_of_homeomorph
#print axioms planeSchoenflies

end GridGenus.Top.DiskStar
end

