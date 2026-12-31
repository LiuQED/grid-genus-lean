import TopoImports
/-!
The coordinate charts use the product norm on the real plane. Its open
unit ball is a square. We compare it with the plane and the round disk.
-/
noncomputable section
namespace GridGenus.Top
open Set Metric
set_option autoImplicit false
set_option maxHeartbeats 1200000

abbrev Plane := ℝ × ℝ
def disk : Set Plane := Metric.ball 0 1

theorem isOpen_disk : IsOpen disk := Metric.isOpen_ball
theorem disk_mem (z : Plane) : z ∈ disk ↔ ‖z‖ < 1 := by simp [disk,Metric.mem_ball]
theorem nonempty_disk : disk.Nonempty := ⟨0,by simp [disk_mem]⟩

private theorem outward_scale {u : ℝ} (h : 0 < 1-u) :
    1 + (1-u)⁻¹*u = (1-u)⁻¹ := by
  have hn := h.ne'
  field_simp <;> ring

private theorem inward_scale {u : ℝ} (h : 0 < 1+u) :
    1 - (1+u)⁻¹*u = (1+u)⁻¹ := by
  have hn := h.ne'
  field_simp <;> ring

/-- Radial expansion for any continuous nonnegative gauge that is positively
    homogeneous. Both maps fix zero, so there is no division by a radius. -/
private def radial (U : Set Plane) (g : Plane → ℝ) (cg : Continuous g)
    (nn : ∀ z, 0 ≤ g z)
    (hom : ∀ c : ℝ, 0 ≤ c → ∀ z, g (c • z) = c * g z)
    (mem : ∀ z, z ∈ U ↔ g z < 1) : U ≃ₜ Plane := by
  have outward (x : U) : 0 < 1 - g x.val := sub_pos.mpr ((mem _).mp x.property)
  have inward (x : Plane) : 0 < 1 + g x := add_pos_of_pos_of_nonneg one_pos (nn x)
  have inside (x : Plane) : (1 + g x)⁻¹ • x ∈ U := by
    rw [mem,hom _ (inv_nonneg.mpr (inward x).le),inv_mul_lt_iff₀ (inward x)]
    linarith
  refine {
    toFun := fun x => (1 - g x.val)⁻¹ • x.val
    invFun := fun x => ⟨(1 + g x)⁻¹ • x,inside x⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }
  · intro x
    apply Subtype.ext
    change (1 + g ((1 - g x.val)⁻¹ • x.val))⁻¹ • ((1 - g x.val)⁻¹ • x.val) = x.val
    rw [hom _ (inv_nonneg.mpr (outward x).le),outward_scale (outward x),
      inv_inv,smul_smul,mul_inv_cancel₀ (outward x).ne',one_smul]
  · intro x
    change (1 - g ((1 + g x)⁻¹ • x))⁻¹ • ((1 + g x)⁻¹ • x) = x
    rw [hom _ (inv_nonneg.mpr (inward x).le),inward_scale (inward x),
      inv_inv,smul_smul,mul_inv_cancel₀ (inward x).ne',one_smul]
  · exact ((continuous_const.sub (cg.comp continuous_subtype_val)).inv₀
      (fun x => (outward x).ne')).smul continuous_subtype_val
  · exact (((continuous_const.add cg).inv₀
      (fun x => (inward x).ne')).smul continuous_id).subtype_mk inside

def diskHomeo : disk ≃ₜ Plane :=
  radial disk (fun z => ‖z‖) continuous_norm norm_nonneg
    (fun c hc z => (norm_smul c z).trans (by rw [Real.norm_of_nonneg hc])) disk_mem

theorem preconnected_disk : IsPreconnected disk := by
  apply isPreconnected_iff_preconnectedSpace.mpr
  constructor
  have h := diskHomeo.symm.isPreconnected_image.mpr (isPreconnected_univ (α := Plane))
  rwa [image_univ,diskHomeo.symm.surjective.range_eq] at h

def roundDisk : Set Plane := {z | z.1^2 + z.2^2 < 1}

def roundDiskHomeo : roundDisk ≃ₜ Plane := by
  refine radial roundDisk (fun z => Real.sqrt (z.1^2 + z.2^2))
    (((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt)
    (fun _ => Real.sqrt_nonneg _) ?_ ?_
  · intro c hc z
    change Real.sqrt ((c*z.1)^2 + (c*z.2)^2) = _
    rw [show (c*z.1)^2 + (c*z.2)^2 = c^2*(z.1^2+z.2^2) by ring,
      Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc]
  · intro z
    rw [Real.sqrt_lt (add_nonneg (sq_nonneg _) (sq_nonneg _)) zero_le_one,one_pow]
    rfl

def diskToRound : disk ≃ₜ roundDisk := diskHomeo.trans roundDiskHomeo.symm

#print axioms diskHomeo
#print axioms preconnected_disk
#print axioms diskToRound

end GridGenus.Top
end
