import Local02
import Local03

-- OddExtension
section


/-!
An antipodal pair of arms is a crosscut. We apply the crosscut
hypothesis once, then symmetrize the resulting homeomorphism. The
half-disk argument uses a determinant and radial segments all the way
to the fixed boundary, so it applies to any diameter of the max-norm disk.
-/
noncomputable section
open Set Topology Function
namespace GridGenus.Top.DiskStar
open Polygon
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Odd

private theorem neg_inj : Injective antipode :=
  (show Involutive antipode from antipode_twice).injective

private theorem neg_norm (z : Disk) : ‖(antipode z).val‖ = ‖z.val‖ := norm_neg _

private theorem center {a : unitInterval → Disk} (s : SingleArm a) :
    antipode (a 0) = a 0 := Subtype.ext (show -(a 0).val = (a 0).val by rw [s.2.1,neg_zero])

private def left (u : unitInterval) : unitInterval :=
  ⟨max 0 (1-2*u.val),le_max_left _ _,max_le zero_le_one (by linarith [u.property.1])⟩

private def right (u : unitInterval) : unitInterval :=
  ⟨max 0 (2*u.val-1),le_max_left _ _,max_le zero_le_one (by linarith [u.property.2])⟩

private theorem left_val {u : unitInterval} (hu : u.val ≤ 1/2) :
    (left u).val = 1-2*u.val := max_eq_right (by linarith)

private theorem right_val {u : unitInterval} (hu : 1/2 ≤ u.val) :
    (right u).val = 2*u.val-1 := max_eq_right (by linarith)

private def chordOf (a : unitInterval → Disk) (u : unitInterval) : Disk :=
  if u.val ≤ 1/2 then antipode (a (left u)) else a (right u)

private def before (u : unitInterval) : unitInterval :=
  ⟨(1-u.val)/2,by linarith [u.property.2],by linarith [u.property.1]⟩

private def after (u : unitInterval) : unitInterval :=
  ⟨(1+u.val)/2,by linarith [u.property.1],by linarith [u.property.2]⟩

private theorem chord_left (a : unitInterval → Disk) (u : unitInterval) :
    chordOf a (before u) = antipode (a u) := by
  have h : (before u).val ≤ 1/2 := by dsimp [before];linarith [u.property.1]
  have e : left (before u) = u := by
    apply Subtype.ext
    rw [left_val h]
    dsimp only [before]
    ring
  rw [chordOf,if_pos h,e]

private theorem chord_right {a : unitInterval → Disk} (s : SingleArm a) (u : unitInterval) :
    chordOf a (after u) = a u := by
  have h : 1/2 ≤ (after u).val := by dsimp [after];linarith [u.property.1]
  rcases h.eq_or_lt with e|e
  · have hu : u = 0 := by
      apply Subtype.ext
      change u.val = 0
      dsimp [after] at e
      linarith
    have z : left (after u) = 0 := Subtype.ext
      (by rw [left_val e.ge,← e];norm_num)
    rw [chordOf,if_pos e.ge,z,center s,hu]
  · have eq : right (after u) = u := by
      apply Subtype.ext
      rw [right_val e.le]
      dsimp only [after]
      ring
    rw [chordOf,if_neg (not_le_of_gt e),eq]

private theorem chord_zero (a : unitInterval → Disk) : chordOf a 0 = antipode (a 1) := by
  rw [← chord_left a 1,show before 1 = 0 by apply Subtype.ext;norm_num [before]]

private theorem chord_one {a : unitInterval → Disk} (s : SingleArm a) : chordOf a 1 = a 1 := by
  rw [← chord_right s 1,show after 1 = 1 by apply Subtype.ext;norm_num [after]]

private theorem chord_of_pair {a : unitInterval → Disk} (s : SingleArm a)
    (dis : ∀ u v, a u = antipode (a v) → u = 0 ∧ v = 0) : Chord (chordOf a) := by
  have cl : Continuous left := by apply Continuous.subtype_mk;fun_prop
  have cr : Continuous right := by apply Continuous.subtype_mk;fun_prop
  have cont : Continuous (chordOf a) := by
    refine Continuous.if_le (antipode_cont.comp (s.1.continuous.comp cl))
      (s.1.continuous.comp cr) continuous_subtype_val continuous_const ?_
    intro u h
    have l : left u = 0 := Subtype.ext (by rw [left_val h.le,h];norm_num)
    have r : right u = 0 := Subtype.ext (by rw [right_val h.ge,h];norm_num)
    simp only [comp_apply,l,r,center s]
  have inj : Injective (chordOf a) := by
    intro u v e
    unfold chordOf at e
    apply Subtype.ext
    split at e <;> rename_i hu <;> split at e <;> rename_i hv
    · have eq := congrArg Subtype.val (s.1.injective (neg_inj e))
      rw [left_val hu,left_val hv] at eq
      linarith
    · have eq := congrArg Subtype.val (dis _ _ e.symm).1
      rw [right_val (le_of_not_ge hv)] at eq
      change 2*v.val-1 = 0 at eq
      linarith
    · have eq := congrArg Subtype.val (dis _ _ e).1
      rw [right_val (le_of_not_ge hu)] at eq
      change 2*u.val-1 = 0 at eq
      linarith
    · have eq := congrArg Subtype.val (s.1.injective e)
      rw [right_val (le_of_not_ge hu),right_val (le_of_not_ge hv)] at eq
      linarith
  refine ⟨(cont.isClosedEmbedding inj).isEmbedding,?_,?_,?_⟩
  · rw [chord_zero,neg_norm,s.2.2.2]
  · rw [chord_one s,s.2.2.2]
  · intro u hu hv
    unfold chordOf
    split
    · rename_i h
      rw [neg_norm]
      apply s.2.2.1
      intro eq
      have l := left_val h
      rw [eq] at l
      change 1 = 1-2*u.val at l
      exact hu (Subtype.ext (show u.val = 0 by linarith))
    · rename_i h
      apply s.2.2.1
      intro eq
      have r := right_val (le_of_not_ge h)
      rw [eq] at r
      change 1 = 2*u.val-1 at r
      exact hv (Subtype.ext (show u.val = 1 by linarith))

private theorem ray_norm {p : Disk} (hp : ‖p.val‖ = 1) (u : unitInterval) :
    ‖(halfRay p u).val‖ = u.val := by
  change ‖u.val • p.val‖ = u.val
  rw [norm_smul,hp,mul_one,Real.norm_eq_abs,abs_of_nonneg u.property.1]

private theorem ray_single {p : Disk} (hp : ‖p.val‖ = 1) : SingleArm (halfRay p) := by
  have hc : Continuous (halfRay p) := (continuous_subtype_val.smul continuous_const).subtype_mk _
  have hi : Injective (halfRay p) := by
    intro u v h
    apply Subtype.ext
    rw [← ray_norm hp u,h,ray_norm hp]
  refine ⟨(hc.isClosedEmbedding hi).isEmbedding,?_,?_,ray_norm hp 1⟩
  · exact zero_smul ℝ p.val
  · intro u hu
    rw [ray_norm hp]
    exact lt_of_le_of_ne u.property.2 fun e => hu (Subtype.ext e)

private theorem ray_dis {p : Disk} (hp : ‖p.val‖ = 1) (u v : unitInterval)
    (e : halfRay p u = antipode (halfRay p v)) : u = 0 ∧ v = 0 := by
  have eq : u.val • p.val = -(v.val • p.val) := congrArg Subtype.val e
  have h : (u.val + v.val) • p.val = 0 := by rw [add_smul,eq,neg_add_cancel]
  have hz := congrArg norm h
  rw [norm_smul,hp,mul_one,Real.norm_eq_abs,abs_of_nonneg (add_nonneg u.property.1 v.property.1),
    norm_zero] at hz
  exact ⟨Subtype.ext (show u.val = 0 by linarith [u.property.1,v.property.1]),
    Subtype.ext (show v.val = 0 by linarith [u.property.1,v.property.1])⟩

private theorem both_arms (cut : DiskCrosscut) {b : unitInterval → Disk}
    (s : SingleArm b) (dis : ∀ u v, b u = antipode (b v) → u = 0 ∧ v = 0) :
    ∃ e : Disk ≃ₜ Disk, (∀ z : Disk, ‖z.val‖ = 1 → e z = z) ∧
      (∀ u, e (halfRay (b 1) u) = b u) ∧
      ∀ u, e (antipode (halfRay (b 1) u)) = antipode (b u) := by
  have a := ray_single s.2.2.2
  have last : halfRay (b 1) 1 = b 1 := Subtype.ext (one_smul ℝ _)
  obtain ⟨e,bound,act⟩ := cut _ _ (chord_of_pair a (ray_dis s.2.2.2))
    (chord_of_pair s dis) (by rw [chord_zero,chord_zero,last]) (by rw [chord_one a,chord_one s,last])
  refine ⟨e,bound,fun u => ?_,fun u => ?_⟩
  · simpa only [chord_right a,chord_right s] using act (after u)
  · simpa only [chord_left] using act (before u)

private def side (p z : Disk) : ℝ := p.val.1*z.val.2 - p.val.2*z.val.1

private theorem side_cont (p : Disk) : Continuous (side p) := by unfold side;fun_prop

private theorem side_smul (p z y : Disk) (s : ℝ) (h : y.val = s • z.val) :
    side p y = s * side p z := by
  unfold side
  rw [h]
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

private theorem side_neg (p z : Disk) : side p (antipode z) = -side p z := by
  rw [side_smul p z _ (-1) (by rw [neg_one_smul];rfl),neg_one_mul]

private theorem side_ray (p : Disk) (u : unitInterval) : side p (halfRay p u) = 0 := by
  rw [side_smul p p _ u.val rfl,show side p p = 0 by unfold side;ring,mul_zero]

private theorem on_line {p : Disk} (hp : ‖p.val‖ = 1) (z : Disk) (h : side p z = 0) :
    ∃ u : unitInterval, z = halfRay p u ∨ z = antipode (halfRay p u) := by
  have nonzero : p.val ≠ 0 := norm_ne_zero_iff.mp (by rw [hp];norm_num)
  have ex : ∃ a : ℝ, z.val = a • p.val := by
    unfold side at h
    by_cases x : p.val.1 = 0
    · have y : p.val.2 ≠ 0 := fun y => nonzero (Prod.ext x y)
      refine ⟨z.val.2 / p.val.2,Prod.ext ?_ ?_⟩
      · rw [Prod.smul_fst,smul_eq_mul,x,mul_zero]
        rw [x,zero_mul,zero_sub,neg_eq_zero] at h
        exact (mul_eq_zero.mp h).resolve_left y
      · rw [Prod.smul_snd,smul_eq_mul,div_mul_cancel₀ _ y]
    · refine ⟨z.val.1 / p.val.1,Prod.ext ?_ ?_⟩
      · rw [Prod.smul_fst,smul_eq_mul,div_mul_cancel₀ _ x]
      · rw [Prod.smul_snd,smul_eq_mul]
        field_simp
        linarith
  obtain ⟨a,ha⟩ := ex
  have hz := z.property
  rw [ha,norm_smul,hp,mul_one,Real.norm_eq_abs,abs_le] at hz
  rcases le_total 0 a with h|h
  · exact ⟨⟨a,h,hz.2⟩,.inl (Subtype.ext ha)⟩
  · refine ⟨⟨-a,neg_nonneg.mpr h,by linarith [hz.1]⟩,.inr (Subtype.ext ?_)⟩
    change z.val = -((-a) • p.val)
    rw [neg_smul,neg_neg,ha]

/-- If a disk homeomorphism fixes a diameter and the boundary pointwise
then it cannot exchange the two sides. Move a point radially outwards:
neither it nor its image can meet the diameter at any time. -/
private theorem preserves_sign (p : Disk) (k : Disk ≃ₜ Disk)
    (rim : ∀ z : Disk, ‖z.val‖ = 1 → k z = z) (line : ∀ z, side p z = 0 → k z = z)
    (z : Disk) (hz : side p z ≠ 0) : 0 < side p z * side p (k z) := by
  have h0 : 0 < ‖z.val‖ := norm_pos_iff.mpr fun e => hz (by simp [side,e])
  let m := fun u : unitInterval => (1-u.val) + u.val / ‖z.val‖
  have pos (u : unitInterval) : 0 < m u := by
    rcases u.property.1.eq_or_lt with e|e
    · simp [m,← e]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr u.property.2) (div_pos e h0)
  have size (u : unitInterval) :
      ‖m u • z.val‖ = (1-u.val)*‖z.val‖ + u.val := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pos u)]
    unfold m
    rw [add_mul,div_mul_cancel₀ _ h0.ne']
  let w : unitInterval → Disk := fun u => ⟨m u • z.val,by
    rw [size]
    linarith [mul_le_of_le_one_right (sub_nonneg.mpr u.property.2) z.property]⟩
  have path : Continuous w := by
    apply Continuous.subtype_mk
    unfold m
    fun_prop
  have nonzero (u : unitInterval) : side p (w u) ≠ 0 := by
    rw [side_smul p z _ (m u) rfl]
    exact mul_ne_zero (pos u).ne' hz
  have start : w 0 = z := by
    apply Subtype.ext
    change m 0 • z.val = z.val
    simp [m]
  have stop : ‖(w 1).val‖ = 1 := by
    change ‖m 1 • z.val‖ = 1
    rw [size]
    simp
  let f := fun u => side p (w u) * side p (k (w u))
  have cf : Continuous f :=
    ((side_cont p).comp path).mul ((side_cont p).comp (k.continuous.comp path))
  have end_pos : 0 < f 1 := by
    unfold f
    rw [rim _ stop]
    exact mul_self_pos.mpr (nonzero _)
  refine lt_of_not_ge fun bad => ?_
  have begin_neg : f 0 ≤ 0 := by unfold f;rw [start];exact bad
  obtain ⟨u,hu⟩ := intermediate_value_univ 0 1 cf ⟨begin_neg,end_pos.le⟩
  have zero := (mul_eq_zero.mp hu).resolve_left (nonzero u)
  have fixed : k (w u) = w u := k.injective (line _ zero)
  rw [fixed] at zero
  exact nonzero u zero

private def piece (p : Disk) (k : Disk ≃ₜ Disk) (z : Disk) : Disk :=
  if 0 ≤ side p z then z else k z

private theorem piece_cont (p : Disk) (k : Disk ≃ₜ Disk)
    (line : ∀ z, side p z = 0 → k z = z) : Continuous (piece p k) :=
  Continuous.if_le continuous_id k.continuous continuous_const (side_cont p)
    (fun z e => (line z e.symm).symm)

private theorem piece_inv (p : Disk) (k : Disk ≃ₜ Disk)
    (rim : ∀ z : Disk, ‖z.val‖ = 1 → k z = z) (line : ∀ z, side p z = 0 → k z = z) :
    LeftInverse (piece p k.symm) (piece p k) := by
  intro z
  by_cases e : 0 ≤ side p z
  · simp only [piece,if_pos e]
  · have h := preserves_sign p k rim line z (lt_of_not_ge e).ne
    have hn : ¬ 0 ≤ side p (k z) := fun hn =>
      (not_le_of_gt h) (mul_nonpos_of_nonpos_of_nonneg (lt_of_not_ge e).le hn)
    simp only [piece,if_neg e,if_neg hn,k.symm_apply_apply]

private theorem piece_homeo (p : Disk) (k : Disk ≃ₜ Disk)
    (rim : ∀ z : Disk, ‖z.val‖ = 1 → k z = z) (line : ∀ z, side p z = 0 → k z = z) :
    ∃ g : Disk ≃ₜ Disk, ∀ z, g z = if 0 ≤ side p z then z else k z := by
  have rim' (z : Disk) (hz : ‖z.val‖ = 1) : k.symm z = z := k.symm_apply_eq.mpr (rim z hz).symm
  have line' (z : Disk) (hz : side p z = 0) : k.symm z = z := k.symm_apply_eq.mpr (line z hz).symm
  exact ⟨⟨⟨piece p k,piece p k.symm,piece_inv p k rim line,piece_inv p k.symm rim' line'⟩,
    piece_cont p k line,piece_cont p k.symm line'⟩,fun _ => rfl⟩

end Odd

open Odd

/-- Extend the prescribed half ray to an odd homeomorphism relative to
the entire boundary. The only geometric hypothesis is the disk crosscut
theorem. The prescribed speed on the ray is retained. -/
theorem odd_extension (cut : DiskCrosscut) {b : unitInterval → Disk} (hs : SingleArm b)
    (dis : ∀ u v, b u = antipode (b v) → u = 0 ∧ v = 0) :
    ∃ h : Disk ≃ₜ Disk, (∀ z : Disk, ‖z.val‖ = 1 → h z = z) ∧
      (∀ z, h (antipode z) = antipode (h z)) ∧
      ∀ u, h (halfRay (b 1) u) = b u := by
  obtain ⟨e,bound,pos,neg⟩ := both_arms cut hs dis
  let p := b 1
  have agree (z : Disk) (hz : side p z = 0) :
      e (antipode z) = antipode (e z) := by
    obtain ⟨u,rfl|rfl⟩ := on_line hs.2.2.2 z hz
    · rw [pos,neg]
    · rw [antipode_twice,pos,neg,antipode_twice]
  let n : Disk ≃ₜ Disk :=
    ⟨⟨antipode,antipode,antipode_twice,antipode_twice⟩,antipode_cont,antipode_cont⟩
  let k := ((n.trans e).trans n).trans e.symm
  have action (z : Disk) : e (k z) = antipode (e (antipode z)) :=
    e.apply_symm_apply _
  have rim (z : Disk) (hz : ‖z.val‖ = 1) : k z = z := by
    apply e.injective
    rw [action,bound _ ((neg_norm z).trans hz),antipode_twice,bound _ hz]
  have line (z : Disk) (hz : side p z = 0) : k z = z := by
    apply e.injective
    rw [action,agree z hz,antipode_twice]
  obtain ⟨g,act⟩ := piece_homeo p k rim line
  refine ⟨g.trans e,?_,?_,?_⟩
  · intro z hz
    rw [Homeomorph.trans_apply,act,rim z hz,ite_self,bound z hz]
  · intro z
    rw [Homeomorph.trans_apply,Homeomorph.trans_apply,act,act,side_neg]
    rcases lt_trichotomy (side p z) 0 with h|h|h
    · rw [if_pos (neg_nonneg.mpr h.le),if_neg (not_le_of_gt h),action,antipode_twice]
    · simp only [h,neg_zero,le_refl,if_true]
      exact agree z h
    · rw [if_neg (not_le_of_gt (neg_neg_of_pos h)),if_pos h.le,action,antipode_twice]
  · intro u
    have hz : side p (halfRay (b 1) u) = 0 := side_ray _ _
    rw [Homeomorph.trans_apply,act,if_pos hz.ge,pos]

#print axioms odd_extension
end GridGenus.Top.DiskStar
end

end

-- Chambers
section


noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Schema
open Polygon
open scoped Classical
namespace Chamber
variable {X S T : Type} {p : Pattern X} [Fintype X]

def rel (p : Pattern X) : Setoid X := ⟨p.link 2,p.link_equivalence 2⟩
abbrev Face (p : Pattern X) := Quotient (rel p)
def idx (p : Pattern X) (x : X) : Face p := Quotient.mk _ x

theorem idx_eq {c : Face p} {x : X} : idx p x = c ↔ p.link 2 c.out x := by
  constructor
  · intro h; subst c
    exact Quotient.mk_out (s:=rel p) x
  · intro h
    exact (Quotient.sound (s:=rel p) h).symm.trans c.out_eq

def num (c : Face p) : Numbering p 2 c.out := (numbering p 2 c.out).some
def letter (c : Face p) (i : Fin (num c).n) := ((num c).onto i i.isLt).choose
theorem owns (c : Face p) (i : Fin (num c).n) : idx p (letter c i) = c :=
  idx_eq.mpr ((num c).onto i i.isLt).choose_spec.1
theorem at_index (c : Face p) (i : Fin (num c).n) : (num c).id (letter c i) = i :=
  ((num c).onto i i.isLt).choose_spec.2

def word (c : Face p) : List X := List.ofFn (letter c)

theorem belongs {c : Face p} {x : X} : x ∈ word c ↔ idx p x = c := by
  rw [word,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩
    exact owns c i
  · intro h
    let i : Fin (num c).n := ⟨(num c).id x,(num c).lt x⟩
    exact ⟨i,(num c).inj _ (idx_eq.mp (owns c i)) _ (idx_eq.mp h) (at_index c i)⟩

def all (p : Pattern X) : List (Face p) :=
  letI : Fintype (Face p) := Fintype.ofFinite _
  (Finset.univ : Finset (Face p)).toList

theorem all_nd : (all p).Nodup := Finset.nodup_toList _
theorem all_mem (c : Face p) : c ∈ all p := by simp [all]

theorem distinct : ((all p).map word).flatten.Nodup := by
  rw [← List.flatMap_def,List.nodup_flatMap]
  constructor
  · intro c _
    apply List.nodup_ofFn.mpr
    intro i j e
    apply Fin.ext
    rw [← at_index c i,← at_index c j,e]
  · apply all_nd.pairwise_of_forall_ne
    intro a _ b _ ne x ha hb
    exact ne ((belongs.mp ha).symm.trans (belongs.mp hb))

theorem every (x : X) : x ∈ ((all p).map word).flatten :=
  List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨idx p x,all_mem _,rfl⟩,belongs.mpr rfl⟩

theorem long (w : List X) (h : w ∈ (all p).map word) : 2 ≤ w.length := by
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
  simpa [word] using (num c).two_le

end Chamber

end Schema

namespace Schema
open Polygon
open scoped Classical
namespace Chamber
variable {X S T : Type} {p : Pattern X} [Fintype X]

def view (p : Pattern X) (x : X) (u : unitInterval) : unitInterval :=
  if p.sign x then u else unitInterval.symm u

omit [Fintype X] in
theorem reverse (p : Pattern X) (x : X) (u : unitInterval) :
    view p (p.wall 2 x) u = view p x (unitInterval.symm u) := by
  cases h : p.sign x <;> simp [view,p.opposite,h]

omit [Fintype X] in
theorem twice (p : Pattern X) (x : X) (u : unitInterval) :
    view p x (view p x u) = u := by cases h : p.sign x <;> simp [view,h]

def paint (c : Face p) (x : X) (v : Tri) : Disk :=
  ⟨(num c).plot (x,v), by
    rw [Numbering.plot_norm,Pattern.rad]
    change 1-v.val 2 ≤ 1
    linarith [Tri.nn v 2]⟩

theorem painted (c : Face p) (x : X) (u : unitInterval) :
    paint c x (Skeleton.seg (view p x u)) =
      port (num c).n ((num c).id x) ((num c).lt x) u := by
  apply Subtype.ext
  have h : p.turnCoord 2 x (Skeleton.seg (view p x u)) = u.val := by
    cases h : p.sign x
    · simp only [Pattern.turnCoord,Pattern.entrySide,view,h,Bool.false_eq_true,if_false]
      change 1-(1-u.val) = u.val
      ring
    · simp only [Pattern.turnCoord,Pattern.entrySide,view,h,if_true]
      rfl
  change ray _ _ (1-0) (p.turnCoord 2 x _) = ray _ _ _ _
  rw [sub_zero,h]

theorem trace_face {c : Face p} {δ : X → unitInterval → T} {g : Disk → T} :
    Trace δ (word c) g ↔
    ∀ (x : X), idx p x = c → ∀ u, g (paint c x (Skeleton.seg (view p x u))) = δ x u := by
  have kk (x : X) (hx : idx p x = c) :
      letter c ⟨(num c).id x,(num c).lt x⟩ = x :=
    (num c).inj _ (idx_eq.mp (owns _ _)) _ (idx_eq.mp hx) (at_index _ _)
  simp only [Trace,word,List.getElem_ofFn,List.length_ofFn,painted]
  constructor
  · intro h x hx u
    simpa only [kk x hx] using h _ ((num c).lt x) u
  · intro h i hi u
    have e := h _ (owns c ⟨i,hi⟩) u
    simp only [at_index] at e
    exact e

end Chamber

end Schema

namespace Schema
open Polygon
open scoped Classical
namespace Chamber
variable {X S T : Type} {p : Pattern X} [Fintype X]

theorem internal (c : Face p) (x : X) (v : Tri) (hx : idx p x = c)
    {m : Fin 3} (hm : v.val m = 0) (h : m ≠ 2) : paint c x v = paint c (p.wall m x) v := by
  apply Subtype.ext
  change (num c).plot (x,v) = (num c).plot (p.wall m x,v)
  by_cases hr : Pattern.rad 2 v = 0
  · have h0 (y : X) : (num c).plot (y,v) = 0 :=
      norm_eq_zero.mp (((num c).plot_norm (y,v)).trans hr)
    rw [h0,h0]
  have hp : 0 < Pattern.rad 2 v :=
    lt_of_le_of_ne (sub_nonneg.mpr (Tri.bound v 2)) (Ne.symm hr)
  have l := idx_eq.mp hx
  rcases (p.three (i:=2) (x:=x) m).resolve_left h with rfl|rfl
  · rw [p.walk]
    exact (num c).plot_step l hp (by linarith [p.span 2 x v])
  · symm
    have st : p.step 2 (p.wall (p.entrySide 2 x) x) = x := by
      rw [← p.walk,p.before,p.flip]
    have h1 := p.span 2 (p.wall (p.entrySide 2 x) x) v
    rw [p.before,hm,zero_add] at h1
    exact ((num c).plot_step (p.link_trans l (p.link_wall h x)) hp h1).trans
      (congrArg (fun b => (num c).plot (b,v)) st)

def readTile (G : Face p → Disk → T) (x : X) (v : Tri) : T :=
  G (idx p x) (paint (idx p x) x v)

theorem along (G : Face p → Disk → T) {δ : X → unitInterval → T}
    (pd : Paired (p.wall 2) δ) (d : ∀ c, Trace δ (word c) (G c)) (x : X) (v : Tri)
    {m : Fin 3} (hm : v.val m = 0) : readTile G x v = readTile G (p.wall m x) v := by
  unfold readTile
  by_cases h : m = 2
  · subst m
    obtain ⟨u,rfl⟩ := Skeleton.seg_onto hm
    have e (y : X) : G (idx p y) (paint (idx p y) y (Skeleton.seg u)) = δ y (view p y u) := by
      simpa only [twice] using (trace_face.mp (d (idx p y))) y rfl (view p y u)
    rw [e,e,pd x,reverse]
    cases hx : p.sign x <;> simp [view,hx]
  · have e : idx p (p.wall m x) = idx p x := (Quotient.sound (s:=rel p) (p.link_wall h x)).symm
    rw [e,internal _ x v rfl hm h]

end Chamber

end Schema

namespace Schema
open Polygon
open scoped Classical
namespace Chamber
variable {X S T : Type} {p : Pattern X} [Fintype X]

theorem enumerate {A B : Type} {l : List A} {b : List B} {R : A → B → Prop}
    (nd : l.Nodup) (all : ∀ x, x ∈ l) (h : List.Forall₂ R l b) :
    ∃ g : A → B, (∀ a, R a (g a)) ∧ b = l.map g := by
  obtain ⟨len,j⟩ := List.forall₂_iff_get.mp h
  have il (a : A) := List.idxOf_lt_length_iff.mpr (all a)
  let g (a : A) := b[l.idxOf a]'(by rw [←len]; exact il a)
  refine ⟨g,fun a => ?_,?_⟩
  · have e := j _ (il a) (by rw [←len]; exact il a)
    simpa [g] using e
  · apply List.ext_getElem (by simp [len])
    intro i hi hi'
    have hi'' : i < l.length := by omega
    simp only [List.getElem_map,g,nd.idxOf_getElem]

theorem in_order {A B : Type} (l : List A) (f : A → B) (R : A → B → Prop)
    (h : ∀ a, R a (f a)) : List.Forall₂ R l (l.map f) := by
  induction l with
  | nil => exact .nil
  | cons a _ ih => exact .cons (h a) ih

end Chamber

end Schema

namespace Schema
open Polygon
open scoped Classical
namespace Chamber
variable {X S T : Type} {p : Pattern X} [Fintype X]

variable [TopologicalSpace X] [DiscreteTopology X] [TopologicalSpace S]

omit [DiscreteTopology X] in
theorem descend (t : Tiling p S) (G : Face p → Disk → T) {δ : X → unitInterval → T}
    (pd : Paired (p.wall 2) δ) (d : ∀ c, Trace δ (word c) (G c)) :
    ∃ f : S → T, ∀ x v, f (t.tile (x,v)) = readTile G x v := by
  choose inv hi using t.onto
  refine ⟨fun y => readTile G (inv y).1 (inv y).2,fun x v => ?_⟩
  have e : ∀ (y z : X × Tri), t.tile y = t.tile z → readTile G y.1 y.2 = readTile G z.1 z.2 := by
    rintro ⟨a,u⟩ ⟨b,w⟩ eq
    obtain ⟨hv,ht⟩ := (t.seams _ _).mp eq
    change u = w at hv
    subst w
    change p.Tied u a b at ht
    change readTile G a u = readTile G b u
    clear eq
    induction ht with
    | refl => rfl
    | tail _ edge ih =>
      obtain ⟨l,hl,rfl⟩ := edge
      exact ih.trans (along G pd d _ _ hl)
  exact e _ (x,v) (hi _)

theorem present (t : Tiling p S) : Presents (p.wall 2) ((all p).map word) S := by
  choose F cf hf using fun c : Face p => LeafChart.fan t (num c)
  have eq (c : Face p) (x : X) (v : Tri) (e : idx p x = c) :
      F c (paint c x v) = t.tile (x,v) := hf c _ x v (idx_eq.mp e) rfl
  refine ⟨(all p).map F,?_,?_,?_,?_⟩
  · intro f h
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
    exact cf c
  · intro y
    obtain ⟨⟨x,v⟩,rfl⟩ := t.onto y
    exact ⟨_,List.mem_map.mpr ⟨idx p x,all_mem _,rfl⟩,_,eq _ x v rfl⟩
  · refine ⟨fun x u => t.tile (x,Skeleton.seg (view p x u)),?_,
      List.forall₂_map_left_iff.mpr (in_order _ _ _ ?_)⟩
    · intro x u
      simp only [reverse]
      symm
      exact (t.seams _ _).mpr ⟨rfl,p.seam (l:=2) (v:=Skeleton.seg (view p x (unitInterval.symm u))) rfl x⟩
    · intro c
      exact trace_face.mpr (fun x e u => eq c x _ e)
  · rintro T G ⟨δ,pd,tr⟩
    obtain ⟨g,d,rfl⟩ := enumerate all_nd all_mem (List.forall₂_map_left_iff.mp tr)
    obtain ⟨h,hh⟩ := descend t g pd d
    refine ⟨h,?_⟩
    rw [List.map_map]
    apply List.map_congr_left
    intro c _
    funext z
    obtain ⟨⟨x,v⟩,hx,he⟩ := (num c).plot_onto z.val z.property
    change g c z = h (F c z)
    rw [hf c z x v hx he,hh,readTile,show idx p x = c from idx_eq.mpr hx,
      show paint c x v = z from Subtype.ext he]

end Chamber

end Schema

end GridGenus.Top


end
end

-- CutRule
section


noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Schema
open Polygon
open scoped Classical
variable {L S T : Type} {s : L → L} {γ : L → unitInterval → S}
  {P Q : List L} {W : List (List L)} {F : List (Disk → S)} {f : Disk → S}

theorem Cut.join (c : Cut P.length Q.length) {a : L} {g : Disk → S}
    (d : Fits s ((a::P)::(s a::Q)::W) (f::g::F)) :
    ∃ h, h ∘ c.l = f ∧ h ∘ c.r = g ∧ Fits s ((P++Q)::W) (h::F) := by
  obtain ⟨γ,pd,df⟩ := d
  obtain ⟨fl,fr⟩ := List.forall₂_cons.mp df
  obtain ⟨gl,gr⟩ := List.forall₂_cons.mp fr
  obtain ⟨fa,fb⟩ := trace_cons.mp fl
  obtain ⟨ga,gb⟩ := trace_cons.mp gl
  obtain ⟨h,hl,hr⟩ := c.glue S f g (by intro u; rw [fa,ga,pd a,unitInterval.symm_symm])
  refine ⟨h, hl, hr, γ, pd,.cons (trace_append.mpr ⟨?_,?_⟩) gr⟩
  · intro i hi u
    rw [← c.left i hi,← comp_apply (g:=c.l) (f:=h), hl,fb i hi]
  · intro i hi u
    rw [← c.right i hi,← comp_apply (g:=c.r) (f:=h),hr,gb i hi]

theorem Cut.det {m n : ℕ} (c : Cut m n) {f g : Disk → S}
    (hl : f ∘ c.l = g ∘ c.l) (hr : f ∘ c.r = g ∘ c.r) : f = g := by
  funext z
  rcases c.cover z with ⟨x,rfl⟩|⟨x,rfl⟩
  · exact congrFun hl x
  · exact congrFun hr x

variable [TopologicalSpace S]

theorem Cut.presents (c : Cut P.length Q.length) (inv : Involutive s) (free : ∀ a, s a ≠ a)
    {a : L} (ha : a ∉ P ++ Q ++ W.flatten) (hb : s a ∉ P ++ Q ++ W.flatten) :
    Presents s ((P++Q)::W) S ↔ Presents s ((a::P)::(s a::Q)::W) S := by
  constructor
  · rintro ⟨_|⟨f,F⟩,cf,sf,d,h⟩
    · obtain ⟨_,_,d'⟩ := d; cases d'
    simp only [List.forall_mem_cons] at cf
    refine ⟨_ ,?_, ?_,c.split inv free ha hb d,?_⟩
    · exact List.forall_mem_cons.mpr ⟨cf.1.comp c.cl, List.forall_mem_cons.mpr ⟨cf.1.comp c.cr,cf.2⟩⟩
    · intro y
      obtain ⟨g,hg,z,hz⟩ := sf y
      rcases List.mem_cons.mp hg with rfl|inF
      · rcases c.cover z with ⟨x,rfl⟩|⟨x,rfl⟩
        · exact ⟨_,.head _,x,hz⟩
        · exact ⟨_,.tail _ (.head _),x,hz⟩
      · exact ⟨g,.tail _ (.tail _ inF),z,hz⟩
    · intro T G dg
      obtain ⟨γ,pd,b⟩ := dg
      obtain ⟨u,_,u',b',rfl⟩ := List.forall₂_cons_left_iff.mp b
      obtain ⟨v,V,v',b'',rfl⟩ := List.forall₂_cons_left_iff.mp b'
      obtain ⟨w,rfl,rfl,dd⟩ := c.join (F:=V) (a:=a) (s:=s)
        ⟨γ,pd,.cons u' (.cons v' b'')⟩
      obtain ⟨k,hk⟩ := h _ _ dd
      simp only [List.map_cons,List.cons.injEq] at hk
      rw [hk.1,hk.2]
      exact ⟨k,rfl⟩
  · rintro ⟨G,cg,sg,⟨γ,pd,b⟩,h⟩
    obtain ⟨u,_,u',b',rfl⟩ := List.forall₂_cons_left_iff.mp b
    obtain ⟨v,V,v',b'',rfl⟩ := List.forall₂_cons_left_iff.mp b'
    obtain ⟨w,wu,wv,d⟩ := c.join (F:=V) (a:=a) (s:=s)
      ⟨γ,pd,.cons u' (.cons v' b'')⟩
    simp only [List.forall_mem_cons] at cg
    refine ⟨_,List.forall_mem_cons.mpr ⟨c.cont w (wu.symm ▸ cg.1) (wv.symm ▸ cg.2.1),cg.2.2⟩, ?_,d,?_⟩
    · intro y
      obtain ⟨g,hg,z,hz⟩ := sg y
      simp only [List.mem_cons] at hg
      rcases hg with rfl|rfl|inF
      · exact ⟨w,.head _,c.l z, (congrFun wu z).trans hz⟩
      · exact ⟨w,.head _,c.r z, (congrFun wv z).trans hz⟩
      · exact ⟨g,.tail _ inF,z,hz⟩
    · intro T G dg
      cases G with
      | nil => obtain ⟨_,_,d'⟩ := dg; cases d'
      | cons g G =>
        obtain ⟨k,hk⟩ := h T _ (c.split inv free ha hb dg)
        simp only [List.map_cons,List.cons.injEq] at hk ⊢
        exact ⟨k,c.det (by rw [comp_assoc,wu,hk.1]) (by rw [comp_assoc,wv,hk.2.1]),hk.2.2⟩

end Schema

namespace Schema
open Polygon
open scoped Classical
variable {L S T : Type} {s : L → L} {γ : L → unitInterval → S}
  {P Q : List L} {W : List (List L)} {F : List (Disk → S)} {f : Disk → S}

variable [TopologicalSpace S]

theorem Presents.reparam (d : Presents s (P::W) S) (q : Disk ≃ₜ Disk)
    (re : ∀ (T : Type) (γ : L → unitInterval → T) (f : Disk → T),
      Trace γ P f ↔ Trace γ Q (f ∘ q)) :
    Presents s (Q::W) S := by
  obtain ⟨F,cf,sf,⟨γ,pd,b⟩,h⟩ := d
  obtain ⟨u,V,u',b',rfl⟩ := List.forall₂_cons_left_iff.mp b
  rw [List.forall_mem_cons] at cf
  refine ⟨(u ∘ q)::V,List.forall_mem_cons.mpr ⟨cf.1.comp q.continuous,cf.2⟩,?_,
    ⟨γ,pd,.cons ((re _ _ _).mp u') b'⟩,?_⟩
  · intro y
    obtain ⟨f,hf,z,hz⟩ := sf y
    rcases List.mem_cons.mp hf with rfl|hv
    · exact ⟨_,.head _,q.symm z, by simpa using hz⟩
    · exact ⟨_,.tail _ hv,z,hz⟩
  · rintro T G ⟨δ,hd,dg⟩
    obtain ⟨g,U,hg,hu,rfl⟩ := List.forall₂_cons_left_iff.mp dg
    have he : (g ∘ q.symm) ∘ q = g := by funext x; simp
    obtain ⟨k,hk⟩ := h T ((g ∘ q.symm)::U) ⟨δ,hd,.cons
      ((re _ _ _).mpr (by rw [he]; exact hg)) hu⟩
    simp only [List.map_cons,List.cons.injEq] at hk ⊢
    exact ⟨k,he.symm.trans (congrArg (· ∘ q) hk.1),hk.2⟩


end Schema

namespace Schema
open Polygon
open scoped Classical
variable {L S T : Type} {s : L → L} {γ : L → unitInterval → S}
  {P Q : List L} {W : List (List L)} {F : List (Disk → S)} {f : Disk → S}

theorem reorder {V : List (List L)} (p : W.Perm V) (ht : List.Forall₂ (Trace γ) W F) :
    ∃ U, F.Perm U ∧ List.Forall₂ (Trace γ) V U ∧
      ∀ (T : Type) (G : List (Disk → T)) (δ : L → unitInterval → T),
        List.Forall₂ (Trace δ) V G → ∃ H, List.Forall₂ (Trace δ) W H ∧
          ∀ k : S → T, H = F.map (k ∘ ·) → G = U.map (k ∘ ·) := by
  induction p generalizing F with
  | nil => exact ⟨F,.refl _,ht,fun _ G _ hg => ⟨G,hg,fun _ t => t⟩⟩
  | trans p q ih jh =>
    obtain ⟨U,p',u,i⟩ := ih ht
    obtain ⟨U',q',u',j⟩ := jh u
    refine ⟨U',p'.trans q',u',?_⟩
    intro T G δ h
    obtain ⟨A,ha,j'⟩ := j T G δ h
    obtain ⟨B,hb,i'⟩ := i T A δ ha
    exact ⟨B,hb,fun k => (j' k) ∘ (i' k)⟩
  | cons P p ih =>
    obtain ⟨a,A,ha,hA,rfl⟩ := List.forall₂_cons_left_iff.mp ht
    obtain ⟨U,p',u,i⟩ := ih hA
    refine ⟨a::U,.cons a p',.cons ha u,?_⟩
    intro T G δ h
    obtain ⟨b,B,hb,hB,rfl⟩ := List.forall₂_cons_left_iff.mp h
    obtain ⟨C,hC,i'⟩ := i T B δ hB
    refine ⟨b::C,.cons hb hC,fun k e => ?_⟩
    simp only [List.map_cons,List.cons.injEq] at e ⊢
    exact ⟨e.1,i' k e.2⟩
  | swap P Q W =>
    obtain ⟨a,_,ha,hA,rfl⟩ := List.forall₂_cons_left_iff.mp ht
    obtain ⟨b,B,hb,hB,rfl⟩ := List.forall₂_cons_left_iff.mp hA
    refine ⟨b::a::B,.swap _ _ _,.cons hb (.cons ha hB),?_⟩
    intro T G δ h
    obtain ⟨u,_,hu,hU,rfl⟩ := List.forall₂_cons_left_iff.mp h
    obtain ⟨v,V,hv,hV,rfl⟩ := List.forall₂_cons_left_iff.mp hU
    refine ⟨v::u::V,.cons hv (.cons hu hV),fun k e => ?_⟩
    simp only [List.map_cons,List.cons.injEq] at e ⊢
    exact ⟨e.2.1,e.1,e.2.2⟩

theorem Presents.perm [TopologicalSpace S] {V : List (List L)}
    (d : Presents s W S) (p : W.Perm V) : Presents s V S := by
  obtain ⟨F,cf,sf,⟨γ,pd,b⟩,h⟩ := d
  obtain ⟨U,p',tr,i⟩ := reorder p b
  refine ⟨U,fun f hf => cf f (p'.mem_iff.mpr hf),?_,⟨γ,pd,tr⟩,?_⟩
  · intro y
    obtain ⟨f,hf,hz⟩ := sf y
    exact ⟨f,p'.mem_iff.mp hf,hz⟩
  · rintro T G ⟨δ,hd,dg⟩
    obtain ⟨H,d',j⟩ := i T G δ dg
    obtain ⟨k,hk⟩ := h T H ⟨δ,hd,d'⟩
    exact ⟨k,j k hk⟩

end Schema

end GridGenus.Top


end
end

-- WordMoves
section


/-! Elementary operations on a single cyclic boundary word.
The paired letter of a is s a. The exchange rotates the two intervals
separated by these occurrences independently. The cancellation rule
never produces an empty boundary word. -/
namespace GridGenus.Top.Schema
set_option autoImplicit false
variable {L : Type}

inductive Moves (s : L → L) : List L → List L → Prop where
  | refl (w : List L) : Moves s w w
  | trans {u v w : List L} (a : Moves s u v) (b : Moves s v w) : Moves s u w
  | rot (P Q : List L) : Moves s (P ++ Q) (Q ++ P)
  | cancel (a : L) (P : List L) (h : P ≠ []) : Moves s ([a,s a] ++ P) P
  | exchange (a : L) (P Q R S : List L) :
      Moves s ([a] ++ P ++ Q ++ [s a] ++ R ++ S) ([a] ++ Q ++ P ++ [s a] ++ S ++ R)

end GridGenus.Top.Schema

end

-- Normalize
section


/-!
An oriented paired word reduces to a bigon or a nonempty sequence of
handles. All intermediate moves act on the whole cyclic word. In particular
the induction never assumes a contextual closure rule for Moves.
-/
namespace GridGenus.Top.Schema
open Function List
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {L : Type} {s : L → L} {u v : List L}

/-- After aligning the two pairs of first and second occurrences, move the
    material between b and s a through the second occurrences. -/
private theorem slide (s : L → L) (a b : L) (X Y : List L) :
    Moves s ([a,b] ++ X ++ [s a,s b] ++ Y) ([a,b,s a,s b] ++ Y ++ X) := by
  have h₁ := Moves.rot (s:=s) [a] ([b] ++ X ++ [s a,s b] ++ Y)
  have h₂ := Moves.exchange (s:=s) b X [s a] [] (Y ++ [a])
  have h₃ := Moves.rot (s:=s) ([b,s a] ++ X ++ [s b] ++ Y) [a]
  have h₄ := Moves.exchange (s:=s) a [] [b] X ([s b] ++ Y)
  simp only [append_assoc,cons_append,nil_append,append_nil] at h₁ h₂ h₃ h₄ ⊢
  exact h₁.trans (h₂.trans (h₃.trans h₄))

/-- The three exchanges have pivots a, b and a. -/
theorem Moves.gather (s : L → L) (a b : L) (M N U V : List L) :
    Moves s ([a] ++ M ++ [b] ++ N ++ [s a] ++ U ++ [s b] ++ V)
      ([a,b,s a,s b] ++ V ++ U ++ N ++ M) := by
  have h := Moves.exchange (s:=s) a M ([b] ++ N) U ([s b] ++ V)
  have k := slide s a b (N ++ M) (V ++ U)
  simp only [append_assoc,cons_append,nil_append,append_nil] at h k ⊢
  exact h.trans k

/-- A completed handle lets us rotate the remaining word while keeping
    that handle fixed. The four exchanges have pivots b, a, b and a. -/
theorem Moves.rotate_tail (s : L → L) (a b : L) (X Y : List L) :
    Moves s ([a,b,s a,s b] ++ X ++ Y) ([a,b,s a,s b] ++ Y ++ X) := by
  have h₁ := Moves.rot (s:=s) [a] ([b,s a,s b] ++ X ++ Y)
  have h₂ := Moves.exchange (s:=s) b [] [s a] X (Y ++ [a])
  have h₃ := Moves.rot (s:=s) ([b,s a,s b] ++ Y) ([a] ++ X)
  have h₄ := Moves.gather s a b X [] [] Y
  simp only [append_assoc,cons_append,nil_append,append_nil] at h₁ h₂ h₃ h₄ ⊢
  exact h₁.trans (h₂.trans (h₃.trans h₄))

/-- Bring an extracted handle in front of the entire existing prefix H.
    No assumption on H is required to perform these moves. -/
private theorem gather_with_prefix (s : L → L) (a b : L) (H I M N U V : List L) :
    Moves s (H ++ (I ++ [a] ++ M ++ [b] ++ N ++ [s a] ++ U ++ [s b] ++ V))
      (([a,b,s a,s b] ++ H) ++ (I ++ U ++ N ++ M ++ V)) := by
  have h₁ := Moves.rot (s:=s) (H ++ I) ([a] ++ M ++ [b] ++ N ++ [s a] ++ U ++ [s b] ++ V)
  have h₂ := Moves.gather s a b M N U (V ++ H ++ I)
  have h₃ := Moves.rotate_tail s a b V (H ++ I ++ U ++ N ++ M)
  simp only [append_assoc,cons_append,nil_append,append_nil] at h₁ h₂ h₃ ⊢
  exact h₁.trans (h₂.trans h₃)

private theorem cancel_with_prefix (s : L → L) (a : L) (H I V : List L)
    (ne : H ++ (I ++ V) ≠ []) :
    Moves s (H ++ (I ++ [a,s a] ++ V)) (H ++ (I ++ V)) := by
  have n : V ++ H ++ I ≠ [] := by
    intro e
    obtain ⟨h,rfl⟩ := append_eq_nil_iff.mp e
    obtain ⟨rfl,rfl⟩ := append_eq_nil_iff.mp h
    exact ne rfl
  have h₁ := Moves.rot (s:=s) (H ++ I) ([a,s a] ++ V)
  have h₂ := Moves.cancel (s:=s) a (V ++ H ++ I) n
  have h₃ := Moves.rot (s:=s) V (H ++ I)
  simp only [append_assoc,cons_append,nil_append,append_nil] at h₁ h₂ h₃ ⊢
  exact h₁.trans (h₂.trans h₃)

private def pairClosed (s : L → L) (u : List L) := ∀ a ∈ u, s a ∈ u

private theorem drop_prefix (inv : Involutive s) (nd : (u ++ v).Nodup)
    (head : pairClosed s u) (all : pairClosed s (u ++ v)) : pairClosed s v := by
  intro a ha
  have m := mem_append.mp (all a (mem_append.mpr (.inr ha)))
  apply m.resolve_left
  intro h
  have k : a ∈ u := by simpa only [inv a] using head _ h
  exact (nodup_append.mp nd).2.2 _ k _ ha rfl

private theorem perm_preserves (p : u.Perm v) (nd : u.Nodup) (cl : pairClosed s u) :
    v.Nodup ∧ pairClosed s v :=
  ⟨p.nodup_iff.mp nd,fun a ha => p.subset (cl a (p.symm.subset ha))⟩

private theorem preserve (inv : Involutive s) (h : Moves s u v)
    (nd : u.Nodup) (cl : pairClosed s u) : v.Nodup ∧ pairClosed s v := by
  induction h with
  | refl w => exact ⟨nd,cl⟩
  | trans _ _ i j =>
    obtain ⟨m,p⟩ := i nd cl
    exact j m p
  | rot P Q => exact perm_preserves perm_append_comm nd cl
  | cancel a P _ =>
    refine ⟨nd.of_append_right,drop_prefix inv nd ?_ cl⟩
    intro b hb
    simp only [mem_cons,not_mem_nil,or_false] at hb ⊢
    rcases hb with rfl|rfl
    · exact .inr rfl
    · exact .inl (inv _)
  | exchange a P Q R S =>
    have p := (((perm_append_comm (l₁:=P) (l₂:=Q)).append_left [a]).append_right [s a]).append
      (perm_append_comm (l₁:=R) (l₂:=S))
    have k := perm_preserves (s:=s) p
    simp only [append_assoc] at k
    simp only [append_assoc] at nd cl ⊢
    exact k nd cl

/-- In the absence of a crossing through the first pair, the nonempty
    interior is itself paired. Recurse there to find a move. -/
private theorem locate (inv : Involutive s) (free : ∀ a, s a ≠ a) (w : List L)
    (ne : w ≠ []) (nd : w.Nodup) (cl : pairClosed s w) :
    (∃ a I V, w = I ++ [a,s a] ++ V) ∨
    (∃ a b I M N U V, w = I ++ [a] ++ M ++ [b] ++ N ++ [s a] ++ U ++ [s b] ++ V) := by
  obtain ⟨a,t,ew⟩ : ∃ a t, w = a::t := by
    cases w with
    | nil => contradiction
    | cons a t => exact ⟨a,t,rfl⟩
  rw [ew] at nd cl ⊢
  have m : s a ∈ t := (mem_cons.mp (cl a (mem_cons_self ..))).resolve_left (free a)
  obtain ⟨P,Q,et⟩ := mem_iff_append.mp m
  rw [et] at nd cl ⊢
  by_cases p : P = []
  · subst P
    exact .inl ⟨a,[],Q,rfl⟩
  obtain ⟨out,n⟩ := nodup_cons.mp nd
  obtain ⟨np,_,dis⟩ := nodup_append.mp n
  by_cases h : pairClosed s P
  · rcases locate inv free P p np h with ⟨b,I,V,e⟩ | ⟨b,c,I,M,N,U,V,e⟩
    · refine .inl ⟨b,a::I,V ++ s a :: Q,?_⟩
      rw [e]
      simp only [append_assoc,cons_append]
    · refine .inr ⟨b,c,a::I,M,N,U,V ++ s a :: Q,?_⟩
      rw [e]
      simp only [append_assoc,cons_append]
  have bad : ∃ b ∈ P, s b ∉ P := by
    apply Classical.byContradiction
    exact fun k => h (fun b hb => Classical.byContradiction (fun t => k ⟨b,hb,t⟩))
  obtain ⟨b,hb,off⟩ := bad
  have n₁ : s b ≠ a := by
    intro e
    have k : s a = b := by rw [←e, inv b]
    exact dis _ hb _ (mem_cons.mpr (.inl k.symm)) rfl
  have n₂ : s b ≠ s a := fun e =>
    out (mem_append.mpr (.inl ((inv.injective e) ▸ hb)))
  have m' := cl b (mem_cons.mpr (.inr (mem_append.mpr (.inl hb))))
  have q : s b ∈ Q := (mem_cons.mp ((mem_append.mp
    ((mem_cons.mp m').resolve_left n₁)).resolve_left off)).resolve_left n₂
  obtain ⟨M,N,rfl⟩ := mem_iff_append.mp hb
  obtain ⟨U,V,rfl⟩ := mem_iff_append.mp q
  refine .inr ⟨a,b,[],M,N,U,V,?_⟩
  simp only [append_assoc,cons_append,nil_append]
termination_by w.length
decreasing_by
  rw [ew,et]
  simp only [length_cons,length_append]
  omega

private def blocks (s : L → L) (t : List (L × L)) :=
  t.flatMap (fun p => [p.1,p.2,s p.1,s p.2])

private theorem blocks_closed (inv : Involutive s) (t : List (L × L)) :
    pairClosed s (blocks s t) := by
  intro a ha
  obtain ⟨⟨b,c⟩,hm,h⟩ := mem_flatMap.mp ha
  refine mem_flatMap.mpr ⟨(b,c),hm,?_⟩
  simp only [mem_cons,not_mem_nil,or_false] at h ⊢
  rcases h with rfl|rfl|rfl|rfl <;> simp [inv _]

private theorem reduce (inv : Involutive s) (free : ∀ a, s a ≠ a) (t : List (L × L))
    (w : List L) (ne : blocks s t ++ w ≠ []) (nd : (blocks s t ++ w).Nodup)
    (cl : pairClosed s (blocks s t ++ w)) :
    ∃ v, Moves s (blocks s t ++ w) v ∧ v.Nodup ∧
      ((∃ a, v = [a,s a]) ∨ ∃ p : List (L × L), p ≠ [] ∧ v = blocks s p) := by
  by_cases done : w = []
  · subst w
    refine ⟨_,.refl _,nd,.inr ⟨t,?_,append_nil _⟩⟩
    intro e
    subst t
    exact ne rfl
  have tail := drop_prefix inv nd (blocks_closed inv t) cl
  rcases locate inv free w done nd.of_append_right tail with ⟨a,I,V,eq⟩|⟨a,b,I,M,N,U,V,eq⟩
  · rw [eq] at nd cl ⊢
    by_cases last : blocks s t ++ (I ++ V) = []
    · obtain ⟨e,p⟩ := append_eq_nil_iff.mp last
      obtain ⟨rfl,rfl⟩ := append_eq_nil_iff.mp p
      exact ⟨_,.refl _,nd,.inl ⟨a,by rw [e]; rfl⟩⟩
    have m := cancel_with_prefix s a (blocks s t) I V last
    obtain ⟨n,k⟩ := preserve inv m nd cl
    obtain ⟨v,h,q⟩ := reduce inv free t (I ++ V) last n k
    exact ⟨v,m.trans h,q⟩
  · rw [eq] at nd cl ⊢
    have m : Moves s _ (blocks s ((a,b)::t) ++ (I ++ U ++ N ++ M ++ V)) :=
      gather_with_prefix s a b (blocks s t) I M N U V
    obtain ⟨n,k⟩ := preserve inv m nd cl
    have nz : blocks s ((a,b)::t) ++ (I ++ U ++ N ++ M ++ V) ≠ [] :=
      cons_ne_nil _ _
    obtain ⟨v,h,q⟩ := reduce inv free ((a,b)::t) (I ++ U ++ N ++ M ++ V) nz n k
    exact ⟨v,m.trans h,q⟩
termination_by w.length
decreasing_by
  all_goals rw [eq]
  all_goals simp only [length_append,length_cons,length_nil]
  all_goals omega

theorem normalize (inv : Involutive s) (free : ∀ a, s a ≠ a)
    (w : List L) (ne : w ≠ []) (nd : w.Nodup) (closed : ∀ a ∈ w, s a ∈ w) :
    ∃ v, Moves s w v ∧ v.Nodup ∧ ((∃ a, v = [a,s a]) ∨
      ∃ t : List (L × L), t ≠ [] ∧ v = t.flatMap (fun p => [p.1,p.2,s p.1,s p.2])) :=
  reduce inv free [] w ne nd closed

end GridGenus.Top.Schema

end

-- Rotate
section




noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Schema
open Polygon
open scoped Classical
variable {L S T : Type} {s : L → L} {γ : L → unitInterval → S}
  {P Q : List L} {W : List (List L)} {F : List (Disk → S)} {f : Disk → S}

theorem moving (m n : ℕ) (pos : 0 < m+n) :
    ∃ e : Disk ≃ₜ Disk,
      (∀ i (hi : i < n) u, e (port (n+m) i (by omega) u) = port (m+n) (m+i) (by omega) u) ∧
      (∀ i (hi : i < m) u, e (port (n+m) (n+i) (by omega) u) = port (m+n) i (by omega) u) := by
  have k : 0 < (m : ℝ) + n := by exact_mod_cast pos
  obtain ⟨e,_,he⟩ := rim_shift (m / ((m : ℝ)+n)) (by positivity)
    ((div_le_one k).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n]))
  have cost : ∀ j (hj : j < n + m) (u : unitInterval),
      (e (port (n+m) j hj u)).val =
        ray 1 0 1 (if (m+j+u.val)/((m:ℝ)+n) ≤ 1 then (m+j+u.val)/((m:ℝ)+n)
          else (m+j+u.val)/((m:ℝ)+n)-1) := by
    intro j hj u
    have h : (j:ℝ)+1 ≤ (n:ℝ)+m := by exact_mod_cast hj
    have p : 0 < (n:ℝ)+m := by linarith
    have h' := he _ ((j+u.val)/↑(n+m : ℕ)) (div_nonneg (add_nonneg (Nat.cast_nonneg _) u.2.1) (by positivity))
      (by push_cast; exact (div_le_one p).mpr (by linarith [u.2.2]))
      (port_val (n+m) j hj u)
    push_cast at h'
    rw [add_comm (n:ℝ),←add_div,add_comm _ (m:ℝ),←add_assoc] at h'
    exact h'
  refine ⟨e,?_,?_⟩
  · intro i hi u
    apply Subtype.ext
    rw [cost,port_val]
    push_cast
    rw [if_pos ((div_le_one k).mpr (by
      have b : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
      linarith [u.2.2]))]
  · intro i hi u
    apply Subtype.ext
    rw [cost,port_val]
    push_cast
    have eq : (m+(n+(i:ℝ))+u.val)/((m:ℝ)+n) = (i+u.val)/((m:ℝ)+n) + 1 := by
      field_simp; ring
    rw [eq]
    split_ifs with h
    · have eq' : (i+u.val)/((m:ℝ)+n) = 0 :=
        le_antisymm (by linarith) (div_nonneg (add_nonneg (Nat.cast_nonneg _) u.2.1) k.le)
      rw [eq',zero_add]
      exact (ray_eq (by decide) (by decide) (by decide) zero_lt_one zero_le_one le_rfl
        le_rfl zero_le_one).mpr (.inr (.inl ⟨rfl,rfl,rfl⟩))
    · rw [add_sub_cancel_right]

theorem Presents.rotate [TopologicalSpace S] (h : Presents s ((P++Q)::W) S) :
    Presents s ((Q++P)::W) S := by
  by_cases pos : 0 < P.length + Q.length
  · obtain ⟨e,l,r⟩ := moving _ _ pos
    apply h.reparam e
    intro T δ g
    rw [trace_append,trace_append,and_comm]
    apply and_congr <;> refine forall_congr' fun i => forall_congr' fun hi => forall_congr' fun u => ?_
    · rw [comp_apply,l i hi]
    · rw [comp_apply,r i hi]
  · have hp : P = [] := List.length_eq_zero_iff.mp (by omega)
    simpa [hp] using h

end Schema

namespace Schema
open Polygon
open scoped Classical
variable {L S T : Type} {s : L → L} {γ : L → unitInterval → S}
  {P Q : List L} {W : List (List L)} {F : List (Disk → S)} {f : Disk → S}

theorem trace_map {B : Type} (e : L → B) (δ : B → unitInterval → S) :
    Trace δ (P.map e) f ↔ Trace (δ ∘ e) P f := by
  simp [Trace]

theorem fits_map {B : Type} {t : B → B} (e : L → B) (r : B → L)
    (het : ∀ a, e (s a) = t (e a)) (hrt : ∀ a, r (t a) = s (r a)) (re : LeftInverse r e) :
    Fits s [P] F ↔ Fits t [P.map e] F := by
  constructor
  · rintro ⟨γ,pd,d⟩
    obtain ⟨g,G,hg,hG,rfl⟩ := List.forall₂_cons_left_iff.mp d
    cases hG
    refine ⟨γ ∘ r,?_,.cons ((trace_map _ _).mpr ?_) .nil⟩
    · intro a u
      simp only [comp_apply,hrt,pd _]
    · simpa [comp_assoc,re.comp_eq_id] using hg
  · rintro ⟨γ,pd,d⟩
    obtain ⟨g,G,hg,hG,rfl⟩ := List.forall₂_cons_left_iff.mp d
    cases hG
    refine ⟨γ ∘ e,?_,.cons ((trace_map _ _).mp hg) .nil⟩
    intro a u
    simp only [comp_apply,het,pd _]

theorem present_map [TopologicalSpace S] {B : Type} {t : B → B} (e : L → B) (r : B → L)
    (het : ∀ a, e (s a) = t (e a)) (hrt : ∀ a, r (t a) = s (r a)) (re : LeftInverse r e) :
    Presents s [P] S ↔ Presents t [P.map e] S := by
  simp only [Presents,fits_map e r het hrt re]

theorem Moves.nd (h : Moves s P Q) (d : P.Nodup) : Q.Nodup := by
  induction h with
  | refl => exact d
  | trans _ _ i j => exact j (i d)
  | rot => exact List.perm_append_comm.nodup_iff.mp d
  | cancel => exact (List.nodup_append.mp d).2.1
  | exchange a P Q R U =>
    refine (List.Perm.nodup_iff ?_).mp d
    simpa only [List.append_assoc] using
      (List.Perm.refl [a]).append
        (List.perm_append_comm (l₁:=P) (l₂:=Q) |>.append
          ((List.Perm.refl [s a]).append (List.perm_append_comm (l₁:=R) (l₂:=U))))

end Schema

namespace Schema
open Polygon
open scoped Classical
variable {L S T : Type} {s : L → L} {γ : L → unitInterval → S}
  {P Q : List L} {W : List (List L)} {F : List (Disk → S)} {f : Disk → S}

def CanCut : Prop := ∀ m n, 0 < m → 0 < n → Nonempty (Cut m n)

theorem present_exchange [TopologicalSpace S] (cut : CanCut)
    (inv : Involutive s) (free : ∀ a, s a ≠ a)
    (a b : L) (P Q R U : List L)
    (ha : a ∉ P ++ Q ++ R ++ U) (ha' : s a ∉ P ++ Q ++ R ++ U)
    (hb : b ∉ [a] ++ P ++ Q ++ [s a] ++ R ++ U)
    (hb' : s b ∉ [a] ++ P ++ Q ++ [s a] ++ R ++ U)
    (d : Presents s [[a] ++ P ++ Q ++ [s a] ++ R ++ U] S) :
    Presents s [[b] ++ Q ++ P ++ [s b] ++ U ++ R] S := by
  have d1 : Presents s [([a] ++ P) ++ (Q ++ [s a] ++ R ++ U)] S := by
    simpa only [List.append_assoc] using d
  have d2 : Presents s [(Q ++ [s a] ++ R) ++ (U ++ [a] ++ P)] S := by
    simpa only [List.append_assoc] using d1.rotate
  obtain ⟨c⟩ := cut (Q ++ [s a] ++ R).length (U ++ [a] ++ P).length
    (by simp) (by simp)
  simp only [List.mem_append,List.mem_singleton,not_or] at hb hb' ha ha'
  have d3 := (c.presents (W:=[]) inv free (a:=b) (by simp; tauto) (by simp; tauto)).mp d2
  have d4 : Presents s [([b] ++ Q) ++ ([s a] ++ R), ([s b] ++ U) ++ ([a] ++ P)] S := by
    simpa [List.append_assoc] using d3
  have d5 := ((d4.rotate.perm (.swap _ _ [])).rotate.perm (.swap _ _ []))
  have d6 : Presents s [s a :: (R ++ [b] ++ Q),s (s a) :: (P ++ [s b] ++ U)] S := by
    simpa [List.append_assoc,inv a] using d5
  obtain ⟨c'⟩ := cut (R ++ [b] ++ Q).length (P ++ [s b] ++ U).length
    (by simp) (by simp)
  have h1 : s a ≠ b := Ne.symm hb.1.1.2
  have h2 : a ≠ b := Ne.symm hb.1.1.1.1.1
  have h3 : s a ≠ s b := inv.injective.ne h2
  have h4 : a ≠ s b := Ne.symm hb'.1.1.1.1.1
  have d7 := (c'.presents (W:=[]) inv free (a:=s a) (by simp [h1,h3]; tauto)
    (by simp [inv a,h2,h4]; tauto)).mpr d6
  have d8 : Presents s [R ++ ([b] ++ Q ++ P ++ [s b] ++ U)] S := by
    simpa only [List.append_assoc] using d7
  exact d8.rotate

end Schema

namespace Schema
open Polygon
open scoped Classical
variable {L S T : Type} {s : L → L} {γ : L → unitInterval → S}
  {P Q : List L} {W : List (List L)} {F : List (Disk → S)} {f : Disk → S}

theorem Presents.exchange [TopologicalSpace S] (cut : CanCut)
    (inv : Involutive s) (free : ∀ a, s a ≠ a)
    (a : L) (P Q R U : List L) (nd : ([a] ++ P ++ Q ++ [s a] ++ R ++ U).Nodup)
    (d : Presents s [[a] ++ P ++ Q ++ [s a] ++ R ++ U] S) :
    Presents s [[a] ++ Q ++ P ++ [s a] ++ U ++ R] S := by
  let t : L × Bool → L × Bool := fun w => (s w.1,w.2)
  let e : L → L × Bool := fun x => (x,false)
  let j : L → L × Bool := fun x => (x,decide (x = a ∨ x = s a))
  have tj : ∀ x, j (s x) = t (j x) := by
    intro x
    have h : s x = a ↔ x = s a := ⟨fun y => by rw [← y,inv x], fun y => by rw [y,inv a]⟩
    simp [j,t,h,inv.injective.eq_iff,Bool.or_comm]
  have d1 := (present_map (s:=s) (t:=t) e Prod.fst (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)).mp d
  simp only [List.map_append,List.map_cons,List.map_nil] at d1
  have ok : ∀ x ∈ P ++ Q ++ R ++ U, x ≠ a ∧ x ≠ s a := by
    have h := ((List.Perm.refl [a]).append
      (List.perm_middle (a:=s a) (l₁:=P++Q) (l₂:=R++U))).nodup_iff.mp
    have h' : (a::s a::(P++Q++(R++U))).Nodup :=
      h (by simpa [List.append_assoc] using nd)
    simp only [List.nodup_cons,List.mem_cons,not_or,List.mem_append] at h'
    intro x hx
    have m : x ∈ P++Q++(R++U) := by simpa [List.append_assoc] using hx
    exact ⟨mem_ne m (by simp only [List.mem_append]; tauto),
      mem_ne m (by simp only [List.mem_append]; tauto)⟩
  have ok' : ∀ x ∈ P.map e ++ Q.map e ++ R.map e ++ U.map e, x.1 ≠ a ∧ x.1 ≠ s a := by
    rw [←List.map_append,←List.map_append,←List.map_append]
    rintro _ hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact ok _ hy
  have d2 := present_exchange cut (s:=t) (fun ⟨x,b⟩ => Prod.ext (inv x) rfl)
    (fun x h => free _ (congrArg Prod.fst h)) (e a) (a,true)
    (P.map e) (Q.map e) (R.map e) (U.map e)
    (fun h => (ok' (e a) h).1 rfl) (fun h => (ok' (e (s a)) h).2 rfl)
    (by simp [e,t]) (by simp [e,t]) d1
  apply (present_map (s:=s) (t:=t) j Prod.fst tj (fun _ => rfl) (fun _ => rfl)).mpr
  have same : ∀ V : List L, (∀ x ∈ V, x ∈ P ++ Q ++ R ++ U) → V.map j = V.map e := by
    intro V sub
    exact List.map_congr_left (fun x hx => by
      obtain ⟨ha,hb⟩ := ok x (sub x hx)
      simp [j,e,ha,hb])
  have ja : j a = (a,true) := by simp [j]
  have jb : j (s a) = t (a,true) := by simp [j,t]
  simp only [List.map_append,List.map_cons,List.map_nil,ja,jb,same P (by intro x h; simp [h]),
    same Q (by intro x h; simp [h]),same R (by intro x h; simp [h]),same U (by intro x h; simp [h])]
  exact d2

end Schema

end GridGenus.Top


end
end

-- MergeFaces
section


/-!
Reduction of a connected presentation with several faces to a single
paired boundary word. Connectivity supplies an edge shared by two faces.
Joining them preserves the hypotheses and decreases the face count by one.
-/
noncomputable section
open Set Topology Function
namespace GridGenus.Top.Schema
open Polygon
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {L S : Type} {s : L → L} {P Q : List L} {W V : List (List L)}
    {F : List (Disk → S)} {γ : L → unitInterval → S}

private theorem mark_tail {δ : L → unitInterval → Bool}
    (low : ∀ a ∈ W.flatten, ∀ u, δ a u = false) (h : List.Forall₂ (Trace γ) W F) :
    List.Forall₂ (Trace δ) W (F.map (fun _ _ => false)) := by
  induction W generalizing F with
  | nil => rw [List.forall₂_nil_left_iff.mp h]; exact .nil
  | cons Q W ih =>
    obtain ⟨f,F,_,t,rfl⟩ := List.forall₂_cons_left_iff.mp h
    rw [List.flatten_cons] at low
    refine .cons ?_ (ih (fun a ha => low a (List.mem_append.mpr (.inr ha))) t)
    intro i hi u
    exact (low _ (List.mem_append.mpr (.inl (List.getElem_mem hi))) u).symm

variable [TopologicalSpace S] [T2Space S]

private theorem closed_images (F : List (Disk → S)) (h : ∀ f ∈ F, Continuous f) :
    IsClosed {y | ∃ f ∈ F, ∃ z, f z = y} := by
  induction F with
  | nil => simp
  | cons f F ih =>
    obtain ⟨cf,ct⟩ := List.forall_mem_cons.mp h
    have e : {y | ∃ g ∈ f :: F, ∃ z, g z = y} =
        range f ∪ {y | ∃ g ∈ F, ∃ z, g z = y} := by
      ext y
      constructor
      · rintro ⟨g,hg,w,rfl⟩
        rcases List.mem_cons.mp hg with rfl|h
        · exact .inl ⟨w,rfl⟩
        · exact .inr ⟨g,h,w,rfl⟩
      · rintro (⟨w,rfl⟩|⟨g,hg,w,rfl⟩)
        · exact ⟨f,.head _,w,rfl⟩
        · exact ⟨g,.tail _ hg,w,rfl⟩
    rw [e]
    exact (isCompact_range cf).isClosed.union (ih ct)

variable [ConnectedSpace S]

/-- The universal property factors the two colours of disks through S.
    No continuity of the colour map is assumed. Both pieces are closed
    because each is a finite union of continuous images of compact disks. -/
private theorem cannot_colour {f : Disk → S} (ne : F ≠ [])
    (cont : ∀ g ∈ f::F, Continuous g)
    (onto : ∀ y : S, ∃ g ∈ f::F, ∃ z, g z = y)
    (h : S → Bool) (one : ∀ z, h (f z) = true)
    (rest : ∀ g ∈ F, ∀ z, h (g z) = false) : False := by
  have e : (range f)ᶜ = {y | ∃ g ∈ F, ∃ z, g z = y} := by
    ext y
    constructor
    · intro hy
      obtain ⟨g,hg,z,k⟩ := onto y
      rcases List.mem_cons.mp hg with rfl|m
      · exact (hy ⟨z,k⟩).elim
      · exact ⟨g,m,z,k⟩
    · rintro ⟨g,hg,z,rfl⟩ ⟨x,k⟩
      have b := one x
      rw [k,rest g hg z] at b
      contradiction
  obtain ⟨cf,ct⟩ := List.forall_mem_cons.mp cont
  have cl : IsClopen (range f) := ⟨(isCompact_range cf).isClosed,
    isClosed_compl_iff.mp (by rw [e]; exact closed_images F ct)⟩
  let z := port 1 0 (by decide) 0
  have all := cl.eq_univ ⟨f z,z,rfl⟩
  obtain ⟨g,hg⟩ := List.exists_mem_of_ne_nil F ne
  have out : g z ∈ (range f)ᶜ := by rw [e]; exact ⟨g,hg,z,rfl⟩
  exact out (by rw [all]; exact mem_univ _)

/-- In a connected space the first of at least two disks must share an
    edge with the others. The pairings, rather than just the intersections
    of the images of faces, are detected here. -/
theorem paired_across_faces (inv : Involutive s) (pr : Presents s (P::W) S)
    (nd : (P::W).flatten.Nodup) (closed : ∀ a ∈ (P::W).flatten, s a ∈ (P::W).flatten)
    (ne : W ≠ []) : ∃ a ∈ P, s a ∈ W.flatten := by
  by_contra fail
  rw [List.flatten_cons] at nd closed
  have inside : ∀ a ∈ P, s a ∈ P := fun a ha =>
    (List.mem_append.mp (closed a (List.mem_append.mpr (.inl ha)))).resolve_right
      (fun k => fail ⟨a,ha,k⟩)
  let δ : L → unitInterval → Bool := fun a _ => if a ∈ P then true else false
  have paired : Paired s δ := by
    intro a u
    have eq : s a ∈ P ↔ a ∈ P := ⟨fun h => by simpa only [inv a] using inside _ h,inside _⟩
    simp only [δ,eq]
  have low : ∀ a ∈ W.flatten, ∀ u, δ a u = false := by
    intro a ha u
    exact if_neg (fun k => (List.nodup_append.mp nd).2.2 _ k _ ha rfl)
  obtain ⟨D,cont,onto,⟨γ,_,data⟩,factor⟩ := pr
  obtain ⟨f,F,_,tail,rfl⟩ := List.forall₂_cons_left_iff.mp data
  have hn : F ≠ [] := by
    intro h
    subst F
    cases tail
    contradiction
  have fit : Fits s (P::W) ((fun _ => true) :: F.map (fun _ _ => false)) :=
    ⟨δ,paired,.cons (fun i hi _ => (if_pos (List.getElem_mem hi)).symm)
      (mark_tail low tail)⟩
  obtain ⟨h,fac⟩ := factor Bool _ fit
  rw [List.map_cons] at fac
  obtain ⟨one,rest⟩ := List.cons.inj fac
  refine cannot_colour hn cont onto h (fun z => (congrFun one z).symm) ?_
  intro g hg z
  have k : h ∘ g ∈ F.map (fun f => h ∘ f) := List.mem_map_of_mem hg
  rw [← rest] at k
  obtain ⟨_,_,eq⟩ := List.mem_map.mp k
  exact (congrFun eq z).symm

private structure MergeState (s : L → L) (W : List (List L))
    (S : Type) [TopologicalSpace S] : Prop where
  pr : Presents s W S
  nd : W.flatten.Nodup
  long : ∀ w ∈ W, 2 ≤ w.length
  closed : ∀ a ∈ W.flatten, s a ∈ W.flatten

omit [T2Space S] [ConnectedSpace S] in
private theorem MergeState.perm (m : MergeState s W S) (p : W.Perm V) :
    MergeState s V S := by
  have q : W.flatten.Perm V.flatten := p.flatten
  exact ⟨m.pr.perm p,q.nodup_iff.mp m.nd,fun w hw => m.long w (p.symm.subset hw),
    fun a ha => q.subset (m.closed a (q.symm.subset ha))⟩

omit [T2Space S] [ConnectedSpace S] in
private theorem MergeState.rotate (m : MergeState s ((P ++ Q)::W) S) :
    MergeState s ((Q ++ P)::W) S := by
  have q : ((P ++ Q)::W).flatten.Perm ((Q ++ P)::W).flatten :=
    List.perm_append_comm.append_right _
  obtain ⟨l,r⟩ := List.forall_mem_cons.mp m.long
  refine ⟨m.pr.rotate,q.nodup_iff.mp m.nd,List.forall_mem_cons.mpr ⟨?_,r⟩,
    fun a ha => q.subset (m.closed a (q.symm.subset ha))⟩
  rw [List.length_append,Nat.add_comm,←List.length_append]
  exact l

omit [T2Space S] [ConnectedSpace S] in
private theorem MergeState.join (cut : CanCut) (inv : Involutive s)
    (free : ∀ a, s a ≠ a) {a : L} (m : MergeState s ((a::P)::(s a::Q)::W) S) :
    MergeState s ((P ++ Q)::W) S := by
  have perm : ((a::P)::(s a::Q)::W).flatten.Perm (a :: s a :: ((P ++ Q)::W).flatten) := by
    simp only [List.flatten_cons,List.cons_append,List.append_assoc]
    exact List.perm_middle.cons a
  obtain ⟨out,d⟩ := List.nodup_cons.mp (perm.nodup_iff.mp m.nd)
  obtain ⟨off,nd⟩ := List.nodup_cons.mp d
  have out' : a ∉ ((P ++ Q)::W).flatten := fun h => out (.tail _ h)
  obtain ⟨p,h⟩ := List.forall_mem_cons.mp m.long
  obtain ⟨q,tail⟩ := List.forall_mem_cons.mp h
  simp only [List.length_cons] at p q
  obtain ⟨c⟩ := cut P.length Q.length (by omega) (by omega)
  refine ⟨(c.presents (P:=P) (Q:=Q) (W:=W) inv free out' off).mpr m.pr,nd,
    List.forall_mem_cons.mpr ⟨by rw [List.length_append]; omega,tail⟩,?_⟩
  intro b hb
  have h := perm.subset (m.closed b (perm.symm.subset (.tail _ (.tail _ hb))))
  simp only [List.mem_cons] at h
  rcases h with e|e|h
  · have k : s a = b := by rw [←e,inv b]
    exact (off (k.symm ▸ hb)).elim
  · exact (out' (inv.injective e ▸ hb)).elim
  · exact h

private theorem shrink_faces (cut : CanCut) (inv : Involutive s) (free : ∀ a, s a ≠ a)
    (m : MergeState s (P::W) S) (ne : W ≠ []) :
    ∃ V : List (List L), V.length < (P::W).length ∧ MergeState s V S := by
  obtain ⟨a,ha,hb⟩ := paired_across_faces inv m.pr m.nd m.closed ne
  obtain ⟨Q,hQ,hsa⟩ := List.mem_flatten.mp hb
  obtain ⟨A,B,hW⟩ := List.mem_iff_append.mp hQ
  have p : W.Perm (Q::(A ++ B)) := by rw [hW]; exact List.perm_middle
  have m' := m.perm (p.cons P)
  obtain ⟨I,J,hi⟩ := List.mem_iff_append.mp ha
  obtain ⟨U,V,hu⟩ := List.mem_iff_append.mp hsa
  rw [hi,hu] at m'
  have n₁ := m'.rotate
  have n₂ := (n₁.perm (.swap _ _ (A ++ B))).rotate
  have n₃ := n₂.perm (.swap _ _ (A ++ B))
  refine ⟨_,?_,n₃.join cut inv free⟩
  simp only [List.length_cons]
  rw [p.length_eq]
  simp

private theorem reduce_faces (cut : CanCut) (inv : Involutive s) (free : ∀ a, s a ≠ a)
    (W : List (List L)) (m : MergeState s W S) :
    ∃ v, Presents s [v] S ∧ v ≠ [] ∧ v.Nodup ∧ ∀ a ∈ v, s a ∈ v := by
  cases W with
  | nil =>
    obtain ⟨F,_,onto,⟨_,_,b⟩,_⟩ := m.pr
    have eq := List.forall₂_nil_left_iff.mp b
    obtain ⟨g,hg,_⟩ := onto (Classical.arbitrary S)
    rw [eq] at hg
    contradiction
  | cons P W =>
    by_cases ne : W = []
    · subst W
      have h := m.long P (.head _)
      refine ⟨P,m.pr,fun e => by rw [e] at h; contradiction,?_,?_⟩
      · simpa using m.nd
      · simpa using m.closed
    obtain ⟨V,lt,n⟩ := shrink_faces cut inv free m ne
    exact reduce_faces cut inv free V n
termination_by W.length

theorem merge_faces (cut : CanCut) (inv : Involutive s) (free : ∀ a, s a ≠ a)
    (pr : Presents s W S) (nd : W.flatten.Nodup) (long : ∀ w ∈ W, 2 ≤ w.length)
    (closed : ∀ a ∈ W.flatten, s a ∈ W.flatten) :
    ∃ v, Presents s [v] S ∧ v ≠ [] ∧ v.Nodup ∧ ∀ a ∈ v, s a ∈ v :=
  reduce_faces cut inv free W ⟨pr,nd,long,closed⟩

end GridGenus.Top.Schema
end

end

-- StandardWord
section



/-!
A one-word presentation whose pairing matches an indexed polygon presents
its actual plane quotient. The universal factorization in Presents rules
out extra identifications of the disk. The normal forms yield the standard
bigon and the standard 4g-sided models.
-/
noncomputable section
open Set Topology Function
namespace GridGenus.Top.Schema
open Polygon
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {L S T : Type} {s : L → L} {n : ℕ} [NeZero n] {v : List L}

private def halfSide (u : unitInterval) : unitInterval :=
  ⟨u.val/2,by constructor <;> linarith [u.property.1,u.property.2]⟩

/-- The indexed polygon uses two half-arcs for each side. -/
private theorem first_arc (i : Fin n) (u : unitInterval) :
    arc n (2*i.val) u = port n i.val i.isLt (halfSide u) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  apply Subtype.ext
  change (port (2*n) (2*i.val) (by omega) u).val = _
  rw [port_val,port_val]
  congr 1
  change ((↑(2*i.val : ℕ) + u.val) / ↑(2*n : ℕ) : ℝ) = (i.val + u.val/2) / n
  push_cast
  field_simp <;> ring

private theorem second_arc (i : Fin n) (u : unitInterval) :
    arc n (2*i.val+1) (unitInterval.symm u) =
      port n i.val i.isLt (unitInterval.symm (halfSide u)) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  apply Subtype.ext
  change (port (2*n) (2*i.val+1) (by omega) (unitInterval.symm u)).val = _
  rw [port_val,port_val]
  congr 1
  change ((↑(2*i.val+1 : ℕ) + (1-u.val)) / ↑(2*n : ℕ) : ℝ) =
    (i.val + (1-u.val/2)) / n
  push_cast
  field_simp <;> ring

private def sidesAgree (w : Word n) (g : Disk → T) : Prop :=
  ∀ (i : Fin n) (u : unitInterval), g (port n i.val i.isLt u) =
    g (port n (w.mate i).val (w.mate i).isLt (unitInterval.symm u))

private theorem agreement_iff (w : Word n) (g : Disk → T) :
    sidesAgree w g ↔ ∀ x y, w.pair x y → g x = g y := by
  constructor
  · rintro h _ _ ⟨i,u,rfl,rfl⟩
    rw [first_arc,second_arc]
    exact h i (halfSide u)
  · intro h
    have first (i : Fin n) (u : unitInterval) (hu : u.val ≤ 1/2) :
        g (port n i.val i.isLt u) =
          g (port n (w.mate i).val (w.mate i).isLt (unitInterval.symm u)) := by
      let z : unitInterval := ⟨2*u.val,by constructor <;> linarith [u.property.1]⟩
      have eq : halfSide z = u := by
        apply Subtype.ext
        change 2*u.val/2 = u.val
        ring
      have m := h _ _ ⟨i,z,rfl,rfl⟩
      rw [first_arc,second_arc,eq] at m
      exact m
    intro i u
    by_cases hu : u.val ≤ 1/2
    · exact first i u hu
    have hi : (unitInterval.symm u).val ≤ 1/2 := by
      change 1-u.val ≤ 1/2
      linarith
    have k := first (w.mate i) (unitInterval.symm u) hi
    simpa only [w.twice,unitInterval.symm_symm] using k.symm

private theorem agree_trace [NeZero v.length] {w : Word v.length}
    (labels : ∀ i, v.get (w.mate i) = s (v.get i)) {f : Disk → T}
    {γ : L → unitInterval → T} (paired : Paired s γ) (tr : Trace γ v f) :
    sidesAgree w f := by
  intro i u
  rw [tr i.val i.isLt,tr (w.mate i).val (w.mate i).isLt]
  change γ (v.get i) u = γ (v.get (w.mate i)) (unitInterval.symm u)
  rw [labels,paired,unitInterval.symm_symm]

/-- Use the unique position of each letter to read off its boundary
    parametrization. A letter not in the word and its mate receive the
    same constant function. -/
private theorem fits_of_agree [NeZero v.length] {w : Word v.length}
    (inv : Involutive s) (nd : v.Nodup) (labels : ∀ i, v.get (w.mate i) = s (v.get i))
    {g : Disk → T} (agree : sidesAgree w g) : Fits s [v] [g] := by
  let pos (a : L) (h : a ∈ v) := (List.mem_iff_get.mp h).choose
  let δ (a : L) (u : unitInterval) := if h : a ∈ v then
      g (port v.length (pos a h).val (pos a h).isLt u)
    else g (port 1 0 (by decide) 0)
  have read (i : Fin v.length) (u : unitInterval) :
      δ (v.get i) u = g (port v.length i.val i.isLt u) := by
    have mem := List.get_mem v i
    have eq : pos (v.get i) mem = i := nd.get_inj_iff.mp (List.mem_iff_get.mp mem).choose_spec
    unfold δ
    rw [dif_pos mem]
    simp only [eq]
  refine ⟨δ,?_,.cons (fun i hi u => (read ⟨i,hi⟩ u).symm) .nil⟩
  intro a u
  by_cases h : a ∈ v
  · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
    rw [← labels i,read,read]
    simpa only [unitInterval.symm_symm] using (agree i (unitInterval.symm u)).symm
  · have missing : s a ∉ v := by
      intro ha
      obtain ⟨i,e⟩ := List.mem_iff_get.mp ha
      have eq : v.get (w.mate i) = a := by rw [labels,e,inv a]
      exact h (List.mem_iff_get.mpr ⟨w.mate i,eq⟩)
    simp only [δ,dif_neg h,dif_neg missing]

variable [TopologicalSpace S] [T2Space S]

private theorem homeo_disk [NeZero v.length] (w : Word v.length)
    (inv : Involutive s) (pr : Presents s [v] S) (nd : v.Nodup)
    (labels : ∀ i, v.get (w.mate i) = s (v.get i)) :
    Nonempty (S ≃ₜ w.PlaneQuotient) := by
  obtain ⟨F,cont,onto,⟨γ,p,trace⟩,factor⟩ := pr
  obtain ⟨f,rfl⟩ : ∃ f, F = [f] := by
    cases F with
    | nil => cases trace
    | cons f fs =>
      have e := List.forall₂_nil_left_iff.mp (List.forall₂_cons.mp trace).2
      exact ⟨f,by rw [e]⟩
  have tr := (List.forall₂_cons.mp trace).1
  have respect := (agreement_iff w f).mp (agree_trace labels p tr)
  have well : ∀ x y, Relation.EqvGen w.pair x y → f x = f y := by
    intro x y h
    induction h with
    | rel a b r => exact respect a b r
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  let q : Disk → w.PlaneQuotient := Quotient.mk _
  have qa : sidesAgree w q := (agreement_iff w q).mpr fun x y h =>
    Quotient.sound (Relation.EqvGen.rel x y h)
  obtain ⟨h,he⟩ := factor w.PlaneQuotient [q] (fits_of_agree inv nd labels qa)
  have fac : q = h ∘ f := (List.cons.inj he).1
  let lift : w.PlaneQuotient → S := Quotient.lift f well
  have bij : Bijective lift := by
    constructor
    · intro a b
      obtain ⟨x,rfl⟩ := Quotient.mk_surjective a
      obtain ⟨y,rfl⟩ := Quotient.mk_surjective b
      intro eq
      change f x = f y at eq
      change q x = q y
      rw [fac,comp_apply,comp_apply,eq]
    · intro y
      obtain ⟨g,hg,z,eq⟩ := onto y
      obtain rfl := List.mem_singleton.mp hg
      exact ⟨q z,eq⟩
  have hc : Continuous lift :=
    (isQuotientMap_quotient_mk' (s:=Relation.EqvGen.setoid w.pair)).continuous_iff.mpr
      (cont f (by simp))
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective lift bij) hc).symm⟩

/-- A single paired word with precisely the indicated incidences has
    the indexed polygon quotient as its underlying topological space. -/
theorem quotient_of_word (w : Word n) (inv : Involutive s) (pr : Presents s [v] S)
    (nd : v.Nodup) (len : v.length = n)
    (labels : ∀ i, v.get ⟨(w.mate i).val,by omega⟩ = s (v.get ⟨i.val,by omega⟩)) :
    Nonempty (S ≃ₜ w.PlaneQuotient) := by
  subst n
  exact homeo_disk w inv pr nd labels

private def fourBlocks (s : L → L) (t : List (L × L)) :=
  t.flatMap (fun p => [p.1,p.2,s p.1,s p.2])

private theorem blocks_length (s : L → L) (t : List (L × L)) :
    (fourBlocks s t).length = 4*t.length := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    change ([p.1,p.2,s p.1,s p.2] ++ fourBlocks s t).length = _
    rw [List.length_append,ih]
    change 4+4*t.length = 4*(t.length+1)
    omega

/-- In each block the first two positions are paired with the last
    two, in order. Shifting by a whole block preserves this rule. -/
private theorem block_pair (inv : Involutive s) (t : List (L × L))
    (i j : ℕ) (hi : i < (fourBlocks s t).length) (hj : j < (fourBlocks s t).length)
    (e : j = if i%4 < 2 then i+2 else i-2) :
    (fourBlocks s t).get ⟨j,hj⟩ = s ((fourBlocks s t).get ⟨i,hi⟩) := by
  induction t generalizing i j with
  | nil => exact False.elim (Nat.not_lt_zero i hi)
  | cons p t ih =>
    by_cases low : i < 4
    · interval_cases i <;> norm_num at e <;> subst j
      · rfl
      · rfl
      · exact (inv p.1).symm
      · exact (inv p.2).symm
    have high : 4 ≤ j := by split at e <;> omega
    obtain ⟨m,rfl⟩ : ∃ m, i = m + 4 := ⟨i-4,by omega⟩
    obtain ⟨k,rfl⟩ : ∃ k, j = k + 4 := ⟨j-4,by omega⟩
    have lt : m < (fourBlocks s t).length := by
      rw [blocks_length,List.length_cons] at hi
      rw [blocks_length]
      omega
    have lt' : k < (fourBlocks s t).length := by
      rw [blocks_length,List.length_cons] at hj
      rw [blocks_length]
      omega
    have e' : k = if m%4 < 2 then m+2 else m-2 := by split_ifs at * <;> omega
    exact ih m k lt lt' e'

theorem genus_of_bigon (inv : Involutive s) (a : L) (pr : Presents s [[a,s a]] S)
    (nd : [a,s a].Nodup) : Polygon.HasGenus S 0 := by
  refine quotient_of_word (standard 0) inv pr nd rfl ?_
  intro i
  change Fin 2 at i
  fin_cases i
  · rfl
  · exact (inv a).symm

theorem genus_of_blocks (inv : Involutive s) (t : List (L × L)) (ne : t ≠ [])
    (pr : Presents s [t.flatMap (fun p => [p.1,p.2,s p.1,s p.2])] S)
    (nd : (t.flatMap (fun p => [p.1,p.2,s p.1,s p.2])).Nodup) :
    Polygon.HasGenus S t.length := by
  have hg : t.length ≠ 0 := fun e => ne (List.length_eq_zero_iff.mp e)
  have len : (fourBlocks s t).length = sides t.length := by
    rw [blocks_length,sides,if_neg hg]
  refine quotient_of_word (v:=fourBlocks s t) (standard t.length) inv pr nd len ?_
  intro i
  refine block_pair inv t i.val ((standard t.length).mate i).val _ _ ?_
  change (if t.length = 0 then 1-i.val else if i.val%4 < 2 then i.val+2 else i.val-2) = _
  rw [if_neg hg]

/-- Both terminal shapes are identified with the concrete polygon
    models independently of an Euler formula or any prior classification result. -/
theorem genus_of_normal (inv : Involutive s) {v : List L}
    (pr : Presents s [v] S) (nd : v.Nodup)
    (norm : (∃ a, v = [a,s a]) ∨
      ∃ t : List (L × L), t ≠ [] ∧ v = t.flatMap (fun p => [p.1,p.2,s p.1,s p.2])) :
    ∃ k, Polygon.HasGenus S k := by
  rcases norm with ⟨a,rfl⟩ | ⟨t,ne,rfl⟩
  · exact ⟨0,genus_of_bigon inv a pr nd⟩
  · exact ⟨t.length,genus_of_blocks inv t ne pr nd⟩

end GridGenus.Top.Schema
end

end

-- FoldDisk
section



/-!
Cancel two consecutive oppositely traversed sides of a polygon. The
triangle's sides 01 and 12 become the two banks of a radial slit. The
opposite side 20 goes once around the target disk. The fibre calculation
on the whole closed disk includes both ends of the slit.
-/
noncomputable section
open Set Topology Function
namespace GridGenus.Top.Schema
open Polygon
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace FoldDisk

private def port (n i : ℕ) (hi : i < n) (u : unitInterval) : Disk :=
  ⟨ray n i 1 u.val, le_of_eq (ray_norm (by omega) i zero_le_one u.2.1 u.2.2)⟩

private theorem port_val (n i : ℕ) (hi : i < n) (u : unitInterval) :
    (port n i hi u).val = ray 1 0 1 ((i + u.val)/n) := by
  unfold port ray
  dsimp
  rw [Nat.mod_eq_of_lt hi]
  congr 1
  push_cast
  ring

private theorem three (i : Fin 3) (u : unitInterval) (z : Disk)
    (e : z.val = ray 1 0 1 (((i.val:ℝ) + u.val)/3)) :
    (TriangleDisk.model z).val i = 1-u.val ∧
    (TriangleDisk.model z).val (j i) = u.val ∧
    (TriangleDisk.model z).val (k i) = 0 := by
  have h := port_val 3 i.val i.isLt u
  rw [show ((3:ℕ):ℝ) = 3 by norm_num] at h
  exact TriangleDisk.boundary i z u.property.1 u.property.2 (e.trans h.symm)

/-- The remaining n sides are sent in order to the last side of the
triangle, with their original affine parametrizations. -/
private theorem marked (n : ℕ) (hn : 0 < n) :
    ∃ E : Disk ≃ₜ Tri,
      (∀ u : unitInterval, (E (port (n+2) 0 (by omega) u)).val 1 = u.val ∧
        (E (port (n+2) 0 (by omega) u)).val 2 = 0) ∧
      (∀ u : unitInterval, (E (port (n+2) 1 (by omega) u)).val 1 = 1-u.val ∧
        (E (port (n+2) 1 (by omega) u)).val 0 = 0) ∧
      (∀ (i : ℕ) (hi : i < n) (u : unitInterval),
        (E (port (n+2) (i+2) (by omega) u)).val 1 = 0 ∧
        (E (port (n+2) (i+2) (by omega) u)).val 0 = ((i:ℝ)+u.val)/n) := by
  have a : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have b : (0:ℝ) < n+2 := by linarith
  obtain ⟨e,-,e₀,e₁,e₂⟩ := rim_three (1/((n:ℝ)+2)) (2/((n:ℝ)+2)) (1/3) (2/3)
    (by positivity) (div_lt_div_of_pos_right (by norm_num) b) ((div_lt_one b).mpr (by linarith))
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨e.trans TriangleDisk.model,?_,?_,?_⟩
  · intro u
    let z := port (n+2) 0 (by omega) u
    have h : z.val = ray 1 0 1 (1/((n:ℝ)+2)*u.val) := by
      unfold z
      rw [port_val]
      congr 1
      push_cast
      ring
    have e' := e₀ z u.val u.property.1 u.property.2 h
    have eq : (e z).val = ray 1 0 1 ((((0:Fin 3).val:ℝ)+u.val)/3) := by
      rw [e']
      congr 1
      simp
      ring
    exact (three 0 u (e z) eq).2
  · intro u
    let z := port (n+2) 1 (by omega) u
    have h : z.val = ray 1 0 1 (1/((n:ℝ)+2)+(2/((n:ℝ)+2)-1/((n:ℝ)+2))*u.val) := by
      unfold z
      rw [port_val]
      congr 1
      push_cast
      ring
    have e' := e₁ z u.val u.property.1 u.property.2 h
    have eq : (e z).val = ray 1 0 1 ((((1:Fin 3).val:ℝ)+u.val)/3) := by
      rw [e']
      congr 1
      simp
      ring
    have d := three 1 u (e z) eq
    exact ⟨d.1,d.2.2⟩
  · intro i hi u
    let z := port (n+2) (i+2) (by omega) u
    have hi' : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
    let v : unitInterval := ⟨((i:ℝ)+u.val)/n,div_nonneg
      (add_nonneg (Nat.cast_nonneg _) u.property.1) a.le,
      (div_le_one a).mpr (by linarith [u.property.2])⟩
    have h : z.val = ray 1 0 1 (2/((n:ℝ)+2)+(1-2/((n:ℝ)+2))*v.val) := by
      unfold z
      rw [port_val]
      congr 1
      dsimp only [v]
      push_cast
      field_simp
      ring
    have e' := e₂ z v.val v.property.1 v.property.2 h
    have eq : (e z).val = ray 1 0 1 ((((2:Fin 3).val:ℝ)+v.val)/3) := by
      rw [e']
      congr 1
      rw [show (2:Fin 3).val = 2 by decide]
      push_cast
      ring
    have d := three 2 v (e z) eq
    exact ⟨d.2.2,d.2.1⟩

private theorem limits (v : Tri) : 0 ≤ 1-v.val 1 ∧ v.val 0 ≤ 1-v.val 1 :=
  ⟨sub_nonneg.mpr (Tri.bound _ _),by linarith [v.property.2,Tri.nn v 2]⟩

private def roll (v : Tri) : Disk :=
  ⟨ray 1 0 (1-v.val 1) (v.val 0),by
    rw [ray_norm (by decide) _ (limits v).1 (Tri.nn v 0) (limits v).2]
    exact sub_le_self _ (Tri.nn v 1)⟩

private theorem roll_cont : Continuous roll :=
  ((ray_cont 1 0).comp ((continuous_const.sub (Tri.coord 1)).prodMk (Tri.coord 0))).subtype_mk _

private theorem roll_norm (v : Tri) : ‖(roll v).val‖ = 1-v.val 1 :=
  ray_norm (by decide) _ (limits v).1 (Tri.nn v 0) (limits v).2

private theorem roll_onto : Surjective roll := by
  intro z
  obtain ⟨i,hi,t,ht,hu,e⟩ := ray_cover (n:=1) (by decide) z.val
  obtain rfl : i = 0 := by omega
  obtain ⟨v,h₁,-,h₀⟩ := Tri.mk 1 ‖z.val‖ t z.property ht hu
  change v.val 0 = t at h₀
  refine ⟨v,Subtype.ext ?_⟩
  change ray 1 0 (1-v.val 1) (v.val 0) = _
  rw [h₁,h₀,sub_sub_cancel,e]

private theorem same (v w : Tri) (h₁ : v.val 1 = w.val 1)
    (h : v.val 0 = w.val 0 ∨ v.val 2 = w.val 2) : v = w := by
  apply Subtype.ext
  funext i
  have hv := v.property.2
  have hw := w.property.2
  fin_cases i
  · change v.val 0 = w.val 0
    rcases h with h|h <;> linarith
  · exact h₁
  · change v.val 2 = w.val 2
    rcases h with h|h <;> linarith

private theorem joined (v w : Tri) (h : v.val 1 = w.val 1) (a : v.val 2 = 0) (b : w.val 0 = 0) :
    roll v = roll w := by
  apply Subtype.ext
  change ray 1 0 (1-v.val 1) (v.val 0) = ray 1 0 (1-w.val 1) (w.val 0)
  rw [← h,b,show v.val 0 = 1-v.val 1 by linarith [v.property.2],Radial.wrap _ (limits v).1]

private theorem fibers (v w : Tri) (e : roll v = roll w) : v = w ∨
    (v.val 1 = w.val 1 ∧ v.val 2 = 0 ∧ w.val 0 = 0) ∨
    (w.val 1 = v.val 1 ∧ w.val 2 = 0 ∧ v.val 0 = 0) := by
  have r : 1-v.val 1 = 1-w.val 1 := by rw [← roll_norm,← roll_norm,e]
  have hr : v.val 1 = w.val 1 := by linarith
  have z := (limits w).2.trans_eq r.symm
  rcases (limits v).1.eq_or_lt with h|h
  · exact .inl (same v w hr (.inl (by linarith [(limits v).2,Tri.nn v 0,Tri.nn w 0])))
  have eq : ray 1 0 (1-v.val 1) (v.val 0) = ray 1 0 (1-w.val 1) (w.val 0) :=
    congrArg Subtype.val e
  rw [← r] at eq
  rcases (ray_eq (by decide) (by decide) (by decide) h (Tri.nn v 0) (limits v).2
      (Tri.nn w 0) z).mp eq with ⟨_,a⟩|⟨a,b,_⟩|⟨a,b,_⟩
  · exact .inl (same v w hr (.inl a))
  · exact .inr (.inl ⟨hr,by linarith [v.property.2],b⟩)
  · exact .inr (.inr ⟨hr.symm,by linarith [w.property.2],b⟩)

end FoldDisk

open FoldDisk

/-- A closed disk with the first two consecutive sides identified backwards
is a closed disk. The factorization is for arbitrary sets of values, so it
rules out every additional identification, including on the boundary. -/
theorem fold_disk (n : ℕ) (hn : 0 < n) :
    ∃ f : Disk → Disk, Continuous f ∧ Surjective f ∧
      (∀ (z w : Disk) (u : unitInterval),
        z.val = ray (n+2) 0 1 u.val →
        w.val = ray (n+2) 1 1 (1-u.val) → f z = f w) ∧
      (∀ (z : Disk) (i : ℕ), i < n → ∀ u : unitInterval,
        z.val = ray (n+2) (i+2) 1 u.val → (f z).val = ray n i 1 u.val) ∧
      (∀ (T : Type) (g : Disk → T),
        (∀ (z w : Disk) (u : unitInterval),
          z.val = ray (n+2) 0 1 u.val →
          w.val = ray (n+2) 1 1 (1-u.val) → g z = g w) →
        ∃ h : Disk → T, h ∘ f = g) := by
  obtain ⟨E,L,R,B⟩ := FoldDisk.marked n hn
  let f : Disk → Disk := roll ∘ E
  have onto : Surjective f := roll_onto.comp E.surjective
  refine ⟨f,roll_cont.comp E.continuous,onto,?_,?_,?_⟩
  · intro z w u hz hw
    have az : z = FoldDisk.port (n+2) 0 (by omega) u := Subtype.ext hz
    have aw : w = FoldDisk.port (n+2) 1 (by omega) (unitInterval.symm u) := Subtype.ext hw
    rw [az,aw]
    refine joined _ _ ?_ (L u).2 (R _).2
    rw [(L u).1,(R _).1]
    exact (sub_sub_cancel _ _).symm
  · intro z i hi u hz
    have az : z = FoldDisk.port (n+2) (i+2) (by omega) u := Subtype.ext hz
    change ray 1 0 (1-(E z).val 1) ((E z).val 0) = _
    rw [az,(B i hi u).1,(B i hi u).2,sub_zero]
    exact (port_val n i hi u).symm
  · intro T g hg
    have oriented (z w : Disk) (h : (E z).val 1 = (E w).val 1)
        (a : (E z).val 2 = 0) (b : (E w).val 0 = 0) : g z = g w := by
      let u : unitInterval := ⟨(E z).val 1,Tri.nn _ _,Tri.bound _ _⟩
      have az : z = FoldDisk.port (n+2) 0 (by omega) u :=
        E.injective (same _ _ (L u).1.symm (.inr (a.trans (L u).2.symm)))
      have aw : w = FoldDisk.port (n+2) 1 (by omega) (unitInterval.symm u) := by
        apply E.injective
        refine same _ _ ?_ (.inl (b.trans (R _).2.symm))
        rw [(R _).1]
        change (E w).val 1 = 1 - (1-(E z).val 1)
        rw [sub_sub_cancel,h]
      exact hg z w u (congrArg Subtype.val az) (congrArg Subtype.val aw)
    have fibersG (z w : Disk) (e : f z = f w) : g z = g w := by
      rcases fibers (E z) (E w) e with h|⟨h,a,b⟩|⟨h,a,b⟩
      · exact congrArg g (E.injective h)
      · exact oriented _ _ h a b
      · exact (oriented _ _ h a b).symm
    exact ⟨fun y => g (onto y).choose, funext fun z => fibersG _ _ (onto (f z)).choose_spec⟩

#print axioms fold_disk
end GridGenus.Top.Schema
end

end

-- Realize
section



noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Schema
open Polygon
open scoped Classical
variable {L S T : Type} {s : L → L} {γ : L → unitInterval → S}
  {P Q : List L} {W : List (List L)} {F : List (Disk → S)} {f : Disk → S}

def CanFold : Prop := ∀ (n : ℕ), 0 < n →
    ∃ q : Disk → Disk, Continuous q ∧ Surjective q ∧
    (∀ u, q (port (n+2) 0 (by omega) u) = q (port (n+2) 1 (by omega) (unitInterval.symm u))) ∧
    (∀ i (hi : i < n) u, q (port (n+2) (i+2) (by omega) u) = port n i hi u) ∧
    ∀ (T : Type) (g : Disk → T),
      (∀ u, g (port (n+2) 0 (by omega) u) = g (port (n+2) 1 (by omega) (unitInterval.symm u))) →
      ∃ h : Disk → T, h ∘ q = g

theorem Presents.cancel [TopologicalSpace S] (fold : CanFold)
    (inv : Involutive s) (free : ∀ a, s a ≠ a) (a : L) (P : List L)
    (nd : ([a,s a]++P).Nodup) (ne : P ≠ []) (d : Presents s [[a,s a] ++ P] S) :
    Presents s [P] S := by
  obtain ⟨q,cq,sq,eq,shift,des⟩ := fold P.length (List.length_pos_iff.mpr ne)
  obtain ⟨F,cf,sf,⟨γ,pd,b⟩,h⟩ := d
  obtain ⟨f,V,f',b',rfl⟩ := List.forall₂_cons_left_iff.mp b
  cases b'
  have h0 := trace_cons.mp f'
  have h1 := h0.2 0 (by simp)
  obtain ⟨g,rfl⟩ := des S f (by
    intro u
    exact (h0.1 u).trans ((by rw [pd a,unitInterval.symm_symm] :
      γ a u = γ (s a) (unitInterval.symm u)).trans (h1 _).symm))
  have ct : Continuous g := (cq.isClosedMap.isQuotientMap cq sq).continuous_iff.mpr
    (cf _ (.head _))
  refine ⟨[g],by simpa using ct, ?_,⟨γ,pd,.cons ?_ .nil⟩,?_⟩
  · intro y
    obtain ⟨f,hf,z,hz⟩ := sf y
    rw [List.mem_singleton] at hf
    subst f
    exact ⟨g,.head _,q z,hz⟩
  · intro i hi u
    rw [← shift i hi]
    exact h0.2 (i+1) (by simpa) u
  · rintro T G ⟨δ,hδ,d'⟩
    obtain ⟨k,U,k',u',rfl⟩ := List.forall₂_cons_left_iff.mp d'
    cases u'
    obtain ⟨ε,pε,e0,e1⟩ := hδ.modify inv free a (fun u => k (q (port (P.length+2) 0 (by omega) u)))
    simp only [List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons,not_or] at nd
    have hε : Trace ε P k := k'.congr (fun x hx =>
      (e1 x (mem_ne hx nd.1.2) (mem_ne hx nd.2.1)).symm)
    have tr : Trace ε (a :: s a :: P) (k ∘ q) := by
      apply trace_cons.mpr
      refine ⟨by rw [e0]; exact fun _ => rfl,?_⟩
      rintro (_|i) hi u
      · change k (q (port (P.length+2) 1 (by omega) u)) = ε (s a) u
        rw [pε a,e0]
        simp [eq]
      · have j : i < P.length := by simpa using hi
        change k (q (port (P.length+2) (i+2) (by omega) u)) = ε P[i] u
        rw [shift i (by simpa using hi), hε]
    obtain ⟨j,hj⟩ := h T [k ∘ q] ⟨ε,pε,.cons tr .nil⟩
    simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at hj ⊢
    refine ⟨j,?_⟩
    funext z
    obtain ⟨x,rfl⟩ := sq z
    exact congrFun hj x

end Schema

namespace Schema
open Polygon
open scoped Classical
variable {L S T : Type} {s : L → L} {γ : L → unitInterval → S}
  {P Q : List L} {W : List (List L)} {F : List (Disk → S)} {f : Disk → S}

theorem Moves.realize [TopologicalSpace S] (cut : CanCut) (fold : CanFold)
    (inv : Involutive s) (free : ∀ a, s a ≠ a)
    (h : Moves s P Q) (nd : P.Nodup) (d : Presents s [P] S) :
    Presents s [Q] S := by
  induction h with
  | refl => exact d
  | trans a _ i j => exact j (a.nd nd) (i nd d)
  | rot => exact d.rotate
  | cancel a P ne => exact d.cancel fold inv free a P nd ne
  | exchange a P Q R U => exact d.exchange cut inv free a P Q R U nd

end Schema

namespace Schema
open Polygon
open scoped Classical

theorem canFold : CanFold := by
  intro n hn
  obtain ⟨q,cq,sq,s,t,d⟩ := fold_disk n hn
  refine ⟨q,cq,sq,fun u => s _ _ u rfl rfl,fun i hi u => Subtype.ext (t _ i hi u rfl),?_⟩
  intro T f hf
  apply d T f
  intro x y u hx hy
  have ex : x = port (n+2) 0 (by omega) u := Subtype.ext hx
  have ey : y = port (n+2) 1 (by omega) (unitInterval.symm u) := Subtype.ext hy
  rw [ex,ey,hf]

end Schema

end GridGenus.Top


end
end

-- DiskCut
section



noncomputable section
open Set Topology Function
namespace GridGenus.Top.Schema
open Polygon
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Bisect

private def clamp (a b : ℝ) := min 1 (max (-1) (max a b))

private theorem high {a b : ℝ} (h : 1 ≤ a ∨ 1 ≤ b) : clamp a b = 1 :=
  min_eq_left (le_max_iff.mpr (.inr (le_max_iff.mpr h)))

private theorem low {a b : ℝ} (ha : a ≤ -1) (hb : b ≤ -1) : clamp a b = -1 := by
  unfold clamp
  rw [max_eq_left (max_le ha hb),min_eq_right (by norm_num)]

private theorem front {a b : ℝ} (ha : -1 ≤ a) (ha' : a ≤ 1) (hb : b ≤ a) :
    clamp a b = a := by
  unfold clamp
  rw [max_eq_left hb,max_eq_right ha,min_eq_right ha']

private theorem back {a b : ℝ} (hb : -1 ≤ b) (hb' : b ≤ 1) (ha : a ≤ b) :
    clamp a b = b := by
  unfold clamp
  rw [max_eq_right ha,max_eq_right hb,min_eq_right hb']

private theorem outline (t : ℝ) :
    ray 1 0 1 t = (clamp (3-8*t) (8*t-7),clamp (1-8*t) (8*t-5)) := by
  let s := 8*((↑(0%1:ℕ):ℝ)*1 + t) / (↑(1:ℕ):ℝ)
  change (clamp (3*1-s) (s-7*1),clamp (1-s) (s-5*1)) = _
  have e : s = 8*t := by simp [s]
  simp only [e,mul_one]

private theorem sideE {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1/4) :
    ray 1 0 1 t = (1,1-8*t) := by
  rw [outline]
  exact Prod.ext (high (.inl (by linarith))) (front (by linarith) (by linarith) (by linarith))

private theorem sideS {t : ℝ} (lo : 1/4 ≤ t) (hi : t ≤ 1/2) :
    ray 1 0 1 t = (3-8*t,-1) := by
  rw [outline]
  exact Prod.ext (front (by linarith) (by linarith) (by linarith)) (low (by linarith) (by linarith))

private theorem sideW {t : ℝ} (lo : 1/2 ≤ t) (hi : t ≤ 3/4) :
    ray 1 0 1 t = (-1,8*t-5) := by
  rw [outline]
  exact Prod.ext (low (by linarith) (by linarith)) (back (by linarith) (by linarith) (by linarith))

private theorem sideN {t : ℝ} (lo : 3/4 ≤ t) (hi : t ≤ 1) :
    ray 1 0 1 t = (8*t-7,1) := by
  rw [outline]
  exact Prod.ext (back (by linarith) (by linarith) (by linarith)) (high (.inr (by linarith)))

theorem in_disk (z : Plane) : ‖z‖ ≤ 1 ↔ (-1 ≤ z.1 ∧ z.1 ≤ 1) ∧ (-1 ≤ z.2 ∧ z.2 ≤ 1) := by
  simp only [Prod.norm_def,max_le_iff,Real.norm_eq_abs,abs_le]

def squeeze (z : Plane) : Plane := ((z.1 - 1)/2,z.2)

def west (z : Disk) : Disk :=
  ⟨squeeze z.val,by
    obtain ⟨⟨h,k⟩,u⟩ := (in_disk _).mp z.property
    exact (in_disk _).mpr ⟨⟨by dsimp [squeeze]; linarith,by dsimp [squeeze]; linarith⟩,u⟩⟩

def anti (z : Disk) : Disk := ⟨-z.val, by rw [norm_neg]; exact z.property⟩
def east (z : Disk) : Disk := anti (west z)

theorem west_cont : Continuous west := by
  apply Continuous.subtype_mk
  unfold squeeze
  fun_prop

theorem anti_cont : Continuous anti := continuous_subtype_val.neg.subtype_mk _
theorem east_cont : Continuous east := anti_cont.comp west_cont

theorem west_inj : Injective west := by
  intro z w h
  have e : squeeze z.val = squeeze w.val := congrArg Subtype.val h
  apply Subtype.ext
  apply Prod.ext
  · have := congrArg Prod.fst e
    dsimp [squeeze] at this
    linarith
  · have h₂ := congrArg Prod.snd e
    exact h₂

theorem east_inj : Injective east := by
  intro z w h
  have e : -(west z).val = -(west w).val := congrArg Subtype.val h
  exact west_inj (Subtype.ext (neg_injective e))

theorem west_le (z : Disk) : (west z).val.1 ≤ 0 := by
  have h := ((in_disk _).mp z.property).1.2
  change (z.val.1-1)/2 ≤ 0
  linarith

theorem east_ge (z : Disk) : 0 ≤ (east z).val.1 := neg_nonneg.mpr (west_le z)

theorem west_hit (z : Disk) (h : z.val.1 ≤ 0) : ∃ x, west x = z := by
  obtain ⟨⟨l,_⟩,v⟩ := (in_disk _).mp z.property
  have hz : ‖(2*z.val.1+1,z.val.2)‖ ≤ 1 :=
    (in_disk _).mpr ⟨⟨by dsimp; linarith,by dsimp; linarith⟩,v⟩
  refine ⟨⟨_,hz⟩,Subtype.ext (Prod.ext ?_ rfl)⟩
  change (2*z.val.1+1-1)/2 = z.val.1
  ring

theorem cover (z : Disk) : (∃ x, west x = z) ∨ ∃ y, east y = z := by
  rcases le_total z.val.1 0 with h|h
  · exact .inl (west_hit z h)
  obtain ⟨x,e⟩ := west_hit (anti z) (neg_nonpos.mpr h)
  exact .inr ⟨x,(congrArg anti e).trans (Subtype.ext (neg_neg z.val))⟩

def frac (m i : ℕ) (u : unitInterval) : ℝ := (i + u.val) / m

theorem bounds (m i : ℕ) (hi : i < m) (u : unitInterval) :
    0 ≤ frac m i u ∧ frac m i u ≤ 1 := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have ri : (i:ℝ) + 1 ≤ m := by exact_mod_cast hi
  exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) u.property.1) hp.le,
    (div_le_one hp).mpr ((add_le_add_right u.property.2 _).trans ri)⟩

/-- The two half-perimeters in clockwise order, starting at the bottom midpoint. -/
def leftArc (t : ℝ) := ray 1 0 1 (3/8+t/2)
def rightArc (t : ℝ) := ray 1 0 1
  (if 1/2+t/2+3/8 ≤ 1 then 1/2+t/2+3/8 else 1/2+t/2+3/8-1)

/-- The vertical diameter occupies the first half of the new perimeter.
The next three pieces are respectively one, two and one units long. -/
theorem stretch :
    ∃ e : Disk ≃ₜ Disk,
      (∀ (z : Disk) (t : ℝ), 0 ≤ t → t ≤ 1 → z.val = ray 1 0 1 (t/2) →
        (west (e z)).val = (0,1-2*t)) ∧
      (∀ (z : Disk) (t : ℝ), 0 ≤ t → t ≤ 1 → z.val = ray 1 0 1 (1/2+t/2) →
        (west (e z)).val = leftArc t ∧ (east (e z)).val = rightArc t) := by
  obtain ⟨e,_,f,g,h,k⟩ := rim_four
  refine ⟨e,?_,?_⟩
  · intro z t lo hi hz
    change squeeze (e z).val = _
    rw [f z t lo hi hz,sideE (by linarith only [lo]) (by linarith only [hi])]
    dsimp [squeeze]
    congr 1 <;> ring
  intro z t lo hi hz
  change squeeze (e z).val = _ ∧ -squeeze (e z).val = _
  unfold leftArc rightArc
  by_cases lt : t ≤ 1/4
  · have l := g z (4*t) (by linarith only [lo]) (by linarith only [lt])
      (by rw [hz]; congr 1; ring)
    rw [l,if_pos (by linarith only [lt]),
      sideS (t:=1/4+4*t/4) (by linarith only [lo]) (by linarith only [lt]),
      sideS (t:=3/8+t/2) (by linarith only [lo]) (by linarith only [lt]),
      sideN (t:=1/2+t/2+3/8) (by linarith only [lo]) (by linarith only [lt])]
    constructor <;> apply Prod.ext <;> dsimp [squeeze] <;> ring
  rw [if_neg (by linarith only [lt])]
  by_cases mid : t ≤ 3/4
  · have l := h z (2*t-1/2) (by linarith only [lt]) (by linarith only [mid])
      (by rw [hz]; congr 1; ring)
    rw [l,
      sideW (t:=1/2+(2*t-1/2)/4) (by linarith only [lt]) (by linarith only [mid]),
      sideW (t:=3/8+t/2) (by linarith only [lt]) (by linarith only [mid]),
      sideE (t:=1/2+t/2+3/8-1) (by linarith only [lt]) (by linarith only [mid])]
    constructor <;> apply Prod.ext <;> dsimp [squeeze] <;> ring
  · have l := k z (4*t-3) (by linarith only [mid]) (by linarith only [hi])
      (by rw [hz]; congr 1; ring)
    rw [l,
      sideN (t:=3/4+(4*t-3)/4) (by linarith only [mid]) (by linarith only [hi]),
      sideN (t:=3/8+t/2) (by linarith only [mid]) (by linarith only [hi]),
      sideS (t:=1/2+t/2+3/8-1) (by linarith only [mid]) (by linarith only [hi])]
    constructor <;> apply Prod.ext <;> dsimp [squeeze] <;> ring

structure Half (m : ℕ) where
  prep : Disk ≃ₜ Disk
  seam : ∀ u : unitInterval,
    (west (prep (port (m+1) 0 (by omega) u))).val = (0,1-2*u.val)
  outer : ∀ i (hi : i < m) u,
    (west (prep (port (m+1) (i+1) (by omega) u))).val = leftArc (frac m i u) ∧
    (east (prep (port (m+1) (i+1) (by omega) u))).val = rightArc (frac m i u)

theorem half (m : ℕ) (hm : 0 < m) : Nonempty (Half m) := by
  have h : 0 < (m:ℝ) := by exact_mod_cast hm
  have pos : 0 < (m:ℝ)+1 := by linarith
  obtain ⟨a,_,f,g⟩ := rim_two (1/((m:ℝ)+1)) (1/2) (by positivity)
    ((div_lt_one pos).mpr (by linarith)) (by norm_num) (by norm_num)
  obtain ⟨b,k,l⟩ := stretch
  refine ⟨⟨a.trans b,?_,?_⟩⟩
  · intro u
    apply k _ _ u.property.1 u.property.2
    have e := f (port (m+1) 0 (by omega) u) u.val u.property.1 u.property.2 (by
      rw [port_val]
      push_cast
      congr 1
      ring)
    exact e.trans (by congr 1; ring)
  · intro i hi u
    obtain ⟨lo,up⟩ := bounds _ _ hi u
    apply l _ _ lo up
    have e := g (port (m+1) (i+1) (by omega) u) (frac m i u) lo up (by
      rw [port_val]
      unfold frac
      push_cast
      congr 1
      field_simp <;> ring)
    exact e.trans (by congr 1; ring)

structure Outer (m n : ℕ) where
  prep : Disk ≃ₜ Disk
  left : ∀ i (hi : i < m) u,
    (prep (port (m+n) i (by omega) u)).val = leftArc (frac m i u)
  right : ∀ i (hi : i < n) u,
    (prep (port (m+n) (m+i) (by omega) u)).val = rightArc (frac n i u)

/-- Put the first m sides on the left half-perimeter and the next n on
the right, with equal speeds on each of the two groups. -/
theorem outer (m n : ℕ) (hm : 0 < m) (hn : 0 < n) : Nonempty (Outer m n) := by
  have pm : 0 < (m:ℝ) := by exact_mod_cast hm
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  have pos : 0 < (m:ℝ)+n := by linarith
  obtain ⟨a,_,f,g⟩ := rim_two (m/((m:ℝ)+n)) (1/2) (by positivity)
    ((div_lt_one pos).mpr (by linarith)) (by norm_num) (by norm_num)
  obtain ⟨b,_,k⟩ := rim_shift (3/8) (by norm_num) (by norm_num)
  refine ⟨⟨a.trans b,?_,?_⟩⟩
  · intro i hi u
    obtain ⟨lo,up⟩ := bounds _ _ hi u
    let z := port (m+n) i (by omega) u
    have e := f z _ lo up (by
      unfold z
      rw [port_val]
      unfold frac
      push_cast
      congr 1
      field_simp <;> ring)
    have t := k (a z) (frac m i u/2) (by linarith) (by linarith) (e.trans (by congr 1; ring))
    rw [if_pos (by linarith)] at t
    exact t.trans (by unfold leftArc; congr 1; ring)
  · intro i hi u
    obtain ⟨lo,up⟩ := bounds _ _ hi u
    let z := port (m+n) (m+i) (by omega) u
    have e := g z _ lo up (by
      unfold z
      rw [port_val]
      unfold frac
      push_cast
      congr 1
      field_simp <;> ring)
    exact k (a z) (1/2+frac n i u/2) (by linarith) (by linarith)
      (e.trans (by congr 1; ring))

/-- This is the set-theoretic gluing property. It also applies to a
codomain without a topology or a distinguished point. -/
theorem glue {l r : Disk → Disk} {p q : unitInterval → Disk}
    (il : Injective l) (ir : Injective r)
    (all : ∀ z, (∃ x, l x = z) ∨ ∃ y, r y = z)
    (meet : ∀ x y, l x = r y → ∃ u, x = p u ∧ y = q u)
    (T : Type) (f g : Disk → T) (h : ∀ u, f (p u) = g (q u)) :
    ∃ k : Disk → T, k ∘ l = f ∧ k ∘ r = g := by
  have agree (x y : Disk) (e : l x = r y) : f x = g y := by
    obtain ⟨u,rfl,rfl⟩ := meet x y e
    exact h u
  have existsValue (z : Disk) :
      ∃ v : T, (∀ x, l x = z → v = f x) ∧ (∀ y, r y = z → v = g y) := by
    rcases all z with ⟨x,rfl⟩ | ⟨y,rfl⟩
    · exact ⟨f x,fun _ e => congrArg f (il e.symm),fun y e => agree x y e.symm⟩
    · exact ⟨g y,fun x e => (agree x y e).symm,fun _ e => congrArg g (ir e.symm)⟩
  choose k hl hr using existsValue
  exact ⟨k,funext fun x => hl _ x rfl,funext fun y => hr _ y rfl⟩

variable {m n : ℕ}

theorem seam (a : Half m) (b : Half n) (u : unitInterval) :
    west (a.prep (port (m+1) 0 (by omega) u)) =
      east (b.prep (port (n+1) 0 (by omega) (unitInterval.symm u))) := by
  apply Subtype.ext
  change _ = -(west (b.prep _)).val
  rw [a.seam,b.seam]
  apply Prod.ext
  · exact neg_zero.symm
  · change 1-2*u.val = -(1-2*(1-u.val))
    ring

theorem meet (a : Half m) (b : Half n) (x y : Disk)
    (e : west (a.prep x) = east (b.prep y)) :
    ∃ u, x = port (m+1) 0 (by omega) u ∧
      y = port (n+1) 0 (by omega) (unitInterval.symm u) := by
  have hx : (west (a.prep x)).val.1 = 0 :=
    le_antisymm (west_le _) (by rw [e]; exact east_ge _)
  obtain ⟨lo,hi⟩ := ((in_disk _).mp (west (a.prep x)).property).2
  let u : unitInterval := ⟨(1-(west (a.prep x)).val.2)/2,by constructor <;> linarith⟩
  have l : west (a.prep x) = west (a.prep (port (m+1) 0 (by omega) u)) := by
    apply Subtype.ext
    rw [a.seam]
    apply Prod.ext hx
    change (west (a.prep x)).val.2 = 1-2*((1-(west (a.prep x)).val.2)/2)
    ring
  exact ⟨u,a.prep.injective (west_inj l),
    b.prep.injective (east_inj (e.symm.trans (l.trans (seam a b u))))⟩

theorem combine (a : Half m) (b : Half n) (t : Outer m n) : Nonempty (Cut m n) := by
  let l := t.prep.symm ∘ west ∘ a.prep
  let r := t.prep.symm ∘ east ∘ b.prep
  have all (z : Disk) : (∃ x, l x = z) ∨ ∃ y, r y = z := by
    rcases cover (t.prep z) with ⟨x,hx⟩|⟨y,hy⟩
    · exact .inl ⟨a.prep.symm x,by simp [l,hx]⟩
    · exact .inr ⟨b.prep.symm y,by simp [r,hy]⟩
  have il : Injective l := t.prep.symm.injective.comp (west_inj.comp a.prep.injective)
  have ir : Injective r := t.prep.symm.injective.comp (east_inj.comp b.prep.injective)
  refine ⟨⟨l,r,t.prep.symm.continuous.comp (west_cont.comp a.prep.continuous),
    t.prep.symm.continuous.comp (east_cont.comp b.prep.continuous),all,?_,?_,?_,?_⟩⟩
  · intro u
    exact congrArg t.prep.symm (seam a b u)
  · intro i hi u
    apply t.prep.symm_apply_eq.mpr
    exact Subtype.ext ((a.outer i hi u).1.trans (t.left i hi u).symm)
  · intro i hi u
    apply t.prep.symm_apply_eq.mpr
    exact Subtype.ext ((b.outer i hi u).2.trans (t.right i hi u).symm)
  · exact glue il ir all (fun x y h => meet a b x y (t.prep.symm.injective h))

end Bisect

/-- Split a closed disk into two closed disks with a single oppositely
parametrized common side. The other sides keep their original parameters. -/
theorem disk_cut (m n : ℕ) (hm : 0 < m) (hn : 0 < n) : Nonempty (Cut m n) := by
  obtain ⟨a⟩ := Bisect.half m hm
  obtain ⟨b⟩ := Bisect.half n hn
  obtain ⟨t⟩ := Bisect.outer m n hm hn
  exact Bisect.combine a b t

end GridGenus.Top.Schema

end
end

-- SurfaceClassification
section






noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- Every connected Hausdorff realization of a finite signed pattern is
homeomorphic to a standard oriented polygon quotient. In particular the
four-around and manifold fields of OrientableSurface are unnecessary here. -/
theorem Tiling.exists_genus {X S : Type} [TopologicalSpace X] [Fintype X]
    [DiscreteTopology X] [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
    {p : Pattern X} (t : Tiling p S) : ∃ k, Polygon.HasGenus S k := by
  have inv : Involutive (p.wall 2) := p.flip 2
  have free : ∀ x, p.wall 2 x ≠ x := by
    intro x eq
    have h := p.opposite 2 x
    rw [eq] at h
    cases hx : p.sign x <;> simp [hx] at h
  have cut : Schema.CanCut := Schema.disk_cut
  obtain ⟨w,pr,ne,nd,c⟩ := Schema.merge_faces cut inv free (Schema.Chamber.present t)
    Schema.Chamber.distinct Schema.Chamber.long (fun _ _ => Schema.Chamber.every _)
  obtain ⟨v,moves,dv,norm⟩ := Schema.normalize inv free w ne nd c
  exact Schema.genus_of_normal inv (moves.realize cut Schema.canFold inv free nd pr) dv norm

theorem polygonClassification : PolygonClassification := by
  intro Y ty h
  obtain ⟨surface,X,fx,tx,dx,p,_,t,_⟩ := h
  letI := surface.1
  letI := surface.2.2.1
  exact t.exists_genus

variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T] {G : Set S} {g : ℕ}

theorem OrientableSurface.standard_genus (h : OrientableSurface S) :
    Polygon.HasGenus S (periodGenus S) := by
  letI := h.1.1
  obtain ⟨k,hk⟩ := polygonClassification h
  rw [hk.period]
  exact hk

theorem OrientableSurface.homeo_iff (h : OrientableSurface S) (j : OrientableSurface T) :
    Nonempty (S ≃ₜ T) ↔ periodGenus S = periodGenus T := by
  constructor
  · rintro ⟨e⟩
    letI := h.1.1
    obtain ⟨g⟩ := j.standard_genus
    exact Polygon.HasGenus.period (S:=S) (g:=periodGenus T) ⟨e.trans g⟩
  · intro eq
    have b := h.standard_genus
    rw [eq] at b
    obtain ⟨u⟩ := b
    obtain ⟨v⟩ := j.standard_genus
    exact ⟨u.trans v.symm⟩

theorem classical_minimum_iff [T2Space S] (hg : Polygon.HasGenus S g) :
    ClassicalMinimum G g ↔ MinimalRank G := (minimum_iff polygonClassification hg).symm

theorem classical_youngs_compatible [T2Space S] (hg : Polygon.HasGenus S g)
    (conn : IsConnected G) (comp : Compatible G) (minim : ClassicalMinimum G g) :
    Cellular G ∧ DiskCuts G :=
  finite_youngs hg conn comp ((classical_minimum_iff hg).mp minim)

theorem youngs_of_relative (relative : RelativeTriangulation) : FullYoungsStatement :=
  full_reduction relative polygonClassification

end GridGenus.Top


end
end

-- Frame
section


noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Schema
open Polygon
open scoped Classical

/-- Cyclic boundary subdivisions of a finite family of disks and a
fixed-point-free involution on the occurrences of the sides. -/
structure Frame (I : Type) where
  n : I → ℕ
  pos : ∀ i, 0 < n i
  rev : (Σ i, Fin (n i)) → (Σ i, Fin (n i))
  flip : Involutive rev
  free : ∀ a, rev a ≠ a

namespace Frame
variable {I : Type} (b : Frame I)

abbrev Side := Σ i, Fin (b.n i)

def edge (a : b.Side) (u : unitInterval) : Disk :=
  port (b.n a.1) a.2.val a.2.isLt u

end Frame

end Schema

end GridGenus.Top


end
end

-- FaceModel
section



/-!
A ribbon model for a finite family of oriented polygons. Each occurrence
of a boundary side is a dart. The two successive triangles over a side
use its positive dart and the negative dart of the paired occurrence.
-/
noncomputable section
open Set Topology Function
namespace GridGenus.Top.Schema.Frame
open Polygon
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {I : Type} (b : Frame I)

private def across : Equiv.Perm b.Side := ⟨b.rev,b.rev,b.flip,b.flip⟩
private def along : Equiv.Perm b.Side :=
  Equiv.sigmaCongrRight (fun i => finRotate (b.n i))

/-- Following a face reverses the dart and applies the vertex rotation.
    The two reversals cancel, leaving exactly the prescribed face cycle. -/
def model : Ribbon b.Side where
  rev := b.across
  turn := b.across.trans b.along
  flip := b.flip
  free := b.free

@[simp] theorem model_rev (a : b.Side) : b.model.rev a = b.rev a := rfl

private def anchor (i : I) : b.Side × Bool := (⟨i,⟨0,b.pos i⟩⟩,true)

private def occurrence (x : b.Side × Bool) : b.Side := if x.2 then x.1 else b.rev x.1

private def place (x : b.Side × Bool) :=
  if x.2 then 2*x.1.2.val else 2*(b.rev x.1).2.val + 1

private theorem next_pos (a : b.Side) :
    b.model.pattern.step 2 (b.model.pattern.step 2 (a,true)) = (b.along a,true) := by
  change (b.along (b.rev (b.rev a)),true) = _
  rw [b.flip a]

private theorem face_step (x : b.Side × Bool) :
    (b.occurrence (b.model.pattern.step 2 x)).1 = (b.occurrence x).1 := by
  obtain ⟨a,p⟩ := x
  cases p
  · rfl
  · change (b.rev (b.rev a)).1 = a.1
    rw [b.flip a]

private theorem same_face {x y : b.Side × Bool} (h : b.model.pattern.link 2 x y) :
    (b.occurrence y).1 = (b.occurrence x).1 := by
  obtain ⟨k,rfl⟩ := h
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply',b.face_step,ih]

private theorem on_face (a : b.Side) :
    b.model.pattern.link 2 (b.anchor a.1) (a,true) := by
  obtain ⟨i,k,hk⟩ := a
  change k < b.n i at hk
  change b.model.pattern.link 2 (b.anchor i) (⟨i,⟨k,hk⟩⟩,true)
  induction k with
  | zero => exact b.model.pattern.link_refl 2 _
  | succ k ih =>
    let d : Fin (b.n i) := ⟨k,by omega⟩
    letI : NeZero (b.n i) := ⟨(b.pos i).ne'⟩
    have e : (⟨k+1,hk⟩ : Fin (b.n i)) = finRotate (b.n i) d := by
      apply Fin.ext
      rw [forward,Nat.mod_eq_of_lt (by change k+1 < b.n i; exact hk)]
    have h := b.model.pattern.link_trans (ih d.isLt)
      (b.model.pattern.link_trans (b.model.pattern.link_step _ _)
        (b.model.pattern.link_step _ _))
    rw [b.next_pos] at h
    rw [e]
    exact h

private theorem contains_triangle (x : b.Side × Bool) :
    b.model.pattern.link 2 (b.anchor (b.occurrence x).1) x := by
  obtain ⟨a,p⟩ := x
  cases p
  · have h := b.model.pattern.link_trans (b.on_face (b.rev a))
      (b.model.pattern.link_step _ _)
    change b.model.pattern.link 2 _ (b.rev (b.rev a),false) at h
    rw [b.flip a] at h
    exact h
  · exact b.on_face a

private theorem place_lt (x : b.Side × Bool) : b.place x < 2*b.n (b.occurrence x).1 := by
  obtain ⟨a,p⟩ := x
  cases p
  · change 2*(b.rev a).2.val + 1 < 2*b.n (b.rev a).1
    omega
  · change 2*a.2.val < 2*b.n a.1
    omega

private theorem place_step (x : b.Side × Bool) : b.place (b.model.pattern.step 2 x) =
    (b.place x + 1) % (2*b.n (b.occurrence x).1) := by
  obtain ⟨a,p⟩ := x
  cases p
  · change 2*(finRotate (b.n (b.rev a).1) (b.rev a).2).val =
      (2*(b.rev a).2.val + 1 + 1) % (2*b.n (b.rev a).1)
    letI : NeZero (b.n (b.rev a).1) := ⟨(b.pos _).ne'⟩
    rw [forward,← Nat.mul_mod_mul_left]
    congr 1
  · change 2*(b.rev (b.rev a)).2.val + 1 = (2*a.2.val + 1) % (2*b.n a.1)
    rw [b.flip a,Nat.mod_eq_of_lt (by omega)]

private theorem same_side (a d : b.Side) (e : a.1 = d.1) (k : a.2.val = d.2.val) : a = d := by
  obtain ⟨i,p⟩ := a
  obtain ⟨j,q⟩ := d
  change i = j at e
  subst j
  exact congrArg (fun x : Fin (b.n i) => (⟨i,x⟩ : b.Side)) (Fin.ext k)

private theorem same_place {x y : b.Side × Bool} (e : (b.occurrence x).1 = (b.occurrence y).1)
    (k : b.place x = b.place y) : x = y := by
  obtain ⟨a,p⟩ := x
  obtain ⟨d,q⟩ := y
  cases p <;> cases q <;> simp only [occurrence,place,Bool.false_eq_true,if_false,if_true] at e k
  · have h := b.same_side (b.rev a) (b.rev d) e (by omega)
    rw [b.flip.injective h]
  · omega
  · omega
  · rw [b.same_side a d e (by omega)]

private def localPlace (i : I) (x : b.Side × Bool) := b.place x % (2*b.n i)

private theorem place_eq {i : I} {x : b.Side × Bool} (h : b.model.pattern.link 2 (b.anchor i) x) :
    b.localPlace i x = b.place x := by
  have e : (b.occurrence x).1 = i := b.same_face h
  exact Nat.mod_eq_of_lt (by rw [←e]; exact b.place_lt x)

private def fan (i : I) : Numbering b.model.pattern 2 (b.anchor i) where
  n := 2*b.n i
  pos := Nat.mul_pos (by decide) (b.pos i)
  id := b.localPlace i
  lt := fun _ => Nat.mod_lt _ (Nat.mul_pos (by decide) (b.pos i))
  advance := by
    intro x h
    have k := b.model.pattern.link_trans h (b.model.pattern.link_step _ _)
    have e : (b.occurrence x).1 = i := b.same_face h
    rw [b.place_eq k,b.place_eq h,b.place_step,e]
  inj := by
    intro x hx y hy h
    rw [b.place_eq hx,b.place_eq hy] at h
    exact b.same_place ((b.same_face hx).trans (b.same_face hy).symm) h
  onto := by
    intro d hd
    let a : b.Side := ⟨i,⟨d/2,by omega⟩⟩
    by_cases e : d % 2 = 0
    · have h : b.model.pattern.link 2 (b.anchor i) (a,true) := b.on_face a
      refine ⟨(a,true),h,?_⟩
      rw [b.place_eq h]
      change 2*(d/2) = d
      omega
    · have h := b.model.pattern.link_trans (b.on_face a) (b.model.pattern.link_step _ _)
      change b.model.pattern.link 2 (b.anchor i) (b.rev a,false) at h
      refine ⟨(b.rev a,false),h,?_⟩
      rw [b.place_eq h]
      change 2*(b.rev (b.rev a)).2.val + 1 = d
      rw [b.flip a]
      change 2*(d/2)+1 = d
      omega

private def paint (x : b.Side × Bool) (v : Tri) : Disk :=
  ⟨(b.fan (b.occurrence x).1).plot (x,v),by
    rw [Numbering.plot_norm,Pattern.rad]
    linarith [Tri.nn v 2]⟩

variable [Fintype I]

/-- The disk map for each individual face. -/
def chart (i : I) : Disk → b.model.pattern.Space :=
  (LeafChart.fan b.model.pattern.canonical (b.fan i)).choose

theorem chart_cont (i : I) : Continuous (b.chart i) :=
  (LeafChart.fan b.model.pattern.canonical (b.fan i)).choose_spec.1

private theorem chart_plot (i : I) (z : Disk) (x : b.Side × Bool) (v : Tri)
    (hx : b.model.pattern.link 2 (b.anchor i) x) (e : (b.fan i).plot (x,v) = z.val) :
    b.chart i z = b.model.pattern.proj (x,v) :=
  (LeafChart.fan b.model.pattern.canonical (b.fan i)).choose_spec.2 z x v hx e

private theorem chart_paint (x : b.Side × Bool) (v : Tri) :
    b.chart (b.occurrence x).1 (b.paint x v) = b.model.pattern.proj (x,v) :=
  b.chart_plot _ _ _ _ (b.contains_triangle x) rfl

theorem chart_onto (y : b.model.pattern.Space) : ∃ i z, b.chart i z = y := by
  obtain ⟨⟨x,v⟩,rfl⟩ := b.model.pattern.onto y
  exact ⟨_,_,b.chart_paint x v⟩

omit [Fintype I] in
private theorem paint_pos (a : b.Side) (u v : unitInterval) (h : v.val = u.val/2) :
    b.paint (a,true) (Skeleton.seg u) = b.edge a v := by
  have hn : (b.n a.1 : ℝ) ≠ 0 := by exact_mod_cast (b.pos a.1).ne'
  apply Subtype.ext
  change ray (2*b.n a.1) (b.localPlace a.1 (a,true)) (1-0) u.val = _
  rw [sub_zero,b.place_eq (b.on_face a)]
  change (port (2*b.n a.1) (2*a.2.val) (by omega) u).val =
    (port (b.n a.1) a.2.val a.2.isLt v).val
  rw [port_val,port_val,h]
  congr 1
  push_cast
  field_simp <;> ring

omit [Fintype I] in
private theorem paint_neg (a : b.Side) (u v : unitInterval) (h : v.val = u.val/2) :
    b.paint (a,false) (Skeleton.seg u) = b.edge (b.rev a) (unitInterval.symm v) := by
  have hn : (b.n (b.rev a).1 : ℝ) ≠ 0 := by exact_mod_cast (b.pos (b.rev a).1).ne'
  have hx : b.model.pattern.link 2 (b.anchor (b.rev a).1) (a,false) :=
    b.contains_triangle (a,false)
  apply Subtype.ext
  change ray (2*b.n (b.rev a).1) (b.localPlace (b.rev a).1 (a,false)) (1-0) (1-u.val) = _
  rw [sub_zero,b.place_eq hx]
  change (port (2*b.n (b.rev a).1) (2*(b.rev a).2.val+1) (by omega) (unitInterval.symm u)).val =
    (port (b.n (b.rev a).1) (b.rev a).2.val (b.rev a).2.isLt (unitInterval.symm v)).val
  rw [port_val,port_val]
  congr 1
  change (↑(2*(b.rev a).2.val+1 : ℕ) + (1-u.val)) / ↑(2*b.n (b.rev a).1 : ℕ) =
    ((b.rev a).2.val + (1-v.val)) / b.n (b.rev a).1
  rw [h]
  push_cast
  field_simp <;> ring

/-- The first half of a side lies on its positive triangle. -/
theorem chart_half (a : b.Side) (u v : unitInterval) (h : v.val = u.val/2) :
    b.chart a.1 (b.edge a v) = b.model.pattern.proj ((a,true),Skeleton.seg u) := by
  rw [← b.paint_pos a u v h]
  exact b.chart_paint (a,true) _

theorem chart_mate_half (a : b.Side) (u v : unitInterval) (h : v.val = u.val/2) :
    b.chart (b.rev a).1 (b.edge (b.rev a) (unitInterval.symm v)) =
      b.model.pattern.proj ((a,false),Skeleton.seg u) := by
  rw [← b.paint_neg a u v h]
  exact b.chart_paint (a,false) _

theorem chart_seam (a : b.Side) (u : unitInterval) :
    b.chart a.1 (b.edge a u) =
      b.chart (b.rev a).1 (b.edge (b.rev a) (unitInterval.symm u)) := by
  have first (d : b.Side) (v : unitInterval) (hv : v.val ≤ 1/2) :
      b.chart d.1 (b.edge d v) =
        b.chart (b.rev d).1 (b.edge (b.rev d) (unitInterval.symm v)) := by
    let t : unitInterval := ⟨2*v.val,by constructor <;> linarith [v.property.1]⟩
    have e : v.val = t.val/2 := by change v.val = 2*v.val/2; ring
    rw [b.chart_half d t v e,b.chart_mate_half d t v e]
    exact b.model.pattern.proj_eq.mpr ⟨rfl,b.model.pattern.seam (l:=2)
      (v:=Skeleton.seg t) rfl (d,true)⟩
  by_cases h : u.val ≤ 1/2
  · exact first a u h
  have h' : (unitInterval.symm u).val ≤ 1/2 := by change 1-u.val ≤ 1/2; linarith
  simpa only [b.flip a,unitInterval.symm_symm] using (first (b.rev a) (unitInterval.symm u) h').symm

/-- At a radial wall of the fan, both sectors have the same coordinates
    in the parametrizing disk. This covers the endpoints as well. -/
private theorem radial_wall {X : Type} [Fintype X] {p : Pattern X}
    {a x : X} (N : Numbering p 2 a) (hx : p.link 2 a x)
    {v : Tri} {m : Fin 3} (hm : v.val m = 0) (hne : m ≠ 2) :
    N.plot (x,v) = N.plot (p.wall m x,v) := by
  by_cases hr : Pattern.rad 2 v = 0
  · have zero (y : X) : N.plot (y,v) = 0 :=
      norm_eq_zero.mp ((N.plot_norm (y,v)).trans hr)
    rw [zero,zero]
  have hp : 0 < Pattern.rad 2 v :=
    lt_of_le_of_ne (sub_nonneg.mpr (Tri.bound _ _)) (Ne.symm hr)
  rcases (p.three (i:=2) (x:=x) m).resolve_left hne with rfl|rfl
  · rw [p.walk]
    exact N.plot_step hx hp (by linarith [p.span 2 x v])
  · symm
    have st : p.step 2 (p.wall (p.entrySide 2 x) x) = x := by
      rw [← p.walk,p.before,p.flip]
    have hw := p.link_trans hx (p.link_wall (p.different (i:=2) (x:=x)).2 x)
    have h := p.span 2 (p.wall (p.entrySide 2 x) x) v
    rw [p.before,hm,zero_add] at h
    exact (N.plot_step hw hp h).trans (congrArg (fun y => N.plot (y,v)) st)

private theorem paint_wall (x : b.Side × Bool) {v : Tri} {m : Fin 3}
    (hm : v.val m = 0) (hne : m ≠ 2) :
    b.paint x v = b.paint (b.model.pattern.wall m x) v := by
  have eq := b.same_face (b.model.pattern.link_wall hne x)
  apply Subtype.ext
  simp only [paint]
  rw [eq]
  exact radial_wall (b.fan (b.occurrence x).1) (b.contains_triangle x) hm hne

private theorem edge_read {T : Type} (F : I → Disk → T)
    (pair : ∀ (a : b.Side) u, F a.1 (b.edge a u) =
      F (b.rev a).1 (b.edge (b.rev a) (unitInterval.symm u)))
    (x : b.Side × Bool) {v : Tri} {m : Fin 3} (hm : v.val m = 0) :
    F (b.occurrence x).1 (b.paint x v) =
    F (b.occurrence (b.model.pattern.wall m x)).1 (b.paint (b.model.pattern.wall m x) v) := by
  by_cases h : m = 2
  · subst m
    obtain ⟨u,rfl⟩ := Skeleton.seg_onto hm
    obtain ⟨a,q⟩ := x
    let t : unitInterval := ⟨u.val/2,by constructor <;> linarith [u.property.1,u.property.2]⟩
    have e : F a.1 (b.paint (a,true) (Skeleton.seg u)) =
        F (b.rev a).1 (b.paint (a,false) (Skeleton.seg u)) := by
      rw [b.paint_pos a u t rfl,b.paint_neg a u t rfl]
      exact pair a t
    cases q
    · exact e.symm
    · exact e
  · rw [b.same_face (b.model.pattern.link_wall h x),b.paint_wall x hm h]

/-- Any functions on the disks respecting paired sides descend together.
    There is no continuity or separation assumption on the target. -/
theorem chart_descend {T : Type} (F : I → Disk → T)
    (pair : ∀ (a : b.Side) u, F a.1 (b.edge a u) =
      F (b.rev a).1 (b.edge (b.rev a) (unitInterval.symm u))) :
    ∃ f : b.model.pattern.Space → T, ∀ i z, f (b.chart i z) = F i z := by
  let raw : (b.Side × Bool) × Tri → T := fun u =>
    F (b.occurrence u.1).1 (b.paint u.1 u.2)
  have agree : ∀ u v, b.model.pattern.glue.r u v → raw u = raw v := by
    rintro ⟨x,p⟩ ⟨y,q⟩ ⟨e,h⟩
    change p = q at e
    subst q
    change b.model.pattern.Tied p x y at h
    induction h with
    | refl => rfl
    | tail _ edge ih =>
      obtain ⟨m,hm,rfl⟩ := edge
      exact ih.trans (b.edge_read F pair _ hm)
  refine ⟨Quotient.lift raw agree,?_⟩
  intro i z
  obtain ⟨⟨x,v⟩,hx,e⟩ := (b.fan i).plot_onto z.val z.property
  have hi : (b.occurrence x).1 = i := b.same_face hx
  rw [b.chart_plot i z x v hx e]
  change F (b.occurrence x).1 (b.paint x v) = F i z
  subst i
  exact congrArg (F _) (Subtype.ext e)

end GridGenus.Top.Schema.Frame
end

end

-- Pinch
section


noncomputable section
open Set Topology Function
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 900000

namespace Pinch

/-- A punctured square of positive radius is the continuous image of a
product of two intervals. The angle parameter wraps once, endpoints included. -/
theorem punctured_ball (a : Plane) {r : ℝ} (hr : 0 < r) :
    IsConnected (Metric.ball a r \ {a}) := by
  let p := fun z : Plane => ray 1 0 z.1 (z.1*z.2) + a
  have cp : Continuous p :=
    ((ray_cont 1 0).comp (continuous_fst.prodMk (continuous_fst.mul continuous_snd))).add
      continuous_const
  have eq : p '' (Ioo 0 r ×ˢ Icc 0 1) = Metric.ball a r \ {a} := by
    ext b
    rw [mem_diff,Metric.mem_ball,dist_eq_norm,mem_singleton_iff]
    constructor
    · rintro ⟨⟨s,t⟩,⟨⟨hs,hs'⟩,⟨ht,ht'⟩⟩,rfl⟩
      change 0 < s at hs
      change s < r at hs'
      change 0 ≤ t at ht
      change t ≤ 1 at ht'
      have hn : ‖p (s,t) - a‖ = s := by
        unfold p
        rw [add_sub_cancel_right]
        exact ray_norm (by decide) _ hs.le (mul_nonneg hs.le ht)
          (mul_le_of_le_one_right hs.le ht')
      refine ⟨hn.trans_lt hs',fun h => ?_⟩
      rw [h,sub_self,norm_zero] at hn
      exact hs.ne hn
    · rintro ⟨hi,ne⟩
      have lo := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
      obtain ⟨i,hi',t,ht,ht',e⟩ := ray_cover (by decide : 0 < 1) (b-a)
      have e0 : i = 0 := by omega
      subst i
      refine ⟨(‖b-a‖,t/‖b-a‖),⟨⟨lo,hi⟩,div_nonneg ht lo.le,(div_le_one lo).mpr ht'⟩,?_⟩
      change ray 1 0 ‖b-a‖ (‖b-a‖*(t/‖b-a‖)) + a = b
      rw [mul_div_cancel₀ _ lo.ne',e,sub_add_cancel]
  rw [← eq]
  exact ((isConnected_Ioo hr).prod (isConnected_Icc zero_le_one)).image _ cp.continuousOn

/-- Every open neighborhood in a plane-charted space contains a smaller
open neighborhood whose punctured part is connected and nonempty. -/
theorem shrink {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]
    {W : Set S} {z : S} (hw : IsOpen W) (hz : z ∈ W) :
    ∃ U : Set S, IsOpen U ∧ z ∈ U ∧ U ⊆ W ∧ IsConnected (U \ {z}) := by
  let c := chartAt Plane z
  have cs : z ∈ c.source := mem_chart_source Plane z
  have ct : c z ∈ c.target := c.map_source cs
  have h := c.symm.isOpen_inter_preimage hw
  obtain ⟨r,hr,inc⟩ := Metric.isOpen_iff.mp h (c z) ⟨ct,by
    change c.symm (c z) ∈ W
    rw [c.left_inv cs]; exact hz⟩
  let B := Metric.ball (c z) r
  have sub : B ⊆ c.target := fun _ hx => (inc hx).1
  refine ⟨c.symm '' B,c.symm.isOpen_image_of_subset_source Metric.isOpen_ball sub,
    ⟨c z,Metric.mem_ball_self hr,c.left_inv cs⟩,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (inc hx).2
  · have eq : c.symm '' B \ {z} = c.symm '' (B \ {c z}) := by
      ext u
      constructor
      · rintro ⟨⟨x,hx,rfl⟩,ne⟩
        refine ⟨x,⟨hx,fun e => ne ?_⟩,rfl⟩
        exact (congrArg c.symm (show x = c z from e)).trans (c.left_inv cs)
      · rintro ⟨x,⟨hx,ne⟩,rfl⟩
        refine ⟨⟨x,hx,rfl⟩,fun e => ne ?_⟩
        exact c.symm.injOn (sub hx) ct ((show c.symm x = z from e).trans (c.left_inv cs).symm)
    rw [eq]
    exact (punctured_ball (c z) hr).image _
      (c.symm.continuousOn.mono (fun _ h => sub h.1))

/-- Every source neighborhood of a point in the fiber meets nearby
singleton fibers. Finiteness is only used to isolate the exceptional points. -/
theorem hits {X Y : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace Plane X]
    [TopologicalSpace Y] {f : X → Y} (cf : Continuous f)
    {B : Set X} (fin : B.Finite)
    (collision : ∀ x y, f x = f y → x = y ∨ x ∈ B ∧ y ∈ B)
    {D : Set Y} {z : Y} (od : IsOpen D) (hz : z ∈ D)
    {U : Set X} (ou : IsOpen U) {x : X} (hx : x ∈ U) (eq : f x = z) :
    ((D \ {z}) ∩ (f '' Uᶜ)ᶜ).Nonempty := by
  have hw := (ou.inter (od.preimage cf)).inter
    (show IsClosed (B \ {x}) from fin.diff.isClosed).isOpen_compl
  obtain ⟨A,_,_,sub,hA⟩ := shrink hw (z:=x)
    ⟨⟨hx,show f x ∈ D by rw [eq]; exact hz⟩,fun h => h.2 rfl⟩
  obtain ⟨w,hw,ne⟩ := hA.nonempty
  obtain ⟨⟨u,d⟩,out⟩ := sub hw
  have away : w ∉ B := fun h => out ⟨h,ne⟩
  have unique (v : X) (e : f w = f v) : w = v :=
    (collision _ _ e).resolve_right (fun h => away h.1)
  refine ⟨f w,⟨d,fun e => ne (unique x ((show f w = z from e).trans eq.symm))⟩,?_⟩
  rintro ⟨v,hv,e⟩
  exact hv (unique v e.symm ▸ u)

end Pinch

/-- A surjection between surfaces that is injective away from finitely
many marked points cannot make any extra identifications at those points. -/
theorem finite_pinch {X Y : Type}
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Plane X]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace Plane Y]
    (f : X → Y) (cf : Continuous f) (sf : Surjective f) (B : Set X) (fin : B.Finite)
    (collision : ∀ x y, f x = f y → x = y ∨ x ∈ B ∧ y ∈ B) :
    Injective f := by
  intro x y eq
  by_contra ne
  have hy := ((collision x y eq).resolve_left ne).2
  -- Separate x from every other marked point at once.
  have small : ({x} : Set X) ⊆ (B \ {x})ᶜ :=
    fun _ h h' => h'.2 h
  obtain ⟨U,ou,su,cl⟩ := normal_exists_closure_subset isClosed_singleton
    fin.diff.isClosed.isOpen_compl small
  let V := (closure U)ᶜ
  have ov : IsOpen V := isClosed_closure.isOpen_compl
  have hx : x ∈ U := su rfl
  have hv : y ∈ V := fun h => cl h ⟨hy,Ne.symm ne⟩
  have sep : Disjoint U V := disjoint_left.mpr (fun _ h k => k (subset_closure h))
  -- All preimages of f x lie in U ∪ V. In a sufficiently small punctured
  -- neighborhood of f x, each fiber is a singleton lying in U or V.
  have avoid : f x ∈ (f '' (U ∪ V)ᶜ)ᶜ := by
    rintro ⟨w,hw,e⟩
    apply hw
    by_cases h : w = x
    · exact .inl (h.symm ▸ hx)
    · exact .inr (fun hc => cl hc ⟨((collision w x e).resolve_left h).1,h⟩)
  have op := (cf.isClosedMap _ (ou.union ov).isClosed_compl).isOpen_compl
  have op' : IsOpen ((f '' B \ {f x})ᶜ) := (fin.image f).diff.isClosed.isOpen_compl
  obtain ⟨D,od,hd,sub,con⟩ := Pinch.shrink (op.inter op')
    (z:=f x) ⟨avoid,fun h => h.2 rfl⟩
  let A := (f '' Uᶜ)ᶜ
  let C := (f '' Vᶜ)ᶜ
  have oa : IsOpen A := (cf.isClosedMap _ ou.isClosed_compl).isOpen_compl
  have oc : IsOpen C := (cf.isClosedMap _ ov.isClosed_compl).isOpen_compl
  have dis : Disjoint A C := by
    apply disjoint_left.mpr
    intro z a c
    obtain ⟨w,rfl⟩ := sf z
    exact disjoint_left.mp sep (show w ∈ U from Classical.byContradiction fun h => a ⟨w,h,rfl⟩)
      (Classical.byContradiction fun h => c ⟨w,h,rfl⟩)
  have cover : D \ {f x} ⊆ A ∪ C := by
    rintro z ⟨h,ne'⟩
    obtain ⟨w,rfl⟩ := sf z
    have outside : w ∉ B := fun k => (sub h).2 ⟨⟨w,k,rfl⟩,ne'⟩
    have inc : w ∈ U ∪ V := by
      by_contra bad
      exact (sub h).1 ⟨w,bad,rfl⟩
    have full {E : Set X} (he : w ∈ E) : f w ∈ (f '' Eᶜ)ᶜ := by
      rintro ⟨v,hv',e⟩
      have k := (collision w v e.symm).resolve_right (fun k => outside k.1)
      exact hv' (k ▸ he)
    exact inc.imp full full
  -- Both open pieces meet the punctured chart, contradicting its connectedness.
  have hitA := Pinch.hits cf fin collision od hd ou hx rfl
  obtain ⟨z,hz,hc⟩ := Pinch.hits cf fin collision od hd ov hv eq.symm
  exact disjoint_left.mp dis
    (con.isPreconnected.subset_left_of_subset_union oa oc dis cover hitA hz) hc

end GridGenus.Top

end
end

-- Filling
section


noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Schema
open Polygon
open scoped Classical
namespace Frame
variable {I S : Type} {b : Frame I} [TopologicalSpace S]

/-- A finite family of closed disks. Coincidences not explained by
the prescribed pairings are allowed on an arbitrary finite set.
No bijection on the vertex classes is required. -/
structure Filling (b : Frame I) (S : Type) [TopologicalSpace S] where
  disk : I → Disk → S
  cont : ∀ i, Continuous (disk i)
  onto : ∀ y : S, ∃ i z, disk i z = y
  paired : ∀ (a : b.Side) u, disk a.1 (b.edge a u) =
    disk (b.rev a).1 (b.edge (b.rev a) (unitInterval.symm u))
  exceptions : Set (I × Disk)
  finite : exceptions.Finite
  agree : ∀ i z j w, disk i z = disk j w →
    (i,z) = (j,w) ∨
    (∃ (a : b.Side) (u : unitInterval), (i,z) = (a.1,b.edge a u) ∧
      (j,w) = ((b.rev a).1,b.edge (b.rev a) (unitInterval.symm u))) ∨
    (i,z) ∈ exceptions ∧ (j,w) ∈ exceptions

def Filling.outline (F : b.Filling S) (A : Set b.Side) : Set S :=
  {y | ∃ a ∈ A, ∃ u, F.disk a.1 (b.edge a u) = y}

theorem Filling.symmetric (F : b.Filling S) (A : Set b.Side) :
    ∃ B, (∀ a, b.rev a ∈ B ↔ a ∈ B) ∧ F.outline A = F.outline B := by
  refine ⟨{a | a ∈ A ∨ b.rev a ∈ A},fun a => by simp [b.flip a,or_comm],?_⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨a,ha,u,rfl⟩
    exact ⟨a,.inl ha,u,rfl⟩
  · rintro _ ⟨a,ha|ha,u,rfl⟩
    · exact ⟨a,ha,u,rfl⟩
    · exact ⟨_,ha,_,(F.paired a u).symm⟩

theorem compatible_draw {D : Type} [TopologicalSpace D] [Fintype D] [DiscreteTopology D]
    {r : Ribbon D} (t : Tiling r.pattern S) (A : Set D) (sym : Patch.Symmetric r A) :
    Compatible (Ribbon.draw t A) := by
  have e (a : D) (v : Tri) (h : v.val 2 = 0) :
      t.tile ((a,true),v) = t.tile ((a,false),v) :=
    (t.seams _ _).mpr ⟨rfl,r.pattern.seam (l:=2) h (a,true)⟩
  refine ⟨D × Bool,inferInstance,inferInstance,inferInstance,_,r.fourAround,t,fun s => ?_⟩
  constructor
  · rintro ⟨d,hd,v,hv,rfl⟩
    exact ⟨(d,true),v,hv,⟨d,hd,tip 1,tip_other (by decide),rfl⟩,rfl⟩
  · rintro ⟨⟨d,b⟩,v,hv,hd,rfl⟩
    have eq (w : Tri) (hw : w.val 2 = 0) : t.tile ((d,true),w) = t.tile ((d,b),w) := by
      cases b
      · exact e _ _ hw
      · rfl
    rw [← eq (tip 1) (tip_other (by decide))] at hd
    obtain ⟨a,ha,w,_,hw⟩ := hd
    obtain ⟨_,ht⟩ := (t.seams _ _).mp hw.symm
    have l : r.pattern.link 1 (d,true) (a,true) := r.pattern.link_at ht (by simp [tip_val])
    refine ⟨d,?_,v,hv,eq _ hv⟩
    rcases (r.link_one_iff _ _).mp l with rfl|rfl
    · exact ha
    · exact (sym _).mp ha

end Frame

end Schema

namespace Schema
open Polygon
open scoped Classical
namespace Frame
variable {I S : Type} {b : Frame I} [TopologicalSpace S]

theorem Filling.draw [Fintype I] (F : b.Filling S) {r : Ribbon b.Side}
    (t : Tiling r.pattern S) (half : ∀ (a : b.Side) (u v : unitInterval), v.val = u.val/2 →
      F.disk a.1 (b.edge a v) = t.tile ((a,true),Skeleton.seg u))
    (A : Set b.Side) (sym : ∀ a, b.rev a ∈ A ↔ a ∈ A) :
    F.outline A = Ribbon.draw t A := by
  have left (a : b.Side) (ha : a ∈ A) (u : unitInterval) (h : u.val ≤ 1/2) :
      F.disk a.1 (b.edge a u) ∈ Ribbon.draw t A := by
    let v : unitInterval := ⟨2*u.val,by constructor <;> linarith [u.2.1]⟩
    exact ⟨a,ha,Skeleton.seg v,rfl,(half a v u (by change u.val = 2*u.val/2; ring)).symm⟩
  apply Subset.antisymm
  · rintro _ ⟨a,ha,u,rfl⟩
    rcases le_total u.val (1/2) with h|h
    · exact left _ ha u h
    · rw [F.paired a u]
      exact left _ ((sym a).mpr ha) _ (by change 1-u.val ≤ 1/2; linarith)
  · rintro _ ⟨a,ha,v,hv,rfl⟩
    obtain ⟨u,rfl⟩ := Skeleton.seg_onto hv
    let w : unitInterval := ⟨u.val/2,by constructor <;> linarith [u.2.1,u.2.2]⟩
    exact ⟨a,ha,w,half a u w rfl⟩

theorem Filling.continuity [Fintype I] (F : b.Filling S)
    {Y : Type} [TopologicalSpace Y] [T2Space Y] (c : I → Disk → Y)
    (hc : ∀ i, Continuous (c i)) (sc : ∀ y, ∃ i z, c i z = y)
    (f : Y → S) (hf : ∀ i z, f (c i z) = F.disk i z) : Continuous f := by
  rw [continuous_iff_isClosed]
  intro U hu
  have e : f ⁻¹' U = ⋃ i, c i '' (F.disk i ⁻¹' U) := by
    ext y
    constructor
    · intro h
      obtain ⟨i,z,rfl⟩ := sc y
      exact mem_iUnion.mpr ⟨i,z,by simpa [hf] using h,rfl⟩
    · intro h
      obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp h
      simpa [hf] using hz
  rw [e]
  exact isClosed_iUnion_of_finite fun i => (hc i).isClosedMap _ (hu.preimage (F.cont i))

theorem Filling.collision (F : b.Filling S) {Y : Type} (c : I → Disk → Y)
    (sc : ∀ y, ∃ i z, c i z = y)
    (paired : ∀ (a : b.Side) u, c a.1 (b.edge a u) =
      c (b.rev a).1 (b.edge (b.rev a) (unitInterval.symm u)))
    (f : Y → S) (hf : ∀ i z, f (c i z) = F.disk i z) :
    ∀ x y, f x = f y → x = y ∨
      x ∈ (uncurry c '' F.exceptions) ∧ y ∈ (uncurry c '' F.exceptions) := by
  intro x y eq
  obtain ⟨i,z,rfl⟩ := sc x
  obtain ⟨j,w,rfl⟩ := sc y
  rw [hf,hf] at eq
  rcases F.agree i z j w eq with e|⟨a,u,e,t⟩|⟨e,t⟩
  · exact .inl (congrArg (uncurry c) e)
  · exact .inl ((congrArg (uncurry c) e).trans
      ((paired a u).trans (congrArg (uncurry c) t.symm)))
  · exact .inr ⟨⟨_,e,rfl⟩,⟨_,t,rfl⟩⟩

end Frame

end Schema

end GridGenus.Top


end
end

-- RelativeFilling
section




noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Schema
open Polygon
open scoped Classical
namespace Frame
variable {I S : Type} {b : Frame I} [TopologicalSpace S]

theorem Filling.realize [Fintype I] [T2Space S] [ChartedSpace Plane S] (F : b.Filling S) :
    ∃ e : b.model.pattern.Space ≃ₜ S, ∀ i z, e (b.chart i z) = F.disk i z := by
  letI := b.model.pattern.hausdorff
  letI := b.model.pattern.canonical.compact
  letI := b.model.pattern.canonical.atlas
  obtain ⟨f,hf⟩ := b.chart_descend F.disk F.paired
  have cf := F.continuity b.chart b.chart_cont b.chart_onto f hf
  have sf : Surjective f := by
    intro y
    obtain ⟨i,z,rfl⟩ := F.onto y
    exact ⟨_,hf i z⟩
  have inj := finite_pinch f cf sf _ (F.finite.image (uncurry b.chart))
    (F.collision b.chart b.chart_onto b.chart_seam f hf)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective f ⟨inj,sf⟩) cf,hf⟩

theorem Filling.compatible [Fintype I] [T2Space S] [ChartedSpace Plane S]
    (F : b.Filling S) (A : Set b.Side) : Compatible (F.outline A) := by
  obtain ⟨e,he⟩ := F.realize
  let p := b.model.pattern
  let t : Tiling p S := {
    tile := e ∘ p.proj
    cont := e.continuous.comp p.quotient.continuous
    onto := e.surjective.comp p.onto
    seams := fun u v => (e.injective.eq_iff).trans p.proj_eq }
  have half (a : b.Side) (u v : unitInterval) (h : v.val = u.val/2) :
      F.disk a.1 (b.edge a v) = t.tile ((a,true),Skeleton.seg u) := by
    rw [← he,b.chart_half a u v h]
    rfl
  obtain ⟨B,sym,eB⟩ := F.symmetric A
  rw [eB,F.draw t half B sym]
  exact compatible_draw t B sym

end Frame

end Schema

end GridGenus.Top


end
end

-- Insert
section



noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T] {G : Set S}

theorem Compatible.transport (h : Compatible G) (e : S ≃ₜ T) : Compatible (e '' G) := by
  obtain ⟨X,fx,tx,dx,p,four,t,sub⟩ := h
  let t' : Tiling p T := {
    tile := e ∘ t.tile
    cont := e.continuous.comp t.cont
    onto := e.surjective.comp t.onto
    seams := fun u v => e.injective.eq_iff.trans (t.seams u v) }
  refine ⟨X,fx,tx,dx,p,four,t',?_⟩
  intro y
  obtain ⟨s,rfl⟩ := e.surjective y
  change e s ∈ e '' G ↔ ∃ (x : X) (v : Tri), v.val 2 = 0 ∧
    e (t.tile (x,tip 1)) ∈ e '' G ∧ e (t.tile (x,v)) = e s
  simp only [e.injective.mem_set_image,e.injective.eq_iff]
  exact sub s

theorem chart_image (e : S ≃ₜ T) (a : unitInterval → S)
    (h : ∃ c : OpenPartialHomeomorph S Plane, range a ⊆ c.source) :
    ∃ c : OpenPartialHomeomorph T Plane, range (e ∘ a) ⊆ c.source := by
  obtain ⟨c,hc⟩ := h
  refine ⟨e.symm.toOpenPartialHomeomorph.trans c,?_⟩
  rintro _ ⟨u,rfl⟩
  exact ⟨mem_univ _,by change e.symm (e (a u)) ∈ c.source; simpa using hc (mem_range_self u)⟩

theorem ArcNetwork.transport (h : ArcNetwork G) (e : S ≃ₜ T) : ArcNetwork (e '' G) := by
  obtain ⟨I,fi,a,eq,em,x,U,good,apart⟩ := h
  refine ⟨I,fi,fun i => e ∘ a i,?_,fun i => e.isEmbedding.comp (em i),?_,fun i => e '' U i,?_,?_⟩
  · rw [eq,image_iUnion]
    simp only [range_comp]
  · intro i j u v hi hx
    exact x _ _ _ _ hi (e.injective hx)
  · intro i
    obtain ⟨o,h,c,k⟩ := good i
    refine ⟨e.isOpenMap _ o,by rw [range_comp]; exact image_mono h,
      e.symm.toOpenPartialHomeomorph.trans c,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨mem_univ _,by change e.symm (e y) ∈ c.source; simpa using k hy⟩
  · intro i j a'
    rw [range_comp,range_comp] at a'
    exact (disjoint_image_iff e.injective).mpr (apart i j ((disjoint_image_iff e.injective).mp a'))

variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T] {G : Set S}

open Schema

/-- An exact embedding as marked edges of a finite disk filling.
The permitted exceptions concern finitely many preimages. -/
def Filled (G : Set S) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (b : Frame I) (F : b.Filling S) (A : Set b.Side), F.outline A = G

theorem Filled.compatible [T2Space S] [ChartedSpace Plane S] (h : Filled G) :
    Compatible G := by
  obtain ⟨I,fi,b,F,A,rfl⟩ := h
  exact F.compatible A

theorem classical_youngs_filled [T2Space S] {g : ℕ} (hg : Polygon.HasGenus S g)
    (conn : IsConnected G) (h : Filled G) (m : ClassicalMinimum G g) :
    Cellular G ∧ DiskCuts G := by
  obtain ⟨_,_,_,surf⟩ := hg.tiled
  obtain ⟨c⟩ := surf.2.2.2.2
  exact classical_youngs_compatible hg conn h.compatible m

theorem empty_compatible [T2Space S] {g : ℕ} (hg : Polygon.HasGenus S g) :
    Compatible (∅ : Set S) := by
  obtain ⟨t,_,_,_⟩ := hg.tiled
  exact ⟨_,inferInstance,inferInstance,inferInstance,_,(Polygon.standard g).rot.fourAround,
    t,by intro; simp⟩

namespace Insert
variable {D : Type} [TopologicalSpace D] [Fintype D] {r : Ribbon D}

theorem mark (t : Tiling r.pattern S) [T2Space S] (A : Set D) :
    t.homeo.symm '' Ribbon.draw t A = Ribbon.draw r.pattern.canonical A := by
  apply Subset.antisymm
  · rintro _ ⟨_,⟨d,hd,v,hv,rfl⟩,rfl⟩
    exact ⟨d,hd,v,hv,(t.homeo.symm_apply_apply (r.pattern.proj ((d,true),v))).symm⟩
  · rintro _ ⟨d,hd,v,hv,rfl⟩
    exact ⟨_,⟨d,hd,v,hv,rfl⟩,t.homeo.symm_apply_apply (r.pattern.proj ((d,true),v))⟩

end Insert

variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T] {G : Set S}

/-- The previous graph is now a fixed set of whole edges in the
canonical realization of a finite ribbon. There is one new arc,
contained in a chart, with interior off that graph. -/
structure Insertion (H : Set S) (a : unitInterval → S) : Prop where
  old : H = ∅ ∨ IsConnected H
  arc : IsEmbedding a
  chart : ∃ c : OpenPartialHomeomorph S Plane, range a ⊆ c.source
  interior : ∀ u, Patch.Interior u → a u ∉ H
  attach : H = ∅ ∨ a 0 ∈ H ∨ a 1 ∈ H
  connected : IsConnected (H ∪ range a)
  network : ArcNetwork (H ∪ range a)

theorem Insertion.transport {a : unitInterval → S} (h : Insertion G a) (e : S ≃ₜ T) :
    Insertion (e '' G) (e ∘ a) := by
  refine ⟨?_,e.isEmbedding.comp h.arc,chart_image e _ h.chart,?_,?_,?_,?_⟩
  · exact h.old.imp (fun t => by rw [t,image_empty]) (fun t => e.isConnected_image.mpr t)
  · intro u hu
    rw [comp_apply,e.injective.mem_set_image]
    exact h.interior u hu
  · simp only [comp_apply,e.injective.mem_set_image,image_eq_empty]
    exact h.attach
  · rw [range_comp,← image_union,e.isConnected_image]
    exact h.connected
  · rw [range_comp,← image_union]
    exact h.network.transport e

def Ribbon.skeletonPart {D : Type} [TopologicalSpace D] (r : Ribbon D) (A : Set D) :=
  Ribbon.draw r.pattern.canonical A

def InsertOne : Prop :=
  ∀ {D : Type} [TopologicalSpace D] [Fintype D] [DiscreteTopology D]
    (r : Ribbon D), ChamberConnected r.pattern →
      ∀ A : Set D, Patch.Symmetric r A →
        ∀ a : unitInterval → r.pattern.Space, Insertion (r.skeletonPart A) a →
          Filled (r.skeletonPart A ∪ range a)

theorem Insertion.extend [T2Space S] [ConnectedSpace S] (step : InsertOne)
    (h : Compatible G) {a : unitInterval → S} (ins : Insertion G a) :
    Compatible (G ∪ range a) := by
  obtain ⟨X,fx,tx,dx,p,four,t,sub⟩ := h
  obtain ⟨A,sym,rfl⟩ := Ribbon.of_subcomplex (sub.normalize four)
  let r := four.ribbon
  let u := t.normalize four
  let e := u.homeo.symm
  have marked : e '' Ribbon.draw u A = r.skeletonPart A := Insert.mark u A
  have new : Insertion (r.skeletonPart A) (e ∘ a) := marked ▸ ins.transport e
  letI := r.pattern.hausdorff
  letI := r.pattern.canonical.atlas
  have tagged := (step r u.chambers_of_preconnected A sym (e ∘ a) new).compatible
  rw [← marked, range_comp,← image_union] at tagged
  have h := tagged.transport e.symm
  rw [image_image,show (fun x => e.symm (e x)) = id from funext e.symm_apply_apply,image_id] at h
  exact h

end GridGenus.Top


end
end

