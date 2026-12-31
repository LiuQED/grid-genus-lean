import BoundaryStatement
import Local02

-- StarExit
section


/-!
First exits of a finite collection of embedded arms in a surface chart.
The cut arms live in a common closed unit disk. A second, smaller open
neighbourhood omits all tails, which may re-enter the first disk infinitely
often. The last reduction isolates the planar straightening question.
-/
noncomputable section
open Set Topology Function Metric
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The only data required of a planar star. No cyclic order, regularity
of the arms, or local straightness at the centre is part of this record. -/
structure DiskStar (I : Type) where
  arm : I → unitInterval → Plane
  embedded : ∀ i, IsEmbedding (arm i)
  center : ∀ i, arm i 0 = 0
  internal : ∀ i (u : unitInterval), u.val < 1 → ‖arm i u‖ < 1
  ends : ∀ i, ‖arm i 1‖ = 1
  meets : ∀ i j u v, arm i u = arm j v ↔ (i = j ∧ u = v) ∨ (u = 0 ∧ v = 0)

namespace DiskStar
variable {I : Type} (A : DiskStar I)

def trace : Set Plane := ⋃ i, range (A.arm i)

theorem endpoints : Injective (fun i => A.arm i 1) := by
  intro i j h
  rcases (A.meets i j 1 1).mp h with ⟨e,-⟩ | ⟨e,-⟩
  · exact e
  · exact (one_ne_zero e).elim

theorem bound (i : I) (u : unitInterval) : ‖A.arm i u‖ ≤ 1 := by
  rcases u.property.2.eq_or_lt with h|h
  · have hu : u = 1 := Subtype.ext h
    rw [hu,A.ends]
  · exact (A.internal i u h).le

end DiskStar

namespace ExitParam

def shorten (a u : unitInterval) : unitInterval :=
  ⟨a.val*u.val, mul_nonneg a.property.1 u.property.1,
    (mul_le_of_le_one_right a.property.1 u.property.2).trans a.property.2⟩

theorem shorten_zero (a : unitInterval) : shorten a 0 = 0 :=
  Subtype.ext (mul_zero _)

theorem shorten_one (a : unitInterval) : shorten a 1 = a :=
  Subtype.ext (mul_one _)

theorem shorten_cont (a : unitInterval) : Continuous (shorten a) :=
  (continuous_const.mul continuous_subtype_val).subtype_mk _

theorem shorten_inj {a : unitInterval} (ha : 0 < a.val) : Injective (shorten a) :=
  fun _ _ e => Subtype.ext (mul_left_cancel₀ ha.ne' (congrArg Subtype.val e))

theorem shorten_exists {a t : unitInterval} (ha : 0 < a.val) (ht : t < a) :
    ∃ u, shorten a u = t := by
  refine ⟨⟨t.val / a.val,div_nonneg t.property.1 ha.le,(div_le_one ha).mpr ht.le⟩,?_⟩
  exact Subtype.ext (mul_div_cancel₀ _ ha.ne')

/-- Choose the very first hit, even when the level set has infinitely
many points, using compactness of that level set. -/
theorem first (f : unitInterval → Plane) (hc : Continuous f) (hz : f 0 = 0)
    (he : 1 < ‖f 1‖) :
    ∃ a : unitInterval, 0 < a.val ∧ a.val < 1 ∧ ‖f a‖ = 1 ∧
      ∀ t : unitInterval, t < a → ‖f t‖ < 1 := by
  let g := fun t => ‖f t‖
  have cg : Continuous g := hc.norm
  have start : g 0 < 1 := by simp [g,hz]
  have hit (t : unitInterval) (ht : 1 ≤ g t) : ∃ u, u ≤ t ∧ g u = 1 := by
    have lo : (g ∘ shorten t) 0 ≤ 1 := by rw [comp_apply,shorten_zero]; exact start.le
    have up : 1 ≤ (g ∘ shorten t) 1 := by rw [comp_apply,shorten_one]; exact ht
    obtain ⟨u,e⟩ := intermediate_value_univ 0 1 (cg.comp (shorten_cont t)) ⟨lo,up⟩
    exact ⟨shorten t u,mul_le_of_le_one_right t.property.1 u.property.2,e⟩
  obtain ⟨v,-,hv⟩ := hit 1 he.le
  obtain ⟨a,ha,hmin⟩ := (isClosed_eq cg (continuous_const (y := (1:ℝ)))).isCompact.exists_isLeast
    ⟨v,hv⟩
  change g a = 1 at ha
  refine ⟨a,lt_of_le_of_ne a.property.1 ?_,lt_of_le_of_ne a.property.2 ?_,ha,?_⟩
  · intro e
    have e' : (0 : unitInterval) = a := Subtype.ext e
    exact start.ne (e' ▸ ha)
  · intro e
    have e' : a = 1 := Subtype.ext e
    exact he.ne' (e' ▸ ha)
  · intro t ht
    refine lt_of_not_ge fun h => ?_
    obtain ⟨u,hu,e⟩ := hit t h
    exact (not_le_of_gt ht) ((hmin e).trans hu)

def normalize (c : Plane) (r : ℝ) (hr : 0 < r) : Plane ≃ₜ Plane where
  toFun := fun z => r⁻¹ • (z - c)
  invFun := fun z => r • z + c
  left_inv := fun z => by simp only [smul_inv_smul₀ hr.ne',sub_add_cancel]
  right_inv := fun z => by simp only [add_sub_cancel_right,inv_smul_smul₀ hr.ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem norm_normalize (c z : Plane) (r : ℝ) (hr : 0 < r) :
    ‖normalize c r hr z‖ = dist z c / r := by
  change ‖r⁻¹ • (z - c)‖ = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),dist_eq_norm,div_eq_inv_mul]

theorem normalize_center (c : Plane) (r : ℝ) (hr : 0 < r) : normalize c r hr c = 0 := by
  change r⁻¹ • (c - c) = 0
  rw [sub_self,smul_zero]

end ExitParam

variable {S : Type} [TopologicalSpace S] {G : Set S} {x : S}

/-- A normalized chart and a labelled family of actual initial subarcs.
Only the smaller open set V is guaranteed to have the stated graph trace. -/
structure FirstExit (L : LocalStar G x) where
  radius : ℝ
  pos : 0 < radius
  chart : OpenPartialHomeomorph S Plane
  source : chart.source = L.chart.source
  formula : ∀ y, chart y = radius⁻¹ • (L.chart y - L.chart x)
  center : chart x = 0
  room : closedBall (0 : Plane) 1 ⊆ chart '' L.U
  time : L.Index → unitInterval
  time_pos : ∀ i, 0 < (time i).val
  time_lt : ∀ i, (time i).val < 1
  hits : ∀ i, ‖chart (L.arm i (time i))‖ = 1
  first : ∀ i t, t < time i → ‖chart (L.arm i t)‖ < 1
  star : DiskStar L.Index
  labelled : ∀ i u, star.arm i u = chart (L.arm i (ExitParam.shorten (time i) u))
  V : Set S
  isOpen : IsOpen V
  mem : x ∈ V
  within : V ⊆ L.U
  noReturn : ∀ i t, L.arm i t ∈ V → t < time i
  trace : chart '' (G ∩ V) = star.trace ∩ chart '' V

namespace LocalStar
open ExitParam
variable (L : LocalStar G x)

private theorem cut_arms (c : OpenPartialHomeomorph S Plane) (cs : c.source = L.chart.source)
    (cz : c x = 0) (endpoints : ∀ i, 1 < ‖c (L.arm i 1)‖) :
    ∃ (time : L.Index → unitInterval) (A : DiskStar L.Index),
      (∀ i, 0 < (time i).val) ∧ (∀ i, (time i).val < 1) ∧
      (∀ i, ‖c (L.arm i (time i))‖ = 1) ∧
      (∀ i t, t < time i → ‖c (L.arm i t)‖ < 1) ∧
      ∀ i u, A.arm i u = c (L.arm i (shorten (time i) u)) := by
  have in_c (i : L.Index) (u : unitInterval) : L.arm i u ∈ c.source := by
    rw [cs]
    exact L.in_chart i u
  have cont (i : L.Index) : Continuous (c ∘ L.arm i) :=
    c.continuousOn.comp_continuous (L.embedded i).continuous (in_c i)
  choose time pos lt hits before using
    fun i => first _ (cont i) (by rw [comp_apply,L.center,cz]) (endpoints i)
  let arm := fun (i : L.Index) (u : unitInterval) => c (L.arm i (shorten (time i) u))
  have embedded (i : L.Index) : IsEmbedding (arm i) := by
    have hc : Continuous (arm i) := (cont i).comp (shorten_cont _)
    apply (hc.isClosedEmbedding ?_).isEmbedding
    intro u v e
    exact shorten_inj (pos i) ((L.embedded i).injective (c.injOn (in_c _ _) (in_c _ _) e))
  have start (i : L.Index) : arm i 0 = 0 := by
    unfold arm
    rw [shorten_zero,L.center,cz]
  have inside (i : L.Index) (u : unitInterval) (hu : u.val < 1) : ‖arm i u‖ < 1 :=
    before i (shorten (time i) u) (show (time i).val * u.val < (time i).val from
      mul_lt_of_lt_one_right (pos i) hu)
  have ends (i : L.Index) : ‖arm i 1‖ = 1 := by
    unfold arm
    rw [shorten_one]
    exact hits i
  have meet (i j : L.Index) (u v : unitInterval) :
      arm i u = arm j v ↔ (i = j ∧ u = v) ∨ (u = 0 ∧ v = 0) := by
    constructor
    · intro h
      have e := c.injOn (in_c i (shorten (time i) u)) (in_c j (shorten (time j) v)) h
      rcases (L.meets _ _ _ _).mp e with ⟨rfl,eq⟩|⟨hu,hv⟩
      · exact .inl ⟨rfl,shorten_inj (pos i) eq⟩
      · exact .inr ⟨shorten_inj (pos i) (hu.trans (shorten_zero _).symm),
          shorten_inj (pos j) (hv.trans (shorten_zero _).symm)⟩
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · rfl
      · rw [start,start]
  exact ⟨time,⟨arm,embedded,start,inside,ends,meet⟩,pos,lt,hits,before,fun _ _ => rfl⟩

/-- Truncate each arm independently at the first exit from one common
disk. Subtract the compact discarded tails before asserting equality of
the two images. -/
theorem first_exit [T2Space S] : Nonempty (FirstExit L) := by
  letI := L.finite
  have op := L.chart.isOpen_image_of_subset_source L.isOpen L.within_chart
  have at_x : L.chart x ∈ L.chart '' L.U := ⟨x,L.center_mem,rfl⟩
  obtain ⟨r,hr,room⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds at_x)
  let e := ExitParam.normalize (L.chart x) r hr
  let c := L.chart.trans e.toOpenPartialHomeomorph
  have cs : c.source = L.chart.source := by
    simp [c,OpenPartialHomeomorph.trans_source]
  have cz : c x = 0 := normalize_center _ _ _
  have norm_c (y : S) : ‖c y‖ = dist (L.chart y) (L.chart x) / r :=
    norm_normalize _ _ _ _
  have in_c (y : S) (hy : y ∈ L.U) : y ∈ c.source := cs.symm ▸ L.within_chart hy
  have covered : closedBall (0 : Plane) 1 ⊆ c '' L.U := by
    intro z hz
    have bound : ‖z‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hz
    have hdist : dist (e.symm z) (L.chart x) ≤ r := by
      apply (div_le_one hr).mp
      rw [← norm_normalize (L.chart x) (e.symm z) r hr]
      exact (show ‖e (e.symm z)‖ ≤ 1 by rw [e.apply_symm_apply]; exact bound)
    obtain ⟨y,hy,hy'⟩ := room (mem_closedBall.mpr hdist)
    exact ⟨y,hy,(congrArg e hy').trans (e.apply_symm_apply z)⟩
  have out (i : L.Index) : 1 < ‖c (L.arm i 1)‖ := by
    refine lt_of_not_ge fun h => ?_
    rw [norm_c] at h
    obtain ⟨y,hy,hy'⟩ := room (mem_closedBall.mpr ((div_le_one hr).mp h))
    have eq := L.chart.injOn (L.within_chart hy) (L.in_chart i 1) hy'
    exact (lt_irrefl (1:ℝ)) ((L.retained i 1).mp (eq ▸ hy))
  obtain ⟨time,A,pos,lt,hits,before,lab⟩ := L.cut_arms c cs cz out
  let tails := ⋃ i, L.arm i '' Ici (time i)
  have closed : IsClosed tails := isClosed_iUnion_of_finite fun i =>
    (isClosed_Ici.isCompact.image (L.embedded i).continuous).isClosed
  let V := L.U ∩ tailsᶜ
  have xv : x ∈ V := by
    refine ⟨L.center_mem,?_⟩
    intro h
    obtain ⟨i,t,ht,e⟩ := mem_iUnion.mp h
    have he := (L.embedded i).injective (e.trans (L.center i).symm)
    exact (not_le_of_gt (show (0 : unitInterval) < time i from pos i))
      ((mem_Ici.mp ht).trans_eq he)
  have early (i : L.Index) (t : unitInterval) (ht : L.arm i t ∈ V) : t < time i := by
    exact lt_of_not_ge fun h => ht.2 (mem_iUnion.mpr ⟨i,t,h,rfl⟩)
  have trace : c '' (G ∩ V) = A.trace ∩ c '' V := by
    ext z
    constructor
    · rintro ⟨y,⟨hy,hv⟩,rfl⟩
      refine ⟨?_,y,hv,rfl⟩
      obtain ⟨i,t,-,rfl⟩ := mem_iUnion.mp (L.trace_eq ▸ (show y ∈ G ∩ L.U from ⟨hy,hv.1⟩))
      obtain ⟨u,hu⟩ := shorten_exists (pos i) (early i t hv)
      exact mem_iUnion.mpr ⟨i,u,by rw [lab,hu]⟩
    · rintro ⟨hz,y,hy,rfl⟩
      obtain ⟨i,u,hu⟩ := mem_iUnion.mp hz
      rw [lab] at hu
      have h : L.arm i (shorten (time i) u) ∈ c.source := by rw [cs];exact L.in_chart i _
      have ey := c.injOn h (in_c y hy.1) hu
      exact ⟨y,⟨ey ▸ L.on_graph i _,hy⟩,rfl⟩
  exact ⟨⟨r,hr,c,cs,fun _ => rfl,cz,covered,time,pos,lt,hits,before,A,lab,V,
    L.isOpen.inter closed.isOpen_compl,xv,inter_subset_left,early,trace⟩⟩

end LocalStar

namespace FirstExit

private theorem shrink {c : OpenPartialHomeomorph S Plane} {V : Set S} {A : Set Plane}
    (op : IsOpen V) (inc : V ⊆ c.source) (mem : x ∈ V) (center : c x = 0)
    (trace : c '' (G ∩ V) = A ∩ c '' V) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ closedBall (0 : Plane) r ⊆ c.target ∧
      MapsTo c.symm (closedBall (0 : Plane) r) V ∧
      c.symm ⁻¹' G ∩ closedBall (0 : Plane) r = A ∩ closedBall (0 : Plane) r := by
  have at_zero : (0 : Plane) ∈ c '' V := ⟨x,mem,center⟩
  obtain ⟨ρ,hρ,h⟩ := nhds_basis_closedBall.mem_iff.mp
    ((c.isOpen_image_of_subset_source op inc).mem_nhds at_zero)
  let r := min ρ (1/2)
  have hr : 0 < r := lt_min hρ (by norm_num)
  have cover : closedBall (0 : Plane) r ⊆ c '' V :=
    (closedBall_subset_closedBall (min_le_left _ _)).trans h
  have target : closedBall (0 : Plane) r ⊆ c.target := by
    rw [← c.image_source_eq_target]
    exact cover.trans (image_mono inc)
  have inside : MapsTo c.symm (closedBall (0 : Plane) r) V := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := cover hz
    rwa [c.left_inv (inc hy)]
  refine ⟨r,hr,lt_of_le_of_lt (min_le_right _ _) (by norm_num),target,inside,?_⟩
  ext z
  constructor
  · rintro ⟨hg,hz⟩
    have hit : z ∈ c '' (G ∩ V) := ⟨c.symm z,⟨hg,inside hz⟩,c.right_inv (target hz)⟩
    rw [trace] at hit
    exact ⟨hit.1,hz⟩
  · rintro ⟨ha,hz⟩
    have hit : z ∈ c '' (G ∩ V) := by rw [trace];exact ⟨ha,cover hz⟩
    obtain ⟨y,hy,rfl⟩ := hit
    exact ⟨show c.symm (c y) ∈ G by rw [c.left_inv (inc hy.2)];exact hy.1,hz⟩

variable {L : LocalStar G x} (E : FirstExit L)

theorem smaller_disk :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ closedBall (0 : Plane) r ⊆ E.chart.target ∧
      MapsTo E.chart.symm (closedBall (0 : Plane) r) E.V ∧
      E.chart.symm ⁻¹' G ∩ closedBall (0 : Plane) r = E.star.trace ∩ closedBall (0 : Plane) r :=
  shrink E.isOpen (by rw [E.source];exact E.within.trans L.within_chart) E.mem E.center E.trace

end FirstExit

namespace DiskStar
open Polygon

def spoke (v : Plane) (u : unitInterval) : Plane := u.val • v

variable {I : Type} (A : DiskStar I)

def inDisk (i : I) (u : unitInterval) : Disk := ⟨A.arm i u,A.bound i u⟩

/-- A plane topology hypothesis on the closed unit disk, fixing its boundary.
Only labelled images, not a prescribed speed on each arm, are required. -/
def Straightenable : Prop :=
  ∃ h : Disk ≃ₜ Disk, (∀ z : Disk, ‖z.val‖ = 1 → h z = z) ∧
    (h ⟨0,by simp⟩).val = 0 ∧
    ∀ i, range (fun u => (h (A.inDisk i u)).val) = range (spoke (A.arm i 1))

private def extend (h : Disk ≃ₜ Disk) (z : Plane) : Plane :=
  if hz : ‖z‖ ≤ 1 then (h ⟨z,hz⟩).val else z

private theorem extend_apply (h : Disk ≃ₜ Disk) (z : Disk) :
    extend h z.val = (h z).val := dif_pos z.property

private theorem extend_left (h : Disk ≃ₜ Disk) : LeftInverse (extend h.symm) (extend h) := by
  intro z
  by_cases hz : ‖z‖ ≤ 1
  · have e := extend_apply h ⟨z,hz⟩
    change extend h z = _ at e
    rw [e,extend_apply,h.symm_apply_apply]
  · simp only [extend,dif_neg hz]

private theorem extend_cont (h : Disk ≃ₜ Disk) (fixed : ∀ z : Disk, ‖z.val‖ = 1 → h z = z) :
    Continuous (extend h) := by
  let B := {z : Plane | ‖z‖ ≤ 1}
  let C := {z : Plane | 1 ≤ ‖z‖}
  have hb : IsClosed B := isClosed_le continuous_id.norm continuous_const
  have hc : IsClosed C := isClosed_le continuous_const continuous_id.norm
  have inside : ContinuousOn (extend h) B := by
    rw [continuousOn_iff_continuous_restrict]
    exact (continuous_subtype_val.comp h.continuous).congr fun z => (extend_apply h z).symm
  have outside : ContinuousOn (extend h) C := by
    apply continuousOn_id.congr
    intro z hz
    by_cases he : ‖z‖ ≤ 1
    · exact (extend_apply h ⟨z,he⟩).trans (congrArg Subtype.val (fixed _ (he.antisymm hz)))
    · exact dif_neg he
  apply continuous_iff_continuousAt.mpr
  intro x
  suffices ContinuousOn (extend h) univ from this.continuousAt Filter.univ_mem
  exact (inside.union_of_isClosed outside hb hc).mono
    (fun z _ => le_total ‖z‖ 1)

/-- Extending by the identity is proved here and is not an assumption
about the ambient plane. -/
theorem plane_extension (hs : A.Straightenable) :
    ∃ h : Plane ≃ₜ Plane, h 0 = 0 ∧ (∀ z, 1 ≤ ‖z‖ → h z = z) ∧
      ∀ i, h '' range (A.arm i) = range (spoke (A.arm i 1)) := by
  obtain ⟨h,hb,h0,ha⟩ := hs
  have inv : ∀ z : Disk, ‖z.val‖ = 1 → h.symm z = z := by
    intro z hz
    exact h.symm_apply_eq.mpr (hb z hz).symm
  let e : Plane ≃ₜ Plane := ⟨⟨extend h,extend h.symm,extend_left h,extend_left h.symm⟩,
    extend_cont h hb,extend_cont h.symm inv⟩
  refine ⟨e,(extend_apply h ⟨0,by simp⟩).trans h0,?_,?_⟩
  · intro z hz
    by_cases he : ‖z‖ ≤ 1
    · exact (extend_apply h ⟨z,he⟩).trans (congrArg Subtype.val (hb _ (he.antisymm hz)))
    · exact dif_neg he
  · intro i
    rw [← ha i,← range_comp]
    exact congrArg range (funext fun u => extend_apply h (A.inDisk i u))

end DiskStar

open DiskStar

def StraightenDiskStars : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] (A : DiskStar I), A.Straightenable

/-- The whole closed unit disk lies in this chart, and the trace on
that disk is exactly a finite star of distinct straight segments. -/
structure RadialChart (G : Set S) (x : S) (W : Set S) (I : Type) where
  chart : OpenPartialHomeomorph S Plane
  source : x ∈ chart.source
  center : chart x = 0
  room : closedBall (0 : Plane) 1 ⊆ chart.target
  contained : MapsTo chart.symm (closedBall (0 : Plane) 1) W
  dir : I → Plane
  norm : ∀ i, ‖dir i‖ = 1
  distinct : Injective dir
  trace : chart.symm ⁻¹' G ∩ closedBall (0 : Plane) 1 = ⋃ i, range (spoke (dir i))

namespace RadialChart
open Polygon
variable {I : Type} {W : Set S} (R : RadialChart G x W I)

def diskMap (z : Disk) := R.chart.symm z.val

private theorem in_ball (z : Disk) : z.val ∈ closedBall (0 : Plane) 1 := by
  simpa only [mem_closedBall,dist_zero_right] using z.property

theorem embedding [T2Space S] : IsEmbedding R.diskMap := by
  have hc : Continuous R.diskMap :=
    R.chart.symm.continuousOn.comp_continuous continuous_subtype_val (fun z => R.room (in_ball z))
  exact (hc.isClosedEmbedding (fun z w h => Subtype.ext
    (R.chart.symm.injOn (R.room (in_ball z)) (R.room (in_ball w)) h))).isEmbedding

theorem disk_center : R.diskMap ⟨0,by simp⟩ = x := by
  change R.chart.symm 0 = x
  rw [← R.center,R.chart.left_inv R.source]

theorem disk_within : range R.diskMap ⊆ W := by
  rintro _ ⟨z,rfl⟩
  exact R.contained (in_ball z)

theorem disk_trace (z : Disk) :
    R.diskMap z ∈ G ↔ ∃ i u, spoke (R.dir i) u = z.val := by
  have h := Set.ext_iff.mp R.trace z.val
  rw [mem_inter_iff,and_iff_left (in_ball z),mem_iUnion] at h
  exact h

theorem disk_rim (z : Disk) (hz : ‖z.val‖ = 1) :
    R.diskMap z ∈ G ↔ ∃ i, R.dir i = z.val := by
  rw [R.disk_trace]
  constructor
  · rintro ⟨i,u,h⟩
    rw [← h,spoke,norm_smul,R.norm,mul_one,Real.norm_eq_abs,abs_of_nonneg u.property.1] at hz
    exact ⟨i,by rw [← h,spoke,hz,one_smul]⟩
  · rintro ⟨i,e⟩
    exact ⟨i,1,by rw [spoke,show (1:unitInterval).val = (1:ℝ) from rfl,one_smul,e]⟩

end RadialChart

namespace FirstExit
variable {L : LocalStar G x} (E : FirstExit L)

/-- Straightening the marked disk star suffices. No condition is imposed
on what happens when the *original* arms return to the first disk.
Each final spoke lifts to the original arm with the matching label. -/
theorem radial_chart (hs : E.star.Straightenable) {W : Set S} (hw : L.U ⊆ W) :
    ∃ R : RadialChart G x W L.Index,
      R.dir = (fun i => E.star.arm i 1) ∧
      ∀ i u, R.chart.symm (spoke (R.dir i) u) ∈ range (L.arm i) := by
  obtain ⟨h,hz,-,ha⟩ := E.star.plane_extension hs
  let c := E.chart.trans h.toOpenPartialHomeomorph
  let v := fun i => E.star.arm i 1
  have cs : c.source = L.chart.source := by simp [c,OpenPartialHomeomorph.trans_source,E.source]
  have cz : c x = 0 := (congrArg h E.center).trans hz
  have ct : c '' (G ∩ E.V) = (⋃ i, range (spoke (v i))) ∩ c '' E.V := by
    change (h ∘ E.chart) '' (G ∩ E.V) = _ ∩ (h ∘ E.chart) '' E.V
    rw [image_comp,E.trace,image_inter h.injective,image_comp,DiskStar.trace,image_iUnion]
    simp only [ha,v]
  obtain ⟨r,hr,lt,target,into,trace⟩ :=
    shrink E.isOpen (by rw [cs];exact E.within.trans L.within_chart) E.mem cz ct
  let e := ExitParam.normalize 0 r hr
  let d := c.trans e.toOpenPartialHomeomorph
  have ds : d.source = L.chart.source := by simp [d,OpenPartialHomeomorph.trans_source,cs]
  have dz : d x = 0 := (congrArg e cz).trans (ExitParam.normalize_center _ _ _)
  have inv (z : Plane) : d.symm z = c.symm (r • z) := by
    change c.symm (r • z + 0) = _
    rw [add_zero]
  have scale (z : Plane) : r • z ∈ closedBall (0 : Plane) r ↔ z ∈ closedBall (0 : Plane) 1 := by
    rw [mem_closedBall,mem_closedBall,dist_zero_right,dist_zero_right,norm_smul,
      Real.norm_eq_abs,abs_of_pos hr]
    exact ⟨fun a => le_of_mul_le_mul_left (by rwa [mul_one]) hr,
      mul_le_of_le_one_right hr.le⟩
  have room : closedBall (0 : Plane) 1 ⊆ d.target := by
    intro z zmem
    obtain ⟨y,hy,eq⟩ : r • z ∈ c '' c.source := by
      rw [c.image_source_eq_target]
      exact target ((scale z).mpr zmem)
    rw [← d.image_source_eq_target]
    refine ⟨y,by rwa [ds,← cs],?_⟩
    change r⁻¹ • (c y - 0) = z
    rw [eq,sub_zero,inv_smul_smul₀ hr.ne']
  have within : MapsTo d.symm (closedBall (0 : Plane) 1) W := by
    intro z zmem
    rw [inv]
    exact hw (E.within (into ((scale z).mpr zmem)))
  have labels (i : L.Index) (u : unitInterval) :
      d.symm (spoke (v i) u) ∈ range (L.arm i) := by
    let t : unitInterval := ⟨r*u.val,mul_nonneg hr.le u.property.1,
      (mul_le_of_le_one_right hr.le u.property.2).trans lt.le⟩
    have onRay : spoke (v i) t ∈ h '' range (E.star.arm i) := by
      rw [ha]
      exact ⟨t,rfl⟩
    obtain ⟨_,⟨w,rfl⟩,eq⟩ := onRay
    rw [E.labelled] at eq
    have pair : c (L.arm i (ExitParam.shorten (E.time i) w)) = r • spoke (v i) u := by
      rw [spoke,← mul_smul]
      exact eq
    rw [inv,← pair,c.left_inv (by rw [cs];exact L.in_chart i _)]
    exact ⟨_,rfl⟩
  have exact_trace :
      d.symm ⁻¹' G ∩ closedBall (0 : Plane) 1 = ⋃ i, range (spoke (v i)) := by
    ext z
    constructor
    · rintro ⟨hg,hb⟩
      have hg' : c.symm (r • z) ∈ G := by rw [← inv];exact hg
      have ht : r • z ∈ c.symm ⁻¹' G ∩ closedBall (0 : Plane) r :=
        ⟨hg',(scale z).mpr hb⟩
      rw [trace] at ht
      obtain ⟨i,u,hu⟩ := mem_iUnion.mp ht.1
      have bound : u.val ≤ r := by
        have hu' := ht.2
        rw [← hu,mem_closedBall,dist_zero_right,spoke,norm_smul,Real.norm_eq_abs,
          abs_of_nonneg u.property.1,show ‖v i‖ = 1 from E.star.ends i,mul_one] at hu'
        exact hu'
      refine mem_iUnion.mpr ⟨i,⟨u.val/r,div_nonneg u.property.1 hr.le,(div_le_one hr).mpr bound⟩,?_⟩
      change (u.val/r) • v i = z
      rw [div_eq_inv_mul,mul_smul,← spoke,hu,inv_smul_smul₀ hr.ne']
    · intro h'
      obtain ⟨i,u,rfl⟩ := mem_iUnion.mp h'
      obtain ⟨t,ht⟩ := labels i u
      refine ⟨show d.symm _ ∈ G by rw [← ht];exact L.on_graph i t,?_⟩
      rw [mem_closedBall,dist_zero_right,spoke,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg u.property.1,show ‖v i‖ = 1 from E.star.ends i,mul_one]
      exact u.property.2
  exact ⟨⟨d,by rw [ds];exact L.within_chart L.center_mem,dz,room,within,v,E.star.ends,
    E.star.endpoints,exact_trace⟩,rfl,labels⟩

end FirstExit

theorem ArcNetwork.straight_chart [T2Space S] (net : ArcNetwork G)
    (straight : StraightenDiskStars) (hx : x ∈ G) (W : Set S) (op : IsOpen W) (hw : x ∈ W) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I), Nonempty (RadialChart G x W I) := by
  obtain ⟨L,sub,-⟩ := net.local_star_within hx W op hw
  obtain ⟨E⟩ := L.first_exit
  letI := L.finite
  letI := L.nonempty
  obtain ⟨R,-⟩ := E.radial_chart (straight E.star) sub
  exact ⟨L.Index,L.finite,L.nonempty,⟨R⟩⟩

#print axioms LocalStar.first_exit
#print axioms FirstExit.smaller_disk
#print axioms DiskStar.plane_extension
#print axioms FirstExit.radial_chart
#print axioms RadialChart.embedding
#print axioms RadialChart.disk_rim
#print axioms ArcNetwork.straight_chart
end GridGenus.Top
end

end

-- StarInduction
section


/-!
Straighten a finite labelled star one arm at a time. At each step the
new arm is transported by the homeomorphism already constructed. The
next homeomorphism fixes the previous rays pointwise.
-/
noncomputable section
open Set Topology Function
namespace GridGenus.Top.DiskStar
open Polygon
set_option autoImplicit false
set_option maxHeartbeats 1000000

def SingleArm (a : unitInterval → Disk) : Prop :=
  IsEmbedding a ∧ (a 0).val = 0 ∧
    (∀ u : unitInterval, u ≠ 1 → ‖(a u).val‖ < 1) ∧ ‖(a 1).val‖ = 1

def MoveArm (a : unitInterval → Disk) (E : Set Plane) : Prop :=
  ∃ h : Disk ≃ₜ Disk, (∀ z : Disk, ‖z.val‖ = 1 → h z = z) ∧
    (h ⟨0,by simp⟩).val = 0 ∧
    (∀ z : Disk, ∀ p ∈ E, z.val ∈ range (spoke p) → h z = z) ∧
    ∀ u, (h (a u)).val = spoke (a 1).val u

/-- The sole geometric hypothesis, including the case of an empty
set of already fixed spokes. -/
def AddArm : Prop :=
  ∀ a : unitInterval → Disk, SingleArm a →
    ∀ E : Set Plane, E.Finite → (∀ p ∈ E, ‖p‖ = 1) →
      (∀ u : unitInterval, u ≠ 0 → ∀ p ∈ E, (a u).val ∉ range (spoke p)) →
      MoveArm a E

variable {I : Type} (A : DiskStar I)

theorem single_inDisk (i : I) : SingleArm (A.inDisk i) := by
  have hc : Continuous (A.inDisk i) := (A.embedded i).continuous.subtype_mk _
  have hinj : Injective (A.inDisk i) := fun _ _ h => (A.embedded i).injective
    (congrArg Subtype.val h)
  refine ⟨(hc.isClosedEmbedding hinj).isEmbedding,A.center i,?_,A.ends i⟩
  intro u hu
  exact A.internal i u (lt_of_le_of_ne u.property.2 fun eq => hu (Subtype.ext eq))

/-- The boundary condition and injectivity ensure that an interior point
cannot become a boundary point. -/
theorem SingleArm.transport {a : unitInterval → Disk} (ha : SingleArm a)
    (h : Disk ≃ₜ Disk) (bound : ∀ z : Disk, ‖z.val‖ = 1 → h z = z)
    (center : (h ⟨0,by simp⟩).val = 0) : SingleArm (h ∘ a) := by
  refine ⟨h.isEmbedding.comp ha.1,?_,?_,?_⟩
  · rw [comp_apply,show a 0 = ⟨0,by simp⟩ from Subtype.ext ha.2.1]
    exact center
  · intro u hu
    refine lt_of_le_of_ne (h (a u)).property fun e => ?_
    have hf : h (a u) = a u := h.injective (bound (h (a u)) e)
    rw [comp_apply,hf] at e
    exact (ha.2.2.1 u hu).ne e
  · rw [comp_apply,bound _ ha.2.2.2]
    exact ha.2.2.2

/-- Stronger than image equality. Every selected arm has the prescribed
parameter, even when other, unselected arms wind around it. -/
theorem straighten_subset (step : AddArm) (B : Set I) (hb : B.Finite) :
    ∃ h : Disk ≃ₜ Disk, (∀ z : Disk, ‖z.val‖ = 1 → h z = z) ∧
      (h ⟨0,by simp⟩).val = 0 ∧
      ∀ i ∈ B, ∀ u, (h (A.inDisk i u)).val = spoke (A.arm i 1) u := by
  induction B,hb using Set.Finite.induction_on with
  | empty =>
    exact ⟨Homeomorph.refl _,fun _ _ => rfl,rfl,by simp⟩
  | @insert i B fresh finite ih =>
    obtain ⟨h,bound,center,done⟩ := ih
    let a := h ∘ A.inDisk i
    let E := (fun j => A.arm j 1) '' B
    have single : SingleArm a := (A.single_inDisk i).transport h bound center
    have unit : ∀ p ∈ E, ‖p‖ = 1 := by
      rintro _ ⟨j,-,rfl⟩
      exact A.ends j
    have avoids : ∀ u : unitInterval, u ≠ 0 → ∀ p ∈ E, (a u).val ∉ range (spoke p) := by
      rintro u hu _ ⟨j,hj,rfl⟩ ⟨w,hw⟩
      have eq : h (A.inDisk j w) = h (A.inDisk i u) :=
        Subtype.ext ((done j hj w).trans hw)
      have both : A.arm j w = A.arm i u := congrArg Subtype.val (h.injective eq)
      rcases (A.meets j i w u).mp both with ⟨e,-⟩|⟨-,e⟩
      · exact fresh (e ▸ hj)
      · exact hu e
    obtain ⟨k,rim,k0,fix,move⟩ := step a single E (finite.image _) unit avoids
    refine ⟨h.trans k,?_,?_,?_⟩
    · intro z hz
      rw [Homeomorph.trans_apply,bound z hz,rim z hz]
    · rw [Homeomorph.trans_apply,show h ⟨0,by simp⟩ = ⟨0,by simp⟩ from Subtype.ext center]
      exact k0
    · intro j hj u
      rcases mem_insert_iff.mp hj with rfl|prev
      · have terminal : (a 1).val = A.arm j 1 := congrArg Subtype.val
          (bound (A.inDisk j 1) (A.ends j))
        exact (move u).trans (congrArg (fun p => spoke p u) terminal)
      · have stay := fix (h (A.inDisk j u)) (A.arm j 1) ⟨j,prev,rfl⟩
          ⟨u,(done j prev u).symm⟩
        exact (congrArg Subtype.val stay).trans (done j prev u)

theorem straighten_of_add (step : AddArm) : StraightenDiskStars := by
  intro J fj _ D
  obtain ⟨h,bound,center,all⟩ := D.straighten_subset step univ finite_univ
  exact ⟨h,bound,center,fun i => congrArg range (funext (all i (mem_univ i)))⟩

#print axioms SingleArm.transport
#print axioms straighten_subset
#print axioms straighten_of_add

end GridGenus.Top.DiskStar
end

end

-- DoubleDisk
section


noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace DiskStar
open Polygon
open scoped Classical

def antipode (z : Disk) : Disk := ⟨-z.val,by simpa using z.property⟩

@[simp] theorem antipode_twice (z : Disk) : antipode (antipode z) = z :=
  Subtype.ext (neg_neg _)

theorem antipode_cont : Continuous antipode := continuous_subtype_val.neg.subtype_mk _

def halfRay (z : Disk) (u : unitInterval) : Disk :=
  ⟨spoke z.val u,by
    rw [spoke,norm_smul,Real.norm_eq_abs,abs_of_nonneg u.2.1]
    exact (mul_le_of_le_one_right u.2.1 z.property).trans u.2.2⟩

structure DoubleDisk where
  map : Disk → Disk
  cont : Continuous map
  onto : Surjective map
  norm : ∀ z : Disk, ‖(map z).val‖ = ‖z.val‖
  fiber : ∀ z w, map z = map w ↔ z = w ∨ z = antipode w

def Chord (a : unitInterval → Disk) : Prop :=
  IsEmbedding a ∧ ‖(a 0).val‖ = 1 ∧ ‖(a 1).val‖ = 1 ∧
    ∀ u : unitInterval, u ≠ 0 → u ≠ 1 → ‖(a u).val‖ < 1

def DiskCrosscut : Prop :=
  ∀ (a b : unitInterval → Disk), Chord a → Chord b → a 0 = b 0 → a 1 = b 1 →
    ∃ h : Disk ≃ₜ Disk, (∀ z : Disk, ‖z.val‖ = 1 → h z = z) ∧ ∀ u, h (a u) = b u

end DiskStar

end GridGenus.Top


end
end

-- JordanRim
section



noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace DiskStar
open Polygon
open scoped Classical

namespace Bar
instance : CompactSpace SquareRim := by
  apply isCompact_iff_compactSpace.mp
  have h := isCompact_sphere (0:Plane) 1
  simp only [Metric.sphere,dist_zero_right] at h
  exact h

def bar (u : unitInterval) : Disk := ⟨(0,1-2*u.val),by
  rw [Prod.norm_def]
  simp only [Real.norm_eq_abs,abs_zero]
  exact max_le zero_le_one (abs_le.mpr (by constructor <;> linarith [u.2.1,u.2.2]))⟩

def param (z : Plane) (h : ‖z‖ ≤ 1) : unitInterval :=
  ⟨(1-z.2)/2,by
    simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_le] at h
    change 0 ≤ _ ∧ _ ≤ 1
    constructor <;> linarith⟩

theorem param_cont : Continuous (fun z : SquareRim => param z.val z.property.le) :=
  ((continuous_const.sub (continuous_snd.comp continuous_subtype_val)).div_const _).subtype_mk _

theorem param_bar (u : unitInterval) : param (bar u).val (bar u).property = u := by
  apply Subtype.ext
  change (1-(1-2*u.val))/2 = u.val
  ring

def outer (z : Plane) : Prop := z.1 = 1 ∨ |z.2| = 1

theorem exhaust (z : SquareRim) : z.val.1 = -1 ∨ outer z.val := by
  have e := z.property
  simp only [Prod.norm_def,Real.norm_eq_abs,max_eq_iff,abs_eq zero_le_one] at e
  unfold outer
  rw [abs_eq zero_le_one]
  tauto

def side (s : ℝ) (hs : s = -1 ∨ s = 1) : Plane ≃ₜ Plane where
  toFun z := (s * (1+z.1) / 2, z.2)
  invFun z := (2*s*z.1-1,z.2)
  left_inv := by intro z; refine Prod.ext ?_ rfl; rcases hs with rfl|rfl <;> dsimp <;> ring
  right_inv := by intro z; refine Prod.ext ?_ rfl; rcases hs with rfl|rfl <;> dsimp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable {s : ℝ} (hs : s = -1 ∨ s = 1)

theorem side_mid (z : SquareRim) (h : z.val.1 = -1) : (side s hs z.val).1 = 0 := by
  change s * (1+z.val.1)/2 = 0
  rw [h];ring

theorem side_outer (z : SquareRim) (h : outer z.val) : ‖side s hs z.val‖ = 1 := by
  have e := z.property.le
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_le] at e
  change max |s * (1+z.val.1)/2| |z.val.2| = (1:ℝ)
  have k : |z.val.2| ≤ 1 := abs_le.mpr e.2
  rcases h with h|h
  · have g : |s * (1+z.val.1)/2| = 1 := by
      rw [h]; rcases hs with rfl|rfl <;> norm_num
    rw [g,max_eq_left k]
  · rw [h,max_eq_right]
    apply abs_le.mpr
    rcases hs with rfl|rfl <;> constructor <;> linarith
end Bar

end DiskStar

namespace DiskStar
open Polygon
open scoped Classical

namespace Bar
variable {s : ℝ} (hs : s = -1 ∨ s = 1) {a : unitInterval → Disk}
def joined (hs : s = -1 ∨ s = 1) (a : unitInterval → Disk) (z : SquareRim) : Plane :=
  if z.val.1 = -1 then (a (param z.val z.property.le)).val else side s hs z.val

theorem single (z : SquareRim) (hz : z.val.1 = -1) :
    joined hs a z = (a (param z.val z.property.le)).val :=
  if_pos hz

theorem ends {z : Plane} (hz : ‖z‖ ≤ 1) :
    |z.2| = 1 ↔ param z hz = 0 ∨ param z hz = 1 := by
  rw [abs_eq zero_le_one,← Subtype.val_inj (b:=(0:unitInterval)),
    ← Subtype.val_inj (a:=param z hz) (b:=(1:unitInterval))]
  change z.2 = 1 ∨ z.2 = -1 ↔ (1-z.2)/2 = 0 ∨ (1-z.2)/2 = 1
  constructor <;> rintro (h|h)
  · left; linarith
  · right; linarith
  · left; linarith
  · right; linarith

variable (ha : Chord a) (h0 : (a 0).val = (0,1)) (h1 : (a 1).val = (0,-1))
include h0 h1 in
theorem outer_side (z : SquareRim) (hz : outer z.val) :
    joined hs a z = side s hs z.val := by
  by_cases b : z.val.1 = -1
  · rw [single hs z b]
    have he := hz.resolve_left (by linarith)
    have r := side_mid hs z b
    rcases (ends z.property.le).mp he with e|e
    · have t : (1-z.val.2)/2 = 0 := congrArg Subtype.val e
      rw [e,h0]
      exact Prod.ext r.symm (show (1:ℝ) = z.val.2 by linarith)
    · have t : (1-z.val.2)/2 = 1 := congrArg Subtype.val e
      rw [e,h1]
      exact Prod.ext r.symm (show (-1:ℝ) = z.val.2 by linarith)
  · exact if_neg b

include ha h0 h1 in
theorem joined_cont : Continuous (joined hs a) := by
  let U := {z : SquareRim | z.val.1 = -1}
  let V := {z : SquareRim | outer z.val}
  have hc := continuous_fst.comp (continuous_subtype_val (p:=fun p : Plane => ‖p‖ = 1))
  have cu : IsClosed U := isClosed_eq hc continuous_const
  have cv : IsClosed V := (isClosed_eq hc continuous_const).union
    (isClosed_eq (continuous_snd.comp continuous_subtype_val).abs continuous_const)
  have u : ContinuousOn (joined hs a) U :=
    (continuous_subtype_val.comp (ha.1.continuous.comp param_cont)).continuousOn.congr
      (fun z hz => single hs z hz)
  have v : ContinuousOn (joined hs a) V :=
    ((side s hs).continuous.comp continuous_subtype_val).continuousOn.congr
      (fun z hz => outer_side hs h0 h1 z hz)
  apply continuous_iff_continuousAt.mpr
  intro x
  suffices ContinuousOn (joined hs a) univ from this.continuousAt univ_mem
  exact (u.union_of_isClosed v cu cv).mono (fun z _ => exhaust z)

include ha h0 h1 in
theorem joined_inj : Injective (joined hs a) := by
  intro z w eq
  have outer_eq (x : SquareRim) : outer x.val ↔ ‖joined hs a x‖ = 1 := by
    constructor
    · intro h; rw [outer_side hs h0 h1 x h,side_outer hs _ h]
    · intro h
      by_contra b
      rw [single hs x ((exhaust x).resolve_right b)] at h
      have q : ¬(param x.val x.property.le = 0 ∨ param x.val x.property.le = 1) :=
        fun e => b (.inr ((ends x.property.le).mpr e))
      exact (ha.2.2.2 _ (not_or.mp q).1 (not_or.mp q).2).ne h
  by_cases v : outer z.val
  · have v' : outer w.val := (outer_eq _).mpr (eq ▸ (outer_eq z).mp v)
    rw [outer_side hs h0 h1 _ v,outer_side hs h0 h1 _ v'] at eq
    exact Subtype.ext ((side s hs).injective eq)
  · have b := (exhaust z).resolve_right v
    have b' := (exhaust w).resolve_right (by rw [outer_eq,←eq,←outer_eq];exact v)
    rw [single hs z b,single hs w b'] at eq
    have e : (1-z.val.2)/2 = (1-w.val.2)/2 :=
      congrArg Subtype.val (ha.1.injective (Subtype.ext eq))
    exact Subtype.ext (Prod.ext (b.trans b'.symm) (by linarith))
end Bar

end DiskStar

namespace DiskStar
open Polygon
open scoped Classical

namespace Bar
variable {s : ℝ} (hs : s = -1 ∨ s = 1)

theorem inv_outer (z : Plane) (hz : ‖z‖ = 1) (sign : 0 ≤ s*z.1) :
    ‖(side s hs).symm z‖ = 1 ∧ outer ((side s hs).symm z) := by
  have h : max |z.1| |z.2| = (1:ℝ) := hz
  have h' : |z.1| = 1 ∨ |z.2| = 1 := by
    rcases max_eq_iff.mp h with d|d
    · exact .inl d.1
    · exact .inr d.1
  have b := max_le_iff.mp h.le
  have k : s*z.1 = |z.1| := by
    rcases hs with rfl|rfl
    · rw [abs_of_nonpos (by linarith)];ring
    · rw [abs_of_nonneg (by linarith)];ring
  have x : ((side s hs).symm z).1 = 2*|z.1|-1 := by
    change 2*s*z.1-1 = _
    rw [mul_assoc,k]
  have y : ((side s hs).symm z).2 = z.2 := rfl
  simp only [outer,Prod.norm_def,Real.norm_eq_abs,x,y]
  rcases h' with h'|h'
  · rw [h']
    norm_num [max_eq_left b.2]
  · have u : |2*|z.1|-1| ≤ 1 := abs_le.mpr (by constructor <;> linarith [b.1])
    rw [h',max_eq_right u]
    simp

include hs in
theorem extend (J : PlaneSchoenflies) {a : unitInterval → Disk} (ha : Chord a)
    (h0 : (a 0).val = (0,1)) (h1 : (a 1).val = (0,-1)) :
    ∃ e : Plane ≃ₜ Plane, (∀ z : Plane, ‖z‖ = 1 → 0 ≤ s*z.1 → e z = z) ∧
      ∀ (z : Plane) (h : ‖z‖ ≤ 1), z.1 = 0 → e z = (a (param z h)).val := by
  obtain ⟨e,he⟩ := J (joined hs a) ((joined_cont hs ha h0 h1).isClosedEmbedding
    (joined_inj hs ha h0 h1)).isEmbedding
  refine ⟨(side s hs).symm.trans e,?_,?_⟩
  · intro z hz sg
    obtain ⟨u,v⟩ := inv_outer hs z hz sg
    let w : SquareRim := ⟨(side s hs).symm z,u⟩
    exact (he w).trans ((outer_side hs h0 h1 w v).trans ((side s hs).apply_symm_apply z))
  · intro z hz b
    have e₁ : ((side s hs).symm z).1 = -1 := by change 2*s*z.1-1 = _;rw [b];ring
    have e₂ : ((side s hs).symm z).2 = z.2 := rfl
    have u : ‖(side s hs).symm z‖ = 1 := by
      simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] at hz
      simp only [Prod.norm_def,Real.norm_eq_abs,e₁,e₂,abs_neg,abs_one,max_eq_left hz.2]
    let w : SquareRim := ⟨(side s hs).symm z,u⟩
    exact (he w).trans (single hs w e₁)

theorem axis_inside {a : unitInterval → Disk} (ha : Chord a) (z : Plane)
    (h : ‖z‖ < 1) : ‖(a (param z h.le)).val‖ < 1 := by
  have m : |z.2| < 1 := lt_of_le_of_lt (le_max_right |z.1| |z.2|) h
  have e := not_or.mp (mt (ends h.le).mpr m.ne)
  exact ha.2.2.2 _ e.1 e.2
end Bar

end DiskStar

end GridGenus.Top

end
end

-- HalfDisks
section


/-!
Pasting two plane homeomorphisms along a crosscut of the square disk.
The two restrictions have disjoint images off their common diameter.
All containment and separation arguments use only compactness and the
intermediate value theorem.
-/
noncomputable section
open Set Topology Function
namespace GridGenus.Top.DiskStar
open Polygon
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace HalfDisk

/-- At level one we are either on the outer rim or on the seam. -/
private def level (r : Plane → ℝ) (x : Plane) : ℝ := max ‖x‖ (r x + 1)

private theorem level_cont {r : Plane → ℝ} (cr : Continuous r) :
    Continuous (level r) :=
  continuous_id.norm.max (cr.add continuous_const)

private theorem level_lt {r : Plane → ℝ} {x : Plane} :
    level r x < 1 ↔ ‖x‖ < 1 ∧ r x < 0 := by
  simp [level,max_lt_iff]

private theorem boundary {r : Plane → ℝ} {x : Plane} (h : level r x = 1) :
    ‖x‖ ≤ 1 ∧ r x ≤ 0 ∧ (‖x‖ = 1 ∨ r x = 0) := by
  have b := max_le_iff.mp (show max ‖x‖ (r x + 1) ≤ 1 from h.le)
  refine ⟨b.1,by linarith [b.2],?_⟩
  rcases max_eq_iff.mp h with t|t
  · exact .inl t.1
  · exact .inr (by linarith [t.1])

/-- If an interior point of a half escaped the open disk, the outward
ray through its image would reach beyond the compact image of the whole
disk without crossing the image of the half's boundary. -/
private theorem into_open (e : Plane ≃ₜ Plane) (r : Plane → ℝ) (cr : Continuous r)
    (rim : ∀ z : Plane, ‖z‖ = 1 → r z ≤ 0 → e z = z)
    (seam : ∀ z : Plane, ‖z‖ < 1 → r z = 0 → ‖e z‖ < 1)
    (z : Plane) (hz : ‖z‖ < 1) (hr : r z ≤ 0) : ‖e z‖ < 1 := by
  rcases hr.eq_or_lt with h|h
  · exact seam z hz h
  refine lt_of_not_ge fun bad => ?_
  obtain ⟨M,bound⟩ := (isCompact_closedBall (0:Plane) 1).exists_bound_of_continuousOn
    e.continuous.continuousOn
  have positive : 0 < M := lt_of_lt_of_le zero_lt_one
    (bad.trans (bound z (by simpa using hz.le)))
  let p (u : unitInterval) : Plane := (1 + u.val * M) • e z
  have cp : Continuous p :=
    (continuous_const.add (continuous_subtype_val.mul continuous_const)).smul continuous_const
  have start : p 0 = e z := by simp [p]
  have lower (u : unitInterval) : 1 + u.val * M ≤ ‖p u‖ := by
    have nn : 0 ≤ 1 + u.val * M := add_nonneg zero_le_one (mul_nonneg u.2.1 positive.le)
    unfold p
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg nn]
    exact le_mul_of_one_le_right nn bad
  let a (u : unitInterval) := level r (e.symm (p u))
  have ca : Continuous a := (level_cont cr).comp (e.symm.continuous.comp cp)
  have begin_lt : a 0 < 1 := by
    unfold a
    rw [start,e.symm_apply_apply]
    exact level_lt.mpr ⟨hz,h⟩
  have end_ge : 1 ≤ a 1 := by
    refine le_of_not_gt fun low => ?_
    have inside := (level_lt.mp low).1
    have b := bound _ (show e.symm (p 1) ∈ Metric.closedBall (0 : Plane) 1 from
      by simpa using inside.le)
    rw [e.apply_symm_apply] at b
    have high : 1 + M ≤ ‖p 1‖ := by simpa using lower 1
    linarith
  obtain ⟨u,hu⟩ := intermediate_value_univ 0 1 ca ⟨begin_lt.le,end_ge⟩
  obtain ⟨disk,side,alt⟩ := boundary (r:=r) (x:=e.symm (p u)) hu
  have b : ‖e (e.symm (p u))‖ ≤ 1 := by
    rcases disk.eq_or_lt with eq|lt
    · rw [rim _ eq side,eq]
    · exact (seam _ lt (alt.resolve_left lt.ne)).le
  rw [e.apply_symm_apply] at b
  have zero : u = 0 := by
    apply Subtype.ext
    change u.val = 0
    have nonpos : u.val * M ≤ 0 := by linarith [lower u]
    exact le_antisymm (le_of_mul_le_mul_right (by simpa using nonpos : u.val*M ≤ 0*M)
      positive) u.2.1
  rw [zero] at hu
  exact begin_lt.ne hu

/-- Join any point strictly to the right of the seam horizontally to
the right rim. Its image under f cannot meet the image of the left
boundary, and the endpoint has no preimage in the open left half. -/
private theorem separate (e f : Plane ≃ₜ Plane)
    (le : ∀ z : Plane, ‖z‖ = 1 → z.1 ≤ 0 → e z = z)
    (ri : ∀ z : Plane, ‖z‖ = 1 → 0 ≤ z.1 → f z = z)
    (meet : ∀ z : Plane, ‖z‖ ≤ 1 → z.1 = 0 → e z = f z)
    (ei : ∀ z : Plane, ‖z‖ < 1 → z.1 ≤ 0 → ‖e z‖ < 1)
    (fi : ∀ z : Plane, ‖z‖ < 1 → 0 ≤ z.1 → ‖f z‖ < 1)
    {x y : Plane} (hx : ‖x‖ ≤ 1) (lx : x.1 ≤ 0) (hy : ‖y‖ ≤ 1) (ry : 0 < y.1) :
    e x ≠ f y := by
  intro eq
  let A (v : Plane) := level Prod.fst (e.symm (f v))
  have avoid (v : Plane) (hv : ‖v‖ ≤ 1) (rv : 0 < v.1) : A v ≠ 1 := by
    intro h
    let z := e.symm (f v)
    have hze : e z = f v := e.apply_symm_apply _
    obtain ⟨disk,side,alt⟩ := boundary (r:=Prod.fst) (x:=z) h
    have ne : z ≠ v := fun hh => (not_le.mpr rv) (hh ▸ side)
    rcases alt with outer|axis
    · have fv : f v = z := hze.symm.trans (le _ outer side)
      rcases hv.eq_or_lt with h1|h1
      · exact ne (fv.symm.trans (ri _ h1 rv.le))
      · have lt := fi _ h1 rv.le
        rw [fv,outer] at lt
        exact lt_irrefl _ lt
    · exact ne (f.injective ((meet _ disk axis).symm.trans hze))
  have yb : |y.1| ≤ 1 ∧ |y.2| ≤ 1 := by
    simpa only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] using hy
  let p (u : unitInterval) : Plane := (max u.val y.1,y.2)
  have cp : Continuous p := (continuous_subtype_val.max continuous_const).prodMk
    continuous_const
  have right (u : unitInterval) : 0 < (p u).1 := ry.trans_le (le_max_right _ _)
  have disk (u : unitInterval) : ‖p u‖ ≤ 1 := by
    rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (right u)]
    exact ⟨max_le u.2.2 ((le_abs_self _).trans yb.1),yb.2⟩
  have start : p 0 = y := Prod.ext (max_eq_right ry.le) rfl
  have stop : ‖p 1‖ = 1 := by
    apply le_antisymm (disk 1)
    rw [Prod.norm_def,Real.norm_eq_abs,abs_of_pos (right 1)]
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have lo : (A ∘ p) 0 ≤ 1 := by
    rw [comp_apply,start]
    unfold A
    rw [← eq,e.symm_apply_apply]
    exact max_le hx (by linarith)
  have hi : 1 ≤ (A ∘ p) 1 := by
    refine le_of_not_gt fun h => ?_
    have i := level_lt.mp (show level Prod.fst (e.symm (f (p 1))) < 1 from h)
    have lt := ei _ i.1 i.2.le
    rw [e.apply_symm_apply,ri _ stop (right 1).le,stop] at lt
    exact lt_irrefl _ lt
  have c : Continuous (A ∘ p) := (level_cont continuous_fst).comp
    (e.symm.continuous.comp (f.continuous.comp cp))
  obtain ⟨u,h⟩ := intermediate_value_univ 0 1 c ⟨lo,hi⟩
  exact avoid _ (disk u) (right u) h

end HalfDisk

/-- Glue the restrictions along the diameter without assuming a priori
that either plane homeomorphism preserves the disk. -/
theorem half_glue (e f : Plane ≃ₜ Plane)
    (le : ∀ z : Plane, ‖z‖ = 1 → z.1 ≤ 0 → e z = z)
    (ri : ∀ z : Plane, ‖z‖ = 1 → 0 ≤ z.1 → f z = z)
    (meet : ∀ z : Plane, ‖z‖ ≤ 1 → z.1 = 0 → e z = f z)
    (inside : ∀ z : Plane, ‖z‖ < 1 → z.1 = 0 → ‖e z‖ < 1) :
    ∃ g : Disk → Disk, Continuous g ∧ Injective g ∧
      (∀ z : Disk, ‖z.val‖ = 1 → g z = z) ∧
      ∀ z : Disk, z.val.1 = 0 → (g z).val = e z.val := by
  have ei : ∀ z : Plane, ‖z‖ < 1 → z.1 ≤ 0 → ‖e z‖ < 1 :=
    HalfDisk.into_open e Prod.fst continuous_fst le inside
  have fi (z : Plane) (hz : ‖z‖ < 1) (hr : 0 ≤ z.1) : ‖f z‖ < 1 := by
    refine HalfDisk.into_open f (fun v => -v.1) continuous_fst.neg ?_ ?_ z hz
      (neg_nonpos.mpr hr)
    · exact fun v hv h => ri v hv (neg_nonpos.mp h)
    · intro v hv h
      have zero := neg_eq_zero.mp h
      rw [← meet _ hv.le zero]
      exact inside _ hv zero
  let g (z : Disk) : Plane := if z.val.1 ≤ 0 then e z.val else f z.val
  have cg : Continuous g := Continuous.if_le
    (e.continuous.comp continuous_subtype_val) (f.continuous.comp continuous_subtype_val)
    (continuous_fst.comp continuous_subtype_val) continuous_const (fun z => meet _ z.property)
  have fixed (z : Disk) (hz : ‖z.val‖ = 1) : g z = z.val := by
    unfold g
    split
    · exact le _ hz ‹_›
    · exact ri _ hz (le_of_not_ge ‹_›)
  have bound (z : Disk) : ‖g z‖ ≤ 1 := by
    rcases z.property.eq_or_lt with h|h
    · rw [fixed z h,h]
    · unfold g
      split
      · exact (ei _ h ‹_›).le
      · exact (fi _ h (le_of_not_ge ‹_›)).le
  have inj : Injective g := by
    intro z w eq
    unfold g at eq
    split at eq <;> split at eq
    · exact Subtype.ext (e.injective eq)
    · exact (HalfDisk.separate e f le ri meet ei fi z.property ‹_› w.property
        (lt_of_not_ge ‹_›) eq).elim
    · exact (HalfDisk.separate e f le ri meet ei fi w.property ‹_› z.property
        (lt_of_not_ge ‹_›) eq.symm).elim
    · exact Subtype.ext (f.injective eq)
  refine ⟨fun z => ⟨g z,bound z⟩,cg.subtype_mk _,fun _ _ h => inj (congrArg Subtype.val h),
    fun z h => Subtype.ext (fixed z h),fun z hz => ?_⟩
  exact if_pos hz.le

end GridGenus.Top.DiskStar


end
end

-- RimMotion
section


noncomputable section
open Set Topology Function
namespace GridGenus.Top.Schema
open Polygon
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Rim
open Rectangle Radial

/-- On the closed parameter interval only the two ends are identified. -/
def Same (x y : ℝ) : Prop := x = y ∨ (x = 1 ∧ y = 0) ∨ (y = 1 ∧ x = 0)

theorem fiber {r x y : ℝ} (hr : 0 < r) (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) :
    ray 1 0 r (r*x) = ray 1 0 r (r*y) ↔ Same x y := by
  rw [ray_eq (by decide) (by decide) (by decide) hr
    (mul_nonneg hr.le hx.1) (mul_le_of_le_one_right hr.le hx.2)
    (mul_nonneg hr.le hy.1) (mul_le_of_le_one_right hr.le hy.2)]
  have top (x : ℝ) : r*x = r ↔ x = 1 := by
    constructor
    · exact fun h => mul_left_cancel₀ hr.ne' (h.trans (mul_one r).symm)
    · intro h; rw [h,mul_one]
  simp [Same,top,mul_eq_zero,hr.ne',mul_right_inj' hr.ne']

def turn (f : ℝ → ℝ) (p : Box) : Plane :=
  ray 1 0 (radius p) (radius p * f p.1.val)

theorem turn_cont {f : ℝ → ℝ} (hf : Continuous f) : Continuous (turn f) := by
  have hr : Continuous radius := continuous_const.sub continuous_snd.subtype_val
  exact (ray_cont 1 0).comp (hr.prodMk (hr.mul (hf.comp continuous_fst.subtype_val)))

theorem turn_norm {f : ℝ → ℝ} (hf : MapsTo f (Icc (0:ℝ) 1) (Icc (0:ℝ) 1)) (p : Box) :
    ‖turn f p‖ = radius p :=
  ray_norm (by decide) 0 (rad_nn p) (mul_nonneg (rad_nn p) (hf p.1.property).1)
    (mul_le_of_le_one_right (rad_nn p) (hf p.1.property).2)

theorem turn_eq {f : ℝ → ℝ} (hf : MapsTo f (Icc (0:ℝ) 1) (Icc (0:ℝ) 1))
    (p q : Box) :
    turn f p = turn f q ↔ radius p = radius q ∧
      (radius p = 0 ∨ Same (f p.1.val) (f q.1.val)) := by
  have aux (h : radius p = radius q) :
      turn f p = turn f q ↔ radius p = 0 ∨ Same (f p.1.val) (f q.1.val) := by
    unfold turn
    rw [← h]
    rcases (rad_nn p).eq_or_lt with h0|h0
    · simp [← h0]
    · rw [or_iff_right h0.ne',fiber h0 (hf p.1.property) (hf q.1.property)]
  constructor
  · intro e
    have h : radius p = radius q := by rw [← turn_norm hf,← turn_norm hf q,e]
    exact ⟨h,(aux h).mp e⟩
  · exact fun e => (aux e.1).mpr e.2

/-- Descend a boundary map through square polar coordinates. Continuity
is required only after wrapping the parameter around the square. -/
theorem lift (f : ℝ → ℝ)
    (hf : MapsTo f (Icc 0 1) (Icc 0 1)) (cont : Continuous (turn f))
    (onto : ∀ y ∈ Icc (0:ℝ) 1, ∃ x ∈ Icc (0:ℝ) 1, Same (f x) y)
    (eq : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, Same x y ↔ Same (f x) (f y)) :
    ∃ e : Disk ≃ₜ Disk, (∀ z, ‖(e z).val‖ = ‖z.val‖) ∧
      ∀ (z : Disk) (x : ℝ), 0 ≤ x → x ≤ 1 → z.val = ray 1 0 1 x →
        (e z).val = ray 1 0 1 (f x) := by
  let U := {z : Plane | ‖z‖ ≤ 1}
  have hi : MapsTo (id : ℝ → ℝ) (Icc 0 1) (Icc 0 1) := fun _ h => h
  have pi (p : Box) : turn id p ∈ U := (openUp p).property
  have pf (p : Box) : turn f p ∈ U := (turn_norm hf p).le.trans (rad_le p)
  have si : U ⊆ range (turn id) := by
    intro z hz
    obtain ⟨p,hp⟩ := open_onto ⟨z,hz⟩
    exact ⟨p,congrArg Subtype.val hp⟩
  have sf : U ⊆ range (turn f) := by
    intro z hz
    obtain ⟨p,rfl⟩ := si hz
    obtain ⟨x,hx,e⟩ := onto _ p.1.property
    refine ⟨(⟨x,hx⟩,p.2),?_⟩
    change ray 1 0 (radius p) (radius p * f x) =
      ray 1 0 (radius p) (radius p * p.1.val)
    rcases (rad_nn p).eq_or_lt with h|h
    · simp [← h]
    · exact (fiber h (hf hx) p.1.property).mpr e
  have compat (p q : Box) : turn id p = turn id q ↔ turn f p = turn f q := by
    rw [turn_eq hi,turn_eq hf,id,id,eq _ p.1.property _ q.1.property]
  obtain ⟨e,he⟩ := fan_homeo_spec (turn id) (turn f) (turn_cont continuous_id) cont
    U U si sf (fun p => iff_of_true (pi p) (pf p)) (fun p q _ _ => compat p q)
  refine ⟨e,?_,?_⟩
  · intro z
    obtain ⟨p,rfl⟩ := open_onto z
    change ‖(e ⟨turn id p,pi p⟩).val‖ = ‖turn id p‖
    rw [he,turn_norm hf,turn_norm hi]
  · intro z x hx hy hz
    let p : Box := (⟨x,hx,hy⟩,0)
    have h : radius p = 1 := sub_zero _
    have ez : z = ⟨turn id p,pi p⟩ := by
      apply Subtype.ext
      rw [hz]
      change ray 1 0 1 x = ray 1 0 (radius p) (radius p * x)
      rw [h,one_mul]
    rw [ez]
    refine (he p (pi p)).trans ?_
    change ray 1 0 (radius p) (radius p * f x) = _
    rw [h,one_mul]

def shift (a x : ℝ) := if x+a ≤ 1 then x+a else x+a-1

theorem shift_turn (a : ℝ) : Continuous (turn (shift a)) := by
  have e : turn (shift a) = fun p : Box =>
      if p.1.val+a ≤ 1 then turn (fun t => t+a) p else turn (fun t => t+a-1) p := by
    funext p
    unfold turn shift
    split <;> rfl
  rw [e]
  apply Continuous.if_le (turn_cont (continuous_id.add continuous_const))
    (turn_cont ((continuous_id.add continuous_const).sub continuous_const))
    (continuous_fst.subtype_val.add continuous_const) continuous_const
  intro p h
  change p.1.val + a = 1 at h
  unfold turn
  simp only [Pi.add_apply, Pi.sub_apply,id_eq]
  rw [h,sub_self,mul_one,mul_zero,Radial.wrap _ (rad_nn p)]

theorem shift_bounds {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    MapsTo (shift a) (Icc 0 1) (Icc 0 1) := by
  rintro x ⟨l,r⟩
  unfold shift
  split <;> constructor <;> linarith

theorem shift_onto {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ∀ y ∈ Icc (0:ℝ) 1, ∃ x ∈ Icc (0:ℝ) 1, Same (shift a x) y := by
  rintro y ⟨lo,hi⟩
  by_cases h : a ≤ y
  · refine ⟨y-a,⟨by linarith,by linarith⟩,.inl ?_⟩
    rw [shift,sub_add_cancel,if_pos hi]
  refine ⟨y+1-a,⟨by linarith,by linarith⟩,?_⟩
  rw [shift,sub_add_cancel]
  split
  · exact .inr (.inl ⟨by linarith,by linarith⟩)
  · exact .inl (add_sub_cancel_right ..)

theorem shift_eq {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, Same x y ↔ Same (shift a x) (shift a y) := by
  rintro x ⟨lx,rx⟩ y ⟨ly,ry⟩
  unfold Same shift
  split_ifs <;> constructor <;> rintro (e | ⟨h,k⟩ | ⟨h,k⟩) <;>
    first | left; linarith | right; left; constructor <;> linarith |
      right; right; constructor <;> linarith

end Rim

/-- Translate the perimeter, with the two endpoint parameters identified. -/
theorem rim_shift (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ∃ e : Disk ≃ₜ Disk, (∀ z, ‖(e z).val‖ = ‖z.val‖) ∧
      ∀ (z : Disk) (t : ℝ), 0 ≤ t → t ≤ 1 → z.val = ray 1 0 1 t →
        (e z).val = ray 1 0 1 (if t+a ≤ 1 then t+a else t+a-1) :=
  Rim.lift (Rim.shift a) (Rim.shift_bounds ha ha') (Rim.shift_turn a)
    (Rim.shift_onto ha ha') (Rim.shift_eq ha ha')

namespace Rim

/-- Increasing, continuous real maps remembering two specified values.
The extension outside the given interval facilitates repeated splicing. -/
structure Piece (a b c d : ℝ) where
  ord : a < b
  f : ℝ → ℝ
  cont : Continuous f
  mono : StrictMono f
  left : f a = c
  right : f b = d

namespace Piece
variable {a b c d e g : ℝ}

def line (h : a < b) (k : c < d) : Piece a b c d where
  ord := h
  f x := c+(d-c)*((x-a)/(b-a))
  cont := by fun_prop
  mono := by
    intro x y xy
    exact add_lt_add_right (mul_lt_mul_of_pos_left
      ((div_lt_div_iff_of_pos_right (sub_pos.mpr h)).mpr (sub_lt_sub_right xy a))
        (sub_pos.mpr k)) c
  left := by simp
  right := by rw [div_self (sub_pos.mpr h).ne',mul_one,add_sub_cancel]

theorem line_at (h : a < b) (k : c < d) (u : ℝ) :
    (line h k).f (a+(b-a)*u) = c+(d-c)*u := by
  change c+(d-c)*((a+(b-a)*u-a)/(b-a)) = _
  rw [add_sub_cancel_left,mul_div_cancel_left₀ _ (sub_pos.mpr h).ne']

theorem line_zero (h : 0 < b) (k : 0 < d) (u : ℝ) :
    (line h k).f (b*u) = d*u := by
  simpa using line_at h k u

def join (p : Piece a b c d) (q : Piece b e d g) : Piece a e c g where
  ord := lt_trans p.ord q.ord
  f x := if x ≤ b then p.f x else q.f x
  cont := p.cont.if_le q.cont continuous_id continuous_const (fun x hx => by
    change x = b at hx
    rw [hx,p.right,q.left])
  mono := by
    intro x y xy
    dsimp only
    by_cases h : y ≤ b
    · rw [if_pos h,if_pos (xy.le.trans h)]
      exact p.mono xy
    rw [if_neg h]
    split
    · have lt := q.mono (lt_of_not_ge h)
      rw [← (p.right.trans q.left.symm)] at lt
      exact lt_of_le_of_lt (p.mono.monotone (by assumption)) lt
    · exact q.mono xy
  left := by rw [if_pos p.ord.le,p.left]
  right := by rw [if_neg (not_le.mpr q.ord),q.right]

theorem join_le (p : Piece a b c d) (q : Piece b e d g) {x : ℝ} (h : x ≤ b) :
    (join p q).f x = p.f x := if_pos h

theorem join_ge (p : Piece a b c d) (q : Piece b e d g) {x : ℝ} (h : b ≤ x) :
    (join p q).f x = q.f x := by
  rcases h.eq_or_lt with h|h
  · subst x
    rw [join_le _ _ le_rfl,p.right,q.left]
  · exact if_neg (not_le.mpr h)

theorem ascend (p : Piece 0 1 0 1) :
    ∃ e : Disk ≃ₜ Disk, (∀ z, ‖(e z).val‖ = ‖z.val‖) ∧
      ∀ (z : Disk) (x : ℝ), 0 ≤ x → x ≤ 1 → z.val = ray 1 0 1 x →
        (e z).val = ray 1 0 1 (p.f x) := by
  apply Rim.lift p.f _ (turn_cont p.cont)
  · intro y hy
    obtain ⟨x,hx,e⟩ := intermediate_value_Icc zero_le_one p.cont.continuousOn
      (show y ∈ Icc (p.f 0) (p.f 1) by rw [p.left,p.right]; exact hy)
    exact ⟨x,hx,.inl e⟩
  · intro x _ y _
    have z (x : ℝ) : p.f x = 0 ↔ x = 0 := by
      conv => lhs; rhs; rw [← p.left]
      exact p.mono.injective.eq_iff
    have o (x : ℝ) : p.f x = 1 ↔ x = 1 := by
      conv => lhs; rhs; rw [← p.right]
      exact p.mono.injective.eq_iff
    simp only [Same,p.mono.injective.eq_iff,z,o]
  · intro x hx
    exact ⟨p.left.ge.trans (p.mono.monotone hx.1),(p.mono.monotone hx.2).trans p.right.le⟩

end Piece
end Rim

open Rim.Piece

theorem rim_two (a b : ℝ) (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1) :
    ∃ e : Disk ≃ₜ Disk, (∀ z, ‖(e z).val‖ = ‖z.val‖) ∧
      (∀ (z : Disk) (u : ℝ), 0 ≤ u → u ≤ 1 → z.val = ray 1 0 1 (a*u) →
        (e z).val = ray 1 0 1 (b*u)) ∧
      (∀ (z : Disk) (u : ℝ), 0 ≤ u → u ≤ 1 → z.val = ray 1 0 1 (a+(1-a)*u) →
        (e z).val = ray 1 0 1 (b+(1-b)*u)) := by
  obtain ⟨e,n,h⟩ := (join (Rim.Piece.line ha hb) (Rim.Piece.line ha' hb')).ascend
  refine ⟨e,n,?_,?_⟩
  · intro z u hu hv hz
    have hi := mul_le_of_le_one_right ha.le hv
    rw [h z _ (mul_nonneg ha.le hu) (hi.trans ha'.le) hz,join_le _ _ hi,line_zero]
  · intro z u hu hv hz
    have lo : a ≤ a+(1-a)*u := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ha'.le) hu)
    have hi : a+(1-a)*u ≤ 1 := by nlinarith
    rw [h z _ (ha.le.trans lo) hi hz,join_ge _ _ lo,line_at]

theorem rim_three (a b c d : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hc : 0 < c) (hcd : c < d) (hd : d < 1) :
    ∃ e : Disk ≃ₜ Disk, (∀ z, ‖(e z).val‖ = ‖z.val‖) ∧
      (∀ (z : Disk) (u : ℝ), 0 ≤ u → u ≤ 1 → z.val = ray 1 0 1 (a*u) →
        (e z).val = ray 1 0 1 (c*u)) ∧
      (∀ (z : Disk) (u : ℝ), 0 ≤ u → u ≤ 1 → z.val = ray 1 0 1 (a+(b-a)*u) →
        (e z).val = ray 1 0 1 (c+(d-c)*u)) ∧
      (∀ (z : Disk) (u : ℝ), 0 ≤ u → u ≤ 1 → z.val = ray 1 0 1 (b+(1-b)*u) →
        (e z).val = ray 1 0 1 (d+(1-d)*u)) := by
  obtain ⟨e,n,h⟩ := (join (Rim.Piece.line ha hc) (join (Rim.Piece.line hab hcd) (Rim.Piece.line hb hd))).ascend
  refine ⟨e,n,?_,?_,?_⟩
  · intro z u hu hv hz
    have hi := mul_le_of_le_one_right ha.le hv
    rw [h z _ (mul_nonneg ha.le hu) (hi.trans (hab.trans hb).le) hz,join_le _ _ hi,line_zero]
  · intro z u hu hv hz
    have lo : a ≤ a+(b-a)*u := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hab.le) hu)
    have hi : a+(b-a)*u ≤ b := by nlinarith
    rw [h z _ (ha.le.trans lo) (hi.trans hb.le) hz,join_ge _ _ lo,join_le _ _ hi,line_at]
  · intro z u hu hv hz
    have lo : b ≤ b+(1-b)*u := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hb.le) hu)
    have hi : b+(1-b)*u ≤ 1 := by nlinarith
    rw [h z _ ((ha.trans hab).le.trans lo) hi hz,join_ge _ _ (hab.le.trans lo),
      join_ge _ _ lo,line_at]

theorem rim_four :
    ∃ e : Disk ≃ₜ Disk, (∀ z, ‖(e z).val‖ = ‖z.val‖) ∧
      (∀ (z : Disk) (u : ℝ), 0 ≤ u → u ≤ 1 → z.val = ray 1 0 1 (u/2) →
        (e z).val = ray 1 0 1 (u/4)) ∧
      (∀ (z : Disk) (u : ℝ), 0 ≤ u → u ≤ 1 → z.val = ray 1 0 1 (1/2+u/8) →
        (e z).val = ray 1 0 1 (1/4+u/4)) ∧
      (∀ (z : Disk) (u : ℝ), 0 ≤ u → u ≤ 1 → z.val = ray 1 0 1 (5/8+u/4) →
        (e z).val = ray 1 0 1 (1/2+u/4)) ∧
      (∀ (z : Disk) (u : ℝ), 0 ≤ u → u ≤ 1 → z.val = ray 1 0 1 (7/8+u/8) →
        (e z).val = ray 1 0 1 (3/4+u/4)) := by
  have a₁ : (0:ℝ) < 1/2 := by norm_num
  have a₂ : (1:ℝ)/2 < 5/8 := by norm_num
  have a₃ : (5:ℝ)/8 < 7/8 := by norm_num
  have a₄ : (7:ℝ)/8 < 1 := by norm_num
  have b₁ : (0:ℝ) < 1/4 := by norm_num
  have b₂ : (1:ℝ)/4 < 1/2 := by norm_num
  have b₃ : (1:ℝ)/2 < 3/4 := by norm_num
  have b₄ : (3:ℝ)/4 < 1 := by norm_num
  obtain ⟨e,n,h⟩ := (join (Rim.Piece.line a₁ b₁) (join (Rim.Piece.line a₂ b₂)
    (join (Rim.Piece.line a₃ b₃) (Rim.Piece.line a₄ b₄)))).ascend
  refine ⟨e,n,?_,?_,?_,?_⟩
  · intro z u hu hv hz
    rw [h z (u/2) (by linarith) (by linarith) hz,join_le _ _ (by linarith),
      show u/2 = (1/2)*u by ring,line_zero,show (1/4)*u = u/4 by ring]
  · intro z u hu hv hz
    rw [h z (1/2+u/8) (by linarith) (by linarith) hz,
      join_ge _ _ (by linarith),join_le _ _ (by linarith),
      show 1/2+u/8 = 1/2+(5/8-1/2)*u by ring,line_at]
    ring_nf
  · intro z u hu hv hz
    rw [h z (5/8+u/4) (by linarith) (by linarith) hz,
      join_ge _ _ (by linarith),join_ge _ _ (by linarith),join_le _ _ (by linarith),
      show 5/8+u/4 = 5/8+(7/8-5/8)*u by ring,line_at]
    ring_nf
  · intro z u hu hv hz
    rw [h z (7/8+u/8) (by linarith) (by linarith) hz,
      join_ge _ _ (by linarith),join_ge _ _ (by linarith),join_ge _ _ (by linarith),
      show 7/8+u/8 = 7/8+(1-7/8)*u by ring,line_at]
    ring_nf

end GridGenus.Top.Schema

end
end

-- RimEndpoints
section



/-! Normalize two distinct, ordered boundary points in the max-norm disk.
The homeomorphism preserves the radius everywhere, including at the origin. -/
noncomputable section
open Set Topology Function
namespace GridGenus.Top.DiskStar
open Polygon
set_option autoImplicit false
set_option maxHeartbeats 1100000

private theorem rim_parameter (z : Disk) (hz : ‖z.val‖ = 1) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z.val = ray 1 0 1 t := by
  obtain ⟨i,hi,t,a,b,e⟩ := ray_cover (n:=1) (by decide) z.val
  obtain rfl : i = 0 := by omega
  rw [hz] at b e
  exact ⟨t,a,b,e.symm⟩

private theorem rim_coords (t : ℝ) :
    ray 1 0 1 t = (min 1 (max (-1) (max (3-8*t) (8*t-7))),
      min 1 (max (-1) (max (1-8*t) (8*t-5)))) := by
  let u := 8*((↑(0%1:ℕ):ℝ)*1+t)/(↑(1:ℕ):ℝ)
  have hu : u = 8*t := by simp [u]
  change (min 1 (max (-1) (max (3*1-u) (u-7*1))),
    min 1 (max (-1) (max (1-u) (u-5*1)))) = _
  rw [hu,mul_one,mul_one,mul_one]

theorem endpoints_move (x y : Disk) (hx : ‖x.val‖ = 1) (hy : ‖y.val‖ = 1) (ne : x ≠ y) :
    ∃ e : Disk ≃ₜ Disk, (∀ z : Disk, ‖(e z).val‖ = ‖z.val‖) ∧
      (e x).val = ((0:ℝ),(1:ℝ)) ∧ (e y).val = ((0:ℝ),(-1:ℝ)) := by
  obtain ⟨s,hs,hs',xs⟩ := rim_parameter x hx
  obtain ⟨f,nf,act⟩ := Schema.rim_shift (1-s) (by linarith) (by linarith)
  have fx := act x s hs hs' xs
  rw [show s+(1-s) = 1 by ring,if_pos le_rfl,Radial.wrap 1 zero_le_one] at fx
  obtain ⟨t,ht,ht',fy⟩ := rim_parameter (f y) ((nf _).trans hy)
  have distinct : (f x).val ≠ (f y).val := fun h => ne (f.injective (Subtype.ext h))
  have lo : 0 < t := by
    refine lt_of_le_of_ne ht fun e => distinct ?_
    rw [fx,fy,← e]
  have hi : t < 1 := by
    refine lt_of_le_of_ne ht' fun e => distinct ?_
    rw [fx,fy,e,Radial.wrap 1 zero_le_one]
  obtain ⟨g,ng,first,-⟩ := Schema.rim_two t (1/2) lo hi (by norm_num) (by norm_num)
  have gx := first (f x) 0 le_rfl zero_le_one (by rw [mul_zero,fx])
  have gy := first (f y) 1 zero_le_one le_rfl (by rw [mul_one,fy])
  rw [mul_zero] at gx
  rw [mul_one] at gy
  obtain ⟨h,nh,turn⟩ := Schema.rim_shift (7/8) (by norm_num) (by norm_num)
  refine ⟨(f.trans g).trans h,?_,?_,?_⟩
  · intro z
    rw [Homeomorph.trans_apply,Homeomorph.trans_apply,nh,ng,nf]
  · have d := turn _ 0 le_rfl zero_le_one gx
    rw [Homeomorph.trans_apply,Homeomorph.trans_apply,d,rim_coords]
    norm_num [min_def,max_def]
  · have d := turn _ (1/2) (by norm_num) (by norm_num) gy
    rw [Homeomorph.trans_apply,Homeomorph.trans_apply,d,rim_coords]
    norm_num [min_def,max_def]

#print axioms endpoints_move
end GridGenus.Top.DiskStar
end

end

-- NoRetraction
section


noncomputable section
open Set Topology Function Filter
namespace GridGenus.Top.DiskStar
open Polygon
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace NoRetraction
open Periods

abbrev Punctured := {z : Plane // z ≠ 0}
abbrev Rim := {z : Plane // ‖z‖ = 1}

instance : CompactSpace Rim := by
  have e : {z : Plane | ‖z‖ = 1} = Metric.sphere (0:Plane) 1 := by
    ext z
    simp [Metric.mem_sphere]
  exact isCompact_iff_compactSpace.mp
    ((congrArg IsCompact e).mpr (isCompact_sphere _ _))

def incl (z : Rim) : Punctured :=
  ⟨z.val,norm_ne_zero_iff.mp (z.property.trans_ne one_ne_zero)⟩

def mark (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0

/-- A local increment measuring passage across the positive vertical ray.
It is defined on the punctured plane, with no radial normalization. -/
def jump (x y : Punctured) : ℝ :=
  if 0 < x.val.2 ∧ 0 < y.val.2 then mark y.val.1 - mark x.val.1 else 0

theorem local_jump : Local jump := by
  intro z
  have c₁ : Continuous fun x : Punctured => x.val.1 := continuous_subtype_val.fst
  have c₂ : Continuous fun x : Punctured => x.val.2 := continuous_subtype_val.snd
  rcases lt_trichotomy 0 z.val.2 with h|h|h
  · refine ⟨{x | 0 < x.val.2},isOpen_lt continuous_const c₂,h,
      fun x => mark x.val.1,fun x hx y hy => ?_⟩
    exact if_pos ⟨hx,hy⟩
  · have nx : z.val.1 ≠ 0 := fun k => z.property (Prod.ext k h.symm)
    rcases lt_or_gt_of_ne nx with n|n
    · refine ⟨{x | x.val.1 < 0},isOpen_lt c₁ continuous_const,n,
        fun _ => 0,fun x hx y hy => ?_⟩
      simp only [jump,mark,if_neg (not_le.mpr (show x.val.1 < 0 from hx)),
        if_neg (not_le.mpr (show y.val.1 < 0 from hy)),sub_self,ite_self]
    · refine ⟨{x | 0 < x.val.1},isOpen_lt continuous_const c₁,n,
        fun _ => 0,fun x hx y hy => ?_⟩
      simp only [jump,mark,if_pos (show 0 < x.val.1 from hx).le,
        if_pos (show 0 < y.val.1 from hy).le,sub_self,ite_self]
  · refine ⟨{x | x.val.2 < 0},isOpen_lt c₂ continuous_const,h,
      fun _ => 0,fun x hx y _ => ?_⟩
    rw [jump,if_neg (fun k => (not_lt_of_gt (show x.val.2 < 0 from hx)) k.1),sub_self]

def coord (t : unitInterval) : ℝ := 2*t.val - 1

theorem bound (t : unitInterval) : |coord t| ≤ 1 := by
  unfold coord
  exact abs_le.mpr ⟨by linarith [t.2.1],by linarith [t.2.2]⟩

def horiz (s : ℝ) (h : |s| = 1) (t : unitInterval) : Rim :=
  ⟨(coord t,s),by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,h,max_eq_right (bound t)]⟩

def vert (s : ℝ) (h : |s| = 1) (t : unitInterval) : Rim :=
  ⟨(s,coord t),by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,h,max_eq_left (bound t)]⟩

theorem c_horiz (s : ℝ) (h : |s| = 1) : Continuous (horiz s h) := by
  apply Continuous.subtype_mk
  unfold coord
  fun_prop

theorem c_vert (s : ℝ) (h : |s| = 1) : Continuous (vert s h) := by
  apply Continuous.subtype_mk
  unfold coord
  fun_prop

/-- The top edge has increment one from left to right. The other
three edges have increment zero, so a single primitive is impossible. -/
theorem nonexact : ¬Exact jump incl := by
  rintro ⟨v,hv⟩
  have evaluate (a : unitInterval → Rim) (ca : Continuous a) (g : unitInterval → ℝ)
      (e : ∀ x y, jump (incl (a x)) (incl (a y)) = g y - g x) :
      v (a 1) - v (a 0) = g 1 - g 0 := by
    have hg : Pr jump (incl ∘ a) g := fun x => Eventually.of_forall (e x)
    exact (hv.comp ca).diff hg 0 1
  have pos : |(1:ℝ)| = 1 := abs_one
  have neg : |(-1:ℝ)| = 1 := by norm_num
  have top := evaluate _ (c_horiz 1 pos) (fun t => mark (coord t))
    (fun x y => if_pos ⟨one_pos,one_pos⟩)
  have bottom := evaluate _ (c_horiz (-1) neg) (fun _ => 0) (by
    intro x y
    simp [jump,incl,horiz])
  have upright (s : ℝ) (hs : |s| = 1) := evaluate _ (c_vert s hs) (fun _ => 0) (by
    intro x y
    simp [jump,incl,vert])
  have corner (s : ℝ) (hs : |s| = 1) :
      horiz s hs 1 = vert 1 pos (if s = 1 then 1 else 0) ∧
      horiz s hs 0 = vert (-1) neg (if s = 1 then 1 else 0) := by
    rcases eq_or_eq_neg_of_abs_eq (hs.trans pos.symm) with rfl|rfl <;>
      constructor <;> apply Subtype.ext <;> norm_num [horiz,vert,coord]
  rw [(corner 1 pos).1,(corner 1 pos).2] at top
  rw [(corner (-1) neg).1,(corner (-1) neg).2] at bottom
  norm_num [mark,coord] at top bottom
  linarith [upright 1 pos,upright (-1) neg]

def radial (u : unitInterval) (z : Rim) : Disk :=
  ⟨u.val • z.val,by
    rw [norm_smul,z.property,mul_one,Real.norm_of_nonneg u.property.1]
    exact u.property.2⟩

theorem radial_cont : Continuous (uncurry radial) := by
  exact (continuous_fst.subtype_val.smul continuous_snd.subtype_val).subtype_mk _

/-- Missing an interior point makes the boundary loop null-homotopic in
the punctured plane. Pull the primitive through both explicit homotopies. -/
theorem missing (f : Disk → Plane) (cf : Continuous f)
    (fixed : ∀ z : Disk, ‖z.val‖ = 1 → f z = z.val)
    (y : Plane) (hy : ‖y‖ < 1) (avoid : ∀ z, f z ≠ y) : False := by
  let H : unitInterval → Rim → Punctured :=
    fun u z => ⟨f (radial u z) - y,sub_ne_zero.mpr (avoid _)⟩
  have ch : Continuous (uncurry H) :=
    ((cf.comp radial_cont).sub continuous_const).subtype_mk _
  have base : Exact jump (H 0) := by
    refine ⟨fun _ => 0,fun x => Eventually.of_forall fun w => ?_⟩
    have e : H 0 x = H 0 w := by
      apply Subtype.ext
      change f (radial 0 x) - y = f (radial 0 w) - y
      have h : radial 0 x = radial 0 w := by
        apply Subtype.ext
        simp [radial]
      rw [h]
    rw [e,local_jump.diag,sub_self]
  have top := homotopy local_jump H ch 0 1 base
  have away (u : unitInterval) (z : Rim) : z.val - u.val • y ≠ 0 := by
    refine sub_ne_zero.mpr (fun h => ?_)
    have small : ‖u.val • y‖ < 1 := by
      rw [norm_smul,Real.norm_of_nonneg u.property.1]
      exact (mul_le_of_le_one_left (norm_nonneg y) u.property.2).trans_lt hy
    exact small.ne ((congrArg norm h.symm).trans z.property)
  let K : unitInterval → Rim → Punctured :=
    fun u z => ⟨z.val - u.val • y,away u z⟩
  have ck : Continuous (uncurry K) :=
    (continuous_snd.subtype_val.sub
      (continuous_fst.subtype_val.smul continuous_const)).subtype_mk _
  have edge : H 1 = K 1 := by
    funext z
    apply Subtype.ext
    change f (radial 1 z) - y = z.val - (1:ℝ) • y
    have e : (radial 1 z).val = z.val := one_smul ℝ _
    rw [fixed _ (by rw [e,z.property]),e,one_smul]
  have rim : K 0 = incl := by
    funext z
    apply Subtype.ext
    change z.val - (0:ℝ) • y = z.val
    rw [zero_smul,sub_zero]
  rw [edge] at top
  have bad := homotopy local_jump K ck 1 0 top
  rw [rim] at bad
  exact nonexact bad

end NoRetraction

/-- A continuous map of the closed square disk into the plane fixing
its boundary pointwise covers the entire closed disk. Its image may
also contain points outside the disk. -/
theorem fixed_disk_onto (f : Disk → Plane) (cf : Continuous f)
    (fixed : ∀ z : Disk, ‖z.val‖ = 1 → f z = z.val)
    (y : Plane) (hy : ‖y‖ ≤ 1) : ∃ z, f z = y := by
  rcases hy.eq_or_lt with e|e
  · exact ⟨⟨y,hy⟩,fixed _ e⟩
  · by_contra h
    exact NoRetraction.missing f cf fixed y e (fun z hz => h ⟨z,hz⟩)

end GridGenus.Top.DiskStar

end
end

-- Angle
section



noncomputable section
open Set Topology Function
namespace GridGenus.Top.DiskStar
open Polygon
set_option autoImplicit false
set_option maxHeartbeats 1000000

private def baseDirection (t : unitInterval) : Disk :=
  ⟨ray 1 0 1 t.val,
    (ray_norm (by decide) _ zero_le_one t.property.1 t.property.2).le⟩

private theorem base_norm (t : unitInterval) : ‖(baseDirection t).val‖ = 1 :=
  ray_norm (by decide) _ zero_le_one t.property.1 t.property.2

private theorem base_onto (z : Plane) (hz : ‖z‖ = 1) :
    ∃ t, (baseDirection t).val = z := by
  obtain ⟨i,hi,t,ht,ht',e⟩ := ray_cover (by decide : 0 < 1) z
  have h : i = 0 := by omega
  rw [h,hz] at e
  exact ⟨⟨t,ht,ht'.trans hz.le⟩,e⟩

/-- Parameterize the unit square starting from an arbitrary boundary point.
The endpoints of the parameter interval are the only double fiber. -/
theorem angle_exists (p : Plane) (hp : ‖p‖ = 1) :
    ∃ d : unitInterval → Plane, Continuous d ∧ (∀ t, ‖d t‖ = 1) ∧
      d 0 = p ∧ d 1 = p ∧ (∀ z : Plane, ‖z‖ = 1 → ∃ t, d t = z) ∧
      ∀ s t, d s = d t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  obtain ⟨a,ha⟩ := base_onto p hp
  obtain ⟨e,n,h⟩ := Schema.rim_shift a.val a.property.1 a.property.2
  let d := fun u => (e (baseDirection u)).val
  have c : Continuous baseDirection :=
    ((ray_cont 1 0).comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _
  have start : d 0 = p := by
    have hh := h (baseDirection 0) 0 le_rfl zero_le_one rfl
    rw [zero_add,if_pos a.property.2] at hh
    exact hh.trans ha
  have wrap : baseDirection 1 = baseDirection 0 := Subtype.ext (Radial.wrap 1 zero_le_one)
  refine ⟨d,continuous_subtype_val.comp (e.continuous.comp c),
    fun t => (n _).trans (base_norm t),start,?_,?_,?_⟩
  · unfold d
    rw [wrap]
    exact start
  · intro z hz
    let w : Disk := ⟨z,hz.le⟩
    have hw : ‖(e.symm w).val‖ = 1 := by
      rw [← n,e.apply_symm_apply]
      exact hz
    obtain ⟨t,ht⟩ := base_onto _ hw
    have v : baseDirection t = e.symm w := Subtype.ext ht
    exact ⟨t,congrArg Subtype.val (e.apply_eq_iff_eq_symm_apply.mpr v)⟩
  · intro s t eq
    have edge := e.injective (Subtype.ext (show (e (baseDirection s)).val =
      (e (baseDirection t)).val from eq))
    have same := (Schema.Rim.fiber one_pos s.property t.property).mp
      (by rw [one_mul,one_mul]; exact congrArg Subtype.val edge)
    rcases same with h|⟨h,k⟩|⟨h,k⟩
    · exact .inl (Subtype.ext h)
    · exact .inr (.inr ⟨Subtype.ext h,Subtype.ext k⟩)
    · exact .inr (.inl ⟨Subtype.ext k,Subtype.ext h⟩)

/-- A continuous direction avoiding the seam has a continuous angle.
There is no a priori continuity assumption on the selected representatives. -/
theorem angle_cont {d : unitInterval → Plane} (hd : Continuous d)
    (fib : ∀ s t, d s = d t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0))
    {X : Type} [TopologicalSpace X] (f : X → unitInterval) (cf : Continuous (d ∘ f))
    (off : ∀ x, d (f x) ≠ d 0) (off' : ∀ x, d (f x) ≠ d 1) : Continuous f := by
  rw [continuous_iff_isClosed]
  intro A hA
  have e : f ⁻¹' A = (d ∘ f) ⁻¹' (d '' A) := by
    ext x
    refine ⟨fun h => ⟨f x,h,rfl⟩,?_⟩
    rintro ⟨t,ht,h⟩
    rcases fib (f x) t h.symm with u|⟨u,_⟩|⟨u,_⟩
    · exact show f x ∈ A from u.symm ▸ ht
    · exact (off x (congrArg d u)).elim
    · exact (off' x (congrArg d u)).elim
  rw [e]
  exact (hd.isClosedMap A hA).preimage cf

/-- The component of the allowed angles containing all selected values.
Both ends of the full parameter interval are forbidden, even for a single spoke. -/
private theorem gap {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    (f : X → unitInterval) (cf : Continuous f) (x : X) (E : Set unitInterval)
    (cl : IsClosed E) (zero : 0 ∈ E) (one : 1 ∈ E) (off : ∀ y, f y ∉ E) :
    ∃ l r : unitInterval, l < r ∧ (∀ y, f y ∈ Ioo l r) ∧ ∀ z ∈ Ioo l r, z ∉ E := by
  obtain ⟨l,⟨hl,lo⟩,ml⟩ := (cl.inter (isClosed_Iic (a:=f x))).isCompact.exists_isGreatest
    ⟨0,zero,(f x).property.1⟩
  obtain ⟨r,⟨hr,hi⟩,mr⟩ := (cl.inter (isClosed_Ici (a:=f x))).isCompact.exists_isLeast
    ⟨1,one,(f x).property.2⟩
  change l ≤ f x at lo
  change f x ≤ r at hi
  have h (y : X) : f y ∈ Ioo l r := by
    constructor
    · by_contra! e
      obtain ⟨z,hz⟩ := intermediate_value_univ y x cf (show l ∈ Icc _ _ from ⟨e,lo⟩)
      exact off z (hz.symm ▸ hl)
    · by_contra! e
      obtain ⟨z,hz⟩ := intermediate_value_univ x y cf (show r ∈ Icc _ _ from ⟨hi,e⟩)
      exact off z (hz.symm ▸ hr)
  refine ⟨l,r,(h x).1.trans (h x).2,h,?_⟩
  rintro z ⟨a,b⟩ ez
  rcases le_total z (f x) with e|e
  · exact (not_le_of_gt a) (ml ⟨ez,e⟩)
  · exact (not_le_of_gt b) (mr ⟨ez,e⟩)

private theorem parameter {l r : unitInterval} (h : l < r) :
    ∃ g : unitInterval → unitInterval, Continuous g ∧ StrictMono g ∧ g 0 = l ∧ g 1 = r := by
  have pos : 0 < r.val - l.val := sub_pos.mpr h
  let g := fun t : unitInterval =>
    (⟨l.val+(r.val-l.val)*t.val,add_nonneg l.property.1 (mul_nonneg pos.le t.property.1),
      by linarith [mul_le_of_le_one_right pos.le t.property.2,r.property.2]⟩ : unitInterval)
  refine ⟨g,?_,?_,?_,?_⟩
  · exact (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _
  · intro a b lt
    exact add_lt_add_right (mul_lt_mul_of_pos_left (show a.val < b.val from lt) pos) _
  · exact Subtype.ext (by dsimp [g]; ring)
  · exact Subtype.ext (by dsimp [g]; ring)

private theorem slice (d : unitInterval → Plane) (hd : Continuous d)
    (unit : ∀ s, ‖d s‖ = 1) (onto : ∀ z : Plane, ‖z‖ = 1 → ∃ t, d t = z)
    (fib : ∀ s t, d s = d t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0))
    {l r : unitInterval} (h : l < r) :
    ∃ e : unitInterval → Plane, Continuous e ∧ (∀ t, ‖e t‖ = 1) ∧
      (∀ s t, e s = e t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) ∧
      (∃ B : Set Plane, IsClosed B ∧ (∀ z : Plane, ‖z‖ = 1 → z ∈ range e ∨ z ∈ B) ∧
        ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → e t ∉ B) ∧
      (∀ t : unitInterval, t ≠ 0 → t ≠ 1 → ∃ x ∈ Ioo l r, e t = d x) ∧
      ∀ x ∈ Ioo l r, ∃ t : unitInterval, t ≠ 0 ∧ t ≠ 1 ∧ e t = d x := by
  obtain ⟨g,cg,mono,lg,rg⟩ := parameter h
  have left {t : unitInterval} (ht : g t = 0) : t = 0 :=
    le_antisymm (mono.le_iff_le.mp (ht.le.trans (g 0).property.1)) t.property.1
  have right {t : unitInterval} (ht : g t = 1) : t = 1 :=
    le_antisymm t.property.2 (mono.le_iff_le.mp ((g 1).property.2.trans ht.ge))
  have inner (t : unitInterval) (a : t ≠ 0) (b : t ≠ 1) : g t ∈ Ioo l r := by
    rw [← lg,← rg]
    exact ⟨mono (lt_of_le_of_ne t.property.1 a.symm),mono (lt_of_le_of_ne t.property.2 b)⟩
  have take (x : unitInterval) (hx : x ∈ Ioo l r) :
      ∃ t : unitInterval, t ≠ 0 ∧ t ≠ 1 ∧ (d ∘ g) t = d x := by
    obtain ⟨t,ht⟩ := intermediate_value_univ 0 1 cg
      (show x ∈ Icc (g 0) (g 1) by rw [lg,rg]; exact ⟨hx.1.le,hx.2.le⟩)
    refine ⟨t,?_,?_,congrArg d ht⟩
    · rintro rfl
      exact hx.1.ne (lg.symm.trans ht)
    · rintro rfl
      exact hx.2.ne (ht.symm.trans rg)
  refine ⟨d ∘ g,hd.comp cg,fun t => unit _,?_,?_,
    fun t a b => ⟨g t,inner t a b,rfl⟩,take⟩
  · intro s t eq
    rcases fib _ _ eq with q | ⟨a,b⟩ | ⟨a,b⟩
    · exact .inl (mono.injective q)
    · exact .inr (.inl ⟨left a,right b⟩)
    · exact .inr (.inr ⟨right a,left b⟩)
  · refine ⟨d '' (Ioo l r)ᶜ,hd.isClosedMap _ isOpen_Ioo.isClosed_compl,?_,?_⟩
    · intro z hz
      obtain ⟨x,rfl⟩ := onto z hz
      by_cases hx : x ∈ Ioo l r
      · obtain ⟨t,_,_,e⟩ := take x hx
        exact .inl ⟨t,e⟩
      · exact .inr ⟨x,hx,rfl⟩
    · rintro t a b ⟨x,hx,e⟩
      rcases fib (g t) x e.symm with q | ⟨u,_⟩ | ⟨u,_⟩
      · exact hx (q ▸ inner t a b)
      · exact a (left u)
      · exact b (right u)

/-- The directions of a punctured arm disjoint from the specified spokes
stay in a single open sector. Its closed complementary set is supplied for
pasting an extension by the identity. A one-spoke sector may wrap fully. -/
theorem angle_sector {a : unitInterval → Disk} (ca : Continuous a)
    (nz : ∀ u : unitInterval, u ≠ 0 → (a u).val ≠ 0)
    {E : Set Plane} (fin : E.Finite) (ne : E.Nonempty) (unit : ∀ p ∈ E, ‖p‖ = 1)
    (off : ∀ u : unitInterval, u ≠ 0 → ∀ p ∈ E, (a u).val ∉ range (spoke p)) :
    ∃ d : unitInterval → Plane, Continuous d ∧ (∀ t, ‖d t‖ = 1) ∧
      (∀ s t, d s = d t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) ∧
      (∃ B : Set Plane, IsClosed B ∧ (∀ z : Plane, ‖z‖ = 1 → z ∈ range d ∨ z ∈ B) ∧
        ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → d t ∉ B) ∧
      (∀ t : unitInterval, t ≠ 0 → t ≠ 1 → d t ∉ E) ∧
      ∀ u : unitInterval, u ≠ 0 → ∃ t : unitInterval, t ≠ 0 ∧ t ≠ 1 ∧
        (a u).val = ‖(a u).val‖ • d t := by
  obtain ⟨p,hp⟩ := ne
  obtain ⟨d,hd,nd,h0,h1,onto,fib⟩ := angle_exists p (unit p hp)
  let U := Ioc (0:ℝ) 1
  haveI : PreconnectedSpace U :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioc
  let i := fun x : U => (⟨x.val,x.property.1.le,x.property.2⟩ : unitInterval)
  have ci : Continuous i := continuous_subtype_val.subtype_mk _
  have ni (x : U) : i x ≠ 0 :=
    ne_of_gt (show 0 < i x from x.property.1)
  let w := fun x => (a (i x)).val
  let v := fun x => ‖w x‖⁻¹ • w x
  have cw : Continuous w := continuous_subtype_val.comp (ca.comp ci)
  have pos (x : U) : 0 < ‖w x‖ := norm_pos_iff.mpr (nz (i x) (ni x))
  have cv : Continuous v := (cw.norm.inv₀ (fun x => (pos x).ne')).smul cw
  have nv (x : U) : ‖v x‖ = 1 := by
    unfold v
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (pos x)).le,inv_mul_cancel₀ (pos x).ne']
  have scale (x : U) : ‖w x‖ • v x = w x := smul_inv_smul₀ (pos x).ne' _
  have safe (x : U) : v x ∉ E := fun h =>
    off _ (ni x) _ h ⟨⟨‖w x‖,(pos x).le,(a (i x)).property⟩,scale x⟩
  choose f hf using fun x => onto (v x) (nv x)
  have cf : Continuous f := angle_cont hd fib f
    (by rw [show d ∘ f = v from funext hf]; exact cv)
    (fun x eq => safe x (by rw [← hf x,eq,h0]; exact hp))
    (fun x eq => safe x (by rw [← hf x,eq,h1]; exact hp))
  obtain ⟨l,r,lt,in_gap,avoid⟩ := gap f cf ⟨1,zero_lt_one,le_rfl⟩ (d ⁻¹' E)
    (fin.isClosed.preimage hd) (show d 0 ∈ E by rw [h0]; exact hp)
    (show d 1 ∈ E by rw [h1]; exact hp)
    (fun x => show d (f x) ∉ E by rw [hf]; exact safe x)
  obtain ⟨e,ce,ue,ie,B,inside,realize⟩ := slice d hd nd onto fib lt
  refine ⟨e,ce,ue,ie,B,?_,?_⟩
  · intro t lo hi
    obtain ⟨x,hx,h⟩ := inside t lo hi
    rw [h]
    exact avoid x hx
  · intro u hu
    have posu : 0 < u := lt_of_le_of_ne u.property.1 hu.symm
    let x : U := ⟨u.val,posu,u.property.2⟩
    obtain ⟨t,lo,hi,h⟩ := realize (f x) (in_gap x)
    refine ⟨t,lo,hi,?_⟩
    rw [h,hf]
    exact (scale x).symm

end GridGenus.Top.DiskStar

end
end

-- Cone
section


noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace DiskStar
open Polygon
open scoped Classical

abbrev Cone := {q : ℝ × ℝ // 0 ≤ q.2 ∧ q.2 ≤ q.1 ∧ q.1 ≤ 1}

namespace Cone
instance : CompactSpace Cone := by
  let K : Set (ℝ × ℝ) := {q | 0 ≤ q.2 ∧ q.2 ≤ q.1 ∧ q.1 ≤ 1}
  have hc : IsClosed K := (isClosed_le continuous_const continuous_snd).inter
    ((isClosed_le continuous_snd continuous_fst).inter (isClosed_le continuous_fst continuous_const))
  have sub : K ⊆ (Icc (0:ℝ) 1) ×ˢ Icc (0:ℝ) 1 := fun _ h =>
    ⟨⟨h.1.trans h.2.1,h.2.2⟩,⟨h.1,h.2.1.trans h.2.2⟩⟩
  exact isCompact_iff_compactSpace.mp ((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hc sub)

def border (q : Cone) : Prop := q.val.2 = 0 ∨ q.val.2 = q.val.1 ∨ q.val.1 = 1

def point (r t : unitInterval) : Cone := ⟨(r.val,r.val*t.val),
  mul_nonneg r.2.1 t.2.1, mul_le_of_le_one_right r.2.1 t.2.2, r.2.2⟩

def radius (q : Cone) : unitInterval := ⟨q.val.1,q.2.1.trans q.2.2.1,q.2.2.2⟩

def angle (q : Cone) : unitInterval := ⟨q.val.2/q.val.1,by
  have hp : 0 ≤ q.val.1 := (radius q).2.1
  refine ⟨div_nonneg q.2.1 hp,?_⟩
  rcases hp.eq_or_lt with e|e
  · simp [← e]
  exact (div_le_one e).mpr q.2.2.1⟩

variable (d : unitInterval → Plane) (hd : ∀ t, ‖d t‖ = 1)

def project (d : unitInterval → Plane) (hd : ∀ t, ‖d t‖ = 1) (q : Cone) : Disk :=
  ⟨q.val.1 • d (angle q),by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ q.val.1 from (radius q).2.1),
      hd,mul_one]
    exact q.2.2.2⟩

theorem norm_project (q : Cone) : ‖(project d hd q).val‖ = q.val.1 := by
  change ‖q.val.1 • d (angle q)‖ = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ q.val.1 from (radius q).2.1),
    hd,mul_one]

theorem at_zero (q : Cone) (h : q.val.1 = 0) : (project d hd q).val = 0 := by
  rw [← norm_eq_zero,norm_project,h]

theorem project_point (r t : unitInterval) : (project d hd (point r t)).val = r.val • d t := by
  by_cases h : r.val = 0
  · rw [at_zero _ _ _ h,h,zero_smul]
  have e : angle (point r t) = t := Subtype.ext (mul_div_cancel_left₀ _ h)
  change r.val • d (angle (point r t)) = _
  rw [e]
end Cone

end DiskStar

namespace DiskStar
open Polygon
open scoped Classical

namespace Cone
variable (d : unitInterval → Plane) (hd : ∀ t, ‖d t‖ = 1)

theorem restore (q : Cone) : point (radius q) (angle q) = q := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change q.val.1 * (q.val.2/q.val.1) = q.val.2
  by_cases h : q.val.1 = 0
  · rw [h,zero_mul]
    exact q.2.1.antisymm (q.2.2.1.trans_eq h)
  exact mul_div_cancel₀ _ h

theorem cont (cd : Continuous d) : Continuous (project d hd) := by
  let f : unitInterval × unitInterval → Cone := fun u => point u.1 u.2
  have cf : Continuous f :=
    ((continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have sf : Surjective f := fun q => ⟨(radius q,angle q),restore q⟩
  rw [(cf.isClosedMap.isQuotientMap cf sf).continuous_iff]
  apply continuous_induced_rng.mpr
  exact ((continuous_subtype_val.comp continuous_fst).smul (cd.comp continuous_snd)).congr
    (fun q => (project_point d hd q.1 q.2).symm)

theorem angle_border (q : Cone) (e : angle q = 0 ∨ angle q = 1) : q.border := by
  have h := restore q
  rcases e with e|e
  · left
    calc
      _ = (point (radius q) (angle q)).val.2 := by rw [h]
      _ = 0 := by rw [e]; exact mul_zero _
  · right; left
    calc
      _ = (point (radius q) (angle q)).val.2 := by rw [h]
      _ = _ := by rw [e]; exact mul_one _

theorem fiber (fib : ∀ s t, d s = d t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0))
    (q w : Cone) (h : project d hd q = project d hd w) :
    q = w ∨ q.border ∧ w.border := by
  have r : q.val.1 = w.val.1 := by rw [← norm_project d hd,← norm_project d hd w,h]
  by_cases z : w.val.1 = 0
  · left
    apply Subtype.ext
    exact Prod.ext r (by linarith [q.2.1,q.2.2.1,w.2.1,w.2.2.1])
  have he : q.val.1 • d (angle q) = w.val.1 • d (angle w) := congrArg Subtype.val h
  rw [r] at he
  have j : d (angle q) = d (angle w) := by
    rw [← inv_smul_smul₀ z (d (angle q)),he,inv_smul_smul₀ z]
  rcases fib _ _ j with e|⟨a,b⟩|⟨a,b⟩
  · left
    have r' : radius q = radius w := Subtype.ext r
    exact (restore q).symm.trans (by rw [r',e,restore])
  · exact .inr ⟨angle_border _ (.inl a),angle_border _ (.inr b)⟩
  · exact .inr ⟨angle_border _ (.inr a),angle_border _ (.inl b)⟩
end Cone

end DiskStar

end GridGenus.Top


end
end

-- SectorExtend
section


/-!
Extend a boundary-fixed homeomorphism of a closed sector to the whole
disk. The two endpoint rays may coincide. The complement is kept fixed,
as are all specified rays outside the open angular interval.
-/
noncomputable section
open Set Topology Function
namespace GridGenus.Top.DiskStar
open Polygon
set_option autoImplicit false
set_option maxHeartbeats 1800000

private theorem same_fibers {X : Type} [TopologicalSpace X] [CompactSpace X]
    {p q : X → Disk} (cp : Continuous p) (cq : Continuous q)
    (sp : Surjective p) (sq : Surjective q)
    (fiber : ∀ x y, p x = p y ↔ q x = q y) :
    ∃ e : Disk ≃ₜ Disk, ∀ x, e (p x) = q x := by
  choose j hj using (fun z => sp z)
  let f := q ∘ j
  have eq (x : X) : f (p x) = q x := (fiber _ x).mp (hj (p x))
  have cf : Continuous f :=
    (cp.isClosedMap.isQuotientMap cp sp).continuous_iff.mpr (by
      rw [show f ∘ p = q from funext eq]
      exact cq)
  have bij : Bijective f := by
    constructor
    · intro x y h
      exact (hj x).symm.trans (((fiber _ _).mpr h).trans (hj y))
    · intro y
      obtain ⟨x,rfl⟩ := sq y
      exact ⟨p x,eq x⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective f bij) cf,eq⟩

/-- Quotient pasting with one moving piece. All repeated parameters in
    that piece and all contacts with the second piece must be fixed. -/
private theorem paste_fixed {X Y : Type} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] {p : X → Disk} {r : Y → Disk}
    (cp : Continuous p) (cr : Continuous r)
    (cover : ∀ z, (∃ x, p x = z) ∨ ∃ y, r y = z)
    (h : X ≃ₜ X)
    (within : ∀ x y, p x = p y → x = y ∨ h x = x ∧ h y = y)
    (across : ∀ x y, p x = r y → h x = x) :
    ∃ e : Disk ≃ₜ Disk, (∀ x, e (p x) = p (h x)) ∧ ∀ y, e (r y) = r y := by
  have sp : Surjective (Sum.elim p r) := by
    intro z
    rcases cover z with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact ⟨Sum.inl x,rfl⟩
    · exact ⟨Sum.inr y,rfl⟩
  have sq : Surjective (Sum.elim (p ∘ h) r) := by
    intro z
    rcases cover z with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact ⟨Sum.inl (h.symm x),congrArg p (h.apply_symm_apply x)⟩
    · exact ⟨Sum.inr y,rfl⟩
  have cross (x : X) (y : Y) : p x = r y ↔ p (h x) = r y := by
    constructor
    · intro k
      rwa [across x y k]
    · intro k
      rwa [h.injective (across (h x) y k)] at k
  have inside (x y : X) : p x = p y ↔ p (h x) = p (h y) := by
    constructor
    · intro k
      rcases within _ _ k with rfl|⟨u,v⟩
      · rfl
      · rwa [u,v]
    · intro k
      rcases within _ _ k with e|⟨u,v⟩
      · rw [h.injective e]
      · rwa [h.injective u,h.injective v] at k
  have eq : ∀ x y, Sum.elim p r x = Sum.elim p r y ↔
      Sum.elim (p ∘ h) r x = Sum.elim (p ∘ h) r y := by
    rintro (x|x) (y|y)
    · exact inside _ _
    · exact cross _ _
    · exact eq_comm.trans ((cross y x).trans eq_comm)
    · rfl
  obtain ⟨e,he⟩ := same_fibers (cp.sumElim cr) ((cp.comp h.continuous).sumElim cr) sp sq eq
  exact ⟨e,fun x => he (.inl x),fun y => he (.inr y)⟩

private def sectorOutside (B : Set Plane) := {p : Plane | ‖p‖ = 1 ∧ p ∈ B}

private theorem compact_outside {B : Set Plane} (hb : IsClosed B) :
    CompactSpace (sectorOutside B) := by
  have e : sectorOutside B = Metric.sphere (0 : Plane) 1 ∩ B := by
    ext p
    simp [sectorOutside,Metric.mem_sphere]
  apply isCompact_iff_compactSpace.mp
  rw [e]
  exact (isCompact_sphere _ _).inter_right hb

private def stay {B : Set Plane} (x : unitInterval × ↥(sectorOutside B)) : Disk :=
  ⟨x.1.val • x.2.val,by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg x.1.property.1,x.2.property.1,mul_one]
    exact x.1.property.2⟩

private theorem stay_cont {B : Set Plane} : Continuous (stay (B:=B)) :=
  (continuous_fst.subtype_val.smul continuous_snd.subtype_val).subtype_mk _

variable {d : unitInterval → Plane}

/-- A point on a ray whose direction misses the open sector can only
    have a boundary parameter. At the origin no normalization is used. -/
private theorem spoke_boundary (hd : ∀ t, ‖d t‖ = 1) (q : Cone) {p : Plane}
    (hp : ‖p‖ = 1) (hit : (Cone.project d hd q).val ∈ range (spoke p))
    (miss : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → d t ≠ p) : q.border := by
  by_cases z : q.val.1 = 0
  · exact .inl (by linarith [q.property.1,q.property.2.1])
  obtain ⟨u,eq⟩ := hit
  have r : q.val.1 = u.val := by
    rw [← Cone.norm_project d hd q,← eq,spoke,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg u.property.1,hp,mul_one]
  have same : p = d (Cone.angle q) := by
    change u.val • p = q.val.1 • d (Cone.angle q) at eq
    rw [← r] at eq
    rw [← inv_smul_smul₀ z p,eq,inv_smul_smul₀ z]
  apply Cone.angle_border
  by_cases a : Cone.angle q = 0
  · exact .inl a
  exact .inr (Classical.byContradiction fun b => miss _ a b same.symm)

private theorem sector_cover (hd : ∀ t, ‖d t‖ = 1) {B : Set Plane}
    (full : ∀ z : Plane, ‖z‖ = 1 → z ∈ range d ∨ z ∈ B)
    (z : Disk) : (∃ q, Cone.project d hd q = z) ∨ ∃ y, stay (B:=B) y = z := by
  by_cases zero : z.val = 0
  · left
    exact ⟨Cone.point 0 0,Subtype.ext ((Cone.at_zero d hd _ rfl).trans zero.symm)⟩
  let r : unitInterval := ⟨‖z.val‖,norm_nonneg _,z.property⟩
  let a := ‖z.val‖⁻¹ • z.val
  have hz := (norm_pos_iff.mpr zero).ne'
  have unit : ‖a‖ = 1 := by
    unfold a
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ hz]
  have back : r.val • a = z.val := smul_inv_smul₀ hz _
  rcases full a unit with ⟨t,eq⟩|out
  · left
    refine ⟨Cone.point r t,Subtype.ext ?_⟩
    rw [Cone.project_point,eq,back]
  · exact .inr ⟨(r,⟨a,unit,out⟩),Subtype.ext back⟩

/-- Extend over one angular sector and use the identity on its complement.
    Coincident endpoint rays, and the degenerate complement consisting of
    a single ray or no rays, are covered by the same pasting argument. -/
theorem sector_extend (cd : Continuous d) (hd : ∀ t, ‖d t‖ = 1)
    (fib : ∀ s t, d s = d t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0))
    (closed : ∃ B : Set Plane, IsClosed B ∧
      (∀ z : Plane, ‖z‖ = 1 → z ∈ range d ∨ z ∈ B) ∧
      ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → d t ∉ B)
    {E : Set Plane}
    (away : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → d t ∉ E)
    (unit : ∀ p ∈ E, ‖p‖ = 1) (h : Cone ≃ₜ Cone)
    (fix : ∀ q, q.border → h q = q) :
    ∃ e : Disk ≃ₜ Disk, (∀ z : Disk, ‖z.val‖ = 1 → e z = z) ∧
      (e ⟨0,by simp⟩).val = 0 ∧
      (∀ z : Disk, ∀ p ∈ E, z.val ∈ range (spoke p) → e z = z) ∧
      ∀ q, e (Cone.project d hd q) = Cone.project d hd (h q) := by
  obtain ⟨B,hB,full,off⟩ := closed
  letI := compact_outside hB
  have cover := sector_cover hd full
  have within (x y : Cone) (eq : Cone.project d hd x = Cone.project d hd y) :
      x = y ∨ h x = x ∧ h y = y :=
    (Cone.fiber d hd fib x y eq).imp_right fun k => ⟨fix _ k.1,fix _ k.2⟩
  have cross (x : Cone) (y : unitInterval × ↥(sectorOutside B))
      (eq : Cone.project d hd x = stay y) : h x = x := by
    apply fix
    exact spoke_boundary hd x (p:=y.2.val) y.2.property.1
      ⟨y.1,congrArg Subtype.val eq.symm⟩
      (fun t t₀ t₁ e => off t t₀ t₁ (e.symm ▸ y.2.property.2))
  obtain ⟨e,act,other⟩ := paste_fixed (Cone.cont d hd cd) stay_cont cover h within cross
  have keep (q : Cone) (hb : q.border) : e (Cone.project d hd q) = Cone.project d hd q := by
    rw [act,fix q hb]
  refine ⟨e,?_,?_,?_,act⟩
  · intro z hz
    rcases cover z with ⟨q,rfl⟩|⟨y,rfl⟩
    · rw [Cone.norm_project] at hz
      exact keep q (.inr (.inr hz))
    · exact other y
  · have eq : Cone.project d hd (Cone.point 0 0) = ⟨0,by simp⟩ :=
      Subtype.ext (Cone.at_zero _ _ _ rfl)
    have zero := keep (Cone.point 0 0) (.inl (zero_mul _))
    rw [eq] at zero
    exact congrArg Subtype.val zero
  · intro z p hp hit
    rcases cover z with ⟨q,rfl⟩|⟨y,rfl⟩
    · exact keep q (spoke_boundary hd q (unit p hp) hit
        (fun t t₀ t₁ k => away t t₀ t₁ (k.symm ▸ hp)))
    · exact other y

end GridGenus.Top.DiskStar
end

end

-- Crosscut
section




noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace DiskStar
open Polygon
open scoped Classical

/-- A proper crosscut of the standard triangle, from its apex to the
opposite open edge. The required homeomorphism is relative to the
whole boundary. -/
def TriangleCrosscut : Prop :=
  ∀ (q : unitInterval → Cone) (t : unitInterval),
    IsEmbedding q → (q 0).val.1 = 0 → q 1 = Cone.point 1 t → t ≠ 0 → t ≠ 1 →
    (∀ u, u ≠ 0 → u ≠ 1 → ¬ (q u).border) →
    ∃ h : Cone ≃ₜ Cone, (∀ z, z.border → h z = z) ∧ ∀ u, h (q u) = Cone.point u t

def DiskSlit : Prop := ∀ a : unitInterval → Disk, SingleArm a → MoveArm a ∅

namespace Cone
theorem point_inside {r t : unitInterval} (hr : r.val ≠ 0) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    (point r t).val.2 ≠ 0 ∧ (point r t).val.2 ≠ (point r t).val.1 := by
  have a : t.val ≠ 0 := fun h => h0 (Subtype.ext h)
  refine ⟨mul_ne_zero hr a,fun h => h1 (Subtype.ext ?_)⟩
  exact mul_left_cancel₀ hr (show r.val*t.val = r.val*1 by rw [mul_one];exact h)

theorem lift_arm {a : unitInterval → Disk} (hs : SingleArm a)
    {d : unitInterval → Plane} (cd : Continuous d) (hd : ∀ t, ‖d t‖ = 1)
    (fib : ∀ s t, d s = d t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0))
    (dir : ∀ u : unitInterval, u ≠ 0 → ∃ t : unitInterval, t ≠ 0 ∧ t ≠ 1 ∧
      (a u).val = ‖(a u).val‖ • d t) (cut : TriangleCrosscut) :
    ∃ h : Cone ≃ₜ Cone, (∀ q, q.border → h q = q) ∧
      ∀ u, ∃ w, project d hd w = a u ∧ (project d hd (h w)).val = spoke (a 1).val u := by
  have nz (u : unitInterval) (hu : u ≠ 0) : ‖(a u).val‖ ≠ 0 := by
    intro h
    exact hu (hs.1.injective (Subtype.ext ((norm_eq_zero.mp h).trans hs.2.1.symm)))
  have ex (u : unitInterval) : ∃ t : unitInterval,
      (u ≠ 0 → t ≠ 0 ∧ t ≠ 1) ∧ (a u).val = ‖(a u).val‖ • d t := by
    by_cases hu : u = 0
    · exact ⟨0,fun h => (h hu).elim,by simp [hu,hs.2.1]⟩
    · obtain ⟨t,b,c,e⟩ := dir u hu
      exact ⟨t,fun _ => ⟨b,c⟩,e⟩
  choose t ends he using ex
  let r (u : unitInterval) : unitInterval := ⟨‖(a u).val‖,norm_nonneg _,(a u).property⟩
  let q (u : unitInterval) := point (r u) (t u)
  have ep (u : unitInterval) : project d hd (q u) = a u :=
    Subtype.ext ((project_point d hd (r u) (t u)).trans (he u).symm)
  have iq (u : unitInterval) (hu : u ≠ 0) :
      (q u).val.2 ≠ 0 ∧ (q u).val.2 ≠ (q u).val.1 :=
    point_inside (nz u hu) (ends u hu).1 (ends u hu).2
  have uniq (u : unitInterval) (y : Cone) (hy : project d hd y = a u) : q u = y := by
    have eq := (ep u).trans hy.symm
    have rr : (q u).val.1 = y.val.1 := by rw [← norm_project d hd,eq,norm_project]
    by_cases hz : u = 0
    · have zero : (q u).val.1 = 0 := by rw [←norm_project d hd,ep,hz,hs.2.1,norm_zero]
      refine Subtype.ext (Prod.ext rr ?_)
      linarith [(q u).2.1,(q u).2.2.1,y.2.1,y.2.2.1]
    · have aa : angle (q u) = t u := Subtype.ext (mul_div_cancel_left₀ _ (nz u hz))
      have j : d (angle (q u)) = d (angle y) := by
        have k : (q u).val.1 • d (angle (q u)) = y.val.1 • d (angle y) :=
          congrArg Subtype.val eq
        rw [←rr] at k
        have b : (q u).val.1 ≠ 0 := nz u hz
        rw [← inv_smul_smul₀ b (d (angle (q u))),k,inv_smul_smul₀ b]
      rcases fib _ _ j with e|⟨b,_⟩|⟨b,_⟩
      · have rr' : radius (q u) = radius y := Subtype.ext rr
        exact (restore _).symm.trans (by rw [rr',e,restore])
      · exact ((ends u hz).1 (aa.symm.trans b)).elim
      · exact ((ends u hz).2 (aa.symm.trans b)).elim
  have cq : Continuous q := by
    rw [continuous_iff_isClosed]
    intro V hV
    have e : q ⁻¹' V = a ⁻¹' (project d hd '' V) := by
      ext u
      exact ⟨fun h => ⟨q u,h,ep u⟩,fun ⟨y,h,k⟩ => show q u ∈ V from (uniq u y k).symm ▸ h⟩
    rw [e]
    exact ((cont d hd cd).isClosedMap V hV).preimage hs.1.continuous
  have emb : IsEmbedding q := (cq.isClosedEmbedding (fun u v e =>
    hs.1.injective (by rw [←ep u,e,ep]))).isEmbedding
  obtain ⟨h,fix,m⟩ := cut q (t 1) emb
    (by rw [←norm_project d hd,ep,hs.2.1,norm_zero])
    (by unfold q; rw [show r 1 = 1 from Subtype.ext hs.2.2.2])
    (ends 1 one_ne_zero).1 (ends 1 one_ne_zero).2
    (fun u h0 h1 => by
      rintro (e|e|e)
      · exact (iq u h0).1 e
      · exact (iq u h0).2 e
      · exact (hs.2.2.1 u h1).ne e)
  have last : (a 1).val = d (t 1) := by simpa [hs.2.2.2] using he 1
  refine ⟨h,fix,fun u => ⟨q u,ep u,?_⟩⟩
  rw [m,project_point,spoke,last]
end Cone

end DiskStar

namespace DiskStar
open Polygon
open scoped Classical

/-- All previously fixed rays are respected, including in the
one-ray case when the two angular endpoints coincide. -/
theorem add_of_crosscut (first : DiskSlit) (cut : TriangleCrosscut) : AddArm := by
  intro a hs E fin unit off
  rcases E.eq_empty_or_nonempty with rfl|ne
  · exact first a hs
  have nz (u : unitInterval) (hu : u ≠ 0) : (a u).val ≠ 0 :=
    fun h => hu (hs.1.injective (Subtype.ext (h.trans hs.2.1.symm)))
  obtain ⟨d,cd,hd,fib,closed,away,dir⟩ := angle_sector hs.1.continuous nz fin ne unit off
  obtain ⟨h,fix,move⟩ := Cone.lift_arm hs cd hd fib dir cut
  obtain ⟨e,rim,zero,keep,act⟩ := sector_extend cd hd fib closed away unit h fix
  refine ⟨e,rim,zero,keep,fun u => ?_⟩
  obtain ⟨w,hw,hw'⟩ := move u
  rw [←hw,act,hw']

theorem straighten_of_crosscut (first : DiskSlit) (cut : TriangleCrosscut) :
    StraightenDiskStars :=
  straighten_of_add (add_of_crosscut first cut)
end DiskStar

end GridGenus.Top


end
end

-- TriangleDisk
section


/-!
The marked triangle with cyclic vertices 0,1,2 is homeomorphic to a closed
disk. Each straight side is sent to one third of the square boundary. On
the sector with smallest coordinate k(i), the radius is 1-3v[k(i)].
-/
noncomputable section
open Set Topology Function
namespace GridGenus.Top.Schema.TriangleDisk
open Polygon
set_option autoImplicit false
set_option maxHeartbeats 1200000

private theorem jk (i : Fin 3) :
    j (j i) = k i ∧ k (j i) = i ∧ (i.val+1)%3 = (j i).val := by
  revert i
  decide

private theorem around (i l : Fin 3) : l = i ∨ l = j i ∨ i = j l := by
  revert i l
  decide

private def base (i : Fin 3) (v : Tri) : Prop := ∀ l, v.val (k i) ≤ v.val l

private theorem cover (v : Tri) : ∃ i, base i v := by
  obtain ⟨m,_,h⟩ := Finset.exists_min_image Finset.univ v.val Finset.univ_nonempty
  exact ⟨j m,fun l => by rw [(jk m).2.1]; exact h l (Finset.mem_univ _)⟩

private theorem closed (i : Fin 3) : IsClosed {v : Tri | base i v} := by
  simp only [base,setOf_forall]
  exact isClosed_iInter fun l => isClosed_le (Tri.coord (k i)) (Tri.coord l)

private def rad (i : Fin 3) (v : Tri) := 1 - 3 * v.val (k i)
private def time (i : Fin 3) (v : Tri) := v.val (j i) - v.val (k i)
private def sweep (i : Fin 3) (v : Tri) := ray 3 i.val (rad i v) (time i v)

private theorem bounds {i : Fin 3} {v : Tri} (h : base i v) :
    0 ≤ time i v ∧ time i v ≤ rad i v ∧ 0 ≤ rad i v ∧ rad i v ≤ 1 := by
  unfold time rad
  have := h i
  have := h (j i)
  have := Tri.sum v i
  have := Tri.nn v (k i)
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

private theorem norm_sweep {i : Fin 3} {v : Tri} (h : base i v) :
    ‖sweep i v‖ = rad i v := by
  obtain ⟨a,b,c,-⟩ := bounds h
  exact ray_norm (by decide) _ c a b

private theorem sweep_cont (i : Fin 3) : Continuous (sweep i) :=
  (ray_cont 3 i.val).comp
    ((continuous_const.sub (continuous_const.mul (Tri.coord (k i)))).prodMk
      ((Tri.coord (j i)).sub (Tri.coord (k i))))

private theorem seam {i : Fin 3} {v : Tri} (hi : base i v) (hl : base (j i) v) :
    sweep i v = sweep (j i) v := by
  have e : v.val i = v.val (k i) :=
    le_antisymm (by simpa only [(jk i).2.1] using hl (k i)) (hi i)
  have r : rad (j i) v = rad i v := by unfold rad; rw [(jk i).2.1,e]
  have t : time i v = rad i v := by unfold time rad; linarith [Tri.sum v i]
  have u : time (j i) v = 0 := by unfold time; rw [(jk i).1,(jk i).2.1,e,sub_self]
  have hr := (bounds hi).2.2.1
  rw [sweep,sweep,t,u,r]
  rcases hr.eq_or_lt with h|h
  · rw [← h,ray_zero,ray_zero]
  · exact (ray_eq (by decide) i.isLt (j i).isLt h hr le_rfl le_rfl hr).mpr
      (.inr (.inl ⟨rfl,rfl,(jk i).2.2⟩))

private def draw (v : Tri) : Disk :=
  ⟨sweep (cover v).choose v,(norm_sweep (cover v).choose_spec).le.trans
    (bounds (cover v).choose_spec).2.2.2⟩

private theorem drawing {i : Fin 3} {v : Tri} (h : base i v) :
    (draw v).val = sweep i v := by
  suffices H : ∀ l, base l v → sweep l v = sweep i v from H _ (cover v).choose_spec
  intro l hl
  rcases around i l with rfl|rfl|rfl
  · rfl
  · exact (seam h hl).symm
  · exact seam hl h

private theorem draw_cont : Continuous draw := by
  apply continuous_induced_rng.mpr
  rw [continuous_iff_isClosed]
  intro C hC
  have e : (Subtype.val ∘ draw) ⁻¹' C = ⋃ i, {v : Tri | base i v} ∩ (sweep i ⁻¹' C) := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,hi⟩ := cover v
      exact mem_iUnion.mpr ⟨i,hi,by rw [mem_preimage,← drawing hi]; exact hv⟩
    · intro hv
      obtain ⟨i,hi,h⟩ := mem_iUnion.mp hv
      change (draw v).val ∈ C
      rw [drawing hi]
      exact h
  rw [e]
  exact isClosed_iUnion_of_finite fun i => (closed i).inter (hC.preimage (sweep_cont i))

private theorem equal_coords (i : Fin 3) (v w : Tri) (h : v.val (k i) = w.val (k i))
    (e : v.val (j i) = w.val (j i)) : v = w := by
  apply Subtype.ext
  funext l
  rcases cases3 i l with rfl|rfl|rfl
  · linarith [Tri.sum v l,Tri.sum w l]
  · exact e
  · exact h

private theorem center {i : Fin 3} {v : Tri} (h : base i v) (hr : rad i v = 0) :
    v = barycenter := by
  obtain ⟨a,b,-⟩ := bounds h
  unfold time rad at *
  apply equal_coords i
  · change v.val _ = (1:ℝ)/3
    linarith
  · change v.val _ = (1:ℝ)/3
    linarith

private theorem adjacent (i : Fin 3) (v w : Tri) (hr : rad i v = rad (j i) w)
    (ht : time i v = rad i v) (hu : time (j i) w = 0) : v = w := by
  unfold time at ht hu
  unfold rad at hr ht
  rw [(jk i).2.1] at hr
  rw [(jk i).1,(jk i).2.1] at hu
  apply equal_coords i <;> linarith [Tri.sum w i]

private theorem draw_inj : Injective draw := by
  intro v w e
  obtain ⟨i,hi⟩ := cover v
  obtain ⟨l,hl⟩ := cover w
  have eq := congrArg Subtype.val e
  rw [drawing hi,drawing hl] at eq
  have hr : rad i v = rad l w := by rw [← norm_sweep hi,eq,norm_sweep hl]
  obtain ⟨a,b,c,-⟩ := bounds hi
  obtain ⟨d,f,-⟩ := bounds hl
  rcases c.eq_or_lt with r|r
  · exact (center hi r.symm).trans (center hl (r.trans hr).symm).symm
  unfold sweep at eq
  rw [← hr] at eq
  rcases (ray_eq (by decide) i.isLt l.isLt r a b d (f.trans_eq hr.symm)).mp eq with
      ⟨ix,h⟩|⟨t,u,h⟩|⟨u,t,h⟩
  · have e' : i = l := Fin.ext ix
    subst l
    unfold time at h
    unfold rad at hr
    apply equal_coords i <;> linarith
  · obtain rfl : l = j i := Fin.ext (h.symm.trans (jk i).2.2)
    exact adjacent i v w hr t u
  · obtain rfl : i = j l := Fin.ext (h.symm.trans (jk l).2.2)
    exact (adjacent l w v hr.symm (u.trans hr) t).symm

private theorem sector (i : Fin 3) {r t : ℝ} (hr : r ≤ 1) (ht : 0 ≤ t) (hu : t ≤ r) :
    ∃ v : Tri, (draw v).val = ray 3 i.val r t ∧
      v.val i = (1-r)/3 + r - t ∧ v.val (j i) = (1-r)/3 + t ∧ v.val (k i) = (1-r)/3 := by
  obtain ⟨v,a,b,c⟩ := Tri.mk i (2*((1-r)/3)+t) ((1-r)/3)
    (by linarith) (by linarith) (by linarith)
  have h : base i v := by
    intro l
    rcases cases3 i l with rfl|rfl|rfl <;> linarith
  refine ⟨v,?_,by linarith,by linarith,c⟩
  rw [drawing h,sweep,show rad i v = r by unfold rad;linarith,
    show time i v = t by unfold time;linarith]

private theorem draw_onto : Surjective draw := by
  intro z
  obtain ⟨i,hi,t,ht,hu,e⟩ := ray_cover (n:=3) (by decide) z.val
  obtain ⟨v,hv,-⟩ := sector ⟨i,hi⟩ z.property ht hu
  exact ⟨v,Subtype.ext (hv.trans e)⟩

/-- Send the three thirds of the boundary to sides 01, 12 and 20. -/
def model : Disk ≃ₜ Tri :=
  (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective draw ⟨draw_inj,draw_onto⟩)
    draw_cont).symm

theorem boundary (i : Fin 3) (z : Disk) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (e : z.val = ray 3 i.val 1 t) :
    (model z).val i = 1-t ∧ (model z).val (j i) = t ∧ (model z).val (k i) = 0 := by
  obtain ⟨v,hv,a,b,c⟩ := sector i le_rfl ht hu
  have he : z = model.symm v := Subtype.ext (e.trans hv.symm)
  rw [he,Homeomorph.apply_symm_apply]
  exact ⟨by linarith,by linarith,by linarith⟩

#print axioms model
#print axioms boundary
end GridGenus.Top.Schema.TriangleDisk
end

end

-- SchemaCore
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

def port (n i : ℕ) (hi : i < n) (u : unitInterval) : Disk :=
  ⟨ray n i 1 u.val, le_of_eq (ray_norm (by omega) i zero_le_one u.2.1 u.2.2)⟩

theorem port_val (n i : ℕ) (hi : i < n) (u : unitInterval) :
    (port n i hi u).val = ray 1 0 1 ((i + u.val)/n) := by
  unfold port ray
  dsimp
  rw [Nat.mod_eq_of_lt hi]
  congr 1
  push_cast
  ring

def Trace (γ : L → unitInterval → S) (w : List L) (f : Disk → S) : Prop :=
  ∀ i (hi : i < w.length) (u : unitInterval), f (port w.length i hi u) = γ w[i] u

def Paired (s : L → L) (γ : L → unitInterval → S) : Prop :=
  ∀ a u, γ (s a) u = γ a (unitInterval.symm u)

def Fits (s : L → L) (W : List (List L)) (F : List (Disk → S)) : Prop :=
  ∃ γ, Paired s γ ∧ List.Forall₂ (Trace γ) W F

def Presents (s : L → L) (W : List (List L)) (S : Type) [TopologicalSpace S] : Prop :=
  ∃ F : List (Disk → S), (∀ f ∈ F, Continuous f) ∧ (∀ y : S, ∃ f ∈ F, ∃ z, f z = y) ∧
    Fits s W F ∧ ∀ (T : Type) (G : List (Disk → T)), Fits s W G →
      ∃ h : S → T, G = F.map (fun f => h ∘ f)

theorem Trace.congr {δ : L → unitInterval → S}
    (h : Trace γ P f) (eq : ∀ a ∈ P, γ a = δ a) : Trace δ P f := by
  intro i hi u
  rw [h i hi, eq _ (List.getElem_mem ..)]

theorem data_congr {δ : L → unitInterval → S}
    (h : List.Forall₂ (Trace γ) W F) (eq : ∀ a ∈ W.flatten, γ a = δ a) :
    List.Forall₂ (Trace δ) W F := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    exact .cons (h.congr fun a ha => eq a (by simp only [List.flatten_cons,List.mem_append]; exact .inl ha))
      (ih fun a ha => eq a (by simp only [List.flatten_cons,List.mem_append]; exact .inr ha))

end Schema

namespace Schema
open Polygon
open scoped Classical
variable {L S T : Type} {s : L → L} {γ : L → unitInterval → S}
  {P Q : List L} {W : List (List L)} {F : List (Disk → S)} {f : Disk → S}

theorem trace_append : Trace γ (P ++ Q) f ↔
    (∀ i (hi : i < P.length) (u : unitInterval),
      f (port (P.length + Q.length) i (by omega) u) = γ P[i] u) ∧
    (∀ i (hi : i < Q.length) (u : unitInterval),
      f (port (P.length + Q.length) (P.length+i) (by omega) u) = γ Q[i] u) := by
  unfold Trace
  simp only [List.length_append]
  constructor
  · intro h
    constructor
    · intro i hi u
      rw [← List.getElem_append_left (bs:=Q) hi]
      exact h i (by omega) u
    · intro i hi u
      have h' := h (P.length+i) (by omega) u
      rw [List.getElem_append_right (by omega)] at h'
      simpa using h'
  · rintro ⟨l,r⟩ i hi u
    by_cases h : i < P.length
    · rw [List.getElem_append_left h]
      exact l i h u
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
      rw [List.getElem_append_right (by omega)]
      simpa using r j (by omega) u

theorem trace_cons {a : L} : Trace γ (a :: P) f ↔
    (∀ u, f (port (P.length+1) 0 (by omega) u) = γ a u) ∧
    (∀ i (hi : i < P.length) (u : unitInterval),
      f (port (P.length+1) (i+1) (by omega) u) = γ P[i] u) := by
  unfold Trace
  constructor
  · intro h
    exact ⟨h 0 (by simp), fun i hi => h (i+1) (by simpa)⟩
  · rintro ⟨l,r⟩ (_|i) hi
    · exact l
    · exact r i (by simpa using hi)

/-- Parameterized splitting of a disk along a diagonal. -/
structure Cut (m n : ℕ) where
  l : Disk → Disk
  r : Disk → Disk
  cl : Continuous l
  cr : Continuous r
  cover : ∀ z, (∃ x, l x = z) ∨ ∃ y, r y = z
  seam : ∀ u, l (port (m+1) 0 (by omega) u) =
    r (port (n+1) 0 (by omega) (unitInterval.symm u))
  left : ∀ i (hi : i < m) u, l (port (m+1) (i+1) (by omega) u) =
    port (m+n) i (by omega) u
  right : ∀ i (hi : i < n) u, r (port (n+1) (i+1) (by omega) u) =
    port (m+n) (m+i) (by omega) u
  glue : ∀ (T : Type) (f g : Disk → T),
    (∀ u, f (port (m+1) 0 (by omega) u) = g (port (n+1) 0 (by omega) (unitInterval.symm u))) →
      ∃ h : Disk → T, h ∘ l = f ∧ h ∘ r = g

end Schema

namespace Schema
open Polygon
open scoped Classical
variable {L S T : Type} {s : L → L} {γ : L → unitInterval → S}
  {P Q : List L} {W : List (List L)} {F : List (Disk → S)} {f : Disk → S}

theorem Cut.cont {m n : ℕ} (c : Cut m n) [TopologicalSpace S] (f : Disk → S)
    (hl : Continuous (f ∘ c.l)) (hr : Continuous (f ∘ c.r)) : Continuous f := by
  have d := c.cl.sumElim c.cr
  have q := d.isClosedMap.isQuotientMap d (by
    intro z
    rcases c.cover z with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact ⟨Sum.inl x,rfl⟩
    · exact ⟨Sum.inr y,rfl⟩)
  apply q.continuous_iff.mpr
  convert hl.sumElim hr using 1
  funext x
  cases x <;> rfl

theorem Paired.modify (inv : Involutive s) (free : ∀ a, s a ≠ a) (a : L)
    (g : unitInterval → S) (h : Paired s γ) :
    ∃ δ, Paired s δ ∧ δ a = g ∧ ∀ b, b ≠ a → b ≠ s a → δ b = γ b := by
  let δ := fun b u => if b = a then g u else if b = s a then g (unitInterval.symm u) else γ b u
  refine ⟨δ, ?_, by simp [δ], fun b hb hb' => by simp [δ,hb,hb']⟩
  intro b u
  by_cases ha : b = a
  · subst b; simp [δ,free]
  by_cases hb : b = s a
  · subst b; simp [δ,free,inv a]
  have h1 : s b ≠ a := fun t => hb (by rw [← t,inv b])
  simp [δ,ha,hb,h1,inv.injective.ne ha,h b]

theorem mem_ne {a b : L} (h : a ∈ P) (hn : b ∉ P) : a ≠ b := fun e => hn (e ▸ h)

theorem Cut.split (c : Cut P.length Q.length) (inv : Involutive s) (free : ∀ a, s a ≠ a)
    {a : L} (ha : a ∉ P ++ Q ++ W.flatten) (hb : s a ∉ P ++ Q ++ W.flatten)
    (h : Fits s ((P++Q)::W) (f::F)) :
    Fits s ((a::P)::(s a::Q)::W) ((f ∘ c.l)::(f ∘ c.r)::F) := by
  obtain ⟨γ,hγ,d⟩ := h
  obtain ⟨dq,dr⟩ := List.forall₂_cons.mp d
  obtain ⟨l,r⟩ := trace_append.mp dq
  obtain ⟨δ,pd,da,other⟩ := hγ.modify inv free a (fun u => f (c.l (port (P.length+1) 0 (by omega) u)))
  simp only [List.mem_append,not_or] at ha hb
  refine ⟨δ,pd,.cons (trace_cons.mpr ⟨?_,?_⟩)
    (.cons (trace_cons.mpr ⟨?_,?_⟩) (data_congr dr ?_))⟩
  · rw [da]; exact fun _ => rfl
  · intro i hi u
    rw [comp_apply,c.left i hi,l i hi,other _ (mem_ne (List.getElem_mem ..) ha.1.1)
      (mem_ne (List.getElem_mem ..) hb.1.1)]
  · intro u
    rw [pd a,da]
    simp [c.seam]
  · intro i hi u
    rw [comp_apply,c.right i hi,r i hi,other _ (mem_ne (List.getElem_mem ..) ha.1.2)
      (mem_ne (List.getElem_mem ..) hb.1.2)]
  · exact fun b bh => (other b (mem_ne bh ha.2) (mem_ne bh hb.2)).symm

end Schema

end GridGenus.Top


end
end

-- TriangleCross
section





noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace DiskStar
open Polygon
open scoped Classical

namespace Cone
open Schema.TriangleDisk

def coords (v : Tri) : Cone :=
  ⟨(1-v.val 2,v.val 1), Tri.nn v 1,
    by change v.val 1 ≤ 1-v.val 2; linarith [v.property.2,Tri.nn v 0],
    sub_le_self _ (Tri.nn v 2)⟩

theorem bij : Bijective coords := by
  constructor
  · intro v w h
    have e : (1-v.val 2,v.val 1) = (1-w.val 2,w.val 1) := congrArg Subtype.val h
    obtain ⟨a,b⟩ := Prod.mk.inj e
    apply Subtype.ext
    funext i
    fin_cases i
    · change v.val 0 = w.val 0
      linarith [v.property.2,w.property.2]
    · exact b
    · exact sub_right_injective a
  · intro q
    obtain ⟨v,h,_,g⟩ := Tri.mk 2 q.val.1 q.val.2 q.2.2.2 q.2.1 q.2.2.1
    exact ⟨v,Subtype.ext (Prod.ext (show 1-v.val 2 = q.val.1 by rw [h,sub_sub_cancel]) g)⟩

def disk : Disk ≃ₜ Cone :=
  model.trans (Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective coords bij)
    (((continuous_const.sub (Tri.coord 2)).prodMk (Tri.coord 1)).subtype_mk _))

theorem rim (i : Fin 3) (t : unitInterval) :
    let q := disk (Schema.port 3 i i.isLt t)
    (i = 0 → q.val = (1,t.val)) ∧ (i = 1 → q.val = (1-t.val,1-t.val)) ∧
      (i = 2 → q.val = (t.val,0)) := by
  let z := Schema.port 3 i i.isLt t
  have b := boundary i z t.2.1 t.2.2 rfl
  change (i = 0 → (1-(model z).val 2,(model z).val 1) = _) ∧
    (i = 1 → (1-(model z).val 2,(model z).val 1) = _) ∧
    (i = 2 → (1-(model z).val 2,(model z).val 1) = _)
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    change _ ∧ (model z).val 1 = t.val ∧ (model z).val 2 = 0 at b
    rw [b.2.2,b.2.1,sub_zero]
  · rintro rfl
    change (model z).val 1 = 1-t.val ∧ (model z).val 2 = t.val ∧ _ at b
    rw [b.1,b.2.1]
  · rintro rfl
    change (model z).val 2 = 1-t.val ∧ _ ∧ (model z).val 1 = 0 at b
    rw [b.1,b.2.2,sub_sub_cancel]
end Cone

end DiskStar

namespace DiskStar
open Polygon
open scoped Classical

namespace Cone
theorem rim_iff (z : Disk) : ‖z.val‖ = 1 ↔ (disk z).border := by
  constructor
  · intro h
    obtain ⟨i,hi,t,a,b,e⟩ := ray_cover (n:=3) (by decide) z.val
    rw [h] at b e
    let u : unitInterval := ⟨t,a,b⟩
    have r : z = Schema.port 3 i hi u := Subtype.ext e.symm
    rw [r]
    have m := rim ⟨i,hi⟩ u
    unfold border
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact .inr (.inr (congrArg Prod.fst (m.1 rfl)))
    · have j := m.2.1 rfl
      exact .inr (.inl ((congrArg Prod.snd j).trans (congrArg Prod.fst j).symm))
    · exact .inl (congrArg Prod.snd (m.2.2 rfl))
  · intro b
    have aux (i : Fin 3) (t : unitInterval) (h : (disk z).val =
        (disk (Schema.port 3 i i.isLt t)).val) : ‖z.val‖ = 1 := by
      rw [disk.injective (Subtype.ext h)]
      exact ray_norm (by decide) _ zero_le_one t.2.1 t.2.2
    let r := radius (disk z)
    rcases b with b|b|b
    · exact aux 2 r ((show (disk z).val = (r.val,0) from Prod.ext rfl b).trans ((rim 2 r).2.2 rfl).symm)
    · let t := unitInterval.symm r
      have k : 1-t.val = (disk z).val.1 := sub_sub_cancel _ _
      exact aux 1 t ((Prod.ext k.symm (b.trans k.symm)).trans ((rim 1 t).2.1 rfl).symm)
    · let t : unitInterval := ⟨(disk z).val.2,(disk z).2.1,(disk z).2.2.1.trans_eq b⟩
      exact aux 0 t ((show (disk z).val = (1,t.val) from Prod.ext b rfl).trans ((rim 0 t).1 rfl).symm)

theorem border_norm (q : Cone) : ‖(disk.symm q).val‖ = 1 ↔ q.border := by
  rw [rim_iff,disk.apply_symm_apply]

theorem to_chord (q : unitInterval → Cone) (e : IsEmbedding q)
    (h0 : (q 0).val.1 = 0) (h1 : (q 1).val.1 = 1)
    (inside : ∀ u, u ≠ 0 → u ≠ 1 → ¬ (q u).border) : Chord (disk.symm ∘ q) := by
  refine ⟨disk.symm.isEmbedding.comp e,(border_norm _).mpr (.inl ?_),
    (border_norm _).mpr (.inr (.inr h1)),fun u hu hu' => ?_⟩
  · exact ((q 0).2.2.1.trans_eq h0).antisymm (q 0).2.1
  · exact lt_of_le_of_ne (disk.symm (q u)).2 (fun k => inside u hu hu' ((border_norm _).mp k))

end Cone

end DiskStar

namespace DiskStar
open Polygon
open scoped Classical

theorem DiskCrosscut.triangle (cut : DiskCrosscut) : TriangleCrosscut := by
  intro q t eq h0 h1 t0 t1 inside
  let g (u : unitInterval) := Cone.point u t
  have cg : Continuous g :=
    (continuous_subtype_val.prodMk (continuous_subtype_val.mul continuous_const)).subtype_mk _
  have eg : IsEmbedding g := (cg.isClosedEmbedding (fun u v e =>
    Subtype.ext (congrArg (fun w : Cone => w.val.1) e))).isEmbedding
  have q0 : q 0 = g 0 := by
    refine Subtype.ext (Prod.ext h0 ?_)
    change (q 0).val.2 = (0:ℝ)*t.val
    rw [zero_mul]
    exact ((q 0).2.2.1.trans_eq h0).antisymm (q 0).2.1
  have cq := Cone.to_chord q eq h0 (by rw [h1];rfl) inside
  have cg' := Cone.to_chord g eg rfl rfl (by
    intro u u0 u1
    obtain ⟨a,b⟩ := Cone.point_inside (r:=u) (fun e => u0 (Subtype.ext e)) t0 t1
    rintro (h|h|h)
    · exact a h
    · exact b h
    · exact u1 (Subtype.ext h))
  obtain ⟨h,hf,he⟩ := cut _ _ cq cg' (congrArg Cone.disk.symm q0) (congrArg Cone.disk.symm h1)
  refine ⟨Cone.disk.symm.trans (h.trans Cone.disk),?_,?_⟩
  · intro z hz
    exact (congrArg Cone.disk (hf _ ((Cone.border_norm z).mpr hz))).trans
      (Cone.disk.apply_symm_apply z)
  · intro u
    exact (congrArg Cone.disk (he u)).trans (Cone.disk.apply_symm_apply (g u))

end DiskStar

namespace DiskStar
open Polygon
open scoped Classical

theorem SingleArm.ray {a : unitInterval → Disk} (h : SingleArm a) :
    SingleArm (halfRay (a 1)) := by
  have nn (u : unitInterval) : ‖(halfRay (a 1) u).val‖ = u.val := by
    change ‖u.val • (a 1).val‖ = _
    rw [norm_smul,h.2.2.2,Real.norm_eq_abs,abs_of_nonneg u.2.1,mul_one]
  have c : Continuous (halfRay (a 1)) :=
    (continuous_subtype_val.smul continuous_const).subtype_mk _
  have e : Injective (halfRay (a 1)) := by
    intro u v eq
    exact Subtype.ext (by rw [←nn u,eq,nn])
  refine ⟨(c.isClosedEmbedding e).isEmbedding,norm_eq_zero.mp (nn 0),?_,nn 1⟩
  intro u hu
  rw [nn]
  exact lt_of_le_of_ne u.2.2 (fun e => hu (Subtype.ext e))

namespace DoubleDisk
theorem project_odd (p : DoubleDisk) (h : Disk ≃ₜ Disk)
    (fix : ∀ z : Disk, ‖z.val‖ = 1 → h z = z) (odd : ∀ z, h (antipode z) = antipode (h z)) :
    ∃ e : Disk ≃ₜ Disk, (∀ z : Disk, ‖z.val‖ = 1 → e z = z) ∧
      ∀ z, e (p.map z) = p.map (h z) := by
  have iff (x y : Disk) : p.map (h x) = p.map (h y) ↔ p.map x = p.map y := by
    rw [p.fiber,←odd,h.injective.eq_iff,h.injective.eq_iff,p.fiber]
  choose s hs using p.onto
  let f := p.map ∘ h ∘ s
  have fm (z : Disk) : f (p.map z) = p.map (h z) := (iff _ _).mpr (hs _)
  have cf : Continuous f := (p.cont.isClosedMap.isQuotientMap p.cont p.onto).continuous_iff.mpr
    (by rw [show f ∘ p.map = p.map ∘ h from funext fm]; exact p.cont.comp h.continuous)
  have inj : Injective f := by
    intro x y e
    obtain ⟨u,rfl⟩ := p.onto x
    obtain ⟨v,rfl⟩ := p.onto y
    rw [fm,fm] at e
    exact (iff u v).mp e
  have sur : Surjective f := by
    intro y
    obtain ⟨x,rfl⟩ := p.onto y
    exact ⟨p.map (h.symm x),by rw [fm,h.apply_symm_apply]⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective f ⟨inj,sur⟩) cf,?_,fm⟩
  intro y hy
  obtain ⟨x,rfl⟩ := p.onto y
  change f (p.map x) = p.map x
  rw [fm,fix x (by rwa [←p.norm])]

theorem raised (p : DoubleDisk) {a : unitInterval → Disk} (hs : SingleArm a)
    {b : unitInterval → Disk} (cb : Continuous b) (hb : ∀ u, p.map (b u) = a u) :
    SingleArm b ∧ ∀ u v, b u = antipode (b v) → u = 0 ∧ v = 0 := by
  have n (u : unitInterval) : ‖(b u).val‖ = ‖(a u).val‖ := by rw [←p.norm,hb]
  have m (u v : unitInterval) (e : p.map (b u) = p.map (b v)) : u = v :=
    hs.1.injective (by rwa [hb,hb] at e)
  have z : (b 0).val = 0 := norm_eq_zero.mp (by rw [n,hs.2.1,norm_zero])
  have inj : Injective b := fun _ _ h => m _ _ (congrArg p.map h)
  refine ⟨⟨(cb.isClosedEmbedding inj).isEmbedding,z,fun u h => by rw [n];exact hs.2.2.1 u h,
    (n 1).trans hs.2.2.2⟩,?_⟩
  intro u v e
  have eq := m u v ((p.fiber _ _).mpr (.inr e))
  subst v
  have hu : (b u).val = -(b u).val := congrArg Subtype.val e
  have w : (b u).val = 0 := by
    ext
    · have := congrArg Prod.fst hu
      simp only [Prod.fst_neg] at this
      change _ = (0:ℝ)
      linarith
    · have := congrArg Prod.snd hu
      simp only [Prod.snd_neg] at this
      change _ = (0:ℝ)
      linarith
  exact ⟨inj (Subtype.ext (w.trans z.symm)),inj (Subtype.ext (w.trans z.symm))⟩
end DoubleDisk

end DiskStar

end GridGenus.Top


end
end

-- DoubleCover
section


/-!
Squaring in the plane identifies precisely antipodal pairs. Radially
rescale the result to preserve the max norm of the square disk. The
factor is only required to be continuous away from the origin.
-/
noncomputable section
open Set Topology Function
namespace GridGenus.Top.DiskStar
open Polygon
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Doubling

private def square (z : Plane) : Plane := (z.1^2 - z.2^2, 2*z.1*z.2)

private theorem square_cont : Continuous square :=
  ((continuous_fst.pow 2).sub (continuous_snd.pow 2)).prodMk
    ((continuous_const.mul continuous_fst).mul continuous_snd)

private theorem square_zero : square 0 = 0 := by
  ext <;> simp [square]

private theorem square_neg (z : Plane) : square (-z) = square z := by
  apply Prod.ext
  · change (-z.1)^2 - (-z.2)^2 = _
    simp [square]
  · change 2*(-z.1)*(-z.2) = 2*z.1*z.2
    ring

private theorem square_smul (t : ℝ) (z : Plane) : square (t • z) = t^2 • square z := by
  apply Prod.ext
  · change (t*z.1)^2 - (t*z.2)^2 = t^2*(z.1^2-z.2^2)
    ring
  · change 2*(t*z.1)*(t*z.2) = t^2*(2*z.1*z.2)
    ring

private def asComplex (z : Plane) : ℂ := ⟨z.1,z.2⟩

private theorem complex_square (z : Plane) : asComplex (square z) = (asComplex z)^2 := by
  rw [pow_two]
  apply Complex.ext
  · change z.1^2-z.2^2 = z.1*z.1-z.2*z.2
    ring
  · change 2*z.1*z.2 = z.1*z.2+z.2*z.1
    ring

private theorem square_fiber {z w : Plane} (e : square z = square w) : z = w ∨ z = -w := by
  have h := congrArg asComplex e
  rw [complex_square,complex_square] at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with k|k
  · exact .inl (Prod.ext (congrArg Complex.re k) (congrArg Complex.im k))
  · exact .inr (Prod.ext (congrArg Complex.re k) (congrArg Complex.im k))

private theorem square_ne {z : Plane} (hz : z ≠ 0) : square z ≠ 0 := by
  intro h
  rcases square_fiber (h.trans square_zero.symm) with e|e
  · exact hz e
  · exact hz (e.trans neg_zero)

/-- An explicit root, with the sign chosen from the second coordinate. -/
private theorem square_onto : Surjective square := by
  rintro ⟨x,y⟩
  let r := Real.sqrt (x^2+y^2)
  have rr : r^2 = x^2 + y^2 := Real.sq_sqrt (by positivity)
  have rp : 0 ≤ r := Real.sqrt_nonneg _
  let a := Real.sqrt ((r+x)/2)
  let b := Real.sqrt ((r-x)/2)
  have ha : a^2 = (r+x)/2 := Real.sq_sqrt (by nlinarith [sq_nonneg y])
  have hb : b^2 = (r-x)/2 := Real.sq_sqrt (by nlinarith [sq_nonneg y])
  have prod : (2*a*b)^2 = y^2 := by
    calc
      _ = 4*a^2*b^2 := by ring
      _ = y^2 := by rw [ha,hb]; nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp prod with e|e
  · exact ⟨(a,b),Prod.ext (show a^2-b^2 = x by linarith) e⟩
  · refine ⟨(a,-b),Prod.ext ?_ ?_⟩
    · change a^2 - (-b)^2 = x
      rw [neg_sq]
      linarith
    · change 2*a*(-b) = y
      rw [mul_neg,e,neg_neg]

private def double (z : Plane) : Plane := (‖z‖ / ‖square z‖) • square z

private theorem double_zero : double 0 = 0 := by simp [double,square_zero]

private theorem double_norm (z : Plane) : ‖double z‖ = ‖z‖ := by
  by_cases hz : z = 0
  · rw [hz,double_zero]
  rw [double,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (square_ne hz))]

private theorem double_cont : Continuous double := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst z
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε,hε,?_⟩
    intro x hx
    rwa [double_zero,dist_zero_right,double_norm,← dist_zero_right]
  · have h : ContinuousAt (fun x : Plane => ‖x‖ / ‖square x‖) z :=
      continuous_id.norm.continuousAt.div square_cont.norm.continuousAt
        (norm_ne_zero_iff.mpr (square_ne hz))
    exact h.smul square_cont.continuousAt

private theorem double_onto : Surjective double := by
  intro w
  by_cases hw : w = 0
  · exact ⟨0,double_zero.trans hw.symm⟩
  obtain ⟨z,e⟩ := square_onto w
  have hz : z ≠ 0 := fun h => hw (e.symm.trans (h ▸ square_zero))
  let t := ‖w‖ / ‖z‖
  have hp := norm_pos_iff.mpr hw
  have hq := norm_pos_iff.mpr hz
  have ht : 0 < t := div_pos hp hq
  have hr : ‖t • z‖ = ‖w‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    exact div_mul_cancel₀ _ hq.ne'
  refine ⟨t • z,?_⟩
  rw [double,hr,square_smul,e,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg t),
    smul_smul,show ‖w‖ / (t^2 * ‖w‖) * t^2 = 1 by field_simp <;> ring,one_smul]

/-- Two positively proportional points of equal nonzero radius agree. -/
private theorem cancel_scale {z w : Plane} {a b : ℝ} (hz : z ≠ 0)
    (ha : 0 < a) (hb : 0 < b) (same : ‖z‖ = ‖w‖) (e : a • z = b • w) : z = w := by
  have k := congrArg norm e
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ha,
    abs_of_pos hb,← same] at k
  obtain rfl := mul_right_cancel₀ (norm_ne_zero_iff.mpr hz) k
  rw [← inv_smul_smul₀ ha.ne' z,e,inv_smul_smul₀ ha.ne']

private theorem double_fiber {z w : Plane} : double z = double w ↔ z = w ∨ z = -w := by
  constructor
  · intro e
    have r : ‖z‖ = ‖w‖ := by rw [← double_norm z,← double_norm w,e]
    by_cases hz : z = 0
    · subst z
      exact .inl (norm_eq_zero.mp (r.symm.trans norm_zero)).symm
    have hw : w ≠ 0 := norm_ne_zero_iff.mp (r ▸ norm_ne_zero_iff.mpr hz)
    let a := ‖z‖ / ‖square z‖
    let b := ‖w‖ / ‖square w‖
    have ha : 0 < a := div_pos (norm_pos_iff.mpr hz) (norm_pos_iff.mpr (square_ne hz))
    have hb : 0 < b := div_pos (norm_pos_iff.mpr hw) (norm_pos_iff.mpr (square_ne hw))
    have sq : square (Real.sqrt a • z) = square (Real.sqrt b • w) := by
      rw [square_smul,square_smul,Real.sq_sqrt ha.le,Real.sq_sqrt hb.le]
      exact e
    have pa := Real.sqrt_pos_of_pos ha
    have pb := Real.sqrt_pos_of_pos hb
    rcases square_fiber sq with t|t
    · exact .inl (cancel_scale hz pa pb r t)
    · rw [← smul_neg] at t
      exact .inr (cancel_scale hz pa pb (by rw [norm_neg,r]) t)
  · rintro (rfl|rfl)
    · rfl
    · rw [double,double,norm_neg,square_neg]

/-- A concrete quotient map on the closed max-norm disk. -/
def cover : DoubleDisk where
  map z := ⟨double z.val,by rw [double_norm]; exact z.property⟩
  cont := (double_cont.comp continuous_subtype_val).subtype_mk (fun z : Disk => by
    rw [comp_apply,double_norm]
    exact z.property)
  onto := by
    intro w
    obtain ⟨z,e⟩ := double_onto w.val
    exact ⟨⟨z,by rw [← double_norm,e]; exact w.property⟩,Subtype.ext e⟩
  norm z := double_norm _
  fiber z w := by
    simp only [Subtype.ext_iff]
    exact double_fiber

end Doubling

theorem double_cover : Nonempty DoubleDisk := ⟨Doubling.cover⟩

end GridGenus.Top.DiskStar
end

end

-- ArmLift
section


noncomputable section
open Set Topology Function Filter
namespace GridGenus.Top.DiskStar
open Polygon
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace ArmLift
variable (p : DoubleDisk)

private theorem fiber_flip (x : Disk) : p.map (antipode x) = p.map x :=
  (p.fiber _ _).mpr (.inr rfl)

private theorem coord (x : Disk) (hx : x.val ≠ 0) :
    ∃ k : Disk → ℝ, Continuous k ∧ k x ≠ 0 ∧ ∀ w, k (antipode w) = -k w := by
  by_cases h : x.val.1 = 0
  · refine ⟨fun w => w.val.2,continuous_subtype_val.snd,?_,fun w => rfl⟩
    exact fun e => hx (Prod.ext h e)
  · exact ⟨fun w => w.val.1,continuous_subtype_val.fst,h,fun w => rfl⟩

/-- Pick the nonnegative half of one coordinate. Away from the image
of its zero set this determines a continuous section by compactness. -/
theorem section_around (y : Disk) (hy : y.val ≠ 0) :
    ∃ U : Set Disk, IsOpen U ∧ y ∈ U ∧ ∃ g : Disk → Disk,
      ContinuousOn g U ∧ ∀ w, p.map (g w) = w := by
  obtain ⟨x,rfl⟩ := p.onto y
  have nz : x.val ≠ 0 := norm_ne_zero_iff.mp ((p.norm x) ▸ norm_ne_zero_iff.mpr hy)
  obtain ⟨k,ck,kx,flip⟩ := coord x nz
  let U := (p.map '' {z | k z = 0})ᶜ
  have op : IsOpen U := (p.cont.isClosedMap _ (isClosed_eq ck continuous_const)).isOpen_compl
  have hx : p.map x ∈ U := by
    rintro ⟨z,hz,e⟩
    change k z = 0 at hz
    rcases (p.fiber z x).mp e with rfl | rfl
    · exact kx hz
    · rw [flip] at hz
      exact kx (neg_eq_zero.mp hz)
  have ex (w : Disk) : ∃ z, 0 ≤ k z ∧ p.map z = w := by
    obtain ⟨z,rfl⟩ := p.onto w
    rcases le_total 0 (k z) with h|h
    · exact ⟨z,h,rfl⟩
    · exact ⟨antipode z,by rw [flip]; exact neg_nonneg.mpr h,fiber_flip p z⟩
  choose g kg right using ex
  refine ⟨U,op,hx,g,?_,right⟩
  rw [continuousOn_iff_continuous_restrict,continuous_iff_isClosed]
  intro A cl
  have eq : (U.restrict g) ⁻¹' A =
      (Subtype.val : U → Disk) ⁻¹' (p.map '' (A ∩ {z | 0 ≤ k z})) := by
    ext w
    refine ⟨fun h => ⟨g w,⟨h,kg _⟩,right _⟩,?_⟩
    rintro ⟨z,⟨hz,le⟩,e⟩
    have a : g w = z := by
      rcases (p.fiber (g w) z).mp ((right _).trans e.symm) with h|h
      · exact h
      have b := kg w
      rw [h,flip,neg_nonneg] at b
      exact (w.property ⟨z,le_antisymm b le,e⟩).elim
    change g w ∈ A
    rw [a]; exact hz
  rw [eq]
  exact (p.cont.isClosedMap _ (cl.inter (isClosed_le continuous_const ck))).preimage
    continuous_subtype_val

variable (a : unitInterval → Disk) (q : Disk)

/-- A lift on the tail interval [t,1], extended continuously but
arbitrarily on [0,t]. The value over the right endpoint is fixed. -/
def Tail (t : unitInterval) : Prop :=
  ∃ b : unitInterval → Disk, Continuous b ∧ b 1 = q ∧ ∀ u, t ≤ u → p.map (b u) = a u

theorem restrict {u v : unitInterval} (h : Tail p a q u) (le : u ≤ v) : Tail p a q v := by
  obtain ⟨b,c,e,hb⟩ := h
  exact ⟨b,c,e,fun w hw => hb w (le.trans hw)⟩

/-- Extend from v down to u while the interval stays in one local chart.
Select the sign that agrees at v, and keep the left extension constant. -/
theorem extend {u v : unitInterval} (le : u ≤ v) (h : Tail p a q v)
    (ca : Continuous a) {U : Set Disk} (inc : ∀ t, u ≤ t → t ≤ v → a t ∈ U)
    (g : Disk → Disk) (cg : ContinuousOn g U) (rg : ∀ w, p.map (g w) = w) :
    Tail p a q u := by
  obtain ⟨b,cb,endb,hb⟩ := h
  obtain ⟨j,cj,rj,eq⟩ : ∃ j : Disk → Disk, ContinuousOn j U ∧
      (∀ w, p.map (j w) = w) ∧ j (a v) = b v := by
    rcases (p.fiber _ _).mp ((hb v le_rfl).trans (rg (a v)).symm) with e|e
    · exact ⟨g,cg,rg,e.symm⟩
    · exact ⟨antipode ∘ g,antipode_cont.comp_continuousOn cg,
        fun w => (fiber_flip p _).trans (rg w),e.symm⟩
  let cut := fun t : unitInterval => max u (min v t)
  have cc : Continuous cut := continuous_const.max (continuous_const.min continuous_id)
  have bounds (t : unitInterval) : a (cut t) ∈ U :=
    inc _ (le_max_left ..) (max_le le (min_le_left ..))
  let l := fun t => j (a (cut t))
  have cl : Continuous l := cj.comp_continuous (ca.comp cc) bounds
  have matchEnd (t : unitInterval) (ht : v ≤ t) : l t = b v := by
    unfold l cut
    rw [min_eq_left ht,max_eq_right le,eq]
  refine ⟨fun t => if t ≤ v then l t else b t,
    cl.if_le cb continuous_id continuous_const (fun t ht => ?_),?_,?_⟩
  · change t = v at ht
    subst t
    exact matchEnd v le_rfl
  · dsimp only
    split
    · rename_i h
      have v1 : v = 1 := le_antisymm v.property.2 h
      exact (matchEnd 1 v.property.2).trans ((congrArg b v1).trans endb)
    · exact endb
  · intro t ht
    dsimp only
    split
    · rename_i h
      unfold l cut
      rw [min_eq_right h,max_eq_right ht,rj]
    · exact hb t (le_of_not_ge (by assumption))

variable (ca : Continuous a) (nz : ∀ u : unitInterval, 0 < u → (a u).val ≠ 0)

include ca nz in
theorem tails (hq : p.map q = a 1) : ∀ t, 0 < t → Tail p a q t := by
  let X := Ioc (0:ℝ) 1
  haveI : PreconnectedSpace X :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioc
  let i := fun x : X => (⟨x.val,x.property.1.le,x.property.2⟩ : unitInterval)
  have ci : Continuous i := continuous_subtype_val.subtype_mk _
  let last : X := ⟨1,zero_lt_one,le_rfl⟩
  have seed : Tail p a q (i last) := by
    refine ⟨fun _ => q,continuous_const,rfl,?_⟩
    intro u hu
    have h : u = 1 := le_antisymm u.property.2 hu
    exact hq.trans (congrArg a h.symm)
  have stable (x : X) : ∀ᶠ y in 𝓝 x, Tail p a q (i y) = Tail p a q (i x) := by
    obtain ⟨U,op,hx,g,cg,rg⟩ := section_around p _ (nz (i x) x.property.1)
    obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp (op.preimage ca) (i x) hx
    filter_upwards [ci.continuousAt (Metric.ball_mem_nhds (i x) hr)] with y hy
    have near : dist (i y) (i x) < r := hy
    rw [Subtype.dist_eq,Real.dist_eq,abs_lt] at near
    have between (t : unitInterval)
        (h : (i x ≤ t ∧ t ≤ i y) ∨ (i y ≤ t ∧ t ≤ i x)) : a t ∈ U := by
      apply sub
      rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq,abs_lt]
      change ((i x).val ≤ t.val ∧ t.val ≤ (i y).val) ∨
        ((i y).val ≤ t.val ∧ t.val ≤ (i x).val) at h
      rcases h with h|h <;> constructor <;> linarith
    apply propext
    rcases le_total (i x) (i y) with h|h
    · exact ⟨fun w => extend p a q h w ca (fun t ht hu => between t (.inl ⟨ht,hu⟩)) g cg rg,
        fun w => restrict p a q w h⟩
    · exact ⟨fun w => restrict p a q w h,
        fun w => extend p a q h w ca (fun t ht hu => between t (.inr ⟨ht,hu⟩)) g cg rg⟩
  intro t ht
  let x : X := ⟨t.val,ht,t.property.2⟩
  exact (Periods.local_const (fun w => Tail p a q (i w)) stable last x).mpr seed

private theorem fixed (z : Disk) (e : z = antipode z) : z.val = 0 := by
  have h : z.val = -z.val := congrArg Subtype.val e
  have x := congrArg Prod.fst h
  have y := congrArg Prod.snd h
  change z.val.1 = -z.val.1 at x
  change z.val.2 = -z.val.2 at y
  exact Prod.ext (show z.val.1 = 0 by linarith) (show z.val.2 = 0 by linarith)

include nz in
/-- Two lifts on the same tail agreeing at the endpoint cannot change
their relative sign on the connected tail without meeting zero. -/
theorem unique {t : unitInterval} (ht : 0 < t) {b c : unitInterval → Disk}
    (cb : Continuous b) (cc : Continuous c) (endpt : b 1 = c 1)
    (hb : ∀ u, t ≤ u → p.map (b u) = a u) (hc : ∀ u, t ≤ u → p.map (c u) = a u) :
    b t = c t := by
  let j := fun u => max t u
  have cj : Continuous j := continuous_const.max continuous_id
  let P := {u | b (j u) = c (j u)}
  let N := {u | b (j u) = antipode (c (j u))}
  have cp : IsClosed P := isClosed_eq (cb.comp cj) (cc.comp cj)
  have cn : IsClosed N := isClosed_eq (cb.comp cj) (antipode_cont.comp (cc.comp cj))
  have lo (u : unitInterval) : t ≤ j u := le_max_left _ _
  have cov : univ ⊆ P ∪ N := fun u _ => (p.fiber _ _).mp
    ((hb _ (lo u)).trans (hc _ (lo u)).symm)
  have one : (univ ∩ P).Nonempty := by
    refine ⟨1,mem_univ _,?_⟩
    change b (max t 1) = c (max t 1)
    rw [max_eq_right (show t ≤ 1 from t.property.2),endpt]
  by_contra ne
  have other : (univ ∩ N).Nonempty := by
    refine ⟨t,mem_univ _,?_⟩
    change b (max t t) = antipode (c (max t t))
    rw [max_self]
    exact ((p.fiber _ _).mp ((hb t le_rfl).trans (hc t le_rfl).symm)).resolve_left ne
  obtain ⟨u,_,hP,hN⟩ := isPreconnected_closed_iff.mp isPreconnected_univ _ _ cp cn cov one other
  have e : c (j u) = antipode (c (j u)) := (show b (j u) = c (j u) from hP).symm.trans hN
  have zero := fixed _ e
  apply nz (j u) (ht.trans_le (lo u))
  apply norm_eq_zero.mp
  rw [← hc _ (lo u),p.norm,zero,norm_zero]

end ArmLift

/-- A continuous lift of an embedded arm through any norm-preserving
antipodal double disk. No limiting direction at the center is required. -/
theorem DoubleDisk.lift (p : DoubleDisk) {a : unitInterval → Disk} (h : SingleArm a) :
    ∃ b : unitInterval → Disk, Continuous b ∧ ∀ u, p.map (b u) = a u := by
  have ca := h.1.continuous
  have nz (t : unitInterval) (ht : 0 < t) : (a t).val ≠ 0 :=
    fun e => ht.ne' (h.1.injective (Subtype.ext (e.trans h.2.1.symm)))
  obtain ⟨q,hq⟩ := p.onto (a 1)
  have tails := ArmLift.tails p a q ca nz hq
  have pick (t : unitInterval) :
      ∃ b : unitInterval → Disk, p.map (b t) = a t ∧
        (0 < t → Continuous b ∧ b 1 = q ∧ ∀ u, t ≤ u → p.map (b u) = a u) := by
    by_cases ht : 0 < t
    · obtain ⟨b,cb,endpt,hb⟩ := tails t ht
      exact ⟨b,hb t le_rfl,fun _ => ⟨cb,endpt,hb⟩⟩
    · obtain ⟨x,hx⟩ := p.onto (a t)
      exact ⟨fun _ => x,hx,fun e => (ht e).elim⟩
  choose B proj cont using pick
  let b := fun t => B t t
  have map (t : unitInterval) : p.map (b t) = a t := proj t
  refine ⟨b,continuous_iff_continuousAt.mpr ?_,map⟩
  intro t
  rcases (show 0 ≤ t from t.property.1).eq_or_lt with e|ht
  · subst t
    have z : (b 0).val = 0 := by
      apply norm_eq_zero.mp
      rw [← p.norm,map,h.2.1,norm_zero]
    have eqdist (s : unitInterval) : dist (b s) (b 0) = dist (a s) (a 0) := by
      rw [Subtype.dist_eq,Subtype.dist_eq,dist_eq_norm,dist_eq_norm,z,h.2.1,
        sub_zero,sub_zero,← map s,p.norm]
    rw [Metric.continuousAt_iff]
    intro ε he
    obtain ⟨δ,hd,k⟩ := Metric.continuousAt_iff.mp (ca.continuousAt (x:=0)) ε he
    exact ⟨δ,hd,fun s hs => (eqdist s).trans_lt (k hs)⟩
  · obtain ⟨u,hu,ut⟩ := exists_between ht
    obtain ⟨cu,eu,hbu⟩ := cont u hu
    apply (cu.continuousAt (x:=t)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds ut] with s hs
    have us : u < s := hs
    have hs' := hu.trans us
    obtain ⟨cs,es,hbs⟩ := cont s hs'
    exact ArmLift.unique p a nz hs' (b:=B s) (c:=B u) cs cu (es.trans eu.symm) hbs
      (fun v hv => hbu v (us.le.trans hv))

end GridGenus.Top.DiskStar

end
end

