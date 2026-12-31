import GridGraph
/-!
The fixed graph quotient is homeomorphic to the ordinary subset of
real three-space formed by all closed unit lattice edges in the box.
The argument checks, in particular, that straight half-edges cannot
acquire unprescribed crossing points.
-/
noncomputable section
namespace GridGenus.Top
open Topology GridGenus.Surface
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {A B C : ℕ} {p v q w : Point} {t u : Skeleton.Segment}

def lattice (p : Point) : Fin 3 → ℕ := ![p.x,p.y,p.z]
def xyz (p : Point) : Fin 3 → ℝ := fun i => ↑(lattice p i)

def linePoint (p v : Point) (r : ℝ) : Fin 3 → ℝ :=
  fun i => (1-r)*xyz v i + r*xyz p i

/-- All straight segments joining adjacent vertices in the Euclidean box. -/
def gridLines (A B C : ℕ) : Set (Fin 3 → ℝ) :=
  {x | ∃ p v : Point, inside A B C p ∧ inside A B C v ∧ Step p v ∧
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ linePoint p v r = x}

namespace Straight

private theorem lattice_ext (h : ∀ i, lattice p i = lattice q i) : p = q := by
  have x : p.x = q.x := h 0
  have y : p.y = q.y := h 1
  have z : p.z = q.z := h 2
  cases p; cases q
  exact Point.mk.injEq .. |>.mpr ⟨x,y,z⟩

private theorem xyz_injective : Function.Injective xyz := by
  intro a b h
  exact lattice_ext (fun i => Nat.cast_inj.mp (congrFun h i : (↑(lattice a i) : ℝ) = _))

private theorem unit_change (s : Step p v) (i : Fin 3) :
    xyz p i ≤ xyz v i + 1 ∧ xyz v i ≤ xyz p i + 1 := by
  have n : lattice p i ≤ lattice v i + 1 ∧ lattice v i ≤ lattice p i + 1 := by
    unfold Step close at s
    fin_cases i <;> simp [lattice] <;> omega
  have a := (Nat.cast_le (α:=ℝ)).mpr n.1
  have b := (Nat.cast_le (α:=ℝ)).mpr n.2
  simpa only [xyz,Nat.cast_add,Nat.cast_one] using And.intro a b

private theorem box_bound (s : Step p v) (t : Skeleton.Segment) (i : Fin 3) :
    2 * xyz v i - t.val ≤ 2 * linePoint p v (t.val/2) i ∧
    2 * linePoint p v (t.val/2) i ≤ 2 * xyz v i + t.val := by
  obtain ⟨a,b⟩ := unit_change s i
  have c := mul_le_mul_of_nonneg_left a t.property.1
  have d := mul_le_mul_of_nonneg_left b t.property.1
  unfold linePoint
  constructor <;> linarith

/-- Two distinct integer centres can share a half-edge point only when
    both parameters are maximal, i.e. at an edge midpoint. -/
private theorem different_centres (s : Step p v) (r : Step q w) (ne : v ≠ w)
    (eq : linePoint p v (t.val/2) = linePoint q w (u.val/2)) :
    t.val = 1 ∧ u.val = 1 := by
  have k : ¬ ∀ i, lattice v i = lattice w i := fun h => ne (lattice_ext h)
  obtain ⟨i,hi⟩ := Classical.not_forall.mp k
  have jump : xyz v i + 1 ≤ xyz w i ∨ xyz w i + 1 ≤ xyz v i := by
    have h : lattice v i + 1 ≤ lattice w i ∨ lattice w i + 1 ≤ lattice v i := by omega
    simpa only [xyz,Nat.cast_add,Nat.cast_one] using
      h.imp ((Nat.cast_le (α:=ℝ)).mpr) ((Nat.cast_le (α:=ℝ)).mpr)
  obtain ⟨h₁,h₂⟩ := box_bound s t i
  obtain ⟨h₃,h₄⟩ := box_bound r u i
  have e := congrFun eq i
  rcases jump with a|a <;> constructor <;> linarith [t.property.2,u.property.2]

private theorem midpoint_nat (s : Step p v) (r : Step q w)
    (hx : p.x+v.x=q.x+w.x) (hy : p.y+v.y=q.y+w.y) (hz : p.z+v.z=q.z+w.z) :
    (p=q ∧ v=w) ∨ (p=w ∧ v=q) := by
  cases p; cases v; cases q; cases w
  simp only [Step,close,Point.mk.injEq] at *
  rcases s with a|a|a <;> rcases r with b|b|b <;> omega

private theorem midpoint (s : Step p v) (r : Step q w) (ne : v ≠ w)
    (eq : linePoint p v (t.val/2) = linePoint q w (u.val/2)) :
    t.val = 1 ∧ u.val = 1 ∧ p=w ∧ v=q := by
  obtain ⟨a,b⟩ := different_centres s r ne eq
  rw [a,b] at eq
  have e (i : Fin 3) : lattice p i + lattice v i = lattice q i + lattice w i := by
    have h := congrFun eq i
    apply (Nat.cast_inj (R:=ℝ)).mp
    rw [Nat.cast_add,Nat.cast_add]
    unfold linePoint xyz at h
    linarith
  exact ⟨a,b,(midpoint_nat s r (e 0) (e 1) (e 2)).resolve_left (fun h => ne h.2)⟩

private def total (x : Fin 3 → ℝ) := x 0 + x 1 + x 2

private theorem total_half (s : Step p v) (t : Skeleton.Segment) :
    total (linePoint p v (t.val/2)) = total (xyz v) + t.val/2 ∨
    total (linePoint p v (t.val/2)) = total (xyz v) - t.val/2 := by
  have law : total (linePoint p v (t.val/2)) =
      total (xyz v) + t.val/2 * (total (xyz p) - total (xyz v)) := by
    unfold total linePoint
    ring
  have e : p.x+p.y+p.z = v.x+v.y+v.z+1 ∨ v.x+v.y+v.z = p.x+p.y+p.z+1 := by
    unfold Step close at s; omega
  have dir : total (xyz p) - total (xyz v) = 1 ∨ total (xyz p) - total (xyz v) = -1 := by
    change (↑p.x + ↑p.y + ↑p.z : ℝ) - (↑v.x + ↑v.y + ↑v.z) = 1 ∨
      (↑p.x + ↑p.y + ↑p.z : ℝ) - (↑v.x + ↑v.y + ↑v.z) = -1
    rcases e with e|e
    · have c := congrArg (fun n : ℕ => (n:ℝ)) e
      simp only [Nat.cast_add,Nat.cast_one] at c
      left; linarith
    · have c := congrArg (fun n : ℕ => (n:ℝ)) e
      simp only [Nat.cast_add,Nat.cast_one] at c
      right; linarith
  rw [law]
  rcases dir with h|h <;> simp [h,sub_eq_add_neg]

private theorem same_centre (s : Step p v) (r : Step q v)
    (eq : linePoint p v (t.val/2) = linePoint q v (u.val/2)) :
    (t.val = 0 ∧ u.val = 0) ∨ (p=q ∧ t=u) := by
  have ee := congrArg total eq
  have a : t.val = u.val := by
    rcases total_half s t with e|e <;> rcases total_half r u with j|j <;>
      linarith [t.property.1,u.property.1]
  by_cases h : t.val = 0
  · exact .inl ⟨h,a.symm.trans h⟩
  · right
    refine ⟨xyz_injective ?_,Subtype.ext a⟩
    rw [← a] at eq
    funext i
    have b := congrFun eq i
    unfold linePoint at b
    exact mul_left_cancel₀ (div_ne_zero h (by norm_num : (2:ℝ) ≠ 0)) (add_left_cancel b)

def half (a : Flag A B C [] × Skeleton.Segment) : Fin 3 → ℝ :=
  linePoint a.1.val.1 a.1.val.2 (a.2.val / 2)

private theorem respects {a b : Flag A B C [] × Skeleton.Segment}
    (h : Skeleton.join (endRel A B C) (gridRev A B C) a b) : half a = half b := by
  rcases h with ⟨ha,hb,e⟩|⟨ha,hb,e⟩
  · unfold endRel at e
    funext i
    simp [half,linePoint,ha,hb,e]
  · have e₁ : a.1.val.2 = b.1.val.1 := congrArg (fun x => x.val.1) e
    have e₂ : a.1.val.1 = b.1.val.2 := congrArg (fun x => x.val.2) e
    funext i
    unfold half linePoint
    rw [ha,hb,e₁,e₂]
    ring

private theorem respects_all {a b : Flag A B C [] × Skeleton.Segment}
    (h : Relation.EqvGen (Skeleton.join (endRel A B C) (gridRev A B C)) a b) :
    half a = half b := by
  induction h with
  | rel _ _ e => exact respects e
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ih.trans ij

def realize (A B C : ℕ) : GridGraph A B C → Fin 3 → ℝ :=
  Quotient.lift half (fun _ _ e => respects_all e)

@[simp] theorem realize_proj (d : Flag A B C []) (s : Skeleton.Segment) :
    realize A B C (Skeleton.proj (endRel A B C) (gridRev A B C) (d,s)) =
      linePoint d.val.1 d.val.2 (s.val/2) := rfl

theorem realization_injective (A B C : ℕ) : Function.Injective (realize A B C) := by
  intro x y eq
  obtain ⟨⟨d,t⟩,rfl⟩ := Skeleton.onto (endRel A B C) (gridRev A B C) x
  obtain ⟨⟨e,u⟩,rfl⟩ := Skeleton.onto (endRel A B C) (gridRev A B C) y
  rw [realize_proj,realize_proj] at eq
  have s : Step d.val.1 d.val.2 := (mem_darts.mp (grid_flag_mem d)).2.2
  have r : Step e.val.1 e.val.2 := (mem_darts.mp (grid_flag_mem e)).2.2
  by_cases h : d.val.2 = e.val.2
  · rw [← h] at r eq
    rcases same_centre s r eq with ⟨ht,hu⟩|⟨a,rfl⟩
    · apply Quotient.sound
      exact Relation.EqvGen.rel _ _ (Or.inl ⟨ht,hu,h⟩)
    · rw [show d = e from Subtype.ext (Prod.ext a h)]
  · obtain ⟨ht,hu,a,b⟩ := midpoint s r h eq
    have rev : gridRev A B C d = e := Subtype.ext (Prod.ext b a)
    apply Quotient.sound
    exact Relation.EqvGen.rel _ _ (Or.inr ⟨ht,hu,rev⟩)

theorem realization_continuous (A B C : ℕ) : Continuous (realize A B C) := by
  apply (Skeleton.quotient (endRel A B C) (gridRev A B C)).continuous_iff.mpr
  apply continuous_pi
  intro i
  have h : Continuous (fun a : Flag A B C [] × Skeleton.Segment => a.2.val / 2) :=
    (continuous_subtype_val.comp continuous_snd).div_const _
  have hv : Continuous (fun d : Flag A B C [] => xyz d.val.2 i) :=
    continuous_of_discreteTopology
  have hp : Continuous (fun d : Flag A B C [] => xyz d.val.1 i) :=
    continuous_of_discreteTopology
  exact ((continuous_const.sub h).mul (hv.comp continuous_fst)).add (h.mul (hp.comp continuous_fst))

theorem realization_embedding (A B C : ℕ) : IsEmbedding (realize A B C) :=
  ((realization_continuous A B C).isClosedEmbedding (realization_injective A B C)).isEmbedding

theorem realization_range (A B C : ℕ) : Set.range (realize A B C) = gridLines A B C := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨⟨d,t⟩,rfl⟩ := Skeleton.onto (endRel A B C) (gridRev A B C) y
    obtain ⟨hp,hv,s⟩ := mem_darts.mp (grid_flag_mem d)
    exact ⟨d.val.1,d.val.2,hp,hv,s,t.val/2,by linarith [t.property.1],
      by linarith [t.property.2],rfl⟩
  · rintro ⟨p,v,hp,hv,s,r,hr,hr',rfl⟩
    by_cases h : r ≤ 1/2
    · let d : Flag A B C [] := ⟨(p,v),grid_sub _ _ _ [] (mem_darts.mpr ⟨hp,hv,s⟩)⟩
      let t : Skeleton.Segment := ⟨2*r,by constructor <;> linarith⟩
      refine ⟨Skeleton.proj (endRel A B C) (gridRev A B C) (d,t),?_⟩
      change linePoint p v (2*r/2) = linePoint p v r
      rw [show 2*r/2 = r by ring]
    · let d : Flag A B C [] := ⟨(v,p),grid_sub _ _ _ [] (mem_darts.mpr ⟨hv,hp,step_rev s⟩)⟩
      let t : Skeleton.Segment := ⟨2*(1-r),by constructor <;> linarith⟩
      refine ⟨Skeleton.proj (endRel A B C) (gridRev A B C) (d,t),?_⟩
      change linePoint v p (2*(1-r)/2) = linePoint p v r
      funext i
      unfold linePoint
      ring

end Straight

def gridLinesHomeo (A B C : ℕ) : GridGraph A B C ≃ₜ ↥(gridLines A B C) :=
  (Straight.realization_embedding A B C).toHomeomorph.trans
    (Homeomorph.setCongr (Straight.realization_range A B C))

theorem gridLinesHomeo_proj (d : Flag A B C []) (t : Skeleton.Segment) :
    (gridLinesHomeo A B C (Skeleton.proj (endRel A B C) (gridRev A B C) (d,t))).val =
      linePoint d.val.1 d.val.2 (t.val/2) := rfl

variable {es : List Dart} {f : Dart → Dart}

def gridLinesEmbed (h : Carries A B C es f) :
    ↥(gridLines A B C) → (flagRibbon h).pattern.Space :=
  gridEmbed h ∘ (gridLinesHomeo A B C).symm

theorem lines_embedding (h : Carries A B C es f) : IsEmbedding (gridLinesEmbed h) :=
  (grid_embedding h).comp (gridLinesHomeo A B C).symm.isEmbedding

theorem lines_range (h : Carries A B C es f) :
    Set.range (gridLinesEmbed h) = Set.range (gridEmbed h) :=
  (gridLinesHomeo A B C).symm.surjective.range_comp _

theorem lines_range_all (h : Carries A B C [] f) :
    Set.range (gridLinesEmbed h) = {s | (flagRibbon h).pattern.weight 2 s = 0} :=
  (lines_range h).trans (grid_range_all h)

end GridGenus.Top
end

