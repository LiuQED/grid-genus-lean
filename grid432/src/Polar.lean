import TopoImports

/-!
Square polar coordinates in the max norm. The closed interval [0, 8r]
traverses the boundary once, starting at (r,r) and moving clockwise.
The arc length is linear in (r,t), avoiding division by the radius.
-/

noncomputable section
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1500000

private def square (r a : ℝ) : ℝ × ℝ :=
  (min r (max (-r) (max (3*r-a) (a-7*r))),
   min r (max (-r) (max (r-a) (a-5*r))))

/-- Sector i has width one nth of the square's perimeter. Its two
boundary rays are given by t=0 and t=r. -/
def ray (n i : ℕ) (r t : ℝ) : ℝ × ℝ :=
  square r (8*((↑(i%n) : ℝ)*r + t)/n)

theorem ray_zero (n i : ℕ) : ray n i 0 0 = 0 := by
  simp [ray,square]

theorem ray_cont (n i : ℕ) : Continuous (fun p : ℝ × ℝ => ray n i p.1 p.2) := by
  unfold ray square
  fun_prop

private theorem high {r a b : ℝ} (h : r ≤ a ∨ r ≤ b) :
    min r (max (-r) (max a b)) = r :=
  min_eq_left (le_max_iff.mpr (.inr (le_max_iff.mpr h)))

private theorem low {r a b : ℝ} (hr : 0 ≤ r) (ha : a ≤ -r) (hb : b ≤ -r) :
    min r (max (-r) (max a b)) = -r := by
  rw [max_eq_left (max_le ha hb),min_eq_right (by linarith)]

private theorem first {r a b : ℝ} (ha : -r ≤ a) (hb : a ≤ r) (h : b ≤ a) :
    min r (max (-r) (max a b)) = a := by
  rw [max_eq_left h,max_eq_right ha,min_eq_right hb]

private theorem second {r a b : ℝ} (ha : -r ≤ b) (hb : b ≤ r) (h : a ≤ b) :
    min r (max (-r) (max a b)) = b := by
  rw [max_eq_right h,max_eq_right ha,min_eq_right hb]

private theorem edge₁ {r a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 2*r) :
    square r a = (r,r-a) := by
  unfold square
  exact Prod.ext (high (.inl (by linarith))) (first (by linarith) (by linarith) (by linarith))

private theorem edge₂ {r a : ℝ} (ha : 2*r ≤ a) (hb : a ≤ 4*r) :
    square r a = (3*r-a,-r) := by
  unfold square
  exact Prod.ext (first (by linarith) (by linarith) (by linarith))
    (low (by linarith) (by linarith) (by linarith))

private theorem edge₃ {r a : ℝ} (ha : 4*r ≤ a) (hb : a ≤ 6*r) :
    square r a = (-r,a-5*r) := by
  unfold square
  exact Prod.ext (low (by linarith) (by linarith) (by linarith))
    (second (by linarith) (by linarith) (by linarith))

private theorem edge₄ {r a : ℝ} (ha : 6*r ≤ a) (hb : a ≤ 8*r) :
    square r a = (a-7*r,r) := by
  unfold square
  exact Prod.ext (second (by linarith) (by linarith) (by linarith)) (high (.inr (by linarith)))

private theorem sides {r a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 8*r) :
    (a ≤ 2*r ∧ square r a = (r,r-a)) ∨
    (2*r ≤ a ∧ a ≤ 4*r ∧ square r a = (3*r-a,-r)) ∨
    (4*r ≤ a ∧ a ≤ 6*r ∧ square r a = (-r,a-5*r)) ∨
    (6*r ≤ a ∧ square r a = (a-7*r,r)) := by
  rcases le_total a (2*r) with h | h
  · exact .inl ⟨h,edge₁ ha h⟩
  rcases le_total a (4*r) with k | k
  · exact .inr (.inl ⟨h,k,edge₂ h k⟩)
  rcases le_total a (6*r) with p | p
  · exact .inr (.inr (.inl ⟨k,p,edge₃ k p⟩))
  exact .inr (.inr (.inr ⟨p,edge₄ p hb⟩))

private theorem square_norm {r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : a ≤ 8*r) :
    ‖square r a‖ = r := by
  rcases sides ha hb with ⟨_,e⟩ | ⟨_,_,e⟩ | ⟨_,_,e⟩ | ⟨_,e⟩
  all_goals
    simp only [e,Prod.norm_def,Real.norm_eq_abs,abs_neg,abs_of_nonneg hr]
    first | apply max_eq_left | apply max_eq_right
    exact abs_le.mpr ⟨by linarith,by linarith⟩

private def arc (n i : ℕ) (r t : ℝ) := 8*((i : ℝ)*r + t)/n

private theorem arc_bounds {n i : ℕ} {r t : ℝ} (hn : 0 < n) (hi : i < n)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (hle : t ≤ r) :
    0 ≤ arc n i r t ∧ arc n i r t ≤ 8*r := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have h : (↑i + 1 : ℝ) ≤ n := by exact_mod_cast hi
  have H := mul_le_mul_of_nonneg_right h hr
  unfold arc
  exact ⟨by positivity,(div_le_iff₀ hn').mpr (by linarith)⟩

theorem ray_norm {n : ℕ} {r t : ℝ} (hn : 0 < n) (i : ℕ) (hr : 0 ≤ r)
    (ht : 0 ≤ t) (hle : t ≤ r) : ‖ray n i r t‖ = r := by
  obtain ⟨lo,hi⟩ := arc_bounds hn (Nat.mod_lt i hn) hr ht hle
  exact square_norm hr lo hi

private theorem square_cover (p : ℝ × ℝ) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 8*‖p‖ ∧ square ‖p‖ a = p := by
  obtain ⟨x,y⟩ := p
  generalize he : ‖(x,y)‖ = r
  have hr : 0 ≤ r := he ▸ norm_nonneg _
  simp only [Prod.norm_def,Real.norm_eq_abs] at he
  have hx := abs_le.mp (le_trans (le_max_left |x| |y|) he.le)
  have hy := abs_le.mp (le_trans (le_max_right |x| |y|) he.le)
  rcases max_eq_iff.mp he with ⟨ex,_⟩ | ⟨ey,_⟩
  · rcases (abs_eq hr).mp ex with h | h
    · refine ⟨r-y,by linarith,by linarith,?_⟩
      rw [edge₁ (by linarith) (by linarith)]
      exact Prod.ext h.symm (by dsimp; ring)
    · refine ⟨y+5*r,by linarith,by linarith,?_⟩
      rw [edge₃ (by linarith) (by linarith)]
      exact Prod.ext h.symm (by dsimp; ring)
  · rcases (abs_eq hr).mp ey with h | h
    · refine ⟨x+7*r,by linarith,by linarith,?_⟩
      rw [edge₄ (by linarith) (by linarith)]
      exact Prod.ext (by dsimp; ring) h.symm
    · refine ⟨3*r-x,by linarith,by linarith,?_⟩
      rw [edge₂ (by linarith) (by linarith)]
      exact Prod.ext (by dsimp; ring) h.symm

/-- Subdivide an interval into n closed pieces. The induction treats r=0
and the far endpoint as well as the interior subdivision points. -/
private theorem subdivide {n : ℕ} {r s : ℝ} (hn : 0 < n) (_hr : 0 ≤ r)
    (hs : 0 ≤ s) (hb : s ≤ n*r) :
    ∃ i : ℕ, i < n ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ r ∧ (i:ℝ)*r + t = s := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [Nat.cast_succ] at hb
    by_cases h : n*r ≤ s
    · exact ⟨n,Nat.lt_succ_self n,s-n*r,by linarith,by linarith,by ring⟩
    · have pos : 0 < n := Nat.pos_of_ne_zero (by
        intro e
        subst n
        simp [hs] at h)
      obtain ⟨i,hi,t,ht⟩ := ih pos (le_of_not_ge h)
      exact ⟨i,Nat.lt_succ_of_lt hi,t,ht⟩

theorem ray_cover {n : ℕ} (hn : 0 < n) (p : ℝ × ℝ) :
    ∃ i : ℕ, i < n ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ ‖p‖ ∧ ray n i ‖p‖ t = p := by
  obtain ⟨a,ha,hb,he⟩ := square_cover p
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hle : a*n/8 ≤ (n:ℝ)*‖p‖ := by
    have h := mul_le_mul_of_nonneg_right hb hn'.le
    linarith
  obtain ⟨i,hi,t,ht,htr,e⟩ := subdivide hn (norm_nonneg p) (by positivity) hle
  refine ⟨i,hi,t,ht,htr,?_⟩
  rw [ray,Nat.mod_eq_of_lt hi,e,show 8*(a*n/8)/(n:ℝ) = a from
    (div_eq_iff hn'.ne').mpr (by ring)]
  exact he

private theorem square_order {r a b : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hb : b ≤ 8*r)
    (hlt : a < b) (eq : square r a = square r b) : a = 0 ∧ b = 8*r := by
  rcases sides ha (hlt.le.trans hb) with ⟨_,ea⟩ | ⟨_,_,ea⟩ | ⟨_,_,ea⟩ | ⟨_,ea⟩ <;>
    rcases sides (ha.trans hlt.le) hb with ⟨_,eb⟩ | ⟨_,_,eb⟩ | ⟨_,_,eb⟩ | ⟨_,eb⟩
  all_goals
    rw [ea,eb,Prod.mk.injEq] at eq
    exact ⟨by linarith,by linarith⟩

private theorem same_arc {n i j : ℕ} {r t u : ℝ} (hn : 0 < n) (hij : i < j)
    (hr : 0 < r) (ht : t ≤ r) (hu : 0 ≤ u) (he : arc n i r t = arc n j r u) :
    t = r ∧ u = 0 ∧ i+1 = j := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold arc at he
  rw [div_left_inj' hn'.ne'] at he
  have h : (↑i + 1 : ℝ) ≤ j := by exact_mod_cast hij
  have H := mul_le_mul_of_nonneg_right h hr.le
  have e : (↑i + 1 : ℝ)*r = j*r := by linarith
  have e' := mul_right_cancel₀ hr.ne' e
  exact ⟨by linarith,by linarith,by exact_mod_cast e'⟩

private theorem arc_zero {n i : ℕ} {r t : ℝ} (hn : 0 < n)
    (hr : 0 < r) (ht : 0 ≤ t) (he : arc n i r t = 0) : i = 0 ∧ t = 0 := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold arc at he
  rw [div_eq_iff hn'.ne'] at he
  have h : 0 ≤ (i : ℝ)*r := by positivity
  have e : (i:ℝ)*r = 0 := by linarith
  have ei := (mul_eq_zero.mp e).resolve_right hr.ne'
  exact ⟨by exact_mod_cast ei,by linarith⟩

private theorem arc_last {n i : ℕ} {r t : ℝ} (hn : 0 < n) (hi : i < n)
    (hr : 0 < r) (ht : t ≤ r) (he : arc n i r t = 8*r) : i+1 = n ∧ t = r := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold arc at he
  rw [div_eq_iff hn'.ne'] at he
  have h : (↑i + 1 : ℝ) ≤ n := by exact_mod_cast hi
  have H := mul_le_mul_of_nonneg_right h hr.le
  have e : (↑i + 1 : ℝ)*r = n*r := by linarith
  have e' := mul_right_cancel₀ hr.ne' e
  exact ⟨by exact_mod_cast e',by linarith⟩

private theorem seam {n i j : ℕ} {r : ℝ} (hn : 0 < n) (hi : i < n)
    (hr : 0 < r) (he : (i+1)%n = j) :
    square r (arc n i r r) = square r (arc n j r 0) := by
  subst j
  by_cases h : i+1 = n
  · have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have e : (↑i + 1 : ℝ) = n := by exact_mod_cast h
    have top : arc n i r r = 8*r := by
      unfold arc
      apply (div_eq_iff hn'.ne').mpr
      rw [← e]
      ring
    rw [h,Nat.mod_self,top,show arc n 0 r 0 = 0 by simp [arc],
      edge₄ (by linarith) le_rfl,edge₁ le_rfl (by linarith)]
    congr 1 <;> ring
  · rw [Nat.mod_eq_of_lt (show i+1 < n by omega)]
    unfold arc
    rw [Nat.cast_add,Nat.cast_one,add_zero,add_mul,one_mul]

theorem ray_eq {n i j : ℕ} {r t u : ℝ} (hn : 0 < n) (hi : i < n) (hj : j < n)
    (hr : 0 < r) (ht : 0 ≤ t) (ht' : t ≤ r) (hu : 0 ≤ u) (hu' : u ≤ r) :
    ray n i r t = ray n j r u ↔
      (i = j ∧ t = u) ∨ (t = r ∧ u = 0 ∧ (i+1)%n = j) ∨
      (u = r ∧ t = 0 ∧ (j+1)%n = i) := by
  rw [ray,ray,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj]
  change square r (arc n i r t) = square r (arc n j r u) ↔ _
  constructor
  · intro eq
    obtain ⟨a,ha⟩ := arc_bounds hn hi hr.le ht ht'
    obtain ⟨b,hb⟩ := arc_bounds hn hj hr.le hu hu'
    rcases lt_trichotomy (arc n i r t) (arc n j r u) with lt | same | gt
    · obtain ⟨ei,ej⟩ := square_order hr a hb lt eq
      obtain ⟨i0,t0⟩ := arc_zero hn hr ht ei
      obtain ⟨jn,ur⟩ := arc_last hn hj hr hu' ej
      exact .inr (.inr ⟨ur,t0,by rw [jn,Nat.mod_self,i0]⟩)
    · rcases lt_trichotomy i j with s | s | s
      · obtain ⟨tr,u0,h⟩ := same_arc hn s hr ht' hu same
        exact .inr (.inl ⟨tr,u0,by rw [h,Nat.mod_eq_of_lt hj]⟩)
      · subst j
        have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
        unfold arc at same
        rw [div_left_inj' hn'.ne'] at same
        exact .inl ⟨rfl,by linarith⟩
      · obtain ⟨ur,t0,h⟩ := same_arc hn s hr hu' ht same.symm
        exact .inr (.inr ⟨ur,t0,by rw [h,Nat.mod_eq_of_lt hi]⟩)
    · obtain ⟨ej,ei⟩ := square_order hr b ha gt eq.symm
      obtain ⟨j0,u0⟩ := arc_zero hn hr hu ej
      obtain ⟨in',tr⟩ := arc_last hn hi hr ht' ei
      exact .inr (.inl ⟨tr,u0,by rw [in',Nat.mod_self,j0]⟩)
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl,e⟩ | ⟨rfl,rfl,e⟩)
    · rfl
    · exact seam hn hi hr e
    · exact (seam hn hj hr e).symm

#print axioms ray_zero
#print axioms ray_cont
#print axioms ray_norm
#print axioms ray_cover
#print axioms ray_eq

end GridGenus.Top
end
