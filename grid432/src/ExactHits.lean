import Incidence

/-!
Exact line multiplicities in any grid rotation. No parity of the axis lengths
is needed. Count the incident corners and subtract the incoming and outgoing
occurrences of the single normal edge at each point of a chosen line.
-/

namespace GridGenus
open List
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {A B C x y z : Nat} {R : Rotation A B C} {fs : List (List Corner)}

private theorem visit_balance (hf : Faces R fs) (f : Point → Nat) (hit : Corner → Nat)
    (normal : Dart → Nat)
    (hs : ∀ d, good A B C d →
      hit d + (normal (entry d) + normal (leave d).swap) = f d.v) :
    foldSum fs.flatten hit + 2 * foldSum (darts A B C) normal =
      foldSum (points A B C) (fun v => degree A B C v * f v) := by
  have eq := sum_eq (corners R) (f := fun d => hit d + (normal (entry d) + normal (leave d).swap))
    (g := fun d => f d.v) (fun d hd => hs d (mem_corners hd).1)
  rw [distribute,distribute,visits] at eq
  have u := congrArg (fun l => foldSum l normal) (entry_perm R)
  have v := sum_perm (((leave_perm R).map Prod.swap).trans (rev_perm A B C)) normal

  rw [sum_map] at u
  rw [sum_map,sum_map] at v
  rw [sum_perm hf.perm]
  omega

private theorem adjacent_sum {n t : Nat} (ht : t < n) (k : Nat) :
    foldSum (line n t) (fun s => if s = t then 0 else k) = deg n t * k := by
  rw [sum_eq _ (g := fun _ => k) (by
    intro s hs
    have u := ((mem_line ht).mp hs).2
    unfold close at u
    exact if_neg (by omega)),sum_const]
  rfl

private def zNormal (f : Point → Nat) (d : Dart) :=
  if d.1.z = d.2.z then 0 else f d.2

private def yNormal (f : Point → Nat) (d : Dart) :=
  if d.1.y = d.2.y then 0 else f d.2

private theorem z_normal_sum (A B C : Nat) (f : Point → Nat) :
    foldSum (darts A B C) (zNormal f) =
      foldSum (points A B C) (fun v => deg C v.z * f v) := by
  rw [sum_darts]
  apply sum_eq
  intro v hv
  have h := (mem_points.mp hv).2.2
  simp only [zNormal, if_true, sum_const, Nat.mul_zero,Nat.zero_add, adjacent_sum h]

private theorem y_normal_sum (A B C : Nat) (f : Point → Nat) :
    foldSum (darts A B C) (yNormal f) =
      foldSum (points A B C) (fun v => deg B v.y * f v) := by
  rw [sum_darts]
  apply sum_eq
  intro v hv
  have h := (mem_points.mp hv).2.1
  simp only [yNormal, if_true, sum_const, Nat.mul_zero,Nat.zero_add,Nat.add_zero, adjacent_sum h]

private theorem along_x (ha : 2 ≤ A) (hy : y < B) (hz : z < C) :
    foldSum (points A B C) (fun v => degree A B C v * onX y z v) =
      2*(A-1) + A * (deg B y + deg C z) ∧
    foldSum (darts A B C) (yNormal (onX y z)) = A * deg B y ∧
    foldSum (darts A B C) (zNormal (onX y z)) = A * deg C z := by
  have a := box_product A B C (deg A) (delta y) (delta z)
  have b := box_product A B C (fun _ => 1) (fun t => deg B t * delta y t) (delta z)
  have c := box_product A B C (fun _ => 1) (delta y) (fun t => deg C t * delta z t)
  simp only [deg_sum ha, sum_range, eval_delta hy, eval_delta hz, delta_sum hy, delta_sum hz,
    Nat.one_mul, Nat.mul_one] at a b c
  rw [y_normal_sum,z_normal_sum]
  refine ⟨?_,?_,?_⟩
  · rw [Nat.mul_add,← a,← b,← c,← distribute,← distribute]
    apply sum_eq; intro v _
    simp only [degree,onX,Nat.add_mul]; ac_rfl
  · rw [← b]; apply sum_eq; intro v _; unfold onX; ac_rfl
  · rw [← c]; apply sum_eq; intro v _; unfold onX; ac_rfl

private theorem along_y (hb : 2 ≤ B) (hx : x < A) (hz : z < C) :
    foldSum (points A B C) (fun v => degree A B C v * onY x z v) =
      2*(B-1) + B * (deg A x + deg C z) ∧
    foldSum (darts A B C) (zNormal (onY x z)) = B * deg C z := by
  have a := box_product A B C (fun t => deg A t * delta x t) (fun _ => 1) (delta z)
  have b := box_product A B C (delta x) (deg B) (delta z)
  have c := box_product A B C (delta x) (fun _ => 1) (fun t => deg C t * delta z t)
  simp only [deg_sum hb, sum_range, eval_delta hx, eval_delta hz, delta_sum hx, delta_sum hz,
    Nat.one_mul, Nat.mul_one] at a b c
  rw [z_normal_sum]
  constructor
  · rw [Nat.mul_add,Nat.mul_comm B (deg A x),← a,← b,← c,← distribute,← distribute]
    apply sum_eq; intro v _
    simp only [degree,onY,Nat.add_mul]; ac_rfl
  · rw [← c]; apply sum_eq; intro v _; unfold onY; ac_rfl

theorem cap_row_exact (hf : Faces R fs) (ha : 2 ≤ A) (hc : 2 ≤ C)
    (hz : z = 0 ∨ z+1 = C) (hy : 1 ≤ y) (hy' : y+1 < B) :
    foldSum fs.flatten (marked B C (.row z y)) = 3*A - 2 := by
  have balance := visit_balance hf (onX y z) (marked B C (.row z y)) (zNormal (onX y z)) (by
    intro d hd
    simp only [marked, onX, delta, zNormal, entry, leave, Prod.swap]
    by_cases ez : z = d.v.z
    · have h := uniqueZ hd (by omega)
      subst z
      by_cases ey : y = d.v.y <;>
        ((repeat' first | split) <;> (try simp only [Nat.mul_one,Nat.one_mul,Nat.zero_mul,Nat.mul_zero]) <;> omega)
    · simp [ez, Ne.symm ez])
  obtain ⟨total,_,normal⟩ := along_x ha (show y < B by omega) (show z < C by omega)
  rw [total,normal,deg_mid hy hy',deg_end hc hz] at balance
  omega

theorem cap_column_exact (hf : Faces R fs) (hb : 2 ≤ B) (hc : 2 ≤ C)
    (hz : z = 0 ∨ z+1 = C) (hx : 1 ≤ x) (hx' : x+1 < A) :
    foldSum fs.flatten (marked B C (.col z x)) = 3*B - 2 := by
  have balance := visit_balance hf (onY x z) (marked B C (.col z x)) (zNormal (onY x z)) (by
    intro d hd
    simp only [marked, onY, delta, zNormal, entry, leave, Prod.swap]
    by_cases ez : z = d.v.z
    · have h := uniqueZ hd (by omega)
      subst z
      by_cases ex : x = d.v.x <;>
        ((repeat' first | split) <;> (try simp only [Nat.mul_one,Nat.one_mul,Nat.zero_mul,Nat.mul_zero]) <;> omega)
    · simp [ez, Ne.symm ez])
  obtain ⟨total,normal⟩ := along_y hb (show x < A by omega) (show z < C by omega)
  rw [total,normal,deg_mid hx hx',deg_end hc hz] at balance
  omega

theorem side_row_exact (hf : Faces R fs) (ha : 2 ≤ A) (hb : 2 ≤ B)
    (hy : y = 0 ∨ y+1 = B) (hz : 2 ≤ z) (hz' : z+3 ≤ C) :
    foldSum fs.flatten (marked B C (.side y z)) = 3*A - 2 := by
  have balance := visit_balance hf (onX y z) (marked B C (.side y z)) (yNormal (onX y z)) (by
    intro d hd
    simp only [marked, onX, delta, yNormal, entry, leave, Prod.swap, onSide, decide_eq_true_eq]
    by_cases ey : y = d.v.y
    · have h := uniqueY hd (by omega)
      subst y
      by_cases ez : z = d.v.z <;>
        ((repeat' first | split) <;> (try simp only [Nat.mul_one,Nat.one_mul,Nat.zero_mul,Nat.mul_zero]) <;> omega)
    · simp [ey, Ne.symm ey])
  obtain ⟨total,normal,_⟩ := along_x ha (show y < B by omega) (show z < C by omega)
  rw [total,normal,deg_end hb hy,deg_mid (t := z) (n := C) (by omega) (by omega)] at balance
  omega

#check cap_row_exact
#check cap_column_exact
#check side_row_exact
#print axioms cap_row_exact
#print axioms cap_column_exact
#print axioms side_row_exact
end GridGenus
