import Box
import Upper

/-!
Each axis perpendicular to a rim edge is fixed to an endpoint. Exactly
one of those two endpoints must be the last vertex of an odd-sized axis.
The indicator therefore splits into two disjoint products.
-/
namespace GridGenus.Upper
open List
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {A B C n t : Nat}

noncomputable def rimWeight (A B C : Nat) (d : Dart) : Nat := by
  classical exact if Rim A B C d.1 d.2 then 1 else 0

def perimeter (A B C : Nat) : Nat :=
  if A%2 = 0 then 0
  else if B%2 = 0 then 2*(B-1) + 2*(C-1)
  else 2*(A+B+C-3)

private noncomputable def o (n t : Nat) : Nat := by
  classical exact if ordinary n t then 1 else 0

private noncomputable def l (n t : Nat) : Nat := by
  classical exact if leftover n t then 1 else 0

private theorem o_count (hn : 2 ≤ n) :
    foldSum (range n) (o n) = if n%2 = 0 then 2 else 1 := by
  split
  · have h : o n = fun t => delta 0 t + delta (n-1) t := by
      funext t
      unfold o ordinary delta
      split <;> split <;> split <;> omega
    rw [h, distribute, delta_sum (by omega), delta_sum (by omega)]
  · have h : o n = delta 0 := by
      funext t
      unfold o ordinary delta
      split <;> split <;> omega
    rw [h, delta_sum (by omega)]

private theorem l_count (hn : 2 ≤ n) :
    foldSum (range n) (l n) = if n%2 = 0 then 0 else 1 := by
  split
  · have h : l n = fun _ => 0 := by
      funext t
      unfold l leftover
      split <;> omega
    rw [h, sum_const, Nat.mul_zero]
  · have h : l n = delta (n-1) := by
      funext t
      unfold l leftover delta
      split <;> split <;> omega
    rw [h, delta_sum (by omega)]

private theorem edge_pair (hA : 2 ≤ A) (hB : 2 ≤ B)
    (x y : Nat) (P : Prop) [Decidable P] (h : P ↔ Border A x B y) :
    (if P then 1 else 0) = o A x * l B y + l A x * o B y := by
  unfold o l
  by_cases hp : P
  · rw [if_pos hp]
    have e := h.mp hp
    unfold Border ordinary leftover at *
    split <;> split <;> split <;> split <;> omega
  · rw [if_neg hp]
    have e := mt h.mpr hp
    unfold Border ordinary leftover at *
    split <;> split <;> split <;> split <;> omega

private theorem line_weight (ht : t < n) (f : Nat → Nat) (c : Nat)
    (h : ∀ s, s ≠ t → f s = c) : foldSum (line n t) f = deg n t * c := by
  have e := sum_eq (line n t) (f:=f) (g:=fun _ => c) (by
    intro s hs
    apply h
    have k := ((mem_line ht).mp hs).2
    unfold close at k
    omega)
  rw [e, sum_const]
  rfl

private noncomputable def weights (A B C : Nat) (v : Point) : Nat :=
  (deg A v.x * o B v.y * l C v.z + deg A v.x * l B v.y * o C v.z) +
  (o A v.x * deg B v.y * l C v.z + l A v.x * deg B v.y * o C v.z) +
  (o A v.x * l B v.y * deg C v.z + l A v.x * o B v.y * deg C v.z)

private theorem weight_sum (hA : 2 ≤ A) (hB : 2 ≤ B) (hC : 2 ≤ C) :
    foldSum (darts A B C) (rimWeight A B C) = foldSum (points A B C) (weights A B C) := by
  classical
  rw [sum_darts]
  apply sum_eq
  intro v hv
  obtain ⟨hx, hy, hz⟩ := mem_points.mp hv
  have ex := line_weight hx (fun x => rimWeight A B C (⟨x,v.y,v.z⟩,v))
    (o B v.y * l C v.z + l B v.y * o C v.z) (by
      intro x h
      unfold rimWeight
      exact edge_pair hB hC v.y v.z _ (by simp [Rim,h]))
  have ey := line_weight hy (fun y => rimWeight A B C (⟨v.x,y,v.z⟩,v))
    (o A v.x * l C v.z + l A v.x * o C v.z) (by
      intro y h
      unfold rimWeight
      exact edge_pair hA hC v.x v.z _ (by simp [Rim,h]))
  have ez := line_weight hz (fun z => rimWeight A B C (⟨v.x,v.y,z⟩,v))
    (o A v.x * l B v.y + l A v.x * o B v.y) (by
      intro z h
      unfold rimWeight
      exact edge_pair hA hB v.x v.y _ (by simp [Rim,h]))
  rw [ex,ey,ez]
  simp only [Nat.mul_add, weights]
  ac_rfl

theorem rim_count (hA : 2 ≤ A) (hB : 2 ≤ B) (hC : 2 ≤ C)
    (h₁ : A%2=0 → B%2=0) (h₂ : B%2=0 → C%2=0) :
    foldSum (darts A B C) (rimWeight A B C) = 2 * perimeter A B C := by
  rw [weight_sum hA hB hC]
  unfold weights
  simp only [distribute, box_product, deg_sum hA, deg_sum hB, deg_sum hC,
    o_count hA, o_count hB, o_count hC, l_count hA, l_count hB, l_count hC, perimeter]
  split <;> split <;> split <;> omega

end GridGenus.Upper

