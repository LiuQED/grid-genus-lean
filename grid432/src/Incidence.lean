import Tags
namespace GridGenus
open List
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {α β : Type} {A B C : Nat}

def degree (A B C : Nat) (v : Point) := deg A v.x + deg B v.y + deg C v.z

theorem visits (R : Rotation A B C) (f : Point → Nat) :
    foldSum (corners R) (fun d => f d.v) =
      foldSum (points A B C) (fun v => degree A B C v * f v) := by
  have h := sum_darts A B C (fun e => f e.2)
  simp only [sum_const] at h
  unfold corners; rw [sum_map]
  simpa only [cornerOf, degree, deg, Nat.add_mul] using h

/-- The incoming and outgoing exceptional visits are counted in pairs.
    To prove oddness we do not have to count how many such pairs there are. -/
theorem visit_parity (R : Rotation A B C) (f : Point → Nat) (hit : Corner → Nat)
    (normal : Dart → Nat)
    (hs : ∀ d, good A B C d →
      hit d + (normal (entry d) + normal (leave d).swap) = f d.v)
    (oddDegree : foldSum (points A B C) (fun v => degree A B C v * f v) % 2 = 1) :
    foldSum (corners R) hit % 2 = 1 := by
  have eq := sum_eq (corners R) (f := fun d => hit d + (normal (entry d) + normal (leave d).swap))
    (g := fun d => f d.v) (fun d hd => hs d (mem_corners hd).1)
  rw [distribute,distribute,visits] at eq
  have x := congrArg (fun l => foldSum l normal) (entry_perm R)
  have y := sum_perm (((leave_perm R).map Prod.swap).trans (rev_perm A B C)) normal

  rw [sum_map] at x
  rw [sum_map,sum_map] at y
  omega

theorem eval_delta {n i : Nat} (h : i < n) (g : Nat → Nat) :
    foldSum (range n) (fun t => g t * delta i t) = g i := by
  rw [sum_eq _ (g := fun t => g i * delta i t) (by
    intro t _; unfold delta; split <;> simp_all), mul_sum, delta_sum h, Nat.mul_one]

def onX (y z : Nat) (v : Point) := delta y v.y * delta z v.z
def onY (x z : Nat) (v : Point) := delta x v.x * delta z v.z

theorem visitsX {y z : Nat} (ha : 2 ≤ A) (hy : y < B) (hz : z < C)
    (h : deg B y + deg C z = 3) (ho : A%2=1) :
    foldSum (points A B C) (fun v => degree A B C v * onX y z v) % 2 = 1 := by
  have a := box_product A B C (deg A) (delta y) (delta z)
  have b := box_product A B C (fun _ => 1) (fun t => deg B t * delta y t) (delta z)
  have c := box_product A B C (fun _ => 1) (delta y) (fun t => deg C t * delta z t)
  simp only [deg_sum ha, sum_range, eval_delta hy, eval_delta hz, delta_sum hy, delta_sum hz,
    Nat.one_mul, Nat.mul_one] at a b c
  have e : foldSum (points A B C) (fun v => degree A B C v * onX y z v) =
      2*(A-1) + A * (deg B y + deg C z) := by
    rw [Nat.mul_add, ← a, ← b, ← c, ← distribute, ← distribute]
    apply sum_eq; intro v _
    simp only [degree,onX,Nat.add_mul]; ac_rfl
  rw [e,h]; omega

theorem visitsY {x z : Nat} (hb : 2 ≤ B) (hx : x < A) (hz : z < C)
    (h : deg A x + deg C z = 3) (ho : B%2=1) :
    foldSum (points A B C) (fun v => degree A B C v * onY x z v) % 2 = 1 := by
  have a := box_product A B C (fun t => deg A t * delta x t) (fun _ => 1) (delta z)
  have b := box_product A B C (delta x) (deg B) (delta z)
  have c := box_product A B C (delta x) (fun _ => 1) (fun t => deg C t * delta z t)
  simp only [deg_sum hb, sum_range, eval_delta hx, eval_delta hz, delta_sum hx, delta_sum hz,
    Nat.one_mul, Nat.mul_one] at a b c
  have e : foldSum (points A B C) (fun v => degree A B C v * onY x z v) =
      2*(B-1) + (deg A x * B + B * deg C z) := by
    rw [← a, ← b, ← c, ← distribute, ← distribute]
    apply sum_eq; intro v _
    simp only [degree,onY,Nat.add_mul]; ac_rfl
  rw [e, Nat.mul_comm (deg A x), ← Nat.mul_add,h]; omega

theorem point_ext {p q : Point} (x : p.x = q.x) (y : p.y = q.y) (z : p.z = q.z) : p = q := by
  cases p; cases q; simp_all

theorem uniqueZ {d : Corner} (h : good A B C d) (he : d.v.z = 0 ∨ d.v.z+1 = C) :
    d.p.z = d.v.z ∨ d.q.z = d.v.z := by
  obtain ⟨hp,hv,hq,sp,sq,ne⟩ := h
  have hn : ¬(d.p.x = d.q.x ∧ d.p.y = d.q.y ∧ d.p.z = d.q.z) := by
    rintro ⟨hx,hy,hz⟩; apply ne; exact point_ext hx hy hz
  unfold inside at hp hv hq
  unfold Step close at sp sq
  omega

theorem uniqueY {d : Corner} (h : good A B C d) (he : d.v.y = 0 ∨ d.v.y+1 = B) :
    d.p.y = d.v.y ∨ d.q.y = d.v.y := by
  obtain ⟨hp,hv,hq,sp,sq,ne⟩ := h
  have hn : ¬(d.p.x = d.q.x ∧ d.p.y = d.q.y ∧ d.p.z = d.q.z) := by
    rintro ⟨hx,hy,hz⟩; apply ne; exact point_ext hx hy hz
  unfold inside at hp hv hq
  unfold Step close at sp sq
  omega

end GridGenus

