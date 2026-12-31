import Parity

/-!
Retaining each face's odd incidences separately gives more information than
only counting the odd incidences of the union. Every required line has an
odd number of incident faces of odd multiplicity. Consequently, every line
for which this number exceeds one consumes at least two units of excess.
-/

namespace GridGenus
open List
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {A B C : Nat} {R : Rotation A B C} {fs : List (List Corner)}

/-- Number of faces that record line t an odd number of times. -/
def oddFaces (B C : Nat) (fs : List (List Corner)) (t : Tag) : Nat :=
  foldSum fs (fun w => foldSum w (marked B C t) % 2)

private theorem odd_flat (B C : Nat) (fs : List (List Corner)) (t : Tag) :
    oddFaces B C fs t % 2 = foldSum fs.flatten (marked B C t) % 2 := by
  induction fs with
  | nil => rfl
  | cons w fs ih =>
    unfold oddFaces at ih ⊢
    rw [sum_cons,flatten_cons,sum_cat]
    omega

theorem oddFaces_odd (hf : Faces R fs) (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 3 ≤ C)
    (ho : A%2 = 1) (t : Tag) (ht : t ∈ needs A B C) : oddFaces B C fs t % 2 = 1 := by
  rw [odd_flat,sum_perm hf.perm]
  exact tag_odd R ha hb hc ho t ht

/-- The packed list has an extra key for all omitted labels. Its contribution
is nonnegative, so it can be discarded when counting only required labels. -/
private theorem required_score (B C : Nat) (ts : List Tag) (hn : ts.Nodup)
    (w : List Corner) :
    foldSum ts (fun t => foldSum w (marked B C t) % 2) ≤
      odd (tagsU ts hn) (w.flatMap (samplesOf B C ts)) := by
  let h := fun k : Key ts => (w.flatMap (samplesOf B C ts)).count k % 2
  change _ ≤ foldSum (none :: ts.attach.map some) h
  rw [sum_cons,sum_map]
  have he : foldSum ts.attach (fun x => h (some x)) =
      foldSum ts (fun t => foldSum w (marked B C t) % 2) := by
    have eq := sum_map ts.attach Subtype.val (fun t => foldSum w (marked B C t) % 2)
    rw [show ts.attach.map Subtype.val = ts by simp] at eq
    rw [eq]
    apply sum_eq
    intro a _
    unfold h
    rw [sum_count,sum_eq _ (g := marked B C a.val) (fun d _ => sample_count B C ts a d)]
  rw [he]
  omega

private theorem all_faces_score (B C : Nat) (ts : List Tag) (fs : List (List Corner))
    (hs : ∀ w ∈ fs, foldSum ts (fun t => foldSum w (marked B C t) % 2) + 4 ≤ w.length) :
    foldSum ts (oddFaces B C fs) + 4 * fs.length ≤ fs.flatten.length := by
  induction fs with
  | nil =>
    change foldSum ts (fun _ => 0) + 0 ≤ 0
    simp [sum_const]
  | cons w fs ih =>
    have h := ih (fun u hu => hs u (mem_cons_of_mem _ hu))
    have hw := hs w (mem_cons_self ..)
    unfold oddFaces at h ⊢
    simp only [sum_cons, distribute, length_cons, flatten_cons, length_append]
    omega

/-- The sum of the k(t) is bounded by the total excess, before subtracting
one unavoidable contribution from every required line. -/
theorem oddFaces_total (hf : Faces R fs) (hb : 2 ≤ B) (hc : 3 ≤ C) :
    foldSum (needs A B C) (oddFaces B C fs) + 4 * fs.length ≤ fs.flatten.length := by
  apply all_faces_score
  intro w hw
  have hn : (needs A B C).Nodup := needs_nd hb (by omega)
  have req := required_score B C _ hn w
  have loc := actual_local (tagsU _ hn)
    (fun z y => pack (needs A B C) (.row z y))
    (fun z x => pack (needs A B C) (.col z x))
    (fun y z => pack (needs A B C) (.side y z)) A B C hc w (hf.ok w hw)
  unfold samplesOf at req
  omega

theorem line_excess (hf : Faces R fs) (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 3 ≤ C)
    (ho : A%2 = 1) :
    foldSum (needs A B C) (fun t => oddFaces B C fs t - 1) + quota A B C +
      4 * fs.length ≤ fs.flatten.length := by
  have h := oddFaces_total hf hb hc
  have eq := sum_eq (needs A B C) (f := oddFaces B C fs)
    (g := fun t => (oddFaces B C fs t - 1) + 1)
    (fun t ht => by
      have := oddFaces_odd hf ha hb hc ho t ht
      change oddFaces B C fs t = oddFaces B C fs t - 1 + 1
      omega)
  rw [distribute,sum_const,needs_length,Nat.mul_one] at eq
  rwa [← eq]

private theorem extra_cost (ts : List Tag) (k : Tag → Nat)
    (ho : ∀ t ∈ ts, k t % 2 = 1) :
    2 * (ts.filter (fun t => decide (1 < k t))).length ≤ foldSum ts (fun t => k t - 1) := by
  induction ts with
  | nil => simp [sum_nil]
  | cons t ts ih =>
    have h := ih (fun a ha => ho a (mem_cons_of_mem _ ha))
    have ht := ho t (mem_cons_self ..)
    rw [filter_cons,sum_cons]
    simp only [decide_eq_true_eq]
    split
    · rw [length_cons]; omega
    · omega

theorem multiplicity (hf : Faces R fs) (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 3 ≤ C)
    (ho : A%2 = 1) (budget : fs.flatten.length ≤ 4*fs.length + quota A B C + 6) :
    foldSum (needs A B C) (fun t => oddFaces B C fs t - 1) ≤ 6 ∧
    ((needs A B C).filter (fun t => decide (1 < oddFaces B C fs t))).length ≤ 3 := by
  have he := line_excess hf ha hb hc ho
  have price := extra_cost _ _ (oddFaces_odd hf ha hb hc ho)
  omega

#print axioms oddFaces_odd
#print axioms line_excess
#print axioms multiplicity
end GridGenus
