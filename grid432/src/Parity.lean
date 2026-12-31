import Incidence
import Local
namespace GridGenus
open List
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {α β : Type} {A B C : Nat}

theorem tag_odd (R : Rotation A B C) (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 3 ≤ C)
    (ho : A%2=1) (t : Tag) (ht : t ∈ needs A B C) :
    foldSum (corners R) (marked B C t) % 2 = 1 := by
  cases t with
  | row z y =>
    have h : (z = 0 ∨ z+1=C) ∧ 1 ≤ y ∧ y+1<B := by
      simp [needs, pairTags] at ht
      rcases ht with ⟨i,hi,e⟩ | ⟨i,hi,e⟩ <;> omega
    refine visit_parity R (onX y z) _
      (fun d => if d.1.z = d.2.z then 0 else onX y z d.2) ?_
      (visitsX ha (by omega) (by omega)
        (by rw [deg_mid h.2.1 h.2.2, deg_end (by omega) h.1]) ho)
    intro d hd
    simp only [marked, onX, delta, entry, leave, Prod.swap]
    by_cases hz : z = d.v.z
    · have he : d.v.z = 0 ∨ d.v.z+1=C := by omega
      have u := uniqueZ hd he
      subst z
      by_cases hy : y = d.v.y <;>
        ((repeat' first | split) <;> (try simp only [Nat.mul_one,Nat.one_mul,Nat.zero_mul,Nat.mul_zero]) <;> omega)
    · simp [hz, Ne.symm hz]
  | col z x =>
    have h : (z = 0 ∨ z+1=C) ∧ 1 ≤ x ∧ x+1<A ∧ B%2=1 := by
      simp [needs, pairTags] at ht
      rcases ht with ⟨i,hi,e⟩ | ⟨i,hi,e⟩ <;> split at hi <;> omega
    refine visit_parity R (onY x z) _
      (fun d => if d.1.z = d.2.z then 0 else onY x z d.2) ?_
      (visitsY hb (by omega) (by omega)
        (by rw [deg_mid h.2.1 h.2.2.1, deg_end (by omega) h.1]) h.2.2.2)
    intro d hd
    simp only [marked, onY, delta, entry, leave, Prod.swap]
    by_cases hz : z = d.v.z
    · have he : d.v.z = 0 ∨ d.v.z+1=C := by omega
      have u := uniqueZ hd he
      subst z
      by_cases hx : x = d.v.x <;>
        ((repeat' first | split) <;> (try simp only [Nat.mul_one,Nat.one_mul,Nat.zero_mul,Nat.mul_zero]) <;> omega)
    · simp [hz, Ne.symm hz]
  | side y z =>
    have h : (y = 0 ∨ y+1=B) ∧ 2 ≤ z ∧ z+3≤C := by
      simp [needs, pairTags] at ht
      rcases ht with ⟨i,hi,e⟩ | ⟨i,hi,e⟩ <;> omega
    refine visit_parity R (onX y z) _
      (fun d => if d.1.y = d.2.y then 0 else onX y z d.2) ?_
      (visitsX ha (by omega) (by omega)
        (by rw [deg_end hb h.1, deg_mid (by omega) (by omega)]) ho)
    intro d hd
    simp only [marked, onX, delta, entry, leave, Prod.swap, onSide, decide_eq_true_eq]
    by_cases hy : y = d.v.y
    · have he : d.v.y = 0 ∨ d.v.y+1=B := by omega
      have u := uniqueY hd he
      subst y
      by_cases hz : z = d.v.z <;>
        ((repeat' first | split) <;> (try simp only [Nat.mul_one,Nat.one_mul,Nat.zero_mul,Nat.mul_zero]) <;> omega)
    · simp [hy, Ne.symm hy]

theorem faces_total (B C : Nat) (ts : List Tag) (hn : ts.Nodup)
    (fs : List (List Corner))
    (hs : ∀ w ∈ fs, odd (tagsU ts hn) (w.flatMap (samplesOf B C ts)) + 4 ≤ w.length) :
    odd (tagsU ts hn) (fs.flatten.flatMap (samplesOf B C ts)) + 4 * fs.length ≤ fs.flatten.length := by
  induction fs with
  | nil =>
    have := basics (tagsU ts hn) []
    simp only [length_nil] at this
    simp; omega
  | cons w fs ih =>
    have h := ih (fun t ht => hs t (mem_cons_of_mem _ ht))
    have hw := hs w (mem_cons_self ..)
    have k := odd_append (tagsU ts hn) (w.flatMap (samplesOf B C ts))
      (fs.flatten.flatMap (samplesOf B C ts))
    simp only [flatten_cons, flatMap_append, length_append, length_cons]
    omega

theorem actual_quota {R : Rotation A B C} {fs : List (List Corner)} (hf : Faces R fs)
    (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 3 ≤ C) (ho : A%2=1) :
    quota A B C + 4*fs.length ≤ fs.flatten.length := by
  let ts := needs A B C
  have hn : ts.Nodup := needs_nd hb (by omega)
  have h := faces_total B C ts hn fs (fun w hw =>
    actual_local (tagsU ts hn) _ _ _ A B C hc w (hf.ok w hw))
  have m : ts.length ≤ odd (tagsU ts hn) (fs.flatten.flatMap (samplesOf B C ts)) := by
    apply tags_demand
    intro a
    rw [sum_count, sum_perm hf.perm,
      sum_eq _ (g := marked B C a.val) (fun d _ => sample_count B C ts a d)]
    exact tag_odd R ha hb hc ho _ a.property
  have eq : ts.length = quota A B C := needs_length ..
  omega

theorem min_four {R : Rotation A B C} {fs : List (List Corner)} (hf : Faces R fs) :
    4*fs.length ≤ fs.flatten.length := by
  suffices ∀ (ts : List (List Corner)), (∀ w ∈ ts, 4 ≤ w.length) →
      4*ts.length ≤ ts.flatten.length from this fs (fun w hw => (hf.ok w hw).2.2.1)
  intro ts hs
  induction ts with
  | nil => simp
  | cons w ts ih =>
    have h := ih (fun t ht => hs t (mem_cons_of_mem _ ht))
    have hw := hs w (mem_cons_self ..)
    simp only [flatten_cons, length_append, length_cons]; omega

end GridGenus

