import Geometry
namespace GridGenus
open List
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {α β : Type} {A B C : Nat}

theorem sum_nil (f : α → Nat) : foldSum [] f = 0 := rfl
theorem sum_cons (f : α → Nat) (x : α) (xs : List α) :
    foldSum (x :: xs) f = f x + foldSum xs f := rfl

theorem sum_cat (xs ys : List α) (f : α → Nat) :
    foldSum (xs ++ ys) f = foldSum xs f + foldSum ys f := by
  induction xs with
  | nil => simp [sum_nil]
  | cons x xs ih => simp [sum_cons, ih, Nat.add_assoc]

theorem sum_perm {l r : List α} (h : l.Perm r) (f : α → Nat) :
    foldSum l f = foldSum r f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [sum_cons, ih]
  | swap a b t => simp only [sum_cons]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem sum_map (xs : List α) (g : α → β) (f : β → Nat) :
    foldSum (xs.map g) f = foldSum xs (fun x => f (g x)) := by
  simp [foldSum, Function.comp_def]

theorem sum_flat (xs : List α) (g : α → List β) (f : β → Nat) :
    foldSum (xs.flatMap g) f = foldSum xs (fun x => foldSum (g x) f) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [flatMap_cons, sum_cat, sum_cons, ih]

theorem sum_const (xs : List α) (n : Nat) :
    foldSum xs (fun _ => n) = xs.length * n := by simp [foldSum, map_const']

theorem sum_eq (xs : List α) {f g : α → Nat} (h : ∀ x ∈ xs, f x = g x) :
    foldSum xs f = foldSum xs g := congrArg List.sum (map_congr_left h)

theorem sum_le (xs : List α) {f g : α → Nat} (h : ∀ x ∈ xs, f x ≤ g x) :
    foldSum xs f ≤ foldSum xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    exact Nat.add_le_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem sum_mul (xs : List α) (f : α → Nat) (n : Nat) :
    foldSum xs (fun x => f x * n) = foldSum xs f * n := by
  induction xs with
  | nil => simp [sum_nil]
  | cons _ _ ih => simp [sum_cons, ih, Nat.add_mul]

theorem mul_sum (xs : List α) (n : Nat) (f : α → Nat) :
    foldSum xs (fun x => n * f x) = n * foldSum xs f := by
  induction xs with
  | nil => simp [sum_nil]
  | cons _ _ ih => simp [sum_cons, ih, Nat.mul_add]

theorem sum_count [DecidableEq β] (xs : List α) (f : α → List β) (k : β) :
    (xs.flatMap f).count k = foldSum xs (fun x => (f x).count k) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [sum_cons, flatMap_cons, count_append, ih]

theorem ndmap {xs : List α} {f : α → β} (h : xs.Nodup)
    (hi : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) : (xs.map f).Nodup :=
  pairwise_map.mpr (Pairwise.imp_of_mem (fun {a b} ha hb (hn : a ≠ b) e => hn (hi a ha b hb e)) h)

theorem ndflat {xs : List α} {f : α → List β} (h : xs.Nodup)
    (hs : ∀ x ∈ xs, (f x).Nodup)
    (hi : ∀ x ∈ xs, ∀ y ∈ xs, ∀ b ∈ f x, b ∈ f y → x = y) : (xs.flatMap f).Nodup := by
  refine pairwise_flatMap.mpr ⟨hs, Pairwise.imp_of_mem ?_ h⟩
  intro x y hx hy ne a ha b hb e
  subst b; exact ne (hi x hx y hy a ha hb)

theorem ndcat {l r : List α} (hl : l.Nodup) (hr : r.Nodup)
    (h : ∀ x ∈ l, x ∈ r → False) : (l ++ r).Nodup := by
  refine pairwise_append.mpr ⟨hl, hr, ?_⟩
  intro a ha b hb eq
  subst b; exact h a ha hb

theorem count_nd [DecidableEq α] {l : List α} (h : l.Nodup) (a : α) :
    l.count a = if a ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨out, hl⟩ := nodup_cons.mp h
    by_cases hx : a = x
    · subst a; simp [count_eq_zero.mpr out]
    · simp [List.count_cons, hx, Ne.symm hx, ih hl]

theorem same_list [DecidableEq α] {l r : List α}
    (hl : l.Nodup) (hr : r.Nodup) (h : ∀ x, x ∈ l ↔ x ∈ r) : l.Perm r := by
  apply perm_iff_count.mpr
  intro x; rw [count_nd hl, count_nd hr]; simp [h]

theorem sum_range (n : Nat) :
    foldSum (range n) (fun _ => 1) = n := by simp [sum_const]

def delta (a b : Nat) := if a = b then 1 else 0

theorem delta_sum {n i : Nat} (h : i < n) :
    foldSum (range n) (delta i) = 1 := by
  unfold delta
  rw [totalIndicator _ _ nodup_range, if_pos (mem_range.mpr h)]

end GridGenus

