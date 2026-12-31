import Orbits
import Upper
namespace GridGenus
open List
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {α β : Type} {A B C : Nat}

def cubes (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C) : Rotation A B C where
  next := Upper.nxt A B C
  ok := Upper.local_ok ha hb hc
  inj := Upper.local_inj ha hb hc
  cycle := Upper.local_cycle ha hb hc

theorem Faces.length {R : Rotation A B C} {fs : List (List Corner)}
    (hf : Faces R fs) (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C) :
    fs.flatten.length = 2 * edges A B C := by
  rw [hf.perm.length_eq, corners, length_map, dart_count ha hb hc]

theorem Faces.unique {R : Rotation A B C} {fs : List (List Corner)}
    (hf : Faces R fs) {w : List Corner} (hw : w ∈ fs) : (w.map entry).Nodup := by
  have h := hf.perm.map entry
  rw [entry_perm] at h
  have hn := h.nodup_iff.mpr (nd_darts ..)
  obtain ⟨x,y,rfl⟩ := mem_iff_append.mp hw
  simp only [flatten_append, flatten_cons, map_append] at hn
  exact (pairwise_append.mp (pairwise_append.mp hn).2.1).1

theorem rev_perm (A B C : Nat) :
    ((darts A B C).map Prod.swap).Perm (darts A B C) := by
  refine self_perm (ndmap (nd_darts ..) ?_) (by simp) ?_
  · intro a _ b _ e
    simpa using congrArg Prod.swap e
  · intro d hd; obtain ⟨⟨p,v⟩,h,rfl⟩ := mem_map.mp hd
    obtain ⟨u,v,s⟩ := mem_darts.mp h
    exact mem_darts.mpr ⟨v,u,step_rev s⟩

def fourth (R : Rotation A B C) (x : Dart) :=
  stepD R (stepD R (stepD R (stepD R x)))

def longD (R : Rotation A B C) (x : Dart) : Nat := if fourth R x = x then 0 else 1

theorem long_start {R : Rotation A B C} {w : List Corner} {a : Corner}
    (h : closed (a::w)) (hn : ((a::w).map entry).Nodup)
    (he : ∀ d ∈ a::w, stepD R (entry d) = leave d)
    (hl : 4 ≤ w.length) : longD R (entry a) = 1 := by
  obtain ⟨_,s,hh⟩ := h
  match w with
  | [] | [_] | [_,_] | [_,_,_] => simp at hl
  | b::c::d::e::t =>
    simp only [walk] at hh
    have off := (nodup_cons.mp hn).1
    have h₁ : fourth R (entry a) = entry e := by
      unfold fourth
      rw [he a (by simp), hh.2.1, he b (by simp), hh.2.2.1,
        he c (by simp), hh.2.2.2.1, he d (by simp), hh.2.2.2.2.1]
    have h₂ : entry e ≠ entry a := by
      intro eq
      apply off
      simp [eq]
    simp [longD, h₁, h₂]

theorem long_walk {R : Rotation A B C} {fs : List (List Corner)} (hf : Faces R fs)
    {w : List Corner} (hw : w ∈ fs) (hl : 4 < w.length) :
    foldSum w (fun d => longD R (entry d)) = w.length := by
  suffices hx : ∀ d ∈ w, longD R (entry d) = 1 by
    rw [sum_eq w (g := fun _ => 1) hx, sum_const, Nat.mul_one]
  intro d hd
  obtain ⟨x,y,rfl⟩ := mem_iff_append.mp hd
  have hp : (d::(y++x)).Perm (x ++ d::y) := by
    simpa only [cons_append] using
      (perm_append_comm (l₁ := d::y) (l₂ := x))
  have h := walk_turn (hf.cycles _ hw)
  rw [cons_append] at h
  refine long_start h ((hp.map entry).nodup_iff.mpr (hf.unique hw)) ?_ ?_
  · intro e he
    have hq := (mem_corners (hf.perm.subset (mem_flatten.mpr ⟨_,hw,hp.subset he⟩))).2
    exact Prod.ext rfl hq.symm
  · simp at hl ⊢; omega

theorem excess_sum {R : Rotation A B C} (fs : List (List Corner))
    (h : ∀ w ∈ fs, 4 < w.length → foldSum w (fun d => longD R (entry d)) = w.length) :
    fs.flatten.length ≤ 4 * fs.length ∨
    fs.flatten.length + 4 ≤ 4 * fs.length + foldSum fs.flatten (fun d => longD R (entry d)) := by
  induction fs with
  | nil => left; simp
  | cons w fs ih =>
    have h₁ := ih (fun t ht => h t (mem_cons_of_mem _ ht))
    simp only [flatten_cons,length_append,length_cons,sum_cat]
    by_cases h₂ : 4 < w.length
    · have h₃ := h w (by simp) h₂; omega
    · omega

theorem face_budget {R : Rotation A B C} {fs : List (List Corner)} (hf : Faces R fs)
    (p : Nat) (h : foldSum (darts A B C) (longD R) ≤ p) :
    fs.flatten.length ≤ 4 * fs.length + (p - 4) := by
  have hx := (hf.perm.map entry)
  rw [entry_perm] at hx
  have he := sum_perm hx (longD R)
  rw [sum_map] at he
  have hs := excess_sum fs (R := R) (fun _ hw hl => long_walk hf hw hl)
  omega

theorem rim_symm {p v : Point} (hs : Step p v) (h : Upper.Rim A B C v p) :
    Upper.Rim A B C p v := by
  unfold Upper.Rim at *
  rcases hs with ⟨s,hy,hz⟩ | ⟨s,hx,hz⟩ | ⟨s,hx,hy⟩ <;>
    simp [*, ne_comm] at * <;> assumption

theorem pair_bound (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C) {p v : Point}
    (hd : (p,v) ∈ darts A B C) (f : Dart → Nat)
    (hr : Upper.Rim A B C p v → f (p,v) = 1) :
    longD (cubes ha hb hc) (p,v) + longD (cubes ha hb hc) (v,p) ≤ f (p,v) := by
  obtain ⟨hp,hv,hs⟩ := mem_darts.mp hd
  have h₁ := Upper.short_or_rim ha hb hc hp hv hs
  have h₂ := Upper.short_or_rim ha hb hc hv hp (step_rev hs)
  have toD : ∀ x y, Upper.Four A B C x y → longD (cubes ha hb hc) (x,y) = 0 :=
    fun x y e => if_pos e
  have lim : ∀ x y, longD (cubes ha hb hc) (x,y) ≤ 1 := by
    intro x y; unfold longD; split <;> omega
  rcases h₁ with a | ⟨a,b⟩
  · rw [toD p v a]
    rcases h₂ with b | ⟨b,_⟩
    · rw [toD v p b]; omega
    · rw [hr (rim_symm hs b)]; have := lim v p; omega
  · rw [hr a, toD v p b]; have := lim p v; omega

theorem total_long (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C)
    (f : Dart → Nat) (hr : ∀ p v, Upper.Rim A B C p v → f (p,v) = 1) (n : Nat)
    (ht : foldSum (darts A B C) f = 2*n) :
    foldSum (darts A B C) (longD (cubes ha hb hc)) ≤ n := by
  let g := longD (cubes ha hb hc)
  have he := sum_perm (rev_perm A B C) g
  rw [sum_map] at he
  have hs := sum_le (darts A B C) (f := fun d => g d + g d.swap) (g := f)
    (fun ⟨p,v⟩ hd => pair_bound ha hb hc hd f (hr p v))
  rw [distribute, he, ht] at hs
  unfold g at hs; omega

end GridGenus

