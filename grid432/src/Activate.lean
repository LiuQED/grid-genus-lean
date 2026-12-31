import VertexCycles

namespace GridGenus.Thin
open List
set_option autoImplicit false
set_option maxHeartbeats 1000000

def slots (es : List Dart) := es.flatMap (fun d => [d,d.swap])

def turn (f : Dart → Dart) (es : List Dart) :=
  es.foldl (fun g d => swapF g d d.swap) f

variable {L : List Dart} {f : Dart → Dart} {es : List Dart} {d : Dart}
variable {A B C : Nat}

theorem slots_cons (d : Dart) (es : List Dart) :
    slots (d :: es) = d :: d.swap :: slots es := rfl

theorem turn_cons (f : Dart → Dart) (d : Dart) (es : List Dart) :
    turn f (d :: es) = turn (swapF f d d.swap) es := rfl

theorem turn_valid (hv : Valid L f) (hs : slots es ⊆ L) : Valid L (turn f es) := by
  induction es generalizing f with
  | nil => exact hv
  | cons d es ih =>
    have hd := hs (show d ∈ slots (d::es) by simp [slots_cons])
    have hr := hs (show d.swap ∈ slots (d::es) by simp [slots_cons])
    exact ih (valid_swap hv hd hr) (fun _ h => hs (by simp [slots_cons,h]))

theorem turn_off (hd : d ∉ slots es) : turn f es d = f d := by
  induction es generalizing f with
  | nil => rfl
  | cons a es ih =>
    simp only [slots_cons,mem_cons,not_or] at hd
    rw [turn_cons,ih hd.2.2]
    simp [swapF,hd.1,hd.2.1]

theorem slots_cat (es ts : List Dart) : slots (es ++ ts) = slots es ++ slots ts :=
  flatMap_append

theorem turn_cat (f : Dart → Dart) (es ts : List Dart) :
    turn f (es ++ ts) = turn (turn f es) ts := foldl_append

theorem slots_swap (hd : d ∈ slots es) : d.swap ∈ slots es := by
  obtain ⟨a,ha,he⟩ := mem_flatMap.mp hd
  refine mem_flatMap.mpr ⟨a,ha,?_⟩
  simp only [mem_cons,not_mem_nil,or_false] at he ⊢
  rcases he with rfl | rfl <;> simp

theorem slots_length (es : List Dart) : (slots es).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons d es ih => simp only [slots_cons,length_cons,ih]; omega

/-- If no dart has been used twice, every activated edge reverses its input. -/
theorem turn_on (hn : (slots es).Nodup) (hd : d ∈ slots es) :
    turn f es d = f d.swap := by
  induction es generalizing f with
  | nil => contradiction
  | cons a es ih =>
    simp only [slots_cons,nodup_cons,mem_cons,not_or] at hn
    rw [turn_cons]
    simp only [slots_cons,mem_cons] at hd
    rcases hd with e | e | ht
    · subst d
      rw [turn_off hn.1.2]
      simp [swapF]
    · subst d
      rw [turn_off hn.2.1]
      simp [swapF,Ne.symm hn.1.1]
    · have hsa : d.swap ≠ a := fun eq => hn.1.2 (eq ▸ slots_swap ht)
      have hsb : d.swap ≠ a.swap := fun eq => hn.2.1 (eq ▸ slots_swap ht)
      rw [ih hn.2.2 ht]
      simp [swapF,hsa,hsb]

private theorem orbit_agree {g : Dart → Dart} (hv : Valid L f)
    (he : ∀ d ∈ L, f d = g d) {x y : Dart} (hx : x ∈ L) (h : orbit f x y) :
    orbit g x y := by
  obtain ⟨n,rfl⟩ := h
  refine ⟨n,?_⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Upper.iterate,Upper.iterate,ih,he _ (orbit_mem hv hx ⟨n,rfl⟩)]

theorem cycles_agree {g : Dart → Dart} (hv : Valid L f)
    (he : ∀ d ∈ L, f d = g d) : cycles L f = cycles L g := by
  have hg : Valid L g := ⟨by rw [← map_congr_left he]; exact hv.1,hv.2⟩
  obtain ⟨R,hi,hc⟩ := representatives hv
  rw [cycles_eq hv hi.sub hi.nd hi.sep hc]
  symm
  apply cycles_eq hg hi.sub hi.nd
  · intro a ha b hb hab
    exact hi.sep a ha b hb (orbit_agree hg (fun x hx => (he x hx).symm) (hi.sub ha) hab)
  · intro x hx
    obtain ⟨a,ha,h⟩ := hc x hx
    exact ⟨a,ha,orbit_agree hv he (hi.sub ha) h⟩

private theorem size_subset {s t : List Dart} (hn : s.Nodup) (hs : s ⊆ t) :
    s.length ≤ t.length := by
  induction s generalizing t with
  | nil => exact Nat.zero_le _
  | cons a s ih =>
    obtain ⟨l,r,rfl⟩ := mem_iff_append.mp (hs (mem_cons_self ..))
    obtain ⟨out,nd⟩ := nodup_cons.mp hn
    have h : s ⊆ l ++ r := by
      intro x hx
      have e := hs (mem_cons_of_mem a hx)
      simp only [mem_append,mem_cons] at e ⊢
      rcases e with hl | rfl | hr
      · exact Or.inl hl
      · contradiction
      · exact Or.inr hr
    have := ih nd h
    simp only [length_append,length_cons] at this ⊢
    omega

private theorem next_edge {s t : List Dart} (hs : s ⊆ t)
    (hn : s.Nodup) (ht : t.Nodup) (hlt : s.length < t.length) :
    ∃ d ∈ t, d ∉ s := by
  by_cases e : ∃ d ∈ t, d ∉ s
  · exact e
  have hts : t ⊆ s := by
    intro d hd
    by_cases hm : d ∈ s
    · exact hm
    · exact False.elim (e ⟨d,hd,hm⟩)
  have eq := (same_list hn ht (fun _ => ⟨fun h => hs h,fun h => hts h⟩)).length_eq
  omega

private theorem rev_in {d : Dart} (hd : d ∈ darts A B C) :
    d.swap ∈ darts A B C ∧ d ≠ d.swap := by
  refine ⟨(rev_perm A B C).subset (mem_map_of_mem hd),?_⟩
  obtain ⟨p,v⟩ := d
  intro he
  have eq : p = v := (Prod.mk.inj he).1
  subst v
  have h := (mem_darts.mp hd).2.2
  unfold Step close at h
  omega

private theorem finish_edges (R : Rotation A B C) (es : List Dart)
    (hs : slots es ⊆ darts A B C) (hn : (slots es).Nodup)
    (hsize : (darts A B C).length = 2 * edges A B C)
    (k : Nat) (hk : es.length + k = edges A B C) :
    cycles (darts A B C) (fun d => vert R d.swap) ≤
      cycles (darts A B C) (turn (vert R) es) + k := by
  induction k generalizing es with
  | zero =>
    have heq : (slots es).length = (darts A B C).length := by rw [slots_length]; omega
    have hp := self_perm hn heq hs
    have h := cycles_agree (g := fun d => vert R d.swap)
      (turn_valid (vertex_valid R) hs) (fun _ hd => turn_on hn (hp.symm.subset hd))
    omega
  | succ k ih =>
    obtain ⟨d,hd,hoff⟩ := next_edge hs hn (nd_darts ..) (by rw [slots_length]; omega)
    obtain ⟨hr,hne⟩ := rev_in hd
    have hroff : d.swap ∉ slots es := by
      intro hm
      exact hoff (by simpa only [Prod.swap_swap] using slots_swap hm)
    have hs' : slots (es ++ [d]) ⊆ darts A B C := by
      rw [slots_cat,append_subset]
      exact ⟨hs,by simp [slots,hd,hr]⟩
    have hn' : (slots (es ++ [d])).Nodup := by
      rw [slots_cat]
      refine ndcat hn (by simp [slots,hne]) ?_
      intro x hx hm
      simp only [slots,flatMap_singleton,mem_cons,not_mem_nil,or_false] at hm
      rcases hm with rfl | rfl <;> contradiction
    have hi := ih _ hs' hn' (by simp only [length_append,length_singleton]; omega)
    have hswap := cycles_swap_le (turn_valid (vertex_valid R) hs) hd hr
    rw [turn_cat,turn_cons] at hi
    change cycles (darts A B C) (fun d => vert R d.swap) ≤
      cycles (darts A B C) (swapF (turn (vert R) es) d d.swap) + k at hi
    omega

/-- Complete the activation by adding missing undirected edges in any order.
Each newly activated edge can create at most one additional cycle. -/
theorem saturation (R : Rotation A B C) (es : List Dart)
    (hs : slots es ⊆ darts A B C) (hn : (slots es).Nodup)
    (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C) :
    cycles (darts A B C) (fun d => vert R d.swap) + es.length ≤
      cycles (darts A B C) (turn (vert R) es) + edges A B C := by
  have h := dart_count ha hb hc
  have bound := size_subset hn hs
  rw [slots_length] at bound
  have := finish_edges R es hs hn h (edges A B C - es.length) (by omega)
  omega

#print axioms saturation
end GridGenus.Thin
