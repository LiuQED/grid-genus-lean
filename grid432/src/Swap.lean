import Orbits

/-!
Cycles of a permutation of a finite list of darts. Swapping two outgoing
images increases the number of cycles by at most one. If the two darts
belong to distinct cycles, it decreases that number by at least one.
-/

namespace GridGenus.Thin
open List Upper
set_option autoImplicit false
set_option maxHeartbeats 1000000

def Valid (L : List Dart) (f : Dart → Dart) := (L.map f).Perm L ∧ L.Nodup

def orbit (f : Dart → Dart) (a b : Dart) := ∃ n, iterate f n a = b

def swapF (f : Dart → Dart) (a b x : Dart) : Dart :=
  if x = a then f b else if x = b then f a else f x

variable {L R : List Dart} {f : Dart → Dart} {a b c : Dart}

theorem orbit_refl (f : Dart → Dart) (a : Dart) : orbit f a a := ⟨0,rfl⟩

theorem orbit_step (f : Dart → Dart) (a : Dart) : orbit f a (f a) := ⟨1,rfl⟩

theorem orbit_trans (hab : orbit f a b) (hbc : orbit f b c) : orbit f a c := by
  obtain ⟨n,rfl⟩ := hab
  obtain ⟨m,rfl⟩ := hbc
  refine ⟨n+m,?_⟩
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.add_succ,iterate,iterate,ih]

theorem valid_mem (hv : Valid L f) (ha : a ∈ L) : f a ∈ L :=
  hv.1.subset (mem_map_of_mem ha)

theorem orbit_mem (hv : Valid L f) (ha : a ∈ L) (hab : orbit f a b) : b ∈ L := by
  obtain ⟨n,rfl⟩ := hab
  induction n with
  | zero => exact ha
  | succ n ih => rw [iterate]; exact valid_mem hv ih

/-- A forward-invariant set in a finite permutation is invariant backwards.
Its indicator cannot increase strictly at any dart, since its sum is fixed. -/
private theorem backwards (hv : Valid L f) (ha : a ∈ L) : orbit f (f a) a := by
  classical
  let g := fun x => if orbit f (f a) x then 1 else 0
  have mono : ∀ x, g x ≤ g (f x) := by
    intro x
    unfold g
    by_cases h : orbit f (f a) x
    · rw [if_pos h,if_pos (orbit_trans h (orbit_step f x))]; exact Nat.le_refl _
    · rw [if_neg h]
      exact Nat.zero_le _
  have h := sum_perm hv.1 g
  rw [sum_map] at h
  obtain ⟨l,r,eq⟩ := mem_iff_append.mp ha
  rw [eq, sum_cat, sum_cons, sum_cat, sum_cons] at h
  have hl := sum_le l (f := g) (g := fun x => g (f x)) (fun x _ => mono x)
  have hr := sum_le r (f := g) (g := fun x => g (f x)) (fun x _ => mono x)
  have h1 : g (f a) = 1 := if_pos (orbit_refl f (f a))
  by_cases he : orbit f (f a) a
  · exact he
  · have h0 : g a = 0 := if_neg he
    omega

theorem orbit_symm (hv : Valid L f) (ha : a ∈ L) (hab : orbit f a b) :
    orbit f b a := by
  obtain ⟨n,rfl⟩ := hab
  induction n with
  | zero => exact orbit_refl _ _
  | succ n ih =>
    exact orbit_trans (backwards hv (orbit_mem hv ha ⟨n,rfl⟩)) ih

private def flipAt (a b x : Dart) := if x = a then b else if x = b then a else x

private theorem flip_twice (a b x : Dart) : flipAt a b (flipAt a b x) = x := by
  by_cases h : x = a
  · subst x
    by_cases e : b = a <;> simp [flipAt,e]
  by_cases e : x = b
  · subst x
    simp [flipAt,h]
  simp [flipAt,h,e]

theorem valid_swap (hv : Valid L f) (ha : a ∈ L) (hb : b ∈ L) :
    Valid L (swapF f a b) := by
  have hp : (L.map (flipAt a b)).Perm L := by
    refine self_perm (ndmap hv.2 ?_) (by simp) ?_
    · intro x _ y _ e
      have := congrArg (flipAt a b) e
      rwa [flip_twice,flip_twice] at this
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
      unfold flipAt
      split <;> first | assumption | split <;> assumption
  have eq : swapF f a b = f ∘ flipAt a b := by
    funext x
    simp only [Function.comp_apply,flipAt,swapF]
    split <;> first | rfl | split <;> rfl
  rw [eq]
  exact ⟨by rw [← map_map]; exact (hp.map f).trans hv.1, hv.2⟩

theorem iter_start (f : Dart → Dart) (n : Nat) (x : Dart) :
    iterate f (n+1) x = iterate f n (f x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate,ih]; rfl

private theorem path_to_b {x : Dart} (hne : ¬ orbit f x a) (hxb : orbit f x b) :
    orbit (swapF f a b) x b := by
  obtain ⟨n,h⟩ := hxb
  induction n generalizing x with
  | zero => exact ⟨0,h⟩
  | succ n ih =>
    by_cases e : x = b
    · subst x; exact orbit_refl ..
    have ne : x ≠ a := fun eq => hne ⟨0,eq⟩
    have fst : orbit (swapF f a b) x (f x) := by
      have st := orbit_step (swapF f a b) x
      simpa [swapF,e,ne] using st
    rw [iter_start] at h
    exact orbit_trans fst (ih (fun hxa => hne (orbit_trans (orbit_step f x) hxa)) h)

theorem orbit_merge (hv : Valid L f) (_ha : a ∈ L) (hb : b ∈ L)
    (hne : ¬ orbit f a b) : orbit (swapF f a b) a b := by
  have hno : ¬ orbit f (f b) a :=
    fun h => hne (orbit_symm hv hb (orbit_trans (orbit_step f b) h))
  have hs : orbit (swapF f a b) a (f b) := ⟨1,by simp [iterate,swapF]⟩
  exact orbit_trans hs (path_to_b hno (orbit_symm hv hb (orbit_step f b)))

theorem orbit_preserved (hv : Valid L f) (ha : a ∈ L) (hb : b ∈ L)
    (hne : ¬ orbit f a b) {x y : Dart} (hxy : orbit f x y) :
    orbit (swapF f a b) x y := by
  have h := orbit_merge hv ha hb hne
  have step : ∀ t, orbit (swapF f a b) t (f t) := by
    intro t
    by_cases e : t = a
    · subst t
      have ne : b ≠ a := fun eq => hne ⟨0,eq.symm⟩
      exact orbit_trans h ⟨1,by simp [iterate,swapF,ne]⟩
    by_cases e' : t = b
    · subst t
      exact orbit_trans (orbit_symm (valid_swap hv ha hb) ha h)
        ⟨1,by simp [iterate,swapF]⟩
    exact ⟨1,by simp [iterate,swapF,e,e']⟩
  obtain ⟨n,rfl⟩ := hxy
  induction n with
  | zero => exact orbit_refl ..
  | succ n ih => rw [iterate]; exact orbit_trans ih (step _)

/-- A list of darts contains at most one member of each cycle. -/
structure Separate (L : List Dart) (f : Dart → Dart) (R : List Dart) : Prop where
  sub : R ⊆ L
  nd : R.Nodup
  sep : ∀ a ∈ R, ∀ b ∈ R, orbit f a b → a = b

def Covers (L : List Dart) (f : Dart → Dart) (R : List Dart) :=
  ∀ x ∈ L, ∃ a ∈ R, orbit f a x

private theorem add_new (hv : Valid L f) (h : Separate L f R) (ha : a ∈ L)
    (hnew : ¬ ∃ b ∈ R, orbit f b a) : Separate L f (a::R) := by
  refine ⟨?_,nodup_cons.mpr ⟨fun hm => hnew ⟨a,hm,orbit_refl ..⟩,h.nd⟩,?_⟩
  · intro x hx
    rcases mem_cons.mp hx with rfl | hm
    · exact ha
    · exact h.sub hm
  · intro x hx y hy hxy
    rcases mem_cons.mp hx with rfl | mx <;> rcases mem_cons.mp hy with rfl | my
    · rfl
    · exact False.elim (hnew ⟨y,my,orbit_symm hv ha hxy⟩)
    · exact False.elim (hnew ⟨x,mx,hxy⟩)
    · exact h.sep x mx y my hxy

private theorem complete_aux (hv : Valid L f) (h : Separate L f R)
    (T : List Dart) (ht : T ⊆ L) :
    ∃ S, R ⊆ S ∧ Separate L f S ∧ Covers T f S := by
  induction T generalizing R with
  | nil => exact ⟨R,fun _ ha => ha,h,by simp [Covers]⟩
  | cons a T ih =>
    have ha := ht (mem_cons_self ..)
    have sub : T ⊆ L := fun _ hx => ht (mem_cons_of_mem a hx)
    by_cases e : ∃ b ∈ R, orbit f b a
    · obtain ⟨S,H,hs,hc⟩ := ih h sub
      refine ⟨S,H,hs,?_⟩
      intro x hx
      rcases mem_cons.mp hx with rfl | hx
      · obtain ⟨b,hb,ho⟩ := e
        exact ⟨b,H hb,ho⟩
      · exact hc x hx
    · obtain ⟨S,H,hs,hc⟩ := ih (add_new hv h ha e) sub
      refine ⟨S,fun _ hx => H (mem_cons_of_mem a hx),hs,?_⟩
      intro x hx
      rcases mem_cons.mp hx with rfl | hx
      · exact ⟨x,H (mem_cons_self ..),orbit_refl ..⟩
      · exact hc x hx

private theorem empty_separate (L : List Dart) (f : Dart → Dart) :
    Separate L f [] := ⟨by simp, by simp, by simp⟩

theorem representatives (hv : Valid L f) :
    ∃ R, Separate L f R ∧ Covers L f R := by
  obtain ⟨S,_,hs,hc⟩ := complete_aux hv (empty_separate L f) L (fun _ hm => hm)
  exact ⟨S,hs,hc⟩

/-- The count for a permutation is independent of the chosen representatives.
Invalid inputs have a dummy value and are excluded by every counting lemma. -/
noncomputable def cycles (L : List Dart) (f : Dart → Dart) : Nat := by
  classical
  exact if h : Valid L f then (Classical.choose (representatives h)).length else 0

private theorem chosen (hv : Valid L f) :
    ∃ R, Separate L f R ∧ Covers L f R ∧ cycles L f = R.length := by
  classical
  have h := Classical.choose_spec (representatives hv)
  exact ⟨_,h.1,h.2,by simp [cycles,hv]⟩

/-- Inject any separated family into any covering list by following its orbits. -/
private theorem size_le (hv : Valid L f) (h : Separate L f R)
    {S : List Dart} (hs : S ⊆ L) (hc : Covers R f S) : R.length ≤ S.length := by
  induction R generalizing S with
  | nil => exact Nat.zero_le _
  | cons a R ih =>
    obtain ⟨b,hb,ho⟩ := hc a (mem_cons_self ..)
    have bm := hs hb
    obtain ⟨l,r,rfl⟩ := mem_iff_append.mp hb
    obtain ⟨out,nd⟩ := nodup_cons.mp h.nd
    have h' : Separate L f R := ⟨fun _ hm => h.sub (mem_cons_of_mem a hm),nd,
      fun x hx y hy => h.sep x (mem_cons_of_mem a hx) y (mem_cons_of_mem a hy)⟩
    have hsub : l ++ r ⊆ L := by
      intro x hx
      apply hs
      simp only [mem_append,mem_cons] at hx ⊢
      exact hx.imp id Or.inr
    have hcov : Covers R f (l ++ r) := by
      intro x hx
      have hx' := mem_cons_of_mem a hx
      obtain ⟨y,hy,hyx⟩ := hc x hx'
      refine ⟨y,?_,hyx⟩
      simp only [mem_append,mem_cons] at hy ⊢
      rcases hy with hl | rfl | hr
      · exact Or.inl hl
      · have e := h.sep a (mem_cons_self ..) x hx' (orbit_trans (orbit_symm hv bm ho) hyx)
        exact False.elim (out (e.symm ▸ hx))
      · exact Or.inr hr
    have bound := ih h' hsub hcov
    simp only [length_append, length_cons] at bound ⊢
    omega

theorem cycles_le (hv : Valid L f) (hsub : R ⊆ L)
    (hc : ∀ x ∈ L, ∃ a ∈ R, orbit f a x) : cycles L f ≤ R.length := by
  obtain ⟨S,hs,_,eq⟩ := chosen hv
  rw [eq]
  exact size_le hv hs hsub (fun x hx => hc x (hs.sub hx))

theorem le_cycles (hv : Valid L f) (hsub : R ⊆ L) (hn : R.Nodup)
    (hi : ∀ a ∈ R, ∀ b ∈ R, orbit f a b → a = b) : R.length ≤ cycles L f := by
  obtain ⟨S,hs,hc,eq⟩ := chosen hv
  rw [eq]
  exact size_le hv ⟨hsub,hn,hi⟩ hs.sub (fun x hx => hc x (hsub hx))

theorem cycles_eq (hv : Valid L f) (hsub : R ⊆ L) (hn : R.Nodup)
    (hi : ∀ a ∈ R, ∀ b ∈ R, orbit f a b → a = b)
    (hc : ∀ x ∈ L, ∃ a ∈ R, orbit f a x) : cycles L f = R.length :=
  Nat.le_antisymm (cycles_le hv hsub hc) (le_cycles hv hsub hn hi)

private theorem one_seed (hv : Valid L f) (ha : a ∈ L) : Separate L f [a] :=
  add_new hv (empty_separate L f) ha (by simp)

private theorem swap_cover (ha : a ∈ R) (hb : b ∈ R)
    {x y : Dart} (hx : x ∈ R) (hxy : orbit f x y) :
    ∃ z ∈ R, orbit (swapF f a b) z y := by
  obtain ⟨n,rfl⟩ := hxy
  induction n with
  | zero => exact ⟨x,hx,orbit_refl ..⟩
  | succ n ih =>
    rw [iterate]
    generalize iterate f n x = t at ih ⊢
    by_cases e : t = a
    · subst t
      exact ⟨b,hb,1,by by_cases eq : b = a <;> simp [swapF,iterate,eq]⟩
    by_cases e' : t = b
    · subst t
      exact ⟨a,ha,1,by simp [swapF,iterate]⟩
    obtain ⟨z,hz,h⟩ := ih
    exact ⟨z,hz,orbit_trans h ⟨1,by simp [swapF,iterate,e,e']⟩⟩

theorem cycles_swap_le (hv : Valid L f) (ha : a ∈ L) (hb : b ∈ L) :
    cycles L (swapF f a b) ≤ cycles L f + 1 := by
  obtain ⟨S,hs,hi,hc⟩ := complete_aux hv (one_seed hv ha) L (fun _ hm => hm)
  rw [cycles_eq hv hi.sub hi.nd hi.sep hc]
  have sub : b :: S ⊆ L := by
    intro x hx
    rcases mem_cons.mp hx with rfl | h
    · exact hb
    · exact hi.sub h
  apply cycles_le (valid_swap hv ha hb) sub
  intro x hx
  obtain ⟨y,hy,ho⟩ := hc _ hx
  exact swap_cover (mem_cons_of_mem b (hs (mem_cons_self ..)))
    (mem_cons_self ..) (mem_cons_of_mem b hy) ho

theorem cycles_merge (hv : Valid L f) (ha : a ∈ L) (hb : b ∈ L)
    (hne : ¬ orbit f a b) : cycles L (swapF f a b) + 1 ≤ cycles L f := by
  have seed : Separate L f [b,a] := add_new hv (one_seed hv ha) hb (by simpa using hne)
  obtain ⟨S,hs,hi,hc⟩ := complete_aux hv seed L (fun _ hm => hm)
  have am : a ∈ S := hs (by simp)
  obtain ⟨l,r,rfl⟩ := mem_iff_append.mp (hs (mem_cons_self ..))
  have ne : a ≠ b := fun eq => hne ⟨0,eq⟩
  have am' : a ∈ l ++ r := by simpa [ne] using am
  have sub : l ++ r ⊆ L := by
    intro x hx
    apply hi.sub
    simp only [mem_append,mem_cons] at hx ⊢
    exact hx.imp id Or.inr
  have cover : Covers L (swapF f a b) (l ++ r) := by
    intro x hx
    obtain ⟨y,hy,ho⟩ := hc x hx
    have h := orbit_preserved hv ha hb hne ho
    simp only [mem_append,mem_cons] at hy
    rcases hy with h₁ | rfl | h₂
    · exact ⟨y,mem_append.mpr (Or.inl h₁),h⟩
    · exact ⟨a,am',orbit_trans (orbit_merge hv ha hb hne) h⟩
    · exact ⟨y,mem_append.mpr (Or.inr h₂),h⟩
  have bound := cycles_le (valid_swap hv ha hb) sub cover
  rw [cycles_eq hv hi.sub hi.nd hi.sep hc]
  simp only [length_append, length_cons] at bound ⊢
  omega

#print axioms cycles_eq
#print axioms cycles_merge
#print axioms cycles_swap_le
end GridGenus.Thin
