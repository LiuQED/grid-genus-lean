import Activate

/-!
Restricting a finite permutation to a subset by taking the first positive
return. Orbits disjoint from the subset are counted separately, and are
unchanged by any rewiring with domain contained in the subset.
-/

namespace GridGenus.Surface
open List Thin
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Starting at x, stop as soon as the current dart is in K. -/
inductive First (K : List Dart) (f : Dart → Dart) : Dart → Dart → Prop where
  | hit {x} : x ∈ K → First K f x x
  | skip {x y} : x ∉ K → First K f (f x) y → First K f x y

/-- Start at f(x), so a return to x has strictly positive length.
The fallback is irrelevant for every dart of the restricted permutation. -/
noncomputable def rtr (K : List Dart) (f : Dart → Dart) (x : Dart) : Dart := by
  classical
  exact if h : ∃ y, First K f (f x) y then Classical.choose h else x

noncomputable def extra (L K : List Dart) (f : Dart → Dart) :=
  cycles L f - cycles K (rtr K f)

def activateK (K : List Dart) (f : Dart → Dart) (d : Dart) :=
  if d ∈ K then f d.swap else f d

variable {L K : List Dart} {f g : Dart → Dart} {x y z : Dart}

theorem First.unique (h : First K f x y) (h' : First K f x z) : y = z := by
  induction h with
  | hit hm =>
    cases h' with
    | hit => rfl
    | skip => contradiction
  | skip hn _ ih =>
    cases h' with
    | hit => contradiction
    | skip _ h'' => exact ih h''

theorem First.mem (h : First K f x y) : y ∈ K := by
  induction h with
  | hit h => exact h
  | skip _ _ ih => exact ih

theorem First.reach (h : First K f x y) : orbit f x y := by
  induction h with
  | hit _ => exact orbit_refl ..
  | skip _ _ ih => exact orbit_trans (orbit_step ..) ih

theorem First.rewire (h : First K f x y) (e : ∀ d ∉ K, g d = f d) : First K g x y := by
  induction h with
  | hit hm => exact .hit hm
  | skip hn _ ih => exact .skip hn (by rw [e _ hn]; exact ih)

theorem First.return_eq (h : First K f (f x) y) : rtr K f x = y := by
  classical
  have ex : ∃ y, First K f (f x) y := ⟨_,h⟩
  rw [rtr,dif_pos ex]
  exact (Classical.choose_spec ex).unique h

private theorem hit_some (h : orbit f x y) (hy : y ∈ K) : ∃ z, First K f x z := by
  obtain ⟨n,he⟩ := h
  induction n generalizing x with
  | zero =>
    change x = y at he
    subst x
    exact ⟨y,.hit hy⟩
  | succ n ih =>
    by_cases hm : x ∈ K
    · exact ⟨x,.hit hm⟩
    rw [iter_start] at he
    obtain ⟨z,hz⟩ := ih he
    exact ⟨z,.skip hm hz⟩

theorem return_first (hv : Valid L f) (hs : K ⊆ L) (hx : x ∈ K) :
    First K f (f x) (rtr K f x) := by
  obtain ⟨y,h⟩ := hit_some (orbit_symm hv (hs hx) (orbit_step f x)) hx
  rw [h.return_eq]
  exact h

theorem return_swap (hv : Valid L f) (hs : K ⊆ L) (hx : x ∈ K) (hr : x.swap ∈ K) :
    rtr K (fun d => if d ∈ K then f d.swap else f d) x = rtr K f x.swap := by
  apply First.return_eq
  have h := (return_first hv hs hr).rewire (g := activateK K f)
    (fun d hd => if_neg hd)
  change First K (activateK K f) (activateK K f x) _
  rw [show activateK K f x = f x.swap from if_pos hx]
  exact h

private theorem forward (hv : Valid L f) (hs : K ⊆ L) (hx : x ∈ K)
    (h : orbit (rtr K f) x y) : y ∈ K ∧ orbit f x y := by
  obtain ⟨n,rfl⟩ := h
  induction n with
  | zero => exact ⟨hx,orbit_refl ..⟩
  | succ n ih =>
    have first := return_first hv hs ih.1
    exact ⟨first.mem,orbit_trans ih.2 (orbit_trans (orbit_step ..) first.reach)⟩

private theorem restrict_path (hx : x ∈ K) (h : orbit f x y)
    (first : First K f y z) : orbit (rtr K f) x z := by
  obtain ⟨n,rfl⟩ := h
  induction n generalizing z with
  | zero =>
    have e : x = z := (First.hit (f := f) hx).unique first
    exact ⟨0,e⟩
  | succ n ih =>
    rw [Upper.iterate] at first
    by_cases hm : Upper.iterate f n x ∈ K
    · exact orbit_trans (ih (.hit hm)) ⟨1,first.return_eq⟩
    · exact ih (.skip hm first)

theorem return_orbit (hv : Valid L f) (hs : K ⊆ L) (hx : x ∈ K) (hy : y ∈ K) :
    orbit (rtr K f) x y ↔ orbit f x y :=
  ⟨fun h => (forward hv hs hx h).2,fun h => restrict_path hx h (.hit hy)⟩

theorem return_valid (hv : Valid L f) (hs : K ⊆ L) (hn : K.Nodup) :
    Valid K (rtr K f) := by
  refine ⟨Perm.symm (self_perm hn (by simp) ?_),hn⟩
  intro y hy
  have first := return_first hv hs hy
  have ret := orbit_symm hv (hs hy) (orbit_trans (orbit_step f y) first.reach)
  obtain ⟨n,he⟩ := (return_orbit hv hs first.mem hy).mpr ret
  apply mem_map.mpr
  cases n with
  | zero => exact ⟨y,hy,he⟩
  | succ n =>
    have o : orbit (rtr K f) (rtr K f y) (Upper.iterate (rtr K f) n (rtr K f y)) := ⟨n,rfl⟩
    exact ⟨_,(forward hv hs first.mem o).1,he⟩

private theorem return_reps (hv : Valid L f) (hs : K ⊆ L) (hn : K.Nodup)
    {Z : List Dart} (se : Separate L f Z)
    (avoids : ∀ x ∈ Z, ∀ y ∈ K, ¬ orbit f x y)
    (covers : ∀ x ∈ L, (∃ y ∈ K, orbit f y x) ∨ ∃ y ∈ Z, orbit f y x) :
    cycles L f = cycles K (rtr K f) + Z.length := by
  have hv' := return_valid hv hs hn
  obtain ⟨T,st,ct⟩ := representatives hv'
  have sub : T ++ Z ⊆ L := append_subset.mpr ⟨Subset.trans st.sub hs,se.sub⟩
  have nd : (T ++ Z).Nodup := ndcat st.nd se.nd
    (fun a hT hZ => avoids a hZ a (st.sub hT) (orbit_refl ..))
  have sep : ∀ a ∈ T ++ Z, ∀ b ∈ T ++ Z, orbit f a b → a = b := by
    intro a ha b hb hab
    rcases mem_append.mp ha with at' | az <;> rcases mem_append.mp hb with bt | bz
    · exact st.sep a at' b bt ((return_orbit hv hs (st.sub at') (st.sub bt)).mpr hab)
    · exact False.elim (avoids b bz a (st.sub at') (orbit_symm hv (hs (st.sub at')) hab))
    · exact False.elim (avoids a az b (st.sub bt) hab)
    · exact se.sep a az b bz hab
  have cov : Covers L f (T ++ Z) := by
    intro x hx
    rcases covers x hx with ⟨y,hy,h⟩ | ⟨y,hy,h⟩
    · obtain ⟨a,ha,ho⟩ := ct y hy
      exact ⟨a,mem_append.mpr (.inl ha),orbit_trans ((return_orbit hv hs (st.sub ha) hy).mp ho) h⟩
    · exact ⟨y,mem_append.mpr (.inr hy),h⟩
  rw [cycles_eq hv sub nd sep cov,cycles_eq hv' st.sub st.nd st.sep ct,length_append]

/-- Representatives of precisely the cycles missing K, with the count identity.
The separation and coverage conditions do not mention the definition of extra. -/
theorem extra_rec (hv : Valid L f) (hs : K ⊆ L) (hn : K.Nodup) :
    ∃ Z : List Dart, Z ⊆ L ∧ Z.Nodup ∧
      (∀ x ∈ Z, ∀ y ∈ Z, orbit f x y → x = y) ∧
      (∀ x ∈ Z, ∀ y ∈ K, ¬ orbit f x y) ∧
      (∀ x ∈ L, (∃ y ∈ K, orbit f y x) ∨ ∃ y ∈ Z, orbit f y x) ∧
      cycles L f = cycles K (rtr K f) + Z.length ∧ extra L K f = Z.length := by
  classical
  obtain ⟨T,st,ct⟩ := representatives hv
  let P := fun x => ∀ y ∈ K, ¬ orbit f x y
  let Z := T.filter (fun x => decide (P x))
  have sub : Z ⊆ T := fun _ h => (mem_filter.mp h).1
  have se : Separate L f Z := ⟨Subset.trans sub st.sub,Pairwise.filter _ st.nd,
    fun a ha b hb => st.sep a (sub ha) b (sub hb)⟩
  have avoids : ∀ x ∈ Z, ∀ y ∈ K, ¬ orbit f x y :=
    fun _ hx => of_decide_eq_true (mem_filter.mp hx).2
  have covers : ∀ x ∈ L, (∃ y ∈ K, orbit f y x) ∨ ∃ y ∈ Z, orbit f y x := by
    intro x hx
    obtain ⟨a,ha,ho⟩ := ct x hx
    by_cases h : ∃ y ∈ K, orbit f a y
    · obtain ⟨y,hy,e⟩ := h
      exact .inl ⟨y,hy,orbit_trans (orbit_symm hv (st.sub ha) e) ho⟩
    · have hp : P a := fun y hy e => h ⟨y,hy,e⟩
      exact .inr ⟨a,mem_filter.mpr ⟨ha,decide_eq_true hp⟩,ho⟩
  have eq := return_reps hv hs hn se avoids covers
  exact ⟨Z,se.sub,se.nd,se.sep,avoids,covers,eq,by unfold extra; omega⟩

theorem cycles_return (hv : Valid L f) (hs : K ⊆ L) (hn : K.Nodup) :
    cycles L f = cycles K (rtr K f) + extra L K f := by
  obtain ⟨_,_,_,_,_,_,eq,len⟩ := extra_rec hv hs hn
  rwa [len]

private theorem away_agree (agree : ∀ d ∉ K, g d = f d)
    (ha : ∀ y ∈ K, ¬ orbit f x y) (z : Dart) : orbit g x z ↔ orbit f x z := by
  have same : ∀ n, Upper.iterate g n x = Upper.iterate f n x := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Upper.iterate,Upper.iterate,ih]
      exact agree _ (fun hm => ha _ hm ⟨n,rfl⟩)
  unfold orbit
  simp only [same]

/-- Rewiring only on K leaves every orbit disjoint from K unchanged. -/
theorem extra_rewire (hv : Valid L f) (hs : K ⊆ L) (hn : K.Nodup)
    (hg : Valid L g) (agree : ∀ d ∉ K, g d = f d) : extra L K g = extra L K f := by
  obtain ⟨Z,sub,nd,sep,avoid,cover,_,hz⟩ := extra_rec hv hs hn
  have se : Separate L g Z := ⟨sub,nd,fun a ha b hb h =>
    sep a ha b hb ((away_agree agree (avoid a ha) b).mp h)⟩
  have no : ∀ a ∈ Z, ∀ b ∈ K, ¬ orbit g a b := by
    intro a ha b hb h
    exact avoid a ha b hb ((away_agree agree (avoid a ha) b).mp h)
  have cov : ∀ x ∈ L, (∃ y ∈ K, orbit g y x) ∨ ∃ y ∈ Z, orbit g y x := by
    intro x hx
    by_cases h : ∃ y ∈ K, orbit g y x
    · exact .inl h
    have ho : ∀ y ∈ K, ¬ orbit g x y := fun y hy e => h ⟨y,hy,orbit_symm hg hx e⟩
    have same := away_agree (fun d hd => (agree d hd).symm) ho
    rcases cover x hx with ⟨y,hy,e⟩ | ⟨y,hy,e⟩
    · exact False.elim (ho y hy ((same y).mp (orbit_symm hv (hs hy) e)))
    · exact .inr ⟨y,hy,(away_agree agree (avoid y hy) x).mpr e⟩
  have eq := return_reps hg hs hn se no cov
  rw [hz]
  unfold extra
  omega

theorem extra_swap (hv : Valid L f) (hs : K ⊆ L) (hn : K.Nodup)
    (hp : Valid L (activateK K f)) :
    extra L K (activateK K f) = extra L K f :=
  extra_rewire hv hs hn hp (fun _ hd => if_neg hd)

#print axioms return_valid
#print axioms return_orbit
#print axioms return_swap
#print axioms extra_rec
#print axioms extra_swap
end GridGenus.Surface
