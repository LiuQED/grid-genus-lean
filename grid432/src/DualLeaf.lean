import YoungsForest

/-!
Leaf faces and spanning subforests of the complementary dual multigraph.
The marked side of a leaf may be the opposite of the listed dart.
No assumption that the boundary of the face is an embedded circle is used.
-/

namespace GridGenus.Top
open GridGenus.Thin GridGenus.Surface List
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {L es ts : List Dart} {F : Dart → Dart} {x y : Dart}

theorem DualPath.mem (hv : Valid L F) (hs : slots es ⊆ L) (hx : x ∈ L)
    (p : DualPath F es x y) : y ∈ L := by
  induction p with
  | face h => exact orbit_mem hv hx h
  | across h => exact hs (mem_flatMap.mpr ⟨_,h,by simp⟩)
  | back h => exact hs (mem_flatMap.mpr ⟨_,h,by simp⟩)
  | join _ _ a b => exact b (a hx)

theorem DualPath.symm (hv : Valid L F) (hs : slots es ⊆ L) (hx : x ∈ L)
    (p : DualPath F es x y) : DualPath F es y x := by
  induction p with
  | face h => exact .face (orbit_symm hv hx h)
  | across h => exact .back h
  | back h => exact .across h
  | join p _ a b => exact .join (b (p.mem hv hs hx)) (a hx)

theorem DualPath.mono (sub : es ⊆ ts) (p : DualPath F es x y) : DualPath F ts x y := by
  induction p with
  | face h => exact .face h
  | across h => exact .across (sub h)
  | back h => exact .back (sub h)
  | join _ _ a b => exact .join a b

theorem DualPath.reroute (hv : Valid L F) (hs : slots ts ⊆ L) (sub : slots es ⊆ L)
    (reach : ∀ e ∈ es, DualPath F ts e e.swap) (p : DualPath F es x y) :
    DualPath F ts x y := by
  induction p with
  | face h => exact .face h
  | across h => exact reach _ h
  | back h => exact (reach _ h).symm hv hs (sub (mem_flatMap.mpr ⟨_,h,by simp⟩))
  | join _ _ a b => exact .join a b

private theorem slots_of_sub (h : ts ⊆ es) : slots ts ⊆ slots es := by
  intro x hx
  obtain ⟨d,hd,e⟩ := mem_flatMap.mp hx
  exact mem_flatMap.mpr ⟨d,h hd,e⟩

/-- Each discarded edge has its two sides joined through the chosen forest.
    Thus this forest has the same dual connected components as the full list. -/
theorem cutting_forest {es : List Dart} (hv : Valid L F) (hs : slots es ⊆ L) :
    ∃ ts us, es.Perm (ts ++ us) ∧ ¬DualCycle F ts ∧ ∀ e ∈ es, DualPath F ts e e.swap := by
  by_cases h : DualCycle F es
  · obtain ⟨d,rs,hp,p⟩ := h
    have sub : rs ⊆ es := fun _ h => hp.symm.subset (mem_append.mpr (.inl h))
    have hrs : slots rs ⊆ L := fun _ h => hs (slots_of_sub sub h)
    obtain ⟨ts,us,q,acyc,r⟩ := cutting_forest hv hrs
    have ht : ts ⊆ rs := fun _ h => q.symm.subset (mem_append.mpr (.inl h))
    have hts : slots ts ⊆ L := fun _ h => hrs (slots_of_sub ht h)
    refine ⟨ts,us++[d],?_,acyc,?_⟩
    · rw [← append_assoc]
      exact hp.trans (q.append_right _)
    intro e he
    rcases mem_append.mp (hp.subset he) with t|t
    · exact r e t
    · obtain rfl := mem_singleton.mp t
      exact p.reroute hv hts hrs r
  · exact ⟨es,[],by rw [append_nil],h,fun _ hd => .across hd⟩
termination_by es.length
decreasing_by
  have len := hp.length_eq
  rw [length_append,length_singleton] at len
  omega

/-- A leaf meets exactly one marked dart in its entire face orbit. -/
def Leaf (F : Dart → Dart) (es : List Dart) (x : Dart) : Prop :=
  x ∈ slots es ∧ ∀ d ∈ slots es, orbit F x d → d = x

private theorem marked_side (h : x ∈ slots es) :
    ∃ e ts, es.Perm (e::ts) ∧ (x = e ∨ x = e.swap) := by
  obtain ⟨e,he,hx⟩ := mem_flatMap.mp h
  obtain ⟨a,b,rfl⟩ := mem_iff_append.mp he
  exact ⟨e,a++b,perm_middle,by simpa using hx⟩

theorem DualPath.cross_marked (h : x ∈ slots es) : DualPath F es x x.swap := by
  obtain ⟨e,he,hx⟩ := mem_flatMap.mp h
  simp only [mem_cons,not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact .across he
  · simpa using (DualPath.back (F := F) he)

private theorem no_bypass {e : Dart} (hv : Valid L F) (hs : slots es ⊆ L)
    (forest : ¬DualCycle F es) (hp : es.Perm (e::ts)) (side : x = e ∨ x = e.swap) :
    ¬DualPath F ts x x.swap := by
  intro p
  have sub : ts ⊆ es := fun _ h => hp.symm.subset (mem_cons_of_mem _ h)
  have ht : slots ts ⊆ L := fun _ h => hs (slots_of_sub sub h)
  have he : e ∈ es := hp.symm.subset (mem_cons_self ..)
  refine forest ⟨e,ts,hp.trans (perm_append_comm (l₁ := [e]) (l₂ := ts)),?_⟩
  rcases side with rfl|rfl
  · exact p
  · have hd : e.swap ∈ L := hs (mem_flatMap.mpr ⟨e,he,by simp⟩)
    simpa using p.symm hv ht hd

private theorem forest_tail {e : Dart} (forest : ¬DualCycle F es)
    (hp : es.Perm (e::ts)) : ¬DualCycle F ts := by
  rintro ⟨k,us,p,path⟩
  exact forest ⟨k,e::us,hp.trans (p.cons e),path.mono (fun _ h => mem_cons_of_mem _ h)⟩

/-- Start on any marked face. Following edges away from it leads to a
    different leaf face in the same component of the dual forest. -/
theorem dual_leaf_from {es : List Dart} {x : Dart} (hv : Valid L F) (hs : slots es ⊆ L)
    (forest : ¬DualCycle F es) (hx : x ∈ slots es) :
    ∃ y, Leaf F es y ∧ ¬orbit F y x ∧ DualPath F es x y := by
  obtain ⟨e,ts,hp,side⟩ := marked_side hx
  have sub : ts ⊆ es := fun _ h => hp.symm.subset (mem_cons_of_mem _ h)
  have ht : slots ts ⊆ L := fun _ h => hs (slots_of_sub sub h)
  have cases' : ∀ d ∈ slots es, d = x ∨ d = x.swap ∨ d ∈ slots ts := by
    have q : (slots es).Perm (slots (e::ts)) := hp.flatMap_right (fun d : Dart => [d,d.swap])
    intro d hd
    have h := q.subset hd
    rw [slots_cons,mem_cons,mem_cons] at h
    rcases side with rfl|rfl
    · exact h
    · simpa only [Prod.swap_swap] using h.elim (fun t => Or.inr (Or.inl t))
        (fun t => t.elim Or.inl (fun u => Or.inr (Or.inr u)))
  have sep := no_bypass hv hs forest hp side
  have hb : x.swap ∈ L := hs (slots_swap hx)
  by_cases next : ∃ u ∈ slots ts, orbit F x.swap u
  · obtain ⟨u,hu,bu⟩ := next
    obtain ⟨y,leaf,ny,p⟩ := dual_leaf_from hv ht (forest_tail forest hp) hu
    have n₁ : ¬orbit F y x := by
      intro h
      have path : DualPath F ts x.swap x := .join (.face bu) (.join p (.face h))
      exact sep (path.symm hv ht hb)
    have n₂ : ¬orbit F y x.swap := fun h => ny (orbit_trans h bu)
    refine ⟨y,⟨slots_of_sub sub leaf.1,?_⟩,n₁,
      .join (.cross_marked hx) (.join (.face bu) (p.mono sub))⟩
    intro d hd hy
    rcases cases' d hd with rfl|rfl|h
    · exact False.elim (n₁ hy)
    · exact False.elim (n₂ hy)
    · exact leaf.2 _ h hy
  · have n : ¬orbit F x.swap x := fun o => sep (.face (orbit_symm hv hb o))
    refine ⟨x.swap,⟨slots_swap hx,?_⟩,n,.cross_marked hx⟩
    intro d hd o
    rcases cases' d hd with t|t|t
    · exact False.elim (n (t ▸ o))
    · exact t
    · exact False.elim (next ⟨d,t,o⟩)
termination_by es.length
decreasing_by
  have len := hp.length_eq
  rw [length_cons] at len
  omega

theorem dual_leaf (hv : Valid L F) (hs : slots es ⊆ L)
    (forest : ¬DualCycle F es) (ne : es ≠ []) : ∃ x, Leaf F es x := by
  obtain ⟨d,hd⟩ := exists_mem_of_ne_nil es ne
  have hx : d ∈ slots es := mem_flatMap.mpr ⟨d,hd,by simp⟩
  obtain ⟨x,h,_⟩ := dual_leaf_from hv hs forest hx
  exact ⟨x,h⟩

theorem dual_leaf_split (hv : Valid L F) (hs : slots es ⊆ L)
    (forest : ¬DualCycle F es) (ne : es ≠ []) :
    ∃ e ts x, es.Perm (e::ts) ∧ (x = e ∨ x = e.swap) ∧ ¬orbit F x x.swap ∧
      (∀ d ∈ slots ts, ¬orbit F x d) ∧ ¬DualCycle F ts := by
  obtain ⟨x,h⟩ := dual_leaf hv hs forest ne
  obtain ⟨e,ts,hp,side⟩ := marked_side h.1
  have sub : ts ⊆ es := fun _ h => hp.symm.subset (mem_cons_of_mem _ h)
  have sep := no_bypass hv hs forest hp side
  refine ⟨e,ts,x,hp,side,fun o => sep (.face o),?_,forest_tail forest hp⟩
  intro d hd ho
  have eq := h.2 d (slots_of_sub sub hd) ho
  exact sep (.cross_marked (eq ▸ hd))

/-- Every step of the contracted permutation lies on the original face or
    first crosses the contracted edge. Thus no dual cycle is created. -/
theorem DualPath.expand {e : Dart} (p : DualPath (swapF F e e.swap) ts x y) :
    DualPath F (e::ts) x y := by
  have step : ∀ d, DualPath F (e::ts) d (swapF F e e.swap d) := by
    intro d
    unfold swapF
    by_cases h : d = e
    · rw [if_pos h,h]
      exact .join (.across (mem_cons_self ..)) (.face (orbit_step ..))
    rw [if_neg h]
    by_cases k : d = e.swap
    · rw [if_pos k,k]
      exact .join (.back (mem_cons_self ..)) (.face (orbit_step ..))
    rw [if_neg k]
    exact .face (orbit_step ..)
  induction p with
  | face h =>
    obtain ⟨n,rfl⟩ := h
    induction n with
    | zero => exact .face (orbit_refl ..)
    | succ n ih => exact .join ih (step _)
  | across h => exact .across (mem_cons_of_mem _ h)
  | back h => exact .back (mem_cons_of_mem _ h)
  | join _ _ a b => exact .join a b

theorem forest_contract {e : Dart} (hp : es.Perm (e::ts)) (forest : ¬DualCycle F es) :
    ¬DualCycle (swapF F e e.swap) ts := by
  rintro ⟨k,us,p,path⟩
  exact forest ⟨k,e::us,hp.trans (p.cons e),path.expand⟩

private theorem least_positive {n : Nat} (hn : 0 < n) (he : Upper.iterate F n x = x) :
    ∃ m, 0 < m ∧ Upper.iterate F m x = x ∧ ∀ i < m, Upper.iterate F i x = x → i = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ i < n, 0 < i ∧ Upper.iterate F i x = x
    · obtain ⟨i,lt,pos,eq⟩ := h
      exact ih i lt pos eq
    refine ⟨n,hn,he,?_⟩
    intro i hi eq
    by_cases k : i = 0
    · exact k
    exact False.elim (h ⟨i,hi,by omega,eq⟩)

/-- Traverse the face once from its marked side. At exactly one index of
    this half-open interval does the walk use any listed side at all.
    In particular the chosen period is the least positive one. -/
theorem Leaf.period (hv : Valid L F) (hs : slots es ⊆ L) (leaf : Leaf F es x) :
    ∃ n, 0 < n ∧ Upper.iterate F n x = x ∧
      ∀ i < n, Upper.iterate F i x ∈ slots es ↔ i = 0 := by
  obtain ⟨m,hm⟩ := orbit_symm hv (hs leaf.1) (orbit_step F x)
  obtain ⟨n,hn,e,h⟩ := least_positive (Nat.succ_pos m) ((iter_start F m x).trans hm)
  refine ⟨n,hn,e,?_⟩
  intro i hi
  constructor
  · intro k
    exact h i hi (leaf.2 _ k ⟨i,rfl⟩)
  · rintro rfl
    exact leaf.1

theorem dual_leaf_period (hv : Valid L F) (hs : slots es ⊆ L)
    (forest : ¬DualCycle F es) (ne : es ≠ []) :
    ∃ x ∈ slots es, ¬orbit F x x.swap ∧ ∃ n, 0 < n ∧ Upper.iterate F n x = x ∧
      ∀ i < n, Upper.iterate F i x ∈ slots es ↔ i = 0 := by
  obtain ⟨x,h⟩ := dual_leaf hv hs forest ne
  obtain ⟨e,ts,hp,side⟩ := marked_side h.1
  exact ⟨x,h.1,fun o => no_bypass hv hs forest hp side (.face o),h.period hv hs⟩

/-- Contract an edge of a dual forest, merging the two incident faces.
    All paths, including those that had used this edge, survive. -/
theorem DualPath.contract {e : Dart} (hv : Valid L F) (hs : slots (e::ts) ⊆ L)
    (forest : ¬DualCycle F (e::ts)) (p : DualPath F (e::ts) x y) :
    DualPath (swapF F e e.swap) ts x y := by
  have he : e ∈ L := hs (mem_cons_self ..)
  have hr : e.swap ∈ L := hs (mem_cons_of_mem _ (mem_cons_self ..))
  have sep : ¬orbit F e e.swap := fun h => forest (dual_loop ⟨e,mem_cons_self ..,h⟩)
  have crossed := orbit_merge hv he hr sep
  induction p with
  | face h => exact .face (orbit_preserved hv he hr sep h)
  | across h =>
    rcases mem_cons.mp h with rfl|h
    · exact .face crossed
    · exact .across h
  | back h =>
    rcases mem_cons.mp h with rfl|h
    · exact .face (orbit_symm (valid_swap hv he hr) he crossed)
    · exact .back h
  | join _ _ a b => exact .join a b

private theorem path_nil (p : DualPath F [] x y) : orbit F x y := by
  generalize eq : ([] : List Dart) = ds at p
  induction p with
  | face h => exact h
  | across h => simp [← eq] at h
  | back h => simp [← eq] at h
  | join _ _ a b => exact orbit_trans a b

/-- After all forest edges are turned off, the face orbits are exactly
    the original dual components spanned by those edges. -/
theorem forest_orbit_iff (hv : Valid L F) (hs : slots es ⊆ L)
    (forest : ¬DualCycle F es) : orbit (turn F es) x y ↔ DualPath F es x y := by
  induction es generalizing F with
  | nil => exact ⟨DualPath.face,path_nil⟩
  | cons e ts ih =>
    have he : e ∈ L := hs (mem_cons_self ..)
    have hr : e.swap ∈ L := hs (mem_cons_of_mem _ (mem_cons_self ..))
    have ht : slots ts ⊆ L := fun _ h => hs (mem_cons_of_mem _ (mem_cons_of_mem _ h))
    rw [turn_cons,ih (valid_swap hv he hr) ht (forest_contract Perm.rfl forest)]
    exact ⟨DualPath.expand,DualPath.contract hv hs forest⟩

theorem dual_forest_count (hv : Valid L F) (hs : slots es ⊆ L)
    (forest : ¬DualCycle F es) : cycles L (turn F es) + es.length = cycles L F := by
  induction es generalizing F with
  | nil => rfl
  | cons e ts ih =>
    have he : e ∈ L := hs (mem_cons_self ..)
    have hr : e.swap ∈ L := hs (mem_cons_of_mem _ (mem_cons_self ..))
    have ht : slots ts ⊆ L := fun _ h => hs (mem_cons_of_mem _ (mem_cons_of_mem _ h))
    have sep : ¬orbit F e e.swap := fun h => forest (dual_loop ⟨e,mem_cons_self ..,h⟩)
    have v := valid_swap hv he hr
    have lt := cycles_merge hv he hr sep
    have ge := cycles_swap_le v he hr
    rw [swap_twice] at ge
    have rest := ih v ht (forest_contract Perm.rfl forest)
    rw [turn_cons,length_cons]
    omega

/-- A spanning dual forest coalesces exactly the same components as
    allowing all edges, while keeping every omitted pair in one orbit. -/
theorem cutting_forest_orbits (hv : Valid L F) (hs : slots es ⊆ L) :
    ∃ ts us, es.Perm (ts ++ us) ∧ ¬DualCycle F ts ∧
      (∀ x y, orbit (turn F ts) x y ↔ DualPath F es x y) ∧
      (∀ e ∈ us, orbit (turn F ts) e e.swap) ∧
      cycles L (turn F ts) + ts.length = cycles L F := by
  obtain ⟨ts,us,hp,forest,h⟩ := cutting_forest hv hs
  have sub : ts ⊆ es := fun _ h => hp.symm.subset (mem_append.mpr (.inl h))
  have ht : slots ts ⊆ L := fun _ h => hs (slots_of_sub sub h)
  refine ⟨ts,us,hp,forest,?_,?_,dual_forest_count hv ht forest⟩
  · intro x y
    rw [forest_orbit_iff hv ht forest]
    exact ⟨DualPath.mono sub,DualPath.reroute hv ht hs h⟩
  · intro e he
    exact (forest_orbit_iff hv ht forest).mpr (h e (hp.symm.subset (mem_append.mpr (.inr he))))

end GridGenus.Top
