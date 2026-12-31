import Ambient
/-!
Strictness under deleting complementary edges from an oriented map.

A complementary dual path may travel around any face and may cross any
listed supplementary edge. A complementary cycle is an edge whose two
sides can still be joined by such a path after that edge is omitted.
This includes a loop in the dual (both sides in the same ambient face).
The dual-cycle result below needs no preferred order of edge deletions.
-/
namespace GridGenus.Top
open GridGenus.Thin GridGenus.Surface List
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {L K es ts : List Dart} {f F : Dart → Dart} {e x y : Dart}

/-- Walk among ambient faces, crossing only edges from the specified list. -/
inductive DualPath (F : Dart → Dart) (es : List Dart) : Dart → Dart → Prop where
  | face {a b} (h : orbit F a b) : DualPath F es a b
  | across {d} (h : d ∈ es) : DualPath F es d d.swap
  | back {d} (h : d ∈ es) : DualPath F es d.swap d
  | join {a b c} (p : DualPath F es a b) (q : DualPath F es b c) : DualPath F es a c

/-- Some edge closes a cycle of the complementary dual multigraph. -/
def DualCycle (F : Dart → Dart) (es : List Dart) : Prop :=
  ∃ e ts, es.Perm (ts ++ [e]) ∧ DualPath F ts e e.swap

theorem dual_loop (same : ∃ e ∈ es, orbit F e e.swap) : DualCycle F es := by
  obtain ⟨d,hd,h⟩ := same
  obtain ⟨a,b,rfl⟩ := mem_iff_append.mp hd
  refine ⟨d,a++b,perm_middle.trans ?_,.face h⟩
  exact perm_append_comm (l₁ := [d]) (l₂ := a++b)

private theorem split_gain (hv : Valid L F) (hd : e ∈ L) (hr : e.swap ∈ L)
    (hne : e ≠ e.swap) (hm : orbit F e e.swap) :
    cycles L F + 1 ≤ cycles L (swapF F e e.swap) := by
  have h := cycles_merge (valid_swap hv hd hr) hd hr (orbit_split hv hd hr hne hm)
  rw [swap_twice] at h
  exact h

private theorem one_loss (hv : Valid L F) (hd : e ∈ L) (hr : e.swap ∈ L) :
    cycles L F ≤ cycles L (swapF F e e.swap) + 1 := by
  have h := cycles_swap_le (valid_swap hv hd hr) hd hr
  rw [swap_twice] at h
  exact h

private theorem delete_floor (hv : Valid L F) (hs : slots es ⊆ L) :
    cycles L F ≤ cycles L (turn F es) + es.length := by
  induction es generalizing F with
  | nil => exact Nat.le_refl _
  | cons d ds ih =>
    have a : d ∈ L := hs (mem_cons_self ..)
    have b : d.swap ∈ L := hs (mem_cons_of_mem _ (mem_cons_self ..))
    have t := ih (valid_swap hv a b)
      (fun _ h => hs (mem_cons_of_mem _ (mem_cons_of_mem _ h)))
    have m := one_loss hv a b
    rw [length_cons,turn_cons]
    omega

private theorem DualPath.merge (hv : Valid L F) (hd : e ∈ L) (hr : e.swap ∈ L)
    (h : ¬orbit F e e.swap) (p : DualPath F (e::es) x y) :
    DualPath (swapF F e e.swap) es x y := by
  have hm := orbit_merge hv hd hr h
  induction p with
  | face hp => exact .face (orbit_preserved hv hd hr h hp)
  | across hp =>
    rcases mem_cons.mp hp with rfl|ht
    · exact .face hm
    · exact .across ht
  | back hp =>
    rcases mem_cons.mp hp with rfl|ht
    · exact .face (orbit_symm (valid_swap hv hd hr) hd hm)
    · exact .back ht
  | join _ _ a b => exact .join a b

/-- Unless a deletion saves two units, all traversed dual paths become
    contained in single cycles of the new face permutation. -/
private theorem paths_if_tight (hv : Valid L F) (hs : slots es ⊆ L) (hn : (slots es).Nodup)
    (ht : cycles L (turn F es) + es.length < cycles L F + 2)
    (p : DualPath F es x y) : orbit (turn F es) x y := by
  induction es generalizing F with
  | nil =>
    change orbit F x y
    suffices ∀ {a b}, DualPath F [] a b → orbit F a b from this p
    intro a b q
    generalize he : ([] : List Dart) = ds at q
    induction q with
    | face h => exact h
    | across h => simp [← he] at h
    | back h => simp [← he] at h
    | join _ _ l r => exact orbit_trans l r
  | cons d ds ih =>
    have a : d ∈ L := hs (mem_cons_self ..)
    have b : d.swap ∈ L := hs (mem_cons_of_mem _ (mem_cons_self ..))
    have u : slots ds ⊆ L := fun _ h => hs (mem_cons_of_mem _ (mem_cons_of_mem _ h))
    have v := valid_swap hv a b
    simp only [slots_cons,nodup_cons,mem_cons,not_or] at hn
    rw [turn_cons,length_cons] at ht
    have sep : ¬orbit F d d.swap := by
      intro same
      have h₁ := split_gain hv a b hn.1.1 same
      have h₂ := delete_floor v u
      omega
    have m := one_loss hv a b
    have t : cycles L (turn (swapF F d d.swap) ds) + ds.length <
        cycles L (swapF F d d.swap) + 2 := by omega
    exact ih v u hn.2.2 t (p.merge hv a b sep)

theorem dual_cycle_gain (hv : Valid L F) (hs : slots es ⊆ L) (hn : (slots es).Nodup)
    (hc : DualCycle F es) :
    cycles L F + 2 ≤ cycles L (turn F es) + es.length := by
  obtain ⟨d,ts,hp,h⟩ := hc
  have hp' : (slots es).Perm (slots (ts++[d])) :=
    hp.flatMap_right (fun x : Dart => [x,x.swap])
  rw [slots_cat] at hp'
  have sub : slots ts ++ slots [d] ⊆ L := fun _ hm => hs (hp'.symm.subset hm)
  obtain ⟨u,w⟩ := append_subset.mp sub
  have nd := pairwise_append.mp (hp'.nodup_iff.mp hn)
  have a : d ∈ L := w (mem_cons_self ..)
  have b : d.swap ∈ L := w (mem_cons_of_mem _ (mem_cons_self ..))
  have ne : d ≠ d.swap := fun e =>
    (nodup_cons.mp nd.2.1).1 (mem_cons.mpr (.inl e))
  have v := turn_valid hv u
  have eq : turn F es = turn F (ts ++ [d]) := attach_perm F hn hp
  rw [eq, turn_cat,turn_cons,hp.length_eq,length_append,length_singleton]
  change cycles L F + 2 ≤ cycles L (swapF (turn F ts) d d.swap) + _
  by_cases tight : cycles L (turn F ts) + ts.length < cycles L F + 2
  · have s := split_gain v a b ne (paths_if_tight hv u nd.1 tight h)
    have m := delete_floor hv u
    omega
  · have m := one_loss v a b
    omega

theorem face_valid (hv : Valid L f)
    (rev : ∀ d ∈ K, d.swap ∈ K) (he : L = K ++ slots es) :
    Valid L (facePerm f) := by
  have perm : (L.map Prod.swap).Perm L := by
    refine self_perm (ndmap hv.2 ?_) (by simp) ?_
    · intro a _ b _ e
      exact Prod.swap_inj.mp e
    · intro d hd
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hd
      rw [he,mem_append] at hx ⊢
      exact hx.imp (rev _) (fun h => slots_swap h)
  have h := (perm.map f).trans hv.1
  rw [map_map] at h
  exact ⟨h,hv.2⟩

/-- Undoing all complementary edges produces precisely the map in which
    grid edges alone have been activated. -/
private theorem deleted (hv : Valid L f) (he : L = K ++ slots es) :
    ∀ d ∈ L, turn (facePerm f) es d = activateK K f d := by
  have hn := hv.2
  rw [he] at hn
  have p := pairwise_append.mp hn
  intro d hd
  rw [he,mem_append] at hd
  rcases hd with a|a
  · have off : d ∉ slots es := fun b => p.2.2 _ a _ b rfl
    rw [turn_off off,activateK,if_pos a]
    rfl
  · have off : d ∉ K := fun b => p.2.2 _ b _ a rfl
    rw [turn_on p.2.1 a,activateK,if_neg off]
    rfl

theorem active_valid (hv : Valid L f)
    (rev : ∀ d ∈ K, d.swap ∈ K) (he : L = K ++ slots es) :
    Valid L (activateK K f) := by
  have sub : slots es ⊆ L := by rw [he]; exact subset_append_right ..
  have p := turn_valid (face_valid hv rev he) sub
  exact ⟨by rw [← map_congr_left (deleted hv he)]; exact p.1,hv.2⟩

theorem strict_active (hv : Valid L f) (rev : ∀ d ∈ K, d.swap ∈ K)
    (he : L = K ++ slots es) (cyc : DualCycle (facePerm f) es) :
    cycles L (facePerm f) + 2 ≤ cycles L (activateK K f) + es.length := by
  have sub : slots es ⊆ L := by rw [he]; exact subset_append_right ..
  have nd := hv.2
  rw [he] at nd
  have v := face_valid hv rev he
  have h := dual_cycle_gain v sub (pairwise_append.mp nd).2.1 cyc
  rw [cycles_agree (turn_valid v sub) (deleted hv he)] at h
  exact h

theorem no_extra (hv : Valid L f) (hs : K ⊆ L) (hn : K.Nodup)
    (hit : ∀ x ∈ L, ∃ y ∈ K, orbit f x y) : extra L K f = 0 := by
  obtain ⟨Z,hz,_,_,avoid,_,_,eq⟩ := extra_rec hv hs hn
  rw [eq]
  cases Z with
  | nil => rfl
  | cons z Z =>
    obtain ⟨x,hx,h⟩ := hit z (hz (mem_cons_self ..))
    exact False.elim (avoid z (mem_cons_self ..) x hx h)

theorem strict_faces_dual (hv : Valid L f) (hs : K ⊆ L) (hn : K.Nodup)
    (rev : ∀ d ∈ K, d.swap ∈ K) (he : L = K ++ slots es)
    (hit : ∀ x ∈ L, ∃ y ∈ K, orbit f x y)
    (cyc : DualCycle (facePerm f) es) :
    cycles L (facePerm f) + 2 ≤ cycles K (fun x => rtr K f x.swap) + es.length := by
  have v := active_valid hv rev he
  have eq : ∀ x ∈ K, rtr K (activateK K f) x = rtr K f x.swap :=
    fun x hx => return_swap hv hs hx (rev x hx)
  have h := strict_active hv rev he cyc
  rw [cycles_return v hs hn,extra_swap hv hs hn v,no_extra hv hs hn hit,
    Nat.add_zero,cycles_agree (return_valid v hs hn) eq] at h
  exact h

theorem strict_faces (hv : Valid L f) (hs : K ⊆ L) (hn : K.Nodup)
    (rev : ∀ d ∈ K, d.swap ∈ K) (he : L = K ++ slots es)
    (hit : ∀ x ∈ L, ∃ y ∈ K, orbit f x y)
    (same : ∃ e ∈ es, orbit (facePerm f) e e.swap) :
    cycles L (facePerm f) + 2 ≤ cycles K (fun x => rtr K f x.swap) + es.length :=
  strict_faces_dual hv hs hn rev he hit (dual_loop same)

variable {A B C g : Nat}

theorem strict_genus (h : Carries A B C es f) (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C)
    (hit : ∀ x ∈ flags A B C es, ∃ y ∈ darts A B C, orbit f x y)
    (eu : 2*g + cycles (flags A B C es) f + cycles (flags A B C es) (facePerm f)
        = 2 + edges A B C + es.length)
    (cyc : DualCycle (facePerm f) es) : genus A B C < g := by
  have gain := strict_active h.valid (K:=darts A B C) (fun _ hx => grid_rev hx) rfl cyc
  obtain ⟨R,fs,hf,vert,act⟩ := restriction h ha hb hc
  obtain ⟨k,hk⟩ := euler_genus hf ha hb hc
  have le := (grid_genus A B C ha hb hc).2.2 k ⟨R,fs,hf,hk⟩
  have zero := no_extra h.valid (grid_sub A B C es) (nd_darts ..) hit
  omega

theorem youngs_dual_forest (h : Carries A B C es f) (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C)
    (hit : ∀ x ∈ flags A B C es, ∃ y ∈ darts A B C, orbit f x y)
    (eu : 2*genus A B C + cycles (flags A B C es) f + cycles (flags A B C es) (facePerm f)
        = 2 + edges A B C + es.length) :
    ¬ DualCycle (facePerm f) es :=
  fun cyc => Nat.lt_irrefl _ (strict_genus h ha hb hc hit eu cyc)

theorem youngs_no_same (h : Carries A B C es f) (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C)
    (hit : ∀ x ∈ flags A B C es, ∃ y ∈ darts A B C, orbit f x y)
    (eu : 2*genus A B C + cycles (flags A B C es) f + cycles (flags A B C es) (facePerm f)
        = 2 + edges A B C + es.length) :
    ¬ ∃ e ∈ es, orbit (facePerm f) e e.swap :=
  fun same => youngs_dual_forest h ha hb hc hit eu (dual_loop same)

/-- If all added edges are cut arcs whose two sides lie in one ambient
    face, then a minimum-genus map without extra vertices has no such arcs. -/
theorem youngs_cuts_empty (h : Carries A B C es f) (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C)
    (hit : ∀ x ∈ flags A B C es, ∃ y ∈ darts A B C, orbit f x y)
    (eu : 2*genus A B C + cycles (flags A B C es) f + cycles (flags A B C es) (facePerm f)
        = 2 + edges A B C + es.length)
    (cuts : ∀ e ∈ es, orbit (facePerm f) e e.swap) : es = [] := by
  by_cases ne : es = []
  · exact ne
  · obtain ⟨e,he⟩ := exists_mem_of_ne_nil es ne
    exact False.elim (youngs_no_same h ha hb hc hit eu ⟨e,he,cuts e he⟩)

end GridGenus.Top

