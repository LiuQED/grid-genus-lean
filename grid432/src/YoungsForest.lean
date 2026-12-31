import YoungsEuler
/-!
Extra vertices are allowed. First grow a relative spanning forest of
complementary primal edges, rooted at the grid. In a minimum map, the
remaining edges must form a forest in the ambient dual multigraph.
-/
namespace GridGenus.Top
open List GridGenus.Thin GridGenus.Surface
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {L K Z es ts us : List Dart} {f : Dart → Dart} {x y z : Dart}

private theorem erase_perm_dart (h : x ∈ Z) : Z.Perm (x::Z.erase x) := by
  induction Z with
  | nil => contradiction
  | cons y Z ih =>
    by_cases e : y = x
    · subst y; rw [erase_cons_head]
    · rw [erase_cons_tail (by simp [e])]
      exact ((ih ((mem_cons.mp h).resolve_left (Ne.symm e))).cons y).trans (Perm.swap ..)

private def covers (f : Dart → Dart) (Z : List Dart) (x : Dart) : Prop :=
  ∃ z ∈ Z, orbit f z x

private def grows (L : List Dart) (f : Dart → Dart) (Z ts : List Dart) : Prop :=
  ∀ P : Dart → Prop, (∀ x ∈ L, ¬covers f Z x → P x) →
    (∀ x ∈ L, P (f x) ↔ P x) → (∀ d ∈ ts, P d ↔ P d.swap) → ∀ x ∈ L, P x

private theorem invariant (hv : Valid L f) (hx : x ∈ L)
    {P : Dart → Prop} (inv : ∀ t ∈ L, P (f t) ↔ P t) (h : orbit f x y) :
    P y ↔ P x := by
  obtain ⟨n,rfl⟩ := h
  induction n with
  | zero => rfl
  | succ n ih => exact (inv _ (orbit_mem hv hx ⟨n,rfl⟩)).trans ih

private theorem pick (hv : Valid L f) (hc : conn L K f es)
    (hz : Z ⊆ L) (ne : Z ≠ [])
    (ho : ∀ z ∈ Z, ∀ y ∈ K, ¬ orbit f z y) :
    ∃ d ∈ es, ∃ z ∈ Z,
      (orbit f z d ∧ ¬covers f Z d.swap) ∨ (orbit f z d.swap ∧ ¬covers f Z d) := by
  apply Classical.byContradiction
  intro fail
  obtain ⟨a,ha⟩ := exists_mem_of_ne_nil Z ne
  suffices ¬covers f Z a from this ⟨a,ha,orbit_refl ..⟩
  refine hc (fun x => ¬covers f Z x) ?_ ?_ ?_ a (hz ha)
  · rintro x hx ⟨z,hz,oz⟩
    exact ho z hz x hx oz
  · intro x hx
    apply not_congr
    constructor
    · rintro ⟨z,hz,oz⟩
      exact ⟨z,hz,orbit_trans oz (orbit_symm hv hx (orbit_step f x))⟩
    · rintro ⟨z,hz,oz⟩
      exact ⟨z,hz,orbit_trans oz (orbit_step f x)⟩
  · intro d hd
    constructor
    · rintro k ⟨z,hz,oz⟩
      exact fail ⟨d,hd,z,hz,.inr ⟨oz,k⟩⟩
    · rintro k ⟨z,hz,oz⟩
      exact fail ⟨d,hd,z,hz,.inl ⟨oz,k⟩⟩

private theorem removed (hv : Valid L f) (hz : Z ⊆ L) (hn : Z.Nodup)
    (hi : ∀ x ∈ Z, ∀ y ∈ Z, orbit f x y → x=y) (mem : z ∈ Z) (oz : orbit f z x) :
    ¬covers f (Z.erase z) x := by
  rintro ⟨y,hy,oy⟩
  have eq := hi y (erase_subset hy) z mem (orbit_trans oy (orbit_symm hv (hz mem) oz))
  have out := (nodup_cons.mp ((erase_perm_dart mem).nodup_iff.mp hn)).1
  subst y
  exact out hy

private theorem grow_step {d : Dart} (hv : Valid L f)
    (hz : Z ⊆ L) (mem : z ∈ Z) (hd : d ∈ L) (hr : d.swap ∈ L)
    (cross : (orbit f z d ∧ ¬covers f Z d.swap) ∨ (orbit f z d.swap ∧ ¬covers f Z d))
    (ih : grows L f (Z.erase z) ts) : grows L f Z (d::ts) := by
  intro P old inv edges
  have mid := edges d (mem_cons_self ..)
  have pz : P z := by
    rcases cross with ⟨o,out⟩|⟨o,out⟩
    · exact (invariant hv (hz mem) inv o).mp (mid.mpr (old _ hr out))
    · exact (invariant hv (hz mem) inv o).mp (mid.mp (old _ hd out))
  refine ih P ?_ inv (fun d hd => edges d (mem_cons_of_mem _ hd))
  intro x hx out
  by_cases h : covers f Z x
  · obtain ⟨y,hy,oy⟩ := h
    by_cases e : y = z
    · subst y; exact (invariant hv (hz mem) inv oy).mpr pz
    · exact False.elim (out ⟨y,(mem_erase_of_ne e).mpr hy,oy⟩)
  · exact old x hx h

private theorem grow (hv : Valid L f) (hc : conn L K f es) (hs : slots es ⊆ L)
    (Z : List Dart) (hz : Z ⊆ L) (hn : Z.Nodup)
    (hi : ∀ x ∈ Z, ∀ y ∈ Z, orbit f x y → x=y)
    (ho : ∀ z ∈ Z, ∀ y ∈ K, ¬ orbit f z y) :
    ∃ ts, ts ⊆ es ∧ ts.Nodup ∧ ts.length = Z.length ∧ grows L f Z ts ∧
      ∀ d ∈ ts, covers f Z d ∨ covers f Z d.swap := by
  by_cases ne : Z = []
  · subst Z
    refine ⟨[],by simp,by simp,rfl,?_,by simp⟩
    exact fun _ old _ _ x hx => old x hx (by simp [covers])
  obtain ⟨d,hd,z,mem,cross⟩ := pick hv hc hz ne ho
  have sub : Z.erase z ⊆ Z := erase_subset
  obtain ⟨ts,st,nd,len,reach,used⟩ := grow hv hc hs (Z.erase z)
    (fun _ h => hz (sub h)) (hn.erase z)
    (fun x hx y hy => hi x (sub hx) y (sub hy)) (fun x hx => ho x (sub hx))
  have a : d ∈ L := hs (mem_flatMap.mpr ⟨d,hd,by simp⟩)
  have b : d.swap ∈ L := hs (mem_flatMap.mpr ⟨d,hd,by simp⟩)
  have lift : ∀ {x}, covers f (Z.erase z) x → covers f Z x := by
    rintro x ⟨w,hw,ow⟩
    exact ⟨w,sub hw,ow⟩
  have out : d ∉ ts := by
    intro e
    rcases cross with ⟨o,k⟩ | ⟨o,k⟩
    · exact (used d e).elim (removed hv hz hn hi mem o) (fun h => k (lift h))
    · exact (used d e).elim (fun h => k (lift h)) (removed hv hz hn hi mem o)
  refine ⟨d::ts,cons_subset.mpr ⟨hd,st⟩,nodup_cons.mpr ⟨out,nd⟩,?_,
    grow_step hv hz mem a b cross reach,?_⟩
  · rw [length_cons,len]
    exact (erase_perm_dart mem).length_eq.symm
  · intro e he
    rcases mem_cons.mp he with rfl|h
    · exact cross.elim (fun h => .inl ⟨z,mem,h.1⟩) (fun h => .inr ⟨z,mem,h.1⟩)
    · exact (used e h).imp lift lift
termination_by Z.length
decreasing_by
  have e := (erase_perm_dart mem).length_eq
  rw [length_cons] at e
  omega

private theorem extract_edges (hs : ts ⊆ es) (hn : ts.Nodup) :
    ∃ us, es.Perm (ts ++ us) := by
  induction ts generalizing es with
  | nil => exact ⟨es,Perm.rfl⟩
  | cons d ts ih =>
    have hd : d ∈ es := hs (mem_cons_self ..)
    obtain ⟨ne,nd⟩ := nodup_cons.mp hn
    have sub : ts ⊆ es.erase d := by
      intro a ha
      have e : a ≠ d := fun eq => ne (eq ▸ ha)
      exact (mem_erase_of_ne e).mpr (hs (mem_cons_of_mem _ ha))
    obtain ⟨us,h⟩ := ih sub nd
    exact ⟨us,(erase_perm_dart hd).trans (h.cons d)⟩

/-- A relative spanning forest. Its number of edges is exactly the
    number of vertex cycles missing the distinguished darts. -/
theorem rooted_forest (hv : Valid L f) (hs : K ⊆ L) (hn : K.Nodup)
    (sub : slots es ⊆ L) (hc : conn L K f es) :
    ∃ ts us, es.Perm (ts ++ us) ∧ ts.length = extra L K f ∧ conn L K f ts := by
  obtain ⟨Z,hz,nz,hi,ho,cov,_,len⟩ := extra_rec hv hs hn
  obtain ⟨ts,st,nd,l,g,_⟩ := grow hv hc sub Z hz nz hi ho
  obtain ⟨us,h⟩ := extract_edges st nd
  refine ⟨ts,us,h,l.trans len.symm,?_⟩
  intro P init inv edges
  refine g P ?_ inv edges
  intro x hx miss
  rcases cov x hx with ⟨a,ha,o⟩|h
  · exact (invariant hv (hs ha) inv o).mpr (init a ha)
  · exact False.elim (miss h)

private theorem ordered_flags (he : L = K ++ slots es) (hp : es.Perm (ts++us)) :
    L.Perm (K ++ (slots ts ++ slots us)) := by
  have p : (slots es).Perm (slots (ts++us)) := hp.flatMap_right (fun d : Dart => [d,d.swap])
  rw [slots_cat] at p
  rw [he]
  exact p.append_left _

/-- Turning off the complement of ts has the same effect as turning on
    only ts, starting with the distinguished edges already active. -/
private theorem rewire_agrees (hv : Valid L f) (he : L = K ++ slots es)
    (hp : es.Perm (ts++us)) :
    ∀ d ∈ L, turn (facePerm f) us d = turn (activateK K f) ts d := by
  have p := ordered_flags he hp
  obtain ⟨_,nd,out⟩ := pairwise_append.mp (p.nodup_iff.mp hv.2)
  obtain ⟨nt,nu,dis⟩ := pairwise_append.mp nd
  have off : ∀ x ∈ slots ts ++ slots us, x ∉ K := fun a ha h => out a h a ha rfl
  intro d hd
  rcases mem_append.mp (p.subset hd) with k|s
  · have t : d ∉ slots ts := fun h => off d (mem_append.mpr (.inl h)) k
    have u : d ∉ slots us := fun h => off d (mem_append.mpr (.inr h)) k
    rw [turn_off u,turn_off t,activateK,if_pos k]
    rfl
  · rcases mem_append.mp s with t|u
    · have n : d ∉ slots us := fun h => dis d t d h rfl
      have r := off d.swap (mem_append.mpr (.inl (slots_swap t)))
      rw [turn_off n,turn_on nt t,activateK,if_neg r]
      rfl
    · have n : d ∉ slots ts := fun h => dis d h d u rfl
      have r := off d (mem_append.mpr (.inr u))
      rw [turn_on nu u,turn_off n,activateK,if_neg r]
      rfl

/-- A strict face-count inequality with the extra vertex count included.
    Any spanning choice ts suffices. It need not be a forest. -/
theorem strict_corrected (hv : Valid L f) (hs : K ⊆ L) (hn : K.Nodup)
    (rev : ∀ d ∈ K, d.swap ∈ K) (he : L = K ++ slots es)
    (hp : es.Perm (ts++us)) (hc : conn L K f ts)
    (cyc : DualCycle (facePerm f) us) :
    cycles L (facePerm f) + extra L K f + 2 ≤
      cycles K (facePerm (rtr K f)) + es.length := by
  have p := ordered_flags he hp
  have st : slots ts ⊆ L := fun _ h =>
    p.symm.subset (mem_append.mpr (.inr (mem_append.mpr (.inl h))))
  have su : slots us ⊆ L := fun _ h =>
    p.symm.subset (mem_append.mpr (.inr (mem_append.mpr (.inr h))))
  obtain ⟨_,nd,out⟩ := pairwise_append.mp (p.nodup_iff.mp hv.2)
  obtain ⟨nt,nu,_⟩ := pairwise_append.mp nd
  have off : ∀ x ∈ slots ts, x ∉ K :=
    fun x hx h => out x h x (mem_append.mpr (.inl hx)) rfl
  have v := active_valid hv rev he
  have r := face_valid hv rev he
  obtain ⟨Z,hz,nz,hi,ho,_,_,len⟩ := extra_rec hv hs hn
  have bound := attach_bound hv v hs (fun _ h => if_neg h) (es:=ts) ⟨nt,st,off⟩
    hz nz hi ho hc
  have gain := dual_cycle_gain r su nu cyc
  rw [cycles_agree (turn_valid r su) (rewire_agrees hv he hp)] at gain
  have eq : ∀ x ∈ K, rtr K (activateK K f) x = facePerm (rtr K f) x :=
    fun x hx => return_swap hv hs hx (rev x hx)
  unfold Surface.attach at bound
  rw [cycles_return v hs hn,extra_swap hv hs hn v,cycles_agree (return_valid v hs hn) eq] at bound
  have n := hp.length_eq
  rw [length_append] at n
  omega

/-- Forest certificate for arbitrary extra vertices. The first list
    connects every outside vertex to the distinguished graph. Exactly
    one edge per outside vertex is used. The rest is dual-acyclic. -/
theorem minimum_forests (hv : Valid L f) (hs : K ⊆ L) (hn : K.Nodup)
    (rev : ∀ d ∈ K, d.swap ∈ K) (he : L = K ++ slots es) (hc : conn L K f es)
    (minimal : eulerDeficit L f ≤ eulerDeficit K (rtr K f)) :
    ∃ ts us, es.Perm (ts ++ us) ∧ ts.length = extra L K f ∧
      conn L K f ts ∧ ¬DualCycle (facePerm f) us := by
  have sub : slots es ⊆ L := by rw [he]; exact subset_append_right ..
  obtain ⟨ts,us,hp,len,rooted⟩ := rooted_forest hv hs hn sub hc
  refine ⟨ts,us,hp,len,rooted,?_⟩
  intro cycle
  have h := euler_from_faces hv hs hn he (strict_corrected hv hs hn rev he hp rooted cycle)
  omega

variable {A B C : Nat}

theorem min_euler_grid (h : Carries A B C es f) (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C)
    (eu : 2*genus A B C + cycles (flags A B C es) f + cycles (flags A B C es) (facePerm f)
        = 2 + edges A B C + es.length) :
    eulerDeficit (flags A B C es) f ≤ eulerDeficit (darts A B C) (rtr (darts A B C) f) := by
  obtain ⟨R,fs,hf,vert,act⟩ := restriction h ha hb hc
  obtain ⟨k,hk⟩ := euler_genus hf ha hb hc
  have lo := (grid_genus A B C ha hb hc).2.2 k ⟨R,fs,hf,hk⟩
  have s := grid_sub A B C es
  have nd := nd_darts A B C
  have eq : ∀ x ∈ darts A B C, rtr (darts A B C) (activateK (darts A B C) f) x =
      facePerm (rtr (darts A B C) f) x :=
    fun _ hx => return_swap h.valid s hx (grid_rev hx)
  have h₁ := cycles_return h.valid s nd
  have h₂ := cycles_return h.active s nd
  rw [extra_swap h.valid s nd h.active,cycles_agree (return_valid h.active s nd) eq] at h₂
  have len : (flags A B C es).length = (darts A B C).length + 2*es.length := by
    rw [flags,length_append,slots_length]
  unfold eulerDeficit
  omega

/-- No restriction on the number of auxiliary vertices. -/
theorem youngs_grid_forests (h : Carries A B C es f) (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C)
    (eu : 2*genus A B C + cycles (flags A B C es) f + cycles (flags A B C es) (facePerm f)
        = 2 + edges A B C + es.length) :
    ∃ ts us, es.Perm (ts ++ us) ∧
      ts.length = extra (flags A B C es) (darts A B C) f ∧
      conn (flags A B C es) (darts A B C) f ts ∧ ¬DualCycle (facePerm f) us :=
  minimum_forests h.valid (grid_sub A B C es) (nd_darts ..) (fun _ hx => grid_rev hx)
    rfl (h.attached ha hb hc) (min_euler_grid h ha hb hc eu)

end GridGenus.Top

