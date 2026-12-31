import YoungsForest

/-!
A relative spanning forest can be restored one pendant edge at a time.
A vertex means an orbit of the full rotation, including at an intermediate
stage when some incident darts have not yet been restored.
-/
namespace GridGenus.Top
open List GridGenus.Thin GridGenus.Surface
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- An order in which each added edge meets the graph in exactly one end. -/
inductive GrowsByTips (f : Dart → Dart) (K : List Dart) : List Dart → Prop where
  | nil : GrowsByTips f K []
  | snoc {ts : List Dart} {e : Dart} (prev : GrowsByTips f K ts)
      (side : ∃ d : Dart, (d = e ∨ d = e.swap) ∧
        (∃ y ∈ K ++ slots ts, orbit f d y) ∧
        (∀ y ∈ K ++ slots ts, ¬orbit f d.swap y)) :
      GrowsByTips f K (ts ++ [e])

variable {L K Z es ts rs : List Dart} {f : Dart → Dart} {x y : Dart}

private def meets (f : Dart → Dart) (K : List Dart) (x : Dart) : Prop :=
  ∃ y ∈ K, orbit f x y

private theorem meets_step (hv : Valid L f) (hx : x ∈ L) :
    meets f K (f x) ↔ meets f K x := by
  constructor
  · rintro ⟨y,hy,h⟩
    exact ⟨y,hy,orbit_trans (orbit_step f x) h⟩
  · rintro ⟨y,hy,h⟩
    exact ⟨y,hy,orbit_trans (orbit_symm hv hx (orbit_step f x)) h⟩

theorem conn_hits (hv : Valid L f) (hc : conn L K f es) :
    ∀ x ∈ L, ∃ y ∈ K ++ slots es, orbit f x y := by
  refine hc (meets f (K ++ slots es)) ?_ (fun _ hx => meets_step hv hx) ?_
  · intro x hx
    exact ⟨x,mem_append.mpr (.inl hx),orbit_refl ..⟩
  · intro e he
    exact iff_of_true
      ⟨e,mem_append.mpr (.inr (mem_flatMap.mpr ⟨e,he,by simp⟩)),orbit_refl ..⟩
      ⟨e.swap,mem_append.mpr (.inr (mem_flatMap.mpr ⟨e,he,by simp⟩)),orbit_refl ..⟩

/-- If some vertex is still absent, at least one unused edge goes from
    the current graph to an absent vertex. -/
private theorem next_tip (hv : Valid L f) (hc : conn L K f es) (hp : es.Perm (ts ++ rs))
    (hx : x ∈ L) (miss : ∀ y ∈ K ++ slots ts, ¬orbit f x y) :
    ∃ e ∈ rs, ∃ d : Dart, (d = e ∨ d = e.swap) ∧
      meets f (K ++ slots ts) d ∧ ¬meets f (K ++ slots ts) d.swap := by
  apply Classical.byContradiction
  intro fail
  have all : ∀ z ∈ L, meets f (K ++ slots ts) z := by
    refine hc _ ?_ (fun _ hz => meets_step hv hz) ?_
    · intro z hz
      exact ⟨z,mem_append.mpr (.inl hz),orbit_refl ..⟩
    · intro e he
      rcases mem_append.mp (hp.subset he) with h|h
      · exact iff_of_true
          ⟨e,mem_append.mpr (.inr (mem_flatMap.mpr ⟨e,h,by simp⟩)),orbit_refl ..⟩
          ⟨e.swap,mem_append.mpr (.inr (mem_flatMap.mpr ⟨e,h,by simp⟩)),orbit_refl ..⟩
      constructor
      · intro a
        exact Classical.byContradiction (fun b => fail ⟨e,h,e,.inl rfl,a,b⟩)
      · intro a
        exact Classical.byContradiction (fun b =>
          fail ⟨e,h,e.swap,.inr rfl,a,by simpa only [Prod.swap_swap] using b⟩)
  obtain ⟨y,hy,h⟩ := all x hx
  exact miss y hy h

/-- At most one of a family of pairwise distinct vertex orbits can
    become accounted for by the new endpoint. -/
private theorem remove_one (hv : Valid L f) (hz : Z ⊆ L) (hn : Z.Nodup)
    (hi : ∀ a ∈ Z, ∀ b ∈ Z, orbit f a b → a = b) (d : Dart) :
    ∃ W, W ⊆ Z ∧ W.Nodup ∧ Z.length ≤ W.length + 1 ∧ ∀ w ∈ W, ¬orbit f w d := by
  by_cases h : ∃ z ∈ Z, orbit f z d
  · obtain ⟨z,mem,oz⟩ := h
    obtain ⟨a,b,rfl⟩ := mem_iff_append.mp mem
    have p : (a ++ z :: b).Perm (z :: (a ++ b)) := perm_middle
    have sub : a ++ b ⊆ a ++ z :: b := fun _ k => p.symm.subset (mem_cons_of_mem _ k)
    obtain ⟨out,nd⟩ := nodup_cons.mp (p.nodup_iff.mp hn)
    refine ⟨a ++ b,sub,nd,Nat.le_of_eq p.length_eq,?_⟩
    intro w hw ow
    have eq := hi w (sub hw) z mem (orbit_trans ow (orbit_symm hv (hz mem) oz))
    exact out (eq ▸ hw)
  · exact ⟨Z,fun _ k => k,hn,by omega,fun w hw ow => h ⟨w,hw,ow⟩⟩

/-- The reserve Z contains at least as many untouched vertices as
    remaining edges. The step consumes only one member of this reserve. -/
private theorem extend_by_tips {Z ts rs : List Dart}
    (hv : Valid L f) (hc : conn L K f es)
    (hp : es.Perm (ts ++ rs)) (grow : GrowsByTips f K ts)
    (hz : Z ⊆ L) (hn : Z.Nodup) (hi : ∀ a ∈ Z, ∀ b ∈ Z, orbit f a b → a = b)
    (miss : ∀ z ∈ Z, ∀ y ∈ K ++ slots ts, ¬orbit f z y)
    (bound : rs.length ≤ Z.length) : ∃ us, es.Perm us ∧ GrowsByTips f K us := by
  by_cases stop : rs = []
  · rw [stop,append_nil] at hp
    exact ⟨ts,hp,grow⟩
  have ne : Z ≠ [] := by
    intro k
    rw [k,length_nil] at bound
    exact stop (length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero bound))
  obtain ⟨z,mz⟩ := exists_mem_of_ne_nil Z ne
  obtain ⟨e,mem,d,side,old,new⟩ := next_tip hv hc hp (hz mz) (miss z mz)
  obtain ⟨rs',q⟩ : ∃ rs', rs.Perm (e::rs') := by
    obtain ⟨a,b,rfl⟩ := mem_iff_append.mp mem
    exact ⟨a++b,perm_middle⟩
  have ord : es.Perm ((ts ++ [e]) ++ rs') := by
    rw [append_assoc]
    exact hp.trans (q.append_left ts)
  have step : GrowsByTips f K (ts ++ [e]) :=
    .snoc grow ⟨d,side,old,fun y hy oy => new ⟨y,hy,oy⟩⟩
  obtain ⟨W,sub,nd,len,absent⟩ := remove_one hv hz hn hi d.swap
  have away : ∀ w ∈ W, ∀ y ∈ K ++ slots (ts ++ [e]), ¬orbit f w y := by
    rw [slots_cat,←append_assoc]
    intro w hw y hy oy
    rcases mem_append.mp hy with h|h
    · exact miss w (sub hw) y h oy
    have cases' : y = d ∨ y = d.swap := by
      change y ∈ [e,e.swap] at h
      simp only [mem_cons,not_mem_nil,or_false] at h
      rcases side with rfl|rfl
      · exact h
      · simpa only [Prod.swap_swap] using h.symm
    rcases cases' with eq|eq
    · obtain ⟨u,hu,ou⟩ := old
      exact miss w (sub hw) u hu (orbit_trans (eq ▸ oy) ou)
    · exact absent w hw (eq ▸ oy)
  have qlen := q.length_eq
  rw [length_cons] at qlen
  exact extend_by_tips hv hc ord step (fun _ h => hz (sub h)) nd
    (fun a ha b hb => hi a (sub ha) b (sub hb)) away (by omega)
termination_by rs.length
decreasing_by
  have l := q.length_eq
  rw [length_cons] at l
  omega

/-- Reorder any spanning family with at most one edge per extra vertex.
    The rooted forest itself need not have been produced by a specified
    choice algorithm. -/
theorem order_by_tips (hv : Valid L f) (hs : K ⊆ L) (hn : K.Nodup)
    (hc : conn L K f es) (bound : es.length ≤ extra L K f) :
    ∃ ts, es.Perm ts ∧ GrowsByTips f K ts := by
  obtain ⟨Z,hz,nd,hi,ho,_,_,len⟩ := extra_rec hv hs hn
  exact extend_by_tips (ts:=[]) (rs:=es) hv hc Perm.rfl .nil hz nd hi
    (by simpa only [show slots [] = [] from rfl,append_nil] using ho)
    (Nat.le_trans bound (Nat.le_of_eq len))

theorem minimum_ordered (hv : Valid L f) (hs : K ⊆ L) (hn : K.Nodup)
    (rev : ∀ d ∈ K, d.swap ∈ K) (he : L = K ++ slots es) (hc : conn L K f es)
    (minimal : eulerDeficit L f ≤ eulerDeficit K (rtr K f)) :
    ∃ ts us, es.Perm (ts ++ us) ∧ ts.length = extra L K f ∧
      conn L K f ts ∧ ¬DualCycle (facePerm f) us ∧ GrowsByTips f K ts := by
  obtain ⟨ts,us,hp,len,reach,forest⟩ := minimum_forests hv hs hn rev he hc minimal
  obtain ⟨ws,p,h⟩ := order_by_tips hv hs hn reach (Nat.le_of_eq len)
  refine ⟨ws,us,hp.trans (p.append_right _),p.length_eq.symm.trans len,?_,forest,h⟩
  exact fun P a b edge => reach P a b (fun e he => edge e (p.subset he))

/-- The fresh end is the unique representative of its vertex in the
    enlarged graph, even when the full map has larger degree there. -/
theorem tip_unique {d e : Dart} (side : d = e ∨ d = e.swap)
    (old : ∃ y ∈ K ++ slots ts, orbit f d y)
    (fresh : ∀ y ∈ K ++ slots ts, ¬orbit f d.swap y) :
    d.swap ∈ K ++ slots (ts ++ [e]) ∧ ¬orbit f d.swap d ∧
      ∀ b ∈ K ++ slots (ts ++ [e]), orbit f d.swap b → b = d.swap := by
  have dist : ¬orbit f d.swap d := by
    obtain ⟨y,hy,oy⟩ := old
    exact fun o => fresh y hy (orbit_trans o oy)
  rw [slots_cat,←append_assoc]
  refine ⟨mem_append.mpr (.inr ?_),dist,?_⟩
  · change d.swap ∈ [e,e.swap]
    rcases side with rfl|rfl <;> simp
  · intro b hb ob
    rcases mem_append.mp hb with h|h
    · exact False.elim (fresh b h ob)
    change b ∈ [e,e.swap] at h
    simp only [mem_cons,not_mem_nil,or_false] at h
    have cases' : b = d ∨ b = d.swap := by
      rcases side with rfl|rfl
      · exact h
      · simpa only [Prod.swap_swap] using h.symm
    exact cases'.resolve_left (fun q => dist (q ▸ ob))

/-- In the restricted rotation the added tip really has degree one. -/
theorem tip_return {d e : Dart} (hv : Valid L f)
    (hs : K ++ slots (ts ++ [e]) ⊆ L) (hn : (K ++ slots (ts ++ [e])).Nodup)
    (side : d = e ∨ d = e.swap)
    (old : ∃ y ∈ K ++ slots ts, orbit f d y)
    (fresh : ∀ y ∈ K ++ slots ts, ¬orbit f d.swap y) :
    rtr (K ++ slots (ts ++ [e])) f d.swap = d.swap := by
  obtain ⟨m,_,only⟩ := tip_unique side old fresh
  have hr := valid_mem (return_valid hv hs hn) m
  exact only _ hr ((return_orbit hv hs m hr).mp (orbit_step ..))

end GridGenus.Top
