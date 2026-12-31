import EdgeIntervals

/-! Part II. Suppress degree-two vertices. Compare vertex, edge and face counts. -/

noncomputable section
namespace GridGenus.Top.Suppression
open Set Function Topology Filter GridGenus.Thin GridGenus.Surface
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.all false
variable {D E X : Type} [TopologicalSpace X]
variable [T2Space X] [Finite D] [Finite E] {b : Book D X} {g : Book E X}
namespace Chain
variable (c : Chain b g)

theorem dir_head (e : E) : c.dir (c.head e) = e := (c.first e).1

theorem lo_head (e : E) : c.lo (c.head e) = 0 := (c.first e).2

theorem head_inj : Injective c.head := LeftInverse.injective c.dir_head

theorem mark (e : E) : b.pt (c.head e) = g.pt e := by
  rw [← (c.seg _).start,c.dir_head,c.lo_head]
  rfl

theorem dir_rev (d : D) : c.dir (b.rev d) = g.rev (c.dir d) :=
  ((c.seg _).unique (c.seg d).reverse c.simple).1

theorem lo_rev (d : D) : c.lo (b.rev d) = σ (c.hi d) :=
  ((c.seg _).unique (c.seg d).reverse c.simple).2.1

theorem before (d : D) : c.lo d < 1 :=
  (c.seg d).lt.trans_le (c.hi d).property.2

theorem coord {d j : D} (h : b.pt d = b.pt j) (k : c.dir d = c.dir j) : d = j := by
  have p := c.seg d
  have q := c.seg j
  rw [k] at p
  have l := (g.embedding _ (c.simple _)).injective
    (p.start.trans (h.trans q.start.symm))
  rw [l] at p
  exact p.out q c.simple

theorem old (d : D) : b.pt d ∈ range g.pt ↔ c.lo d = 0 := by
  rw [← (c.seg d).start]
  constructor
  · intro a
    by_contra bad
    exact g.away ⟨(show 0 ≤ c.lo d from (c.lo d).property.1).lt_of_ne (Ne.symm bad),c.before d⟩ a
  · intro h;rw [h];exact ⟨_,rfl⟩

theorem at_head (d : D) (h : b.pt d ∈ range g.pt) : c.head (c.dir d) = d := by
  apply c.coord _ (c.dir_head _)
  rw [c.mark,← (c.seg d).start,(c.old d).mp h]
  rfl

theorem other {d j : D} (extra : b.pt d ∉ range g.pt) (h : b.pt d = b.pt j)
    (ne : j ≠ d) : c.dir j = g.rev (c.dir d) := by
  have hl := (show 0 ≤ c.lo d from (c.lo d).property.1).lt_of_ne (Ne.symm (mt (c.old d).mpr extra))
  rcases g.meet ⟨hl,c.before d⟩ ((c.seg d).start.trans (h.trans (c.seg j).start.symm))
    with ⟨k,_⟩|⟨k,_⟩
  · exact (ne (c.coord h k).symm).elim
  · exact k.symm

include c in
theorem neighbor (d : D) (extra : b.pt d ∉ range g.pt) :
    ∃ j, b.pt d = b.pt j ∧ j ≠ d := by
  have hl := (show 0 ≤ c.lo d from (c.lo d).property.1).lt_of_ne (Ne.symm (mt (c.old d).mpr extra))
  have eq := (g.back _ _).trans (c.seg d).start
  obtain ⟨j,h,p⟩ := outgoing c.simple c.branch (inner_flip ⟨hl,c.before d⟩).2 ⟨d,eq.symm⟩
  refine ⟨j,eq.symm.trans p.start,?_⟩
  intro k; subst j
  exact g.free _ (p.unique (c.seg d) c.simple).1

end Chain

end GridGenus.Top.Suppression
end

noncomputable section
namespace GridGenus.Top.Suppression
open Set Function Topology Filter GridGenus.Thin GridGenus.Surface
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.all false
variable {D E X : Type} [TopologicalSpace X]

def Travel (f : D → D) (x y : D) := ∃ n : ℕ, f^[n] x = y

namespace Travel
variable {f : D → D} {x y z : D}

theorem refl (f : D → D) (x : D) : Travel f x x := ⟨0,rfl⟩
theorem step (f : D → D) (x : D) : Travel f x (f x) := ⟨1,rfl⟩
theorem trans (h : Travel f x y) (k : Travel f y z) : Travel f x z := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := k
  exact ⟨j+i,iterate_add_apply ..⟩

theorem map {g : E → E} (φ : D → E) (h : ∀ d, Travel g (φ d) (φ (f d)))
    (t : Travel f x y) : Travel g (φ x) (φ y) := by
  obtain ⟨n,rfl⟩ := t
  induction n with
  | zero => exact refl .. 
  | succ n ih => rw [iterate_succ_apply'];exact ih.trans (h _)

end Travel

/-- A rotation is supplied by the retained darts of an actual tiling.
Its vertex cycles are exactly the fibers at the initial endpoints. -/
structure OrderAt (b : Book D X) where
  turn : Equiv.Perm D
  vertex : ∀ d j, b.pt d = b.pt j ↔ Travel turn d j

end GridGenus.Top.Suppression
end

noncomputable section
namespace GridGenus.Top.Suppression
open Set Function Topology Filter GridGenus.Thin GridGenus.Surface
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.all false
variable {D E X : Type} [TopologicalSpace X]
variable [T2Space X] [Finite D] [Finite E] {b : Book D X} {g : Book E X}
namespace Chain
variable (c : Chain b g)
variable (o : OrderAt b)

theorem same (d : D) : b.pt d = b.pt (o.turn d) :=
  (o.vertex ..).mpr (Travel.step ..)

include c in
theorem swapped (d : D) (fresh : b.pt d ∉ range g.pt) : o.turn d ≠ d := by
  intro k
  obtain ⟨j,h,ne⟩ := c.neighbor d fresh
  obtain ⟨n,eq⟩ := (o.vertex d j).mp h
  exact ne (eq.symm.trans (iterate_fixed k n))

theorem swap_dir (d : D) (fresh : b.pt d ∉ range g.pt) :
    c.dir (o.turn d) = g.rev (c.dir d) :=
  c.other fresh (same o d) (c.swapped o d fresh)

include c in
theorem pair {d j : D} (fresh : b.pt d ∉ range g.pt) (h : b.pt d = b.pt j) :
    j = d ∨ j = o.turn d := by
  by_cases k : j = d
  · exact .inl k
  exact .inr (c.coord (h.symm.trans (same o d))
    ((c.other fresh h k).trans (c.swap_dir o d fresh).symm))

theorem turn_head (e : E) : c.head (c.dir (o.turn (c.head e))) = o.turn (c.head e) :=
  c.at_head _ ⟨e,(c.mark e).symm.trans (same o _)⟩

def spin : Equiv.Perm E :=
  Equiv.ofBijective (fun e => c.dir (o.turn (c.head e)))
    (Finite.injective_iff_bijective.mp (by
      intro i j eq
      exact c.head_inj (o.turn.injective ((c.turn_head o i).symm.trans
        ((congrArg c.head eq).trans (c.turn_head o j))))))

theorem conjugate : Semiconj c.head (c.spin o) o.turn := c.turn_head o

theorem vertices (e f : E) : g.pt e = g.pt f ↔ Travel (c.spin o) e f := by
  rw [← c.mark e,← c.mark f,o.vertex]
  constructor
  · rintro ⟨n,p⟩
    exact ⟨n,c.head_inj (((c.conjugate o).iterate_right n e).trans p)⟩
  · rintro ⟨n,rfl⟩
    exact ⟨n,((c.conjugate o).iterate_right n e).symm⟩

def fine (d : D) : D := o.turn (b.rev d)
def coarse (e : E) : E := c.spin o (g.rev e)

theorem finish (d : D) (h : b.pt (b.rev d) ∈ range g.pt) :
    fine o d = c.head (c.coarse o (c.dir d)) := by
  rw [coarse,← c.dir_rev]
  exact ((c.turn_head o (c.dir (b.rev d))).trans
    (congrArg o.turn (c.at_head _ h))).symm

theorem continue_edge (d : D) (h : b.pt (b.rev d) ∉ range g.pt) :
    c.dir (fine o d) = c.dir d ∧ c.lo d < c.lo (fine o d) := by
  have p : c.dir (fine o d) = c.dir d := by
    rw [fine,c.swap_dir o _ h,c.dir_rev,g.flip]
  have q := (c.seg (fine o d)).start
  rw [p] at q
  have u := (g.embedding _ (c.simple _)).injective
    ((c.seg d).finish.trans ((same o (b.rev d)).trans q.symm))
  exact ⟨p,(c.seg d).lt.trans_eq u⟩

/-- Follow a face along the original edge. Each internal step strictly
increases the coordinate, so a finite segment chain must reach its end. -/
theorem follows (d : D) : Travel (fine o) d (c.head (c.coarse o (c.dir d))) := by
  let S := {x | Travel (fine o) d x ∧ c.dir x = c.dir d}
  obtain ⟨j,⟨hj,k⟩,mx⟩ := (Set.toFinite S).exists_maximalFor c.lo S
    ⟨d,Travel.refl ..,rfl⟩
  have reach := hj.trans (Travel.step ..)
  by_cases old : b.pt (b.rev j) ∈ range g.pt
  · rw [c.finish o j old,k] at reach
    exact reach
  obtain ⟨e,l⟩ := c.continue_edge o j old
  exact (l.not_ge (mx ⟨reach,e.trans k⟩ l.le)).elim

theorem down (d j : D) (h : Travel (fine o) d j) :
    Travel (c.coarse o) (c.dir d) (c.dir j) := by
  refine Travel.map c.dir (fun x => ?_) h
  by_cases old : b.pt (b.rev x) ∈ range g.pt
  · rw [c.finish o x old,c.dir_head]
    exact Travel.step ..
  · rw [(c.continue_edge o x old).1]
    exact Travel.refl ..

theorem faces (e f : E) : Travel (fine o) (c.head e) (c.head f) ↔ Travel (c.coarse o) e f := by
  constructor
  · intro h
    have p := c.down o _ _ h
    rwa [c.dir_head,c.dir_head] at p
  · apply Travel.map c.head
    intro x
    have p := c.follows o (c.head x)
    rwa [c.dir_head] at p

end Chain

end GridGenus.Top.Suppression
end

noncomputable section
namespace GridGenus.Top.Suppression
open Set Function Topology Filter GridGenus.Thin GridGenus.Surface
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.all false
variable {D E X : Type} [TopologicalSpace X]
variable [T2Space X] [Finite D] [Finite E] {b : Book D X} {g : Book E X}
namespace Chain
variable (c : Chain b g)
variable (o : OrderAt b)

include c o in
theorem auxiliary {S : Set X} (h : S.Finite) (k : S ⊆ range b.pt \ range g.pt) :
    (b.pt ⁻¹' S).ncard = 2 * S.ncard := by
  induction S,h using Set.Finite.induction_on with
  | empty => simp
  | @insert x S hx hs ih =>
    obtain ⟨⟨d,rfl⟩,fresh⟩ := k (mem_insert _ _)
    have pair : (b.pt ⁻¹' {b.pt d}) = {d,o.turn d} := by
      ext j
      change b.pt j = b.pt d ↔ j = d ∨ j = o.turn d
      refine ⟨fun h => c.pair o fresh h.symm,?_⟩
      rintro (rfl|rfl)
      · rfl
      · exact (same o _).symm
    have dis : Disjoint (b.pt ⁻¹' {b.pt d}) (b.pt ⁻¹' S) := by
      intro T p q j hj
      have e : b.pt j = b.pt d := p hj
      exact hx (e ▸ (show b.pt j ∈ S from q hj))
    have it := ih ((subset_insert _ _).trans k)
    rw [ncard_insert_of_notMem hx hs,show insert (b.pt d) S = {b.pt d} ∪ S by rfl,
      preimage_union,ncard_union_eq dis,pair,ncard_pair (c.swapped o d fresh).symm,it]
    omega

include c o in
theorem counts : ∃ n : ℕ, (range b.pt).ncard = (range g.pt).ncard + n ∧
    Nat.card D = Nat.card E + 2 * n := by
  let Q := range b.pt \ range g.pt
  have a : (b.pt ⁻¹' Q).ncard = 2 * Q.ncard := c.auxiliary o
    ((finite_range _).diff) (Subset.refl _)
  have u : (range c.head)ᶜ = b.pt ⁻¹' Q := by
    ext d
    change (d ∉ range c.head) ↔ b.pt d ∈ range b.pt ∧ b.pt d ∉ range g.pt
    refine ⟨fun h => ⟨mem_range_self _,fun k => h ⟨_,c.at_head _ k⟩⟩,?_⟩
    rintro ⟨_,h⟩ ⟨e,rfl⟩
    exact h ⟨e,(c.mark e).symm⟩
  refine ⟨Q.ncard,?_,?_⟩
  · rw [add_comm]
    exact (ncard_diff_add_ncard_of_subset (Suppression.branch b g c.simple c.branch) (finite_range _)).symm
  · have v := ncard_add_ncard_compl (range c.head)
    rwa [u,a,ncard_range_of_injective c.head_inj,eq_comm] at v

end Chain

end GridGenus.Top.Suppression
end

noncomputable section
namespace GridGenus.Top.Suppression
open Set Function Topology Filter GridGenus.Thin GridGenus.Surface
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.all false

variable {X : Type} [TopologicalSpace X] [T2Space X]
variable {K L : List Dart} {f q : Dart → Dart}

theorem tokens (h : L.Nodup) : Nat.card (Token L) = L.length := by
  change Nat.card ↥{d | d ∈ L} = _
  rw [Nat.card_coe_set_eq,show {d | d ∈ L} = (L.toFinset : Set Dart) by ext;simp,
    ncard_coe_finset,List.toFinset_card_of_nodup h]

theorem collect {Y : Type} (v : Valid K f) (u : Token K → Y)
    (h : ∀ d j, u d = u j ↔ orbit f d.val j.val) :
    (range u).ncard = cycles K f := CellCount.ncard_of_orbits v u h

def faceClass (f : Dart → Dart) (d : Token K) : Set Dart :=
  {x | orbit (facePerm f) d.val x}

theorem class_eq (p : Code K f) (d j : Token K) :
    faceClass f d = faceClass f j ↔ orbit (facePerm f) d.val j.val := by
  constructor
  · intro h
    have k : j.val ∈ faceClass f j := orbit_refl ..
    rw [← h] at k
    exact k
  · intro h
    ext x
    exact ⟨orbit_trans (orbit_symm (code_face_valid p) d.property h),orbit_trans h⟩

/-- The face permutation after suppression is the first return of
the subdivided face walk to the darts based at the original vertices.
Both pictures have exactly the same set of face classes. -/
theorem suppress_counts {b : Book (Token K) X} {g : Book (Token L) X}
    (p : Code K f) (o : OrderAt b) (bturn : o.turn = p.ribbon.turn)
    (brev : b.rev = ⇑p.ribbon.rev) (c : Chain b g)
    (z : Code L q) (turn : z.ribbon.turn = c.spin o) (rev : ⇑z.ribbon.rev = g.rev) :
    cycles K (facePerm f) = cycles L (facePerm q) ∧
    ∃ n : ℕ, cycles K f = cycles L q + n ∧ K.length = L.length + 2*n := by
  have faces (d j : Token K) :
      faceClass f d = faceClass f j ↔ Travel (Chain.fine o) d j := by
    rw [class_eq p,← p.link_two,p.ribbon.link_two,Travel]
    unfold Chain.fine
    rw [bturn,brev]
    rfl
  have original (d j : Token L) :
      (faceClass f ∘ c.head) d = (faceClass f ∘ c.head) j ↔ orbit (facePerm q) d.val j.val := by
    rw [comp_apply,comp_apply,faces,c.faces,← z.link_two,z.ribbon.link_two,turn,rev]
    rfl
  have cover : range (faceClass f (K:=K)) = range (faceClass f ∘ c.head) := by
    refine Subset.antisymm ?_ (range_comp_subset_range _ _)
    rintro _ ⟨d,rfl⟩
    exact ⟨_,((faces _ _).mpr (c.follows o d)).symm⟩
  constructor
  · rw [← collect (code_face_valid p) _ (class_eq p),cover,
      collect (code_face_valid z) _ original]
  · have a := collect p.valid b.pt (fun d j => by
      rw [o.vertex,Travel,bturn,← p.link_zero,p.ribbon.link_zero])
    have a' := collect z.valid g.pt (fun d j => by
      rw [c.vertices o,Travel,← turn,← z.link_zero,z.ribbon.link_zero])
    rw [← a,← a',← tokens p.valid.2,← tokens z.valid.2]
    exact c.counts o

theorem suppress_deficit {b : Book (Token K) X} {g : Book (Token L) X}
    (p : Code K f) (o : OrderAt b) (bturn : o.turn = p.ribbon.turn)
    (brev : b.rev = ⇑p.ribbon.rev) (c : Chain b g)
    (z : Code L q) (turn : z.ribbon.turn = c.spin o) (rev : ⇑z.ribbon.rev = g.rev) :
    eulerDeficit K f = eulerDeficit L q := by
  obtain ⟨faces,n,vertices,darts⟩ := suppress_counts p o bturn brev c z turn rev
  unfold eulerDeficit
  omega

end GridGenus.Top.Suppression
end

