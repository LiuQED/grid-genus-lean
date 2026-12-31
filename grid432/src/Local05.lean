import Local02
import Local03
import Local04

-- ExtractFrame
section



/-!
The converse construction for finite polygon fillings. Subdivide every
graph edge at its marked midpoint. Then each chamber contributes one
whole side of the disk of its face. Consequently the exceptional set
consists only of preimages of vertices and marked midpoints.
-/
noncomputable section
open Set Topology Function
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Schema.Extract
open Polygon Chamber
open scoped Classical
variable {X : Type} [Fintype X] (p : Pattern X)

private abbrev Position := Σ i : Face p, Fin (num i).n

private def locate (x : X) : Position p :=
  ⟨idx p x,⟨(num (idx p x)).id x,(num (idx p x)).lt x⟩⟩

private def read (a : Position p) := letter a.1 a.2

private theorem read_locate (x : X) : read p (locate p x) = x :=
  (num (idx p x)).inj _ (idx_eq.mp (owns _ _)) x (idx_eq.mp rfl) (at_index _ _)

private theorem read_injective : Injective (read p) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  change letter i a = letter j b at h
  have e : i = j := (owns i a).symm.trans ((congrArg (idx p) h).trans (owns j b))
  subst j
  have k : a = b := Fin.ext (by rw [← at_index i a,h,at_index i b])
  rw [k]

private theorem locate_read (a : Position p) : locate p (read p a) = a :=
  read_injective p (read_locate p _)

private def frame : Frame (Face p) where
  n i := (num i).n
  pos i := (num i).pos
  rev a := locate p (p.wall 2 (read p a))
  flip := by
    intro a
    change locate p (p.wall 2 (read p (locate p (p.wall 2 (read p a))))) = a
    rw [read_locate,p.flip,locate_read]
  free := by
    intro a e
    have k := congrArg (read p) e
    rw [read_locate] at k
    have h := p.opposite 2 (read p a)
    rw [k] at h
    cases q : p.sign (read p a) <;> simp [q] at h

private theorem rev_locate (x : X) :
    (frame p).rev (locate p x) = locate p (p.wall 2 x) := by
  change locate p (p.wall 2 (read p (locate p x))) = _
  rw [read_locate]

private def point (x : X) (v : Tri) : Face p × Disk := (idx p x,paint (idx p x) x v)

private def side (a : (frame p).Side) (u : unitInterval) : Face p × Disk :=
  (a.1,(frame p).edge a u)

private theorem point_edge (x : X) (u : unitInterval) :
    point p x (Skeleton.seg (view p x u)) = side p (locate p x) u :=
  Prod.ext rfl (painted (idx p x) x u)

private theorem all_points (q : Face p × Disk) : ∃ x v, point p x v = q := by
  obtain ⟨i,z⟩ := q
  obtain ⟨⟨x,v⟩,hx,e⟩ := (num i).plot_onto z.val z.property
  refine ⟨x,v,?_⟩
  unfold point
  rw [show idx p x = i from idx_eq.mpr hx]
  exact Prod.ext rfl (Subtype.ext e)

private def ends : Set (Face p × Disk) :=
  range (fun x => point p x (tip 0)) ∪ range (fun x => point p x (tip 1))

private theorem only_ends (m : Fin 3) (hm : m ≠ 2) (x : X) :
    point p x (tip m) ∈ ends p := by
  fin_cases m
  · exact .inl ⟨x,rfl⟩
  · exact .inr ⟨x,rfl⟩
  · contradiction

/-- A seam internal to a face identifies the very same point of its
    parameter disk. A graph seam gives the prescribed reversed side.
    At a corner the two representatives are both in the endpoint list. -/
private theorem point_cases {x y : X} {v : Tri} (h : p.Tied v x y) :
    point p x v = point p y v ∨
      (∃ (a : (frame p).Side) (u : unitInterval),
        point p x v = side p a u ∧
          point p y v = side p ((frame p).rev a) (unitInterval.symm u)) ∨
      point p x v ∈ ends p ∧ point p y v ∈ ends p := by
  rcases p.normal.mp h with eq|⟨l,hl,rfl⟩|⟨m,hm,link⟩
  · subst y
    exact .inl rfl
  · by_cases e : l = 2
    · subst l
      obtain ⟨u,rfl⟩ := Skeleton.seg_onto hl
      refine .inr (.inl ⟨locate p x,view p x u,?_,?_⟩)
      · rw [← point_edge,twice]
      · rw [rev_locate,← point_edge,reverse,unitInterval.symm_symm,twice]
    · left
      have eq : idx p (p.wall l x) = idx p x :=
        (Quotient.sound (s:=rel p) (p.link_wall e x)).symm
      unfold point
      rw [eq,internal _ x v rfl hl e]
  · by_cases e : m = 2
    · subst m
      left
      have eq : idx p y = idx p x := (Quotient.sound (s:=rel p) link).symm
      unfold point
      rw [eq]
      refine Prod.ext rfl (Subtype.ext ?_)
      exact ((num (idx p x)).interior_eq (idx_eq.mp rfl) (idx_eq.mp eq)
        (show 0 < v.val 2 by rw [hm]; norm_num)).mp (p.proj_eq.mpr ⟨rfl,h⟩)
    · have eq : v = tip m := by
        apply Subtype.ext
        funext i
        by_cases k : i = m
        · subst i
          exact hm.trans (tip_val m).symm
        · exact (Tri.other_zero v m hm k).trans (tip_other k).symm
      subst v
      exact .inr (.inr ⟨only_ends p m e x,only_ends p m e y⟩)

variable {S : Type} [TopologicalSpace X] [DiscreteTopology X] [TopologicalSpace S]

/-- The first subdivision permits using the sectors of any signed
    pattern directly, without a four-chambers hypothesis. -/
theorem of_subcomplex (t : Tiling p S) {G : Set S} (sub : t.Subcomplex G) :
    ∃ (F : (frame p).Filling S) (A : Set (frame p).Side), F.outline A = G := by
  choose F cf hf using fun i : Face p => LeafChart.fan t (num i)
  have at_point (x : X) (v : Tri) : uncurry F (point p x v) = t.tile (x,v) :=
    hf _ _ x v (idx_eq.mp rfl) rfl
  have at_edge (x : X) (u : unitInterval) :
      uncurry F (side p (locate p x) u) = t.tile (x,Skeleton.seg (view p x u)) := by
    rw [← point_edge,at_point]
  have surj : ∀ y, ∃ i z, F i z = y := by
    intro y
    obtain ⟨⟨x,v⟩,rfl⟩ := t.onto y
    exact ⟨_,_,at_point x v⟩
  have pair (a : (frame p).Side) (u : unitInterval) :
      F a.1 ((frame p).edge a u) =
        F ((frame p).rev a).1 ((frame p).edge ((frame p).rev a) (unitInterval.symm u)) := by
    change uncurry F (side p a u) = uncurry F (side p ((frame p).rev a) (unitInterval.symm u))
    obtain ⟨x,rfl⟩ : ∃ x, locate p x = a := ⟨_,locate_read p a⟩
    rw [rev_locate,at_edge,at_edge,reverse,unitInterval.symm_symm]
    exact (t.seams _ _).mpr ⟨rfl,p.seam (l:=2) (v:=Skeleton.seg (view p x u)) rfl _⟩
  have agree (i : Face p) (z : Disk) (j : Face p) (w : Disk)
      (h : F i z = F j w) :
      (i,z) = (j,w) ∨
      (∃ (a : (frame p).Side) (u : unitInterval), (i,z) = side p a u ∧
        (j,w) = side p ((frame p).rev a) (unitInterval.symm u)) ∨
      (i,z) ∈ ends p ∧ (j,w) ∈ ends p := by
    obtain ⟨x,v,hx⟩ := all_points p (i,z)
    obtain ⟨y,q,hy⟩ := all_points p (j,w)
    change uncurry F (i,z) = uncurry F (j,w) at h
    rw [← hx,← hy,at_point,at_point] at h
    obtain ⟨e,tie⟩ := (t.seams _ _).mp h
    change v = q at e
    subst q
    rw [← hx,← hy]
    exact point_cases p tie
  let filling : (frame p).Filling S :=
    ⟨F,cf,surj,pair,ends p,(finite_range _).union (finite_range _),agree⟩
  let selected := {a : (frame p).Side | t.tile (read p a,tip 1) ∈ G}
  refine ⟨filling,selected,?_⟩
  ext y
  rw [sub y]
  constructor
  · rintro ⟨a,ha,u,eq⟩
    obtain ⟨x,rfl⟩ : ∃ x, locate p x = a := ⟨_,locate_read p a⟩
    change t.tile (read p (locate p x),tip 1) ∈ G at ha
    rw [read_locate] at ha
    exact ⟨x,Skeleton.seg (view p x u),rfl,ha,(at_edge x u).symm.trans eq⟩
  · rintro ⟨x,v,hv,ha,eq⟩
    obtain ⟨u,rfl⟩ := Skeleton.seg_onto hv
    refine ⟨locate p x,?_,view p x u,?_⟩
    · change t.tile (read p (locate p x),tip 1) ∈ G
      rwa [read_locate]
    · change uncurry F (side p (locate p x) (view p x u)) = y
      rw [at_edge,twice,eq]

end Schema.Extract

/-- Every compatible subset is the outline of a finite polygon filling,
    even with exceptions confined to the endpoints of subdivided sides. -/
theorem Compatible.filling {S : Type} [TopologicalSpace S] [T2Space S]
    {G : Set S} (h : Compatible G) :
    ∃ (I : Type) (_ : Fintype I) (b : Schema.Frame I) (F : b.Filling S)
      (A : Set b.Side), F.outline A = G := by
  obtain ⟨X,fx,tx,dx,p,_,t,g⟩ := h
  obtain ⟨F,A,e⟩ := Schema.Extract.of_subcomplex p t g
  exact ⟨Schema.Chamber.Face p,Fintype.ofFinite _,_,F,A,e⟩

end GridGenus.Top
end

end

-- NetworkInduction
section


noncomputable section
open Set Topology Function
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 900000

/-- Induction by adjoining one embedded chart arc at a time. After the
first step at least one end belongs to the old network. Both ends may
already belong to it, and no choice of a simple abstract graph is needed. -/
theorem ArcNetwork.induct_connected {S : Type} [TopologicalSpace S] [T2Space S]
    {G : Set S} (net : ArcNetwork G) (conn : IsConnected G)
    (P : Set S → Prop) (seed : P ∅)
    (step : ∀ (A : Set S), (A = ∅ ∨ IsConnected A) → P A →
      ∀ a : unitInterval → S, IsEmbedding a →
        (∃ c : OpenPartialHomeomorph S Plane, range a ⊆ c.source) →
        (∀ u, Patch.Interior u → a u ∉ A) →
        (A = ∅ ∨ a 0 ∈ A ∨ a 1 ∈ A) →
        IsConnected (A ∪ range a) → ArcNetwork (A ∪ range a) → P (A ∪ range a)) :
    P G := by
  classical
  obtain ⟨I,fi,a,total,emb,meet,U,charts,dis⟩ := net
  let part := fun J : Set I => ⋃ i ∈ J, range (a i)
  have empty : part ∅ = ∅ := by simp [part]
  have whole : part univ = G := by simpa [part] using total.symm
  have sub (J : Set I) : part J ⊆ G := by
    rw [total]
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion.mpr ⟨i,hi⟩
  have closed (J : Set I) : IsClosed (part J) :=
    (Set.toFinite J).isClosed_biUnion (fun i _ => (isCompact_range (emb i).continuous).isClosed)
  -- Restricting to any subfamily keeps all the original chart neighborhoods.
  have network (J : Set I) : ArcNetwork (part J) := by
    refine ⟨J,inferInstance,fun i => a i.val,?_,fun i => emb i.val,?_,
      fun i => U i.val,fun i => charts i.val,fun i j => dis i.val j.val⟩
    · exact (iUnion_subtype (fun i => i ∈ J) (fun i => range (a i.val))).symm
    · intro i j u v hu e
      obtain ⟨h,k⟩ := meet i.val j.val u v hu e
      exact ⟨Subtype.ext h,k⟩
  -- A partition of the index set into two nonempty families must have
  -- a point in common between their two unions, since both unions are closed.
  have next (J : Set I) (hJ : J ≠ univ) :
      ∃ i ∉ J, part J = ∅ ∨ (part J ∩ range (a i)).Nonempty := by
    obtain ⟨j,hj⟩ := not_forall.mp (mt eq_univ_iff_forall.mpr hJ)
    rcases (part J).eq_empty_or_nonempty with e|⟨x,hx⟩
    · exact ⟨j,hj,.inl e⟩
    have hy : a j 0 ∈ part Jᶜ := mem_iUnion₂.mpr ⟨j,hj,0,rfl⟩
    have cov : G ⊆ part J ∪ part Jᶜ := by
      rw [total]
      intro z hz
      obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      by_cases h : i ∈ J
      · exact .inl (mem_iUnion₂.mpr ⟨i,h,hi⟩)
      · exact .inr (mem_iUnion₂.mpr ⟨i,h,hi⟩)
    obtain ⟨z,_,hz,hw⟩ := isPreconnected_closed_iff.mp conn.isPreconnected
      _ _ (closed J) (closed Jᶜ) cov ⟨x,sub J hx,hx⟩ ⟨a j 0,sub Jᶜ hy,hy⟩
    obtain ⟨i,hi,hz'⟩ := mem_iUnion₂.mp hw
    exact ⟨i,hi,.inr ⟨z,hz,hz'⟩⟩
  -- Choose a maximal successful subfamily. An admissible extra arc would
  -- contradict maximality, so this finite induction reaches the whole family.
  let good : Set (Set I) := {J | (part J = ∅ ∨ IsConnected (part J)) ∧ P (part J)}
  have start : good.Nonempty := ⟨∅,.inl empty,empty.symm ▸ seed⟩
  obtain ⟨J,⟨old,hp⟩,maxJ⟩ := (Set.toFinite good).exists_maximal start
  suffices h : J = univ by rwa [← whole,← h]
  by_contra hJ
  obtain ⟨i,hi,touch⟩ := next J hJ
  have free (u : unitInterval) (hu : Patch.Interior u) : a i u ∉ part J := by
    intro bad
    obtain ⟨j,hj,v,e⟩ := mem_iUnion₂.mp bad
    exact hi ((meet i j u v hu e.symm).1.symm ▸ hj)
  have ends : part J = ∅ ∨ a i 0 ∈ part J ∨ a i 1 ∈ part J := by
    rcases touch with e | ⟨_,hx,u,rfl⟩
    · exact .inl e
    right
    rcases u.property.1.eq_or_lt with h|lo
    · have eq : u = 0 := Subtype.ext h.symm
      exact .inl (eq ▸ hx)
    rcases u.property.2.eq_or_lt with h|up
    · have eq : u = 1 := Subtype.ext h
      exact .inr (eq ▸ hx)
    exact (free u ⟨lo,up⟩ hx).elim
  have hc : IsConnected (part J ∪ range (a i)) := by
    have ha := isConnected_range (emb i).continuous
    rcases old with e|old
    · rw [e,empty_union]; exact ha
    exact old.union (touch.resolve_left old.nonempty.ne_empty) ha
  have grow : part (insert i J) = part J ∪ range (a i) := by
    unfold part
    rw [biUnion_insert,union_comm]
  have new : insert i J ∈ good := by
    change (_ ∨ _) ∧ P (part (insert i J))
    rw [grow]
    obtain ⟨_,su,c,sc⟩ := charts i
    exact ⟨.inr hc,step _ old hp _ (emb i) ⟨c,su.trans sc⟩ free ends hc
      (grow ▸ network (insert i J))⟩
  have equal : J = insert i J := Subset.antisymm (subset_insert _ _) (maxJ new (subset_insert _ _))
  exact hi (equal.symm ▸ mem_insert i J)

end GridGenus.Top

end
end

-- OneArc
section





noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T] {G : Set S}

theorem compatible_iff_filled [T2Space S] [ChartedSpace Plane S] :
    Compatible G ↔ Filled G := ⟨fun h => h.filling,fun h => h.compatible⟩

theorem InsertOne.relative (step : InsertOne) : RelativeTriangulation := by
  intro Y ty hy k hg A conn net
  obtain ⟨_,_,_,surf⟩ := hg.tiled
  letI := surf.2.2.1
  apply net.induct_connected conn Compatible (empty_compatible hg)
  intro H old comp a arc chart inter attach connected network
  exact Insertion.extend step comp ⟨old,arc,chart,inter,attach,connected,network⟩

theorem RelativeTriangulation.insert (rel : RelativeTriangulation) : InsertOne := by
  intro D td fd dd r cr A sym a ins
  obtain ⟨z,_⟩ := r.pattern.onto (a 0)
  letI : Nonempty (D × Bool) := ⟨z.1⟩
  letI := r.pattern.hausdorff
  letI := r.pattern.canonical.paths cr
  obtain ⟨k,hk⟩ := r.pattern.canonical.exists_genus
  exact (rel hk _ ins.connected ins.network).filling

theorem relative_iff_insert : RelativeTriangulation ↔ InsertOne :=
  ⟨RelativeTriangulation.insert,InsertOne.relative⟩

theorem youngs_of_insert (step : InsertOne) : FullYoungsStatement :=
  youngs_of_relative step.relative

def LocallyRadial (G : Set S) : Prop :=
  ∀ x ∈ G, ∀ W : Set S, IsOpen W → x ∈ W →
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I), Nonempty (RadialChart G x W I)

def InsertRadial : Prop :=
  ∀ {D : Type} [TopologicalSpace D] [Fintype D] [DiscreteTopology D]
    (r : Ribbon D), ChamberConnected r.pattern →
      ∀ A : Set D, Patch.Symmetric r A →
        ∀ a : unitInterval → r.pattern.Space, Insertion (r.skeletonPart A) a →
          LocallyRadial (r.skeletonPart A ∪ range a) → Filled (r.skeletonPart A ∪ range a)

theorem InsertRadial.insert (step : InsertRadial) (straight : StraightenDiskStars) :
    InsertOne := by
  intro D td fd dd r cr A sym a i
  letI := r.pattern.hausdorff
  exact step r cr A sym a i (fun _ hx => i.network.straight_chart straight hx)

end GridGenus.Top


end
end

-- RelativeReduction
section






noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace DiskStar
open Polygon
open scoped Classical

/-- Descend a symmetric straightening of a lift. The point over the
boundary endpoint is specified in advance, up to its two possible signs. -/
theorem DoubleDisk.parametrize (p : DoubleDisk) (cut : DiskCrosscut)
    {a : unitInterval → Disk} (hs : SingleArm a) {w : Disk} (hw : p.map w = a 1) :
    ∃ e : Disk ≃ₜ Disk, (∀ z : Disk, ‖z.val‖ = 1 → e z = z) ∧
      ∀ u, e (p.map (halfRay w u)) = a u := by
  obtain ⟨b,cb,hb⟩ := p.lift hs
  obtain ⟨arm,sep⟩ := p.raised hs cb hb
  obtain ⟨h,bound,odd,hh⟩ := odd_extension cut arm sep
  obtain ⟨e,fixed,desc⟩ := p.project_odd h bound odd
  refine ⟨e,fixed,fun u => ?_⟩
  rw [desc]
  rcases (p.fiber w (b 1)).mp (hw.trans (hb 1).symm) with same|opp
  · rw [same,hh,hb]
  · have k : halfRay w u = antipode (halfRay (b 1) u) := by
      rw [opp]
      exact Subtype.ext (smul_neg u.val (b 1).val)
    rw [k,odd,hh,← hb u]
    exact (p.fiber _ _).mpr (.inr rfl)

theorem DiskCrosscut.slit (cut : DiskCrosscut) : DiskSlit := by
  intro a hs
  obtain ⟨p⟩ := double_cover
  obtain ⟨w,hw⟩ := p.onto (a 1)
  have k : p.map w = halfRay (a 1) 1 :=
    hw.trans (Subtype.ext (one_smul ℝ (a 1).val).symm)
  obtain ⟨ea,fa,ga⟩ := p.parametrize cut hs hw
  obtain ⟨eb,fb,gb⟩ := p.parametrize cut hs.ray k
  let h := ea.symm.trans eb
  have e (u : unitInterval) : h (a u) = halfRay (a 1) u := by
    change eb (ea.symm (a u)) = _
    rw [←ga u,ea.symm_apply_apply,gb]
  refine ⟨h,fun z hz => ?_,?_,fun _ _ hp => hp.elim,fun u => congrArg Subtype.val (e u)⟩
  · change eb (ea.symm z) = _
    exact (congrArg eb (ea.symm_apply_eq.mpr (fa z hz).symm)).trans (fb z hz)
  · rw [show (⟨0,by simp⟩ : Disk) = a 0 from Subtype.ext hs.2.1.symm,e]
    exact zero_smul ℝ _

theorem DiskCrosscut.stars (cut : DiskCrosscut) : StraightenDiskStars :=
  straighten_of_crosscut cut.slit cut.triangle
end DiskStar

theorem relative_from_crosscuts (disk : DiskStar.DiskCrosscut) (insert : InsertRadial) :
    RelativeTriangulation :=
  InsertOne.relative (InsertRadial.insert insert (DiskStar.DiskCrosscut.stars disk))

theorem youngs_from_crosscuts (disk : DiskStar.DiskCrosscut) (insert : InsertRadial) :
    FullYoungsStatement :=
  youngs_of_relative (relative_from_crosscuts disk insert)

end GridGenus.Top


end
end

-- JordanReduction
section






noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace DiskStar
open Polygon
open scoped Classical

theorem Chord.transform {a : unitInterval → Disk} (h : Chord a)
    (e : Disk ≃ₜ Disk) (pres : ∀ z : Disk, ‖(e z).val‖ = ‖z.val‖) : Chord (e ∘ a) :=
  ⟨e.isEmbedding.comp h.1,(pres _).trans h.2.1,(pres _).trans h.2.2.1,
    fun u a' b => lt_of_eq_of_lt (pres _) (h.2.2.2 u a' b)⟩

theorem normalize_chords
    (move : ∀ x y : Disk, ‖x.val‖ = 1 → ‖y.val‖ = 1 → x ≠ y →
      ∃ e : Disk ≃ₜ Disk, (∀ z : Disk, ‖(e z).val‖ = ‖z.val‖) ∧
      (e x).val = (0,1) ∧ (e y).val = (0,-1))
    (fill : ∀ (a : unitInterval → Disk), Chord a → (a 0).val = (0,1) → (a 1).val = (0,-1) →
      ∃ h : Disk ≃ₜ Disk, (∀ z : Disk, ‖z.val‖ = 1 → h z = z) ∧ ∀ u, h (Bar.bar u) = a u) :
    DiskCrosscut := by
  intro a b ha hb a0 a1
  obtain ⟨e,ce,m0,m1⟩ := move (a 0) (a 1) ha.2.1 ha.2.2.1 (ha.1.injective.ne zero_ne_one)
  obtain ⟨f,hf,sf⟩ := fill _ (ha.transform e ce) m0 m1
  rw [a0] at m0
  rw [a1] at m1
  obtain ⟨g,hg,sg⟩ := fill _ (hb.transform e ce) m0 m1
  refine ⟨e.trans (f.symm.trans (g.trans e.symm)),?_,?_⟩
  · intro z hz
    have hz' := (ce z).trans hz
    have k : f.symm (e z) = e z := f.symm_apply_eq.mpr (hf _ hz').symm
    change e.symm (g (f.symm (e z))) = z
    rw [k,hg _ hz',e.symm_apply_apply]
  · intro u
    have u' : f.symm (e (a u)) = Bar.bar u := f.symm_apply_eq.mpr (sf u).symm
    change e.symm (g (f.symm (e (a u)))) = b u
    rw [u',sg,comp_apply,e.symm_apply_apply]

end DiskStar

namespace DiskStar
open Polygon
open scoped Classical

/-- Half-disks bounded by the new chord and one of the two boundary
arcs are parametrized separately, then joined relative to the rim.
Surjectivity of the resulting map uses the disk no-retraction lemma. -/
theorem PlaneSchoenflies.crosscut (J : PlaneSchoenflies) : DiskCrosscut := by
  apply normalize_chords endpoints_move
  intro a ha h0 h1
  obtain ⟨e,le,eaxis⟩ := Bar.extend (s:=-1) (.inl rfl) J ha h0 h1
  obtain ⟨f,ri,faxis⟩ := Bar.extend (s:=1) (.inr rfl) J ha h0 h1
  have meet (z : Plane) (hz : ‖z‖ ≤ 1) (zero : z.1 = 0) : e z = f z := by
    rw [eaxis z hz zero,faxis z hz zero]
  have inside (z : Plane) (hz : ‖z‖ < 1) (zero : z.1 = 0) : ‖e z‖ < 1 := by
    rw [eaxis z hz.le zero]
    exact Bar.axis_inside ha z hz
  obtain ⟨g,cg,inj,fix,axis⟩ := half_glue e f
    (fun z hz h => le _ hz (by linarith)) (fun z hz h => ri _ hz (by linarith)) meet inside
  have onto : Surjective g := by
    intro y
    obtain ⟨z,hz⟩ := fixed_disk_onto (Subtype.val ∘ g) (continuous_subtype_val.comp cg)
      (fun z hz => congrArg Subtype.val (fix z hz)) y.val y.property
    exact ⟨z,Subtype.ext hz⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective g ⟨inj,onto⟩) cg,fix,?_⟩
  intro u
  change g (Bar.bar u) = a u
  apply Subtype.ext
  rw [axis _ rfl,eaxis _ (Bar.bar u).property rfl,Bar.param_bar]

end DiskStar


theorem relative_iff_radial (J : DiskStar.PlaneSchoenflies) :
    RelativeTriangulation ↔ InsertRadial := by
  constructor
  · intro rel D td fd dd r cc A sym a ins _
    exact RelativeTriangulation.insert rel r cc A sym a ins
  · exact relative_from_crosscuts (DiskStar.PlaneSchoenflies.crosscut J)

theorem youngs_from_schoenflies (J : DiskStar.PlaneSchoenflies) (insert : InsertRadial) :
    FullYoungsStatement :=
  youngs_of_relative ((relative_iff_radial J).mpr insert)

end GridGenus.Top


end
end

-- StarCover
section


noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T] {G : Set S}

namespace RadialChart
variable {x : S} {I : Type} {W : Set S} (R : RadialChart G x W I)

def core : Set S := R.chart.source ∩ R.chart ⁻¹' Metric.ball (0:Plane) 1

theorem core_open : IsOpen R.core :=
  R.chart.isOpen_inter_preimage Metric.isOpen_ball

theorem center_core : x ∈ R.core :=
  ⟨R.source,by simp [R.center,Metric.mem_ball]⟩

theorem core_disk : R.core ⊆ range R.diskMap := by
  intro y hy
  have b : ‖R.chart y‖ < 1 := by simpa [Metric.mem_ball] using hy.2
  exact ⟨⟨R.chart y,b.le⟩,R.chart.left_inv hy.1⟩

theorem rim_finite [Fintype I] :
    (G ∩ R.diskMap '' {z : Polygon.Disk | ‖z.val‖ = 1}).Finite := by
  apply (Set.finite_range (fun i => R.chart.symm (R.dir i))).subset
  rintro _ ⟨h,z,hz,rfl⟩
  obtain ⟨i,hi⟩ := (R.disk_rim z hz).mp h
  exact ⟨i,congrArg R.chart.symm hi⟩
end RadialChart

theorem ArcNetwork.isCompact (h : ArcNetwork G) : IsCompact G := by
  obtain ⟨I,fi,a,rfl,em,-⟩ := h
  exact isCompact_iUnion fun i => isCompact_range (em i).continuous

/-- Actual disks about a finite set of prescribed graph points can be
kept pairwise disjoint, with each disk inside its own prescribed open set.
All remaining disks avoid those marked points. This is a cover, so the
individual disks may still overlap away from the marked points. -/
theorem LocallyRadial.cover [T2Space S] (h : LocallyRadial G) (compact : IsCompact G)
    (V : Set (↥G)) (finite : V.Finite) (U : ↥G → Set S)
    (op : ∀ x, IsOpen (U x)) (mem : ∀ x, x.val ∈ U x) :
    ∃ (P : Finset ↥G) (I : ↥G → Type) (_ : ∀ x, Fintype (I x)) (_ : ∀ x, Nonempty (I x))
      (R : ∀ x : ↥G, RadialChart G x.val (U x) (I x)),
      V ⊆ ↑P ∧ G ⊆ ⋃ x ∈ P, (R x).core ∧
      V.PairwiseDisjoint (fun x => range (R x).diskMap) ∧
      ∀ x : ↥G, ∀ v ∈ V, v ≠ x → v.val ∉ range (R x).diskMap := by
  classical
  have fin : (Subtype.val '' V).Finite := finite.image _
  obtain ⟨A,ao,dis⟩ := fin.t2_separation
  let B (x : ↥G) := U x ∩ A x.val ∩ (Subtype.val '' V \ {x.val})ᶜ
  have openB (x : ↥G) : IsOpen (B x) :=
    ((op x).inter (ao _).2).inter fin.diff.isClosed.isOpen_compl
  have self (x : ↥G) : x.val ∈ B x :=
    ⟨⟨mem x,(ao _).1⟩,fun y => y.2 rfl⟩
  choose I fi ne r using fun x : ↥G => h x.val x.2 (B x) (openB x) (self x)
  let L (x : ↥G) := (r x).some
  let R (x : ↥G) : RadialChart G x.val (U x) (I x) :=
    { L x with contained := fun _ b => ((L x).contained b).1.1 }
  obtain ⟨P,hP⟩ := compact.elim_finite_subcover (fun x => (R x).core)
    (fun x => (R x).core_open) (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,(R _).center_core⟩)
  refine ⟨P ∪ finite.toFinset,I,fi,ne,R,?_,?_,?_,?_⟩
  · exact fun x hx => Finset.mem_union.mpr (.inr (finite.mem_toFinset.mpr hx))
  · exact hP.trans (iUnion_mono' fun x => ⟨x,
      iUnion_mono' fun hx => ⟨Finset.mem_union.mpr (.inl hx),Subset.rfl⟩⟩)
  · intro x hx y hy dxy
    exact (dis (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
      (fun eq => dxy (Subtype.ext eq))).mono
      (fun _ hz => ((L x).disk_within hz).1.2) (fun _ hz => ((L y).disk_within hz).1.2)
  · intro x v hv ne' he
    exact ((L x).disk_within he).2 ⟨mem_image_of_mem _ hv,fun eq => ne' (Subtype.ext eq)⟩

end GridGenus.Top


end
end

-- ChopNetwork
section


noncomputable section
open Set Topology Function
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ArcNetwork.Cut
open Patch

/-- Ordered pairs of consecutive marks, always of positive length. -/
def pieces (T : Set unitInterval) : Set (unitInterval × unitInterval) :=
  {q | q.1 ∈ T ∧ q.2 ∈ T ∧ q.1 < q.2 ∧ ∀ t ∈ T, q.1 < t → t < q.2 → False}

variable {T : Set unitInterval}

theorem finite (h : T.Finite) : (pieces T).Finite :=
  (h.prod h).subset (fun _ k => ⟨k.1,k.2.1⟩)

theorem cover (h : T.Finite) (zero : 0 ∈ T) (one : 1 ∈ T) (x : unitInterval) :
    ∃ p : pieces T, p.val.1 ≤ x ∧ x ≤ p.val.2 := by
  rcases (show x ≤ 1 from x.property.2).eq_or_lt with e|lt
  · subst x
    obtain ⟨l,⟨hl,lo⟩,mx⟩ :=
      (h.inter_of_left (Iio 1)).isCompact.exists_isGreatest ⟨0,zero,(show (0:unitInterval) < 1 from zero_lt_one)⟩
    refine ⟨⟨(l,1),hl,one,lo,?_⟩,(show l < 1 from lo).le,le_rfl⟩
    exact fun t ht a b => (not_le_of_gt a) (mx ⟨ht,b⟩)
  obtain ⟨l,⟨hl,lo⟩,mx⟩ :=
    (h.inter_of_left (Iic x)).isCompact.exists_isGreatest ⟨0,zero,x.property.1⟩
  obtain ⟨r,⟨hr,hi⟩,mn⟩ :=
    (h.inter_of_left (Ioi x)).isCompact.exists_isLeast ⟨1,one,lt⟩
  change l ≤ x at lo
  change x < r at hi
  refine ⟨⟨(l,r),hl,hr,lo.trans_lt hi,?_⟩,lo,hi.le⟩
  intro t ht a b
  rcases le_or_gt t x with l|r
  · exact (not_le_of_gt a) (mx ⟨ht,l⟩)
  · exact (not_le_of_gt b) (mn ⟨ht,r⟩)

/-- Linear parametrization of the corresponding subinterval. -/
def subarc (p : pieces T) (u : unitInterval) : unitInterval :=
  let a := p.val.1.val
  let d := p.val.2.val - a
  have pos : 0 < d := sub_pos.mpr p.property.2.2.1
  ⟨a+d*u.val, add_nonneg p.val.1.property.1 (mul_nonneg pos.le u.property.1),by
    have hd := mul_le_of_le_one_right pos.le u.property.2
    have hr := p.val.2.property.2
    dsimp [d,a] at *
    linarith⟩

theorem start (p : pieces T) : subarc p 0 = p.val.1 := by
  apply Subtype.ext
  simp [subarc]

theorem finish (p : pieces T) : subarc p 1 = p.val.2 := by
  apply Subtype.ext
  simp [subarc]

theorem mono (p : pieces T) : StrictMono (subarc p) := by
  intro x y h
  exact add_lt_add_right (mul_lt_mul_of_pos_left (show x.val < y.val from h)
    (sub_pos.mpr (show p.val.1.val < p.val.2.val from p.property.2.2.1))) _

theorem embedded (p : pieces T) : IsEmbedding (subarc p) := by
  have c : Continuous (subarc p) :=
    (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _
  exact (c.isClosedEmbedding (mono p).injective).isEmbedding

theorem realize (h : T.Finite) (zero : 0 ∈ T) (one : 1 ∈ T) (x : unitInterval) :
    ∃ (p : pieces T) (u : unitInterval), subarc p u = x := by
  obtain ⟨p,lo,hi⟩ := cover h zero one x
  exact ⟨p,intermediate_value_univ 0 1 (embedded p).continuous
    (show x ∈ Icc (subarc p 0) (subarc p 1) by rw [start,finish]; exact ⟨lo,hi⟩)⟩

theorem between (p : pieces T) {u : unitInterval} (h : Interior u) :
    p.val.1 < subarc p u ∧ subarc p u < p.val.2 := by
  have a := mono p (show 0 < u from h.1)
  have b := mono p (show u < 1 from h.2)
  rw [start] at a
  rw [finish] at b
  exact ⟨a,b⟩

theorem inner (p : pieces T) {u : unitInterval} (h : Interior u) :
    Interior (subarc p u) := by
  obtain ⟨lo,hi⟩ := between p h
  exact ⟨lt_of_le_of_lt p.val.1.property.1 lo,lt_of_lt_of_le hi p.val.2.property.2⟩

theorem clear (p : pieces T) {u : unitInterval} (h : Interior u) :
    subarc p u ∉ T := fun e => p.property.2.2.2 _ e (between p h).1 (between p h).2

theorem unique (p q : pieces T) {u v : unitInterval} (hu : Interior u)
    (eq : subarc p u = subarc q v) : p = q := by
  obtain ⟨l,r⟩ := between p hu
  have c := (mono q).monotone (show 0 ≤ v from v.property.1)
  have d := (mono q).monotone (show v ≤ 1 from v.property.2)
  rw [start,← eq] at c
  rw [finish,← eq] at d
  have m := p.property.2.2.2
  have n := q.property.2.2.2
  apply Subtype.ext
  apply Prod.ext
  · apply le_antisymm
    · exact le_of_not_gt (fun h => n _ p.property.1 h (l.trans_le d))
    · exact le_of_not_gt (fun h => m _ q.property.1 h (c.trans_lt r))
  · apply le_antisymm
    · exact le_of_not_gt (fun h => m _ q.property.2.1 (l.trans_le d) h)
    · exact le_of_not_gt (fun h => n _ p.property.2.1 (c.trans_lt r) h)

end ArcNetwork.Cut

/-- Split a finite arc network at all points of a finite marked subset.
Each piece is still embedded in its original chart. No ambient separation
condition or local straightening hypothesis is used. -/
theorem ArcNetwork.chop {S : Type} [TopologicalSpace S] {G V : Set S}
    (n : ArcNetwork G) (fin : V.Finite) :
    ∃ (I : Type) (_ : Fintype I) (a : I → unitInterval → S),
      G = ⋃ i, range (a i) ∧ (∀ i, IsEmbedding (a i)) ∧
      (∀ i j u v, Patch.Interior u → a i u = a j v → i = j ∧ u = v) ∧
      (∀ i u, Patch.Interior u → a i u ∉ V) ∧
      (∀ i, ∃ c : OpenPartialHomeomorph S Plane, range (a i) ⊆ c.source) := by
  classical
  obtain ⟨J,fj,b,hG,emb,meet,U,charts,_⟩ := n
  let T := fun i => insert (0:unitInterval) (insert 1 (b i ⁻¹' V))
  have finite (i : J) : (T i).Finite :=
    ((fin.preimage (emb i).injective.injOn).insert 1).insert 0
  letI : ∀ i, Fintype (Cut.pieces (T i)) := fun i => (Cut.finite (finite i)).fintype
  let I := Σ i, ↥(Cut.pieces (T i))
  let a := fun p : I => b p.1 ∘ Cut.subarc p.2
  refine ⟨I,inferInstance,a,?_,fun p => (emb p.1).comp (Cut.embedded p.2),?_,?_,?_⟩
  · rw [hG]
    ext x
    constructor
    · intro h
      obtain ⟨i,t,rfl⟩ := mem_iUnion.mp h
      obtain ⟨p,u,e⟩ := Cut.realize (finite i) (by simp [T]) (by simp [T]) t
      exact mem_iUnion.mpr ⟨⟨i,p⟩,u,congrArg (b i) e⟩
    · intro h
      obtain ⟨p,u,rfl⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨p.1,Cut.subarc p.2 u,rfl⟩
  · rintro ⟨i,p⟩ ⟨j,q⟩ u v hu e
    obtain ⟨rfl,eq⟩ := meet i j _ (Cut.subarc q v) (Cut.inner p hu) e
    have t := Cut.unique p q hu eq
    subst q
    exact ⟨rfl,(Cut.embedded p).injective eq⟩
  · intro p u hu hit
    exact Cut.clear p.2 hu (mem_insert_iff.mpr (.inr (mem_insert_iff.mpr (.inr hit))))
  · intro p
    obtain ⟨_,sub,c,sc⟩ := charts p.1
    exact ⟨c,(range_comp_subset_range (Cut.subarc p.2) (b p.1)).trans (sub.trans sc)⟩

end GridGenus.Top

end
end

-- LinearArc
section


/-!
An embedded arc contained in one spoke has an endpoint-preserving
affine parametrization, even if the arc runs towards the centre.
-/
noncomputable section
open Set Topology Function
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Match the affine parameter to the original parameter by the
intermediate value theorem, with either order of the endpoint radii. -/
private theorem affine_param (r : unitInterval → ℝ) (cr : Continuous r) (ir : Injective r) :
    ∃ h : unitInterval ≃ₜ unitInterval, h 0 = 0 ∧ h 1 = 1 ∧
      ∀ u, r (h u) = (1-u.val) * r 0 + u.val * r 1 := by
  let g (u : unitInterval) := (1-u.val) * r 0 + u.val * r 1
  have cg : Continuous g :=
    ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  have inside (u : unitInterval) : ∃ v, r v = g u := by
    rcases le_total (r 0) (r 1) with le|le
    · apply intermediate_value_univ 0 1 cr
      unfold g
      constructor
      · nlinarith [mul_nonneg u.2.1 (sub_nonneg.mpr le)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr u.2.2) (sub_nonneg.mpr le)]
    · apply intermediate_value_univ 1 0 cr
      unfold g
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr u.2.2) (sub_nonneg.mpr le)]
      · nlinarith [mul_nonneg u.2.1 (sub_nonneg.mpr le)]
  choose h eq using inside
  have h0 : h 0 = 0 := ir (by simp [eq,g])
  have h1 : h 1 = 1 := ir (by simp [eq,g])
  have ch : Continuous h := by
    rw [continuous_iff_isClosed]
    intro s hs
    have e : h ⁻¹' s = g ⁻¹' (r '' s) := by
      ext u
      exact ⟨fun hu => ⟨h u,hu,eq u⟩,fun ⟨v,hv,b⟩ => show h u ∈ s from
        (ir (b.trans (eq u).symm)) ▸ hv⟩
    rw [e]
    exact (cr.isClosedMap s hs).preimage cg
  have ih : Injective h := by
    intro u v same
    have e : g u = g v := (eq u).symm.trans ((congrArg r same).trans (eq v))
    unfold g at e
    have ne : r 1 - r 0 ≠ 0 := sub_ne_zero.mpr (ir.ne one_ne_zero)
    exact Subtype.ext (mul_right_cancel₀ ne (by linarith))
  have sh : Surjective h := by
    intro u
    apply intermediate_value_univ 0 1 ch
    rw [h0,h1]
    exact ⟨u.2.1,u.2.2⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective h ⟨ih,sh⟩) ch,h0,h1,eq⟩

theorem linearize_arc {S : Type} [TopologicalSpace S] (c : OpenPartialHomeomorph S Plane)
    (a : unitInterval → S) (ha : IsEmbedding a) (p : Plane) (hp : ‖p‖ = 1)
    (sub : ∀ u, a u ∈ c.source ∧ ∃ t, c (a u) = DiskStar.spoke p t) :
    ∃ h : unitInterval ≃ₜ unitInterval, h 0 = 0 ∧ h 1 = 1 ∧
      ∀ u, c (a (h u)) = (1-u.val) • c (a 0) + u.val • c (a 1) := by
  let r (u : unitInterval) := ‖c (a u)‖
  have cr : Continuous r :=
    (c.continuousOn.comp_continuous ha.continuous (fun u => (sub u).1)).norm
  have along (u : unitInterval) : c (a u) = r u • p := by
    obtain ⟨t,ht⟩ := (sub u).2
    unfold r
    rw [ht,DiskStar.spoke,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.2.1,hp,mul_one]
  have ir : Injective r := by
    intro u v h
    apply ha.injective
    apply c.injOn (sub u).1 (sub v).1
    rw [along u,along v,h]
  obtain ⟨h,h0,h1,eq⟩ := affine_param r cr ir
  refine ⟨h,h0,h1,fun u => ?_⟩
  rw [along (h u),along 0,along 1,eq,add_smul,mul_smul,mul_smul]

end GridGenus.Top


end
end

-- SpokeTrace
section


/-!
An arc meeting the open star and avoiding both the centre and the rim
on the open parameter interval stays on a single closed spoke. The
endpoints can lie at the centre or on the rim. Injectivity is unnecessary.
-/
noncomputable section
open Set Topology Function Metric
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace RadialChart
open DiskStar
variable {S : Type} [TopologicalSpace S] {G W : Set S} {x : S} {I : Type}
  (R : RadialChart G x W I)

private def track (i : I) : Set S := range (R.chart.symm ∘ spoke (R.dir i))

private theorem spoke_norm (i : I) (t : unitInterval) : ‖spoke (R.dir i) t‖ = t.val := by
  rw [spoke,norm_smul,R.norm,mul_one,Real.norm_eq_abs,abs_of_nonneg t.property.1]

private theorem spoke_target (i : I) (t : unitInterval) :
    spoke (R.dir i) t ∈ R.chart.target := by
  apply R.room
  rw [mem_closedBall,dist_zero_right,R.spoke_norm]
  exact t.property.2

private theorem track_closed [T2Space S] (i : I) : IsClosed (R.track i) := by
  have c : Continuous (spoke (R.dir i)) := continuous_subtype_val.smul continuous_const
  exact (isCompact_range
    (R.chart.symm.continuousOn.comp_continuous c (R.spoke_target i))).isClosed

private theorem hits_track {y : S} (hg : y ∈ G) (hc : y ∈ R.core) :
    ∃ i, y ∈ R.track i := by
  obtain ⟨z,rfl⟩ := R.core_disk hc
  obtain ⟨i,t,ht⟩ := (R.disk_trace z).mp hg
  exact ⟨i,t,congrArg R.chart.symm ht⟩

private theorem track_core {y : S} {i : I} (hy : y ∈ R.track i)
    (hr : y ∉ R.diskMap '' {z : Polygon.Disk | ‖z.val‖ = 1}) : y ∈ R.core := by
  obtain ⟨t,rfl⟩ := hy
  have ht : t.val < 1 := lt_of_le_of_ne t.property.2 fun e =>
    hr ⟨⟨_,(R.spoke_norm i t).le.trans t.property.2⟩,(R.spoke_norm i t).trans e,rfl⟩
  refine ⟨R.chart.map_target (R.spoke_target i t),?_⟩
  rw [mem_preimage,comp_apply,R.chart.right_inv (R.spoke_target i t),mem_ball,
    dist_zero_right,R.spoke_norm]
  exact ht

private theorem track_unique {i j : I} {y : S} (hi : y ∈ R.track i) (hj : y ∈ R.track j)
    (hy : y ≠ x) : i = j := by
  obtain ⟨s,rfl⟩ := hi
  obtain ⟨t,he⟩ := hj
  have h : spoke (R.dir j) t = spoke (R.dir i) s :=
    R.chart.symm.injOn (R.spoke_target j t) (R.spoke_target i s) he
  have same : t.val = s.val := by rw [← R.spoke_norm j t,h,R.spoke_norm]
  have nz : s.val ≠ 0 := by
    intro hz
    apply hy
    rw [comp_apply,spoke,hz,zero_smul,← R.center,R.chart.left_inv R.source]
  apply R.distinct
  unfold spoke at h
  rw [same] at h
  rw [← inv_smul_smul₀ nz (R.dir i),← h,inv_smul_smul₀ nz]

variable [T2Space S] [Fintype I]

/-- A connected open arc cannot leave one spoke by passing through another
or leaving the closed disk. The two forbidden sets are the centre and rim. -/
theorem on_spoke (a : unitInterval → S) (ca : Continuous a) (inG : range a ⊆ G)
    (center : ∀ u, Patch.Interior u → a u ≠ x)
    (rim : ∀ u, Patch.Interior u → a u ∉ R.diskMap '' {z : Polygon.Disk | ‖z.val‖ = 1})
    (hit : ∃ u, Patch.Interior u ∧ a u ∈ R.core) :
    ∃ i, ∀ u, a u ∈ R.chart.source ∧
      ∃ t : unitInterval, R.chart (a u) = spoke (R.dir i) t := by
  obtain ⟨w,hw,win⟩ := hit
  obtain ⟨i,hi⟩ := R.hits_track (inG ⟨w,rfl⟩) win
  -- Attach the entire complement of the open disk to the other spokes.
  let N := R.coreᶜ ∪ ⋃ j : {j : I // j ≠ i}, R.track j.val
  have closed : IsClosed N := R.core_open.isClosed_compl.union
    (isClosed_iUnion_of_finite fun j => R.track_closed j.val)
  have cover : range a ⊆ R.track i ∪ N := by
    intro y hy
    by_cases hc : y ∈ R.core
    · obtain ⟨j,hj⟩ := R.hits_track (inG hy) hc
      by_cases eq : j = i
      · exact .inl (eq ▸ hj)
      · exact .inr (.inr (mem_iUnion.mpr ⟨⟨j,eq⟩,hj⟩))
    · exact .inr (.inl hc)
  let T := Ioo (0:ℝ) 1
  haveI : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  let incl := fun t : T => (⟨t.val,t.property.1.le,t.property.2.le⟩ : unitInterval)
  have c : Continuous incl := continuous_subtype_val.subtype_mk _
  have sub : range (a ∘ incl) ⊆ range a := by
    rintro _ ⟨t,rfl⟩
    exact ⟨incl t,rfl⟩
  have first : (range (a ∘ incl) ∩ R.track i).Nonempty :=
    ⟨a w,⟨⟨w.val,hw⟩,rfl⟩,hi⟩
  have interior : Ioo (0:unitInterval) 1 ⊆ a ⁻¹' R.track i := by
    intro u hu
    by_contra miss
    have other : (range (a ∘ incl) ∩ N).Nonempty :=
      ⟨a u,⟨⟨u.val,hu⟩,rfl⟩,(cover ⟨u,rfl⟩).resolve_left miss⟩
    obtain ⟨_,⟨t,rfl⟩,hin,hout⟩ := isPreconnected_closed_iff.mp
      (isPreconnected_range (ca.comp c)) _ _ (R.track_closed i) closed (sub.trans cover)
      first other
    rcases hout with outside|on_other
    · exact outside (R.track_core hin (rim (incl t) t.property))
    · obtain ⟨j,hj⟩ := mem_iUnion.mp on_other
      exact j.property (R.track_unique hj hin (center (incl t) t.property))
  have all := closure_minimal interior ((R.track_closed i).preimage ca)
  rw [closure_Ioo zero_ne_one] at all
  refine ⟨i,fun u => ?_⟩
  obtain ⟨t,ht⟩ := all (show u ∈ Icc (0:unitInterval) 1 from u.property)
  rw [← ht,comp_apply]
  exact ⟨R.chart.map_target (R.spoke_target i t),t,R.chart.right_inv (R.spoke_target i t)⟩

theorem on_spoke_symm (a : unitInterval → S) (ca : Continuous a) (inG : range a ⊆ G)
    (center : ∀ u, Patch.Interior u → a u ≠ x)
    (rim : ∀ u, Patch.Interior u → a u ∉ R.diskMap '' {z : Polygon.Disk | ‖z.val‖ = 1})
    (hit : ∃ u, Patch.Interior u ∧ a u ∈ R.core) :
    ∃ i, ∀ u, ∃ t : unitInterval, a u = R.chart.symm (spoke (R.dir i) t) := by
  obtain ⟨i,h⟩ := R.on_spoke a ca inG center rim hit
  refine ⟨i,fun u => ?_⟩
  obtain ⟨hs,t,ht⟩ := h u
  exact ⟨t,by rw [← ht,R.chart.left_inv hs]⟩

end RadialChart

#print axioms RadialChart.on_spoke
#print axioms RadialChart.on_spoke_symm
end GridGenus.Top
end

end

-- Oscillation
section


noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T] {G : Set S}

namespace Oscillation
open Real

def height (x : ℝ) : ℝ := x^2 * sin (π/x)
def curve (u : unitInterval) : Plane := (u.val,height u.val)
def base (u : unitInterval) : Plane := (u.val,0)
def shear : Plane ≃ₜ Plane := by
  have c : Continuous height := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases h : x = 0
    · subst x
      rw [Metric.continuousAt_iff]
      intro ε he
      obtain ⟨δ,hd,hδ⟩ := Metric.continuousAt_iff.mp
        (show ContinuousAt (fun x : ℝ => x^2) 0 from (continuous_id.pow 2).continuousAt) ε he
      refine ⟨δ,hd,fun {x} hx => ?_⟩
      have b := hδ hx
      simp only [Real.dist_eq,sub_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
        zero_pow,abs_of_nonneg (sq_nonneg x)] at b
      have eq : height 0 = 0 := by simp [height]
      rw [Real.dist_eq,eq,sub_zero,height,abs_mul,abs_of_nonneg (sq_nonneg x)]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (sq_nonneg _) (abs_sin_le_one _)) b
    · exact ((continuous_id.pow 2).continuousAt).mul
        (Real.continuous_sin.continuousAt.comp (continuousAt_const.div continuousAt_id h))
  exact {
    toFun := fun z => (z.1,z.2-height z.1)
    invFun := fun z => (z.1,z.2+height z.1)
    left_inv := fun z => Prod.ext rfl (sub_add_cancel _ _)
    right_inv := fun z => Prod.ext rfl (add_sub_cancel_right _ _)
    continuous_toFun := continuous_fst.prodMk (continuous_snd.sub (c.comp continuous_fst))
    continuous_invFun := continuous_fst.prodMk (continuous_snd.add (c.comp continuous_fst)) }

theorem straight (u : unitInterval) : shear (curve u) = base u := Prod.ext rfl (sub_self _)

theorem embedded : IsEmbedding curve := by
  have cb : Continuous base := continuous_subtype_val.prodMk continuous_const
  have eq : curve = shear.symm ∘ base := funext fun u => (shear.symm_apply_eq.mpr (straight u).symm).symm
  rw [eq]
  exact shear.symm.isEmbedding.comp
    (cb.isClosedEmbedding (fun _ _ h => Subtype.ext (congrArg Prod.fst h))).isEmbedding

theorem crossing : (range curve ∩ range base).Infinite := by
  let f (n : ℕ) : Plane := (1/((n:ℝ)+1),0)
  apply Set.infinite_of_injective_forall_mem (f:=f)
  · intro i j e
    have h : 1/((i:ℝ)+1) = 1/((j:ℝ)+1) := congrArg Prod.fst e
    simp at h
    exact h
  · intro n
    let u : unitInterval := ⟨1/((n:ℝ)+1),by
      exact ⟨by positivity,div_le_one_of_le₀ (by simp) (by positivity)⟩⟩
    have z : height u.val = 0 := by
      change (u.val)^2 * sin (π/(1/((n:ℝ)+1))) = _
      rw [div_div_eq_mul_div,div_one,mul_comm π,←Nat.cast_succ,Real.sin_nat_mul_pi,mul_zero]
    exact ⟨⟨u,Prod.ext rfl z⟩,u,rfl⟩
end Oscillation

variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T] {G : Set S}

namespace Oscillation
open Real

/-- Even the first subarc of any nondegenerate interval subdivision
meets both open half-planes. -/
theorem signs (δ : ℝ) (hd : 0 < δ) :
    ∃ u v : unitInterval, 0 < u.val ∧ u.val < δ ∧ 0 < v.val ∧ v.val < δ ∧
      0 < (curve u).2 ∧ (curve v).2 < 0 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/δ)
  have b (k : ℕ) (hk : n < k) :
      ∃ u : unitInterval, 0 < u.val ∧ u.val < δ ∧ height u.val = u.val^2 * (-1)^k := by
    have hk' : (n:ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast hk
    have p : 0 < (1 / 2 : ℝ) + k := by positivity
    let u : unitInterval := ⟨1/((1/2:ℝ)+k),by
      refine ⟨by positivity,(div_le_one p).mpr ?_⟩
      linarith [Nat.cast_nonneg (α:=ℝ) n]⟩
    have z : π/u.val = π/2 + k*π := by
      change π/(1/((1/2:ℝ)+k)) = _
      rw [div_div_eq_mul_div]
      ring
    refine ⟨u,div_pos one_pos p,?_,?_⟩
    · exact (div_lt_iff₀ p).mpr (by rw [mul_comm];exact (div_lt_iff₀ hd).mp (by linarith))
    · rw [height,z,sin_add_nat_mul_pi,sin_pi_div_two,mul_one]
  obtain ⟨u,up,uh,e⟩ := b (2*(n+1)) (by omega)
  obtain ⟨v,vp,vh,f⟩ := b (2*(n+1)+1) (by omega)
  refine ⟨u,v,up,uh,vp,vh,?_,?_⟩
  · change 0 < height u.val
    rw [e,pow_mul]
    norm_num
    positivity
  · change height v.val < 0
    rw [f,pow_succ (-1:ℝ) (2*(n+1)),pow_mul]
    norm_num
    positivity

theorem network : ArcNetwork (range curve) := by
  refine ⟨Unit,inferInstance,fun _ => curve,by ext y; exact ⟨fun h => mem_iUnion.mpr ⟨(),h⟩, fun h => (mem_iUnion.mp h).choose_spec⟩,fun _ => embedded,
    fun _ _ _ _ _ h => ⟨Subsingleton.elim _ _,embedded.injective h⟩,
    fun _ => univ,fun _ => ⟨isOpen_univ,subset_univ _,OpenPartialHomeomorph.refl Plane,Subset.rfl⟩,?_⟩
  intro i j h
  exact (Set.disjoint_left.mp h (mem_range_self 0) (mem_range_self 0)).elim
end Oscillation

variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T] {G : Set S}

/-- A chart-contained connected network can be straightened even by a
single ambient shear, yet no first subinterval lies on one side of the
fixed horizontal diameter. -/
theorem Oscillation.obstruction :
    ∃ a : unitInterval → Plane, IsEmbedding a ∧ ArcNetwork (range a) ∧ IsConnected (range a) ∧
      (∃ h : Plane ≃ₜ Plane, ∀ u, h (a u) = Oscillation.base u) ∧
      (range a ∩ range Oscillation.base).Infinite ∧
      ∀ δ : ℝ, 0 < δ → ∃ u v : unitInterval,
        0 < u.val ∧ u.val < δ ∧ 0 < v.val ∧ v.val < δ ∧ 0 < (a u).2 ∧ (a v).2 < 0 :=
  ⟨_,Oscillation.embedded,Oscillation.network,isConnected_range Oscillation.embedded.continuous,
    ⟨Oscillation.shear,Oscillation.straight⟩,Oscillation.crossing,Oscillation.signs⟩

end GridGenus.Top


end
end

-- Classification
section






noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T] {G : Set S}

theorem OrientableSurface.unique_genus (surf : OrientableSurface S) : ∃! k, Polygon.HasGenus S k :=
  ⟨_,surf.standard_genus,fun _ hk => Polygon.genus_unique hk surf.standard_genus⟩

/-- If a compatible embedding is noncellular, the same subspace has
an embedding on an actual standard polygon surface of smaller genus. -/
theorem lower_classical [T2Space S] {g : ℕ} (hg : Polygon.HasGenus S g)
    (conn : IsConnected G) (comp : Compatible G) (bad : ¬ Cellular G) :
    ∃ k, k < g ∧ ∃ f : ↥G → Polygon.Surface k, IsEmbedding f := by
  obtain ⟨_,_,_,surf⟩ := hg.tiled
  letI := surf.2.2.1
  obtain ⟨Y,ty,hY,f,hf,lt⟩ := lower_embedding conn comp bad
  letI := hY.1.1
  obtain ⟨k,hk⟩ := polygonClassification hY
  rw [hg.rank,hk.rank] at lt
  obtain ⟨e⟩ := hk
  exact ⟨k,by omega,e ∘ f,e.isEmbedding.comp hf⟩

/-- The competitors may be restricted to the explicit models. The
embeddings themselves have no compatibility requirement. -/
theorem minimum_models {g : ℕ} :
    ClassicalMinimum G g ↔ ∀ k, ∀ f : ↥G → Polygon.Surface k, IsEmbedding f → g ≤ k := by
  constructor
  · intro m k f hf
    letI := (Polygon.surface k).1.1
    exact m (Polygon.model_genus k) f hf
  · rintro m Y ty hy k ⟨e⟩ f hf
    exact m k (e ∘ f) (e.isEmbedding.comp hf)

theorem classical_youngs_models [T2Space S] {g : ℕ} (hg : Polygon.HasGenus S g)
    (conn : IsConnected G) (comp : Compatible G)
    (m : ∀ k, ∀ f : ↥G → Polygon.Surface k, IsEmbedding f → g ≤ k) :
    Cellular G ∧ DiskCuts G :=
  classical_youngs_compatible hg conn comp (minimum_models.mpr m)

variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T] {G : Set S}

/-- Finite linearization on the graph. Even a chart meeting just
one interior point of a piece parametrizes that entire piece as a
line segment. We make no assertion of linearity off the graph. -/
structure LinearCover (G : Set S) where
  Edge : Type
  edges : Fintype Edge
  arc : Edge → unitInterval → S
  total : G = ⋃ i, range (arc i)
  emb : ∀ i, IsEmbedding (arc i)
  meets : ∀ i j u v, Patch.Interior u → arc i u = arc j v → i = j ∧ u = v
  Index : Type
  finite : Fintype Index
  center : Index → S
  dirs : Index → Type
  finite_dirs : ∀ i, Fintype (dirs i)
  star : ∀ i, RadialChart G (center i) univ (dirs i)
  cover : G ⊆ ⋃ i, (star i).core
  whole : ∀ j i, (∃ u, Patch.Interior u ∧ arc i u ∈ (star j).core) →
    range (arc i) ⊆ (star j).chart.source ∧
    ∃ h : unitInterval ≃ₜ unitInterval, h 0 = 0 ∧ h 1 = 1 ∧
      ∀ u, (star j).chart (arc i (h u)) =
        (1-u.val) • (star j).chart (arc i 0) + u.val • (star j).chart (arc i 1)

theorem LinearCover.chart_piece (C : LinearCover G) (i : C.Edge) :
    ∃ j : C.Index, range (C.arc i) ⊆ (C.star j).chart.source ∧
      ∃ h : unitInterval ≃ₜ unitInterval, h 0 = 0 ∧ h 1 = 1 ∧
        ∀ u, (C.star j).chart (C.arc i (h u)) =
          (1-u.val) • (C.star j).chart (C.arc i 0) + u.val • (C.star j).chart (C.arc i 1) := by
  let u : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
  have g : C.arc i u ∈ G := C.total.ge (mem_iUnion.mpr ⟨i,mem_range_self _⟩)
  obtain ⟨j,hj⟩ := mem_iUnion.mp (C.cover g)
  refine ⟨j,C.whole j i ⟨u,?_,hj⟩⟩
  change (0:ℝ) < 1/2 ∧ (1:ℝ)/2 < 1
  constructor <;> norm_num

theorem LocallyRadial.finite_cuts [T2Space S] (n : ArcNetwork G) (l : LocallyRadial G) :
    ∃ (K : Type) (_ : Fintype K) (x : K → S) (I : K → Type) (_ : ∀ i, Fintype (I i))
      (R : ∀ i, RadialChart G (x i) univ (I i)) (V : Set S),
      V.Finite ∧ G ⊆ ⋃ i, (R i).core ∧
      ∀ i, x i ∈ V ∧ G ∩ (R i).diskMap '' {z : Polygon.Disk | ‖z.val‖ = 1} ⊆ V := by
  obtain ⟨P,I,fi,_,R,_,cv,_⟩ := l.cover n.isCompact ∅ Set.finite_empty
    (fun _ => univ) (fun _ => isOpen_univ) (fun _ => mem_univ _)
  let K := ↥P
  let V : K → Set S := fun i => G ∩ (R i.val).diskMap '' {z : Polygon.Disk | ‖z.val‖ = 1}
  let x : K → S := fun i => i.val.val
  refine ⟨K,inferInstance,x,fun i => I i.val,fun i => fi i.val,fun i => R i.val,
    range x ∪ ⋃ i, V i,(Set.finite_range _).union (Set.finite_iUnion fun i => (R i.val).rim_finite),
    ?_,fun i => ⟨.inl (mem_range_self _),fun _ h => .inr (mem_iUnion.mpr ⟨i,h⟩)⟩⟩
  intro z hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp (cv hz)
  obtain ⟨m,t⟩ := mem_iUnion.mp hi
  exact mem_iUnion.mpr ⟨⟨i,m⟩,t⟩

variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T] {G : Set S}

theorem ArcNetwork.linear_cover [T2Space S] (n : ArcNetwork G) (radial : LocallyRadial G) :
    Nonempty (LinearCover G) := by
  obtain ⟨K,fk,x,I,fi,R,V,fin,cov,avoid⟩ := radial.finite_cuts n
  obtain ⟨D,fd,a,eq,em,dis,out,_⟩ := n.chop fin
  refine ⟨⟨D,fd,a,eq,em,dis,K,fk,x,I,fi,R,cov,?_⟩⟩
  intro j i hit
  have incl : range (a i) ⊆ G := (subset_iUnion (fun i => range (a i)) i).trans eq.ge
  have ins (u : unitInterval) (hu : Patch.Interior u) : a i u ≠ x j :=
    fun e => out i u hu (e.symm ▸ (avoid j).1)
  have edge (u : unitInterval) (hu : Patch.Interior u) :
      a i u ∉ (R j).diskMap '' {z : Polygon.Disk | ‖z.val‖ = 1} :=
    fun h => out i u hu ((avoid j).2 ⟨incl (mem_range_self _),h⟩)
  letI := fi j
  obtain ⟨k,sub⟩ := (R j).on_spoke (a i) (em i).continuous incl ins edge hit
  exact ⟨by rintro _ ⟨u,rfl⟩;exact (sub u).1,
    linearize_arc (R j).chart _ (em i) _ ((R j).norm k) sub⟩

theorem FiniteGraphImage.linear_cover [T2Space S] {k : ℕ} (fg : FiniteGraphImage G)
    (hg : Polygon.HasGenus S k) (J : DiskStar.PlaneSchoenflies) :
    Nonempty (LinearCover G) := by
  have net := graph_in_charts hg fg
  exact net.linear_cover (fun x hx => net.straight_chart
    (DiskStar.DiskCrosscut.stars (DiskStar.PlaneSchoenflies.crosscut J)) hx)

/-- The extension problem for one extra arc when a single finite
subdivision has already been linearized in all the covering charts.
Linearity of transitions away from the graph is not required. -/
def InsertLinear : Prop :=
  ∀ {D : Type} [TopologicalSpace D] [Fintype D] [DiscreteTopology D]
    (r : Ribbon D), ChamberConnected r.pattern →
      ∀ A : Set D, Patch.Symmetric r A →
        ∀ a : unitInterval → r.pattern.Space, Insertion (r.skeletonPart A) a →
          LinearCover (r.skeletonPart A ∪ range a) → Filled (r.skeletonPart A ∪ range a)

theorem InsertLinear.radial (step : InsertLinear) : InsertRadial := by
  intro D td fd dd r cc A sym a ins rad
  letI := r.pattern.hausdorff
  obtain ⟨c⟩ := ins.network.linear_cover rad
  exact step r cc A sym a ins c

theorem relative_iff_linear (J : DiskStar.PlaneSchoenflies) :
    RelativeTriangulation ↔ InsertLinear := by
  constructor
  · intro rel D td fd dd r cc A sym a ins _
    exact RelativeTriangulation.insert rel r cc A sym a ins
  · exact fun step => (relative_iff_radial J).mpr (InsertLinear.radial step)

theorem youngs_from_linear (J : DiskStar.PlaneSchoenflies) (step : InsertLinear) :
    FullYoungsStatement :=
  youngs_of_relative ((relative_iff_linear J).mpr step)

end GridGenus.Top


end
end

