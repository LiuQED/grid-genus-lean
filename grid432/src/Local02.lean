import Local01
import RootOrder

-- YoungsCompletion
section




noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000

open GridGenus.Thin GridGenus.Surface
variable {L K es ts us : List Dart} {f : Dart → Dart} {S : Type} [TopologicalSpace S]
  [T2Space S] (c : Code L f) (t : Tiling c.ribbon.pattern S)

theorem perm_active (hp : es.Perm ts) : (slots es).Perm (slots ts) :=
  hp.flatMap_right _

omit [TopologicalSpace S] [T2Space S] in
theorem prune_leaf (hs : slots es ⊆ L) (forest : ¬DualCycle (facePerm f) es)
    (ne : es ≠ []) : ∃ ts, ts.length < es.length ∧ slots ts ⊆ L ∧
      ¬DualCycle (facePerm f) ts ∧ ∃ d, Patch.Prune c.ribbon (active es) (active ts) d := by
  obtain ⟨e,ts,x,hp,side,diff,leaf,acyc⟩ :=
    dual_leaf_split (code_face_valid c) hs forest ne
  have mem (y : Dart) : y ∈ slots es ↔ y ∈ slots ts ∨ y = e ∨ y = e.swap := by
    rw [(perm_active hp).mem_iff]
    simp [slots,or_assoc,or_comm,or_left_comm]
  have hx := hs ((mem x).mpr (.inr side))
  let d : Token L := ⟨x,hx⟩
  refine ⟨ts,by rw [hp.length_eq]; simp,fun y hy => hs ((mem y).mpr (.inl hy)),
    acyc,d,active_symmetric c es,active_symmetric c ts,?_,?_,?_⟩
  · intro a
    change a.val ∈ slots es ↔ a.val ∈ slots ts ∨ _ ∨ _
    rw [mem,Subtype.ext_iff,Subtype.ext_iff]
    change (_ ∨ a.val = e ∨ a.val = e.swap) ↔ _ ∨ a.val = x ∨ a.val = x.swap
    rcases side with rfl|rfl
    · rfl
    · simp [or_comm,or_assoc,or_left_comm]
  · exact fun h => diff ((c.link_two ..).mp h)
  · exact fun a ha h => leaf a.val ha ((c.link_two ..).mp h)

theorem forest_cellular {es : List Dart} (hs : slots es ⊆ L) (forest : ¬DualCycle (facePerm f) es) :
    Cellular (Patch.region t (active es))ᶜ := by
  by_cases ne : es = []
  · subst es
    have u : active (L:=L) [] = ∅ := by ext; simp [active,slots]
    rw [u,Patch.region_empty,compl_compl]
    exact t.cellular _
  obtain ⟨ts,lt,sub,h,d,p⟩ := prune_leaf c hs forest ne
  exact Patch.absorb_disk t p (forest_cellular sub h)
termination_by es.length


open GridGenus.Thin GridGenus.Surface
variable {L K es ts us : List Dart} {f : Dart → Dart} {S : Type} [TopologicalSpace S]
  [T2Space S] (c : Code L f) (t : Tiling c.ribbon.pattern S)

theorem active_compl (nd : L.Nodup) (he : L = K ++ slots es) :
    (active (L:=L) es)ᶜ = Code.retained K := by
  rw [he] at nd
  ext d
  have hd := d.property
  have hd := List.mem_append.mp ((show L ⊆ K ++ slots es by rw [he];exact List.Subset.refl _) hd)
  exact ⟨fun h => hd.resolve_right h,fun h k => (List.nodup_append.mp nd).2.2 _ h _ k rfl⟩

omit [T2Space S] in
theorem region_graph {G : Set S} (he : L = K ++ slots es)
    (image : G = Ribbon.draw t (Code.retained K)) (ends : t.tips 0 ⊆ G) :
    (Patch.region t (active es))ᶜ = G := by
  rw [image,← active_compl c.valid.2 he] at ends ⊢
  rw [Patch.region_draw t (active_symmetric c es) ends,compl_compl]

omit [T2Space S] in
theorem all_vertices {G : Set S} (image : G = Ribbon.draw t (Code.retained K))
    (ends : t.tips 0 ⊆ G) : ∀ x ∈ L, ∃ y ∈ K, orbit f x y := by
  subst G
  intro x hx
  let d : Token L := ⟨x,hx⟩
  obtain ⟨e,he,v,_,eq⟩ := ends (show t.tile ((d,true),tip 0) ∈ t.tips 0 from ⟨_,rfl⟩)
  have h := ((t.seams _ _).mp eq.symm).2
  exact ⟨e.val,he,(c.link_zero d e).mp (c.ribbon.pattern.link_at h (by simp [tip_val]))⟩

theorem competitor_bound {G : Set S} (hs : K ⊆ L) (hn : K.Nodup)
    (rev : ∀ d ∈ K, d.swap ∈ K) (image : G = Ribbon.draw t (Code.retained K))
    (conn : IsConnected G) (minimal : NoBetterCellulation G t.deficit) :
    eulerDeficit L f ≤ eulerDeficit K (rtr K f) := by
  subst G
  haveI : Nonempty (Token K) := by
    obtain ⟨s,d,hd,_⟩ := conn.nonempty
    exact ⟨⟨d.val,hd⟩⟩
  let a := c.restrict hs hn rev
  let b := (c.onGraph t hs hn rev).symm
  letI := isPreconnected_iff_preconnectedSpace.mp conn.isPreconnected
  letI : PreconnectedSpace a.ribbon.Graph := by
    constructor
    rw [← b.surjective.range_eq]
    exact isPreconnected_range b.continuous
  let r := a.ribbon
  let u := r.pattern.canonical
  let j := r.realize u ∘ b
  have ej : IsEmbedding j := (r.embedded u).comp b.isEmbedding
  have hj : range j = range (r.realize u) := b.surjective.range_comp _
  have cl : Cellular (range j) := by
    rw [hj]
    exact (r.rotation_realization u).2.1
  obtain ⟨surf,orient⟩ := u.surface (a.chambers a.connected_of_graph)
  have bound := minimal u surf r.fourAround orient j ej (hj.trans (r.image_graph u)) cl
  rw [← c.count_deficit t,← a.count_deficit u]
  exact bound

/-- Any cellular extension using the original vertices suffices.
No hypothesis on connectivity after cutting occurs here. -/
theorem youngs_completion {G : Set S} (he : L = K ++ slots es)
    (rev : ∀ d ∈ K, d.swap ∈ K) (image : G = Ribbon.draw t (Code.retained K))
    (conn : IsConnected G) (ends : t.tips 0 ⊆ G)
    (minimal : NoBetterCellulation G t.deficit) : Cellular G := by
  have hs : K ⊆ L := by rw [he]; exact List.subset_append_left ..
  have hn := c.valid.2.sublist (show K.Sublist L by rw [he]; exact List.sublist_append_left ..)
  have hf := min_dual_forest c.valid hs hn rev he (all_vertices c t image ends)
    (competitor_bound c t hs hn rev image conn minimal)
  rw [← region_graph c t he image ends]
  apply forest_cellular c t _ hf
  rw [he]
  exact List.subset_append_right ..

theorem youngs_min_rank [ConnectedSpace S] {G : Set S} (he : L = K ++ slots es)
    (rev : ∀ d ∈ K, d.swap ∈ K) (image : G = Ribbon.draw t (Code.retained K))
    (conn : IsConnected G) (ends : t.tips 0 ⊆ G) (minimal : MinimalRank G) :
    Cellular G :=
  youngs_completion c t he rev image conn ends (minimal.no_better t c.ribbon.fourAround)

end GridGenus.Top


end
end

-- CutSelection
section


noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Patch
open scoped Classical
variable {D S : Type} [TopologicalSpace D] [TopologicalSpace S]
  {r : Ribbon D} (t : Tiling r.pattern S)
variable [Fintype D] {d : D} {A B : Set D} {x y : D × Bool} {v w : Tri}
variable {b c : Bool} {a a' y' z : unitInterval}

def param (p : Bool × unitInterval) := horiz p.1 p.2

theorem cover_param : Surjective param := by
  intro u
  obtain ⟨b,a,h⟩ := horiz_surj u
  exact ⟨(b,a),h⟩

def wing (d : D) (p : Bool × unitInterval) := t.tile (side r d p.1,edgePoint p.2)
def slit (d : D) (u : unitInterval) := wing t d (cover_param u).choose

theorem slit_param (d : D) (b : Bool) (a : unitInterval) :
    slit t d (horiz b a) = t.tile (side r d b,edgePoint a) := by
  have e := (cover_param (horiz b a)).choose_spec
  unfold slit
  generalize (cover_param (horiz b a)).choose = p at e ⊢
  obtain ⟨c,z⟩ := p
  obtain ⟨rfl,h⟩ := (horiz_eq c b z a).mp e
  rcases h with rfl|h
  · rfl
  · exact (side_eq t d c b (v:=edgePoint z) (sub_pos.mpr (by rw [h]; norm_num))).mpr (.inr h)

theorem slit_cont (d : D) : Continuous (slit t d) := by
  have hp : Continuous param := continuous_prod_of_discrete_left.mpr horiz_cont
  have q := hp.isClosedMap.isQuotientMap hp cover_param
  have he : Continuous edgePoint := by
    apply Continuous.subtype_mk
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · exact continuous_subtype_val
    · exact continuous_const.sub continuous_subtype_val
    · exact continuous_const
  rw [q.continuous_iff,show slit t d ∘ param = wing t d from funext fun p =>
    slit_param t d p.1 p.2,continuous_prod_of_discrete_left]
  intro b
  exact t.cont.comp (f:=fun a => (side r d b,edgePoint a)) (continuous_const.prodMk he)

def Interior (u : unitInterval) := 0 < u.val ∧ u.val < 1

theorem slit_end (d : D) (u : unitInterval) (e : ¬Interior u) :
    slit t d u ∈ t.tips 0 := by
  obtain ⟨b,a,rfl⟩ := horiz_surj u
  have ha := le_antisymm a.property.2 (not_lt.mp (mt (horiz_iff b a).mpr e))
  rw [slit_param]
  have hv : edgePoint a = tip 0 := by
    apply tip_of_zero rfl
    exact sub_eq_zero.mpr ha.symm
  rw [hv]
  exact ⟨_,rfl⟩

theorem slit_in (h : Symmetric r A) (d : D) (u : unitInterval) (e : Interior u) :
    slit t d u ∈ region t A ↔ d ∈ A := by
  obtain ⟨b,a,rfl⟩ := horiz_surj u
  have hp := sub_pos.mpr ((horiz_iff b a).mp e)
  rw [slit_param,member t h,Allowed]
  change 0 < (0:ℝ) ∨ 0 < 1-a.val ∧ (side r d b).1 ∈ A ↔ _
  rw [or_iff_right (lt_irrefl _),and_iff_right hp]
  cases b
  · rfl
  · exact h d

theorem slit_dart (d e : D) (u z : unitInterval) (hu : Interior u)
    (eq : slit t d u = slit t e z) : e = d ∨ e = r.rev d := by
  obtain ⟨b,a,rfl⟩ := horiz_surj u
  obtain ⟨c,v,rfl⟩ := horiz_surj z
  rw [slit_param,slit_param] at eq
  have hp : 0 < (edgePoint a).val 1 := sub_pos.mpr ((horiz_iff b a).mp hu)
  have h := (edges t d eq hp).mp (side_edge r d b)
  cases c
  · exact h
  · change r.rev e = d ∨ r.rev e = r.rev d at h
    rcases h with h|h
    · exact .inr ((r.flip e).symm.trans (congrArg r.rev h))
    · exact .inl (r.rev.injective h)

theorem slit_injective (d : D) (u z : unitInterval) (hu : Interior u)
    (eq : slit t d u = slit t d z) : u = z := by
  obtain ⟨b,a,rfl⟩ := horiz_surj u
  obtain ⟨c,v,rfl⟩ := horiz_surj z
  rw [slit_param,slit_param] at eq
  have hp : 0 < (edgePoint a).val 1 := sub_pos.mpr ((horiz_iff b a).mp hu)
  have e : edgePoint a = edgePoint v := ((t.seams _ _).mp eq).1
  have ee := congrArg (fun x : Tri => x.val 0) e
  have eav : a = v := Subtype.ext ee
  subst v
  exact (horiz_eq ..).mpr ⟨rfl,(side_eq t d b c hp).mp eq⟩

end Patch


namespace Patch
open scoped Classical
variable {D S : Type} [TopologicalSpace D] [TopologicalSpace S]
  {r : Ribbon D} (t : Tiling r.pattern S)
variable [Fintype D] {d : D} {A B : Set D} {x y : D × Bool} {v w : Tri}
variable {b c : Bool} {a a' y' z : unitInterval}

omit [Fintype D] in
theorem mirror (d : D) (b c : Bool) (hv : v.val 2 = 0) :
    t.tile ((d,b),v) = t.tile ((d,c),v) := by
  cases b <;> cases c
  · rfl
  · exact (t.seams _ _).mpr ⟨rfl,r.pattern.seam (l:=2) hv (d,false)⟩
  · exact (t.seams _ _).mpr ⟨rfl,r.pattern.seam (l:=2) hv (d,true)⟩
  · rfl

theorem slit_hits (hx : OnEdge r d x) (hv : v.val 2 = 0) (hp : 0 < v.val 1) :
    ∃ u, Interior u ∧ slit t d u = t.tile (x,v) := by
  let a : unitInterval := ⟨v.val 0,Tri.nn _ _,Tri.bound _ _⟩
  have ha : a.val < 1 := by
    change v.val 0 < 1
    linarith [v.property.2]
  have he : edgePoint a = v := by
    refine tri_ext rfl ?_
    change 1-v.val 0 = v.val 1
    linarith [v.property.2]
  obtain ⟨e,b⟩ := x
  change e = d ∨ e = r.rev d at hx
  rcases hx with h|h
  · subst e
    refine ⟨horiz false a,(horiz_iff _ _).mpr ha,?_⟩
    rw [slit_param,he]
    exact mirror t d false b hv
  · subst e
    refine ⟨horiz true a,(horiz_iff _ _).mpr ha,?_⟩
    rw [slit_param,he]
    exact mirror t _ true b hv

theorem slit_embedding [T2Space S] (d : D) :
    IsEmbedding (fun u : {u // Interior u} => slit t d u.val) := by
  let V := slit t d '' {u | Interior u}
  have hm : ∀ u, u ∈ {u | Interior u} ↔ slit t d u ∈ V := by
    intro u
    refine ⟨fun h => ⟨u,h,rfl⟩,?_⟩
    rintro ⟨v,hv,e⟩
    exact slit_injective t d v u hv e ▸ hv
  obtain ⟨g,he⟩ := fan_homeo_spec id (slit t d) continuous_id (slit_cont t d)
    {u | Interior u} V (fun u _ => ⟨u,rfl⟩) (image_subset_range ..) hm
    (fun u v hu _ => ⟨fun e => congrArg _ e,slit_injective t d u v ((hm u).mpr hu)⟩)
  have eq : (fun u : {u // Interior u} => slit t d u.val) =
      Subtype.val ∘ g := funext fun u => (he u.val u.property).symm
  rw [eq]
  exact IsEmbedding.subtypeVal.comp g.isEmbedding

end Patch


open GridGenus.Thin GridGenus.Surface
variable {L K es ts us : List Dart} {f : Dart → Dart} {S : Type} [TopologicalSpace S]
  [T2Space S] (c : Code L f) (t : Tiling c.ribbon.pattern S)

open Patch

/-- An actual finite system of closed parametrizing intervals. Endpoints
may coincide. The union of their open arcs is exactly H minus G. -/
structure ArcSystem (G H : Set S) (I : Type) where
  path : I → unitInterval → S
  cont : ∀ i, Continuous (path i)
  ends : ∀ i u, ¬Interior u → path i u ∈ G
  outside : ∀ i u, Interior u → path i u ∉ G
  embeds : ∀ i, IsEmbedding (fun u : {u // Interior u} => path i u.val)
  separate : ∀ i j u v, Interior u → Interior v → path i u = path j v → i = j
  union : ∀ s, s ∈ H ↔ s ∈ G ∨ ∃ i u, Interior u ∧ path i u = s

theorem paired_distinct (hn : (slots us).Nodup) {d e : Dart} (hd : d ∈ us) (he : e ∈ us)
    (h : e = d.swap) : e = d := by
  by_contra hne
  have hp := (List.nodup_flatMap.mp hn).2
  letI : Std.Symm (fun x y : Dart => List.Disjoint [x,x.swap] [y,y.swap]) := ⟨fun _ _ h => List.Disjoint.symm h⟩
  have hdj : List.Disjoint [d,d.swap] [e,e.swap] :=
    hp.forall hd he (Ne.symm hne)
  exact hdj (show e ∈ [d,d.swap] by simp [h]) (by simp)

variable {G : Set S}
theorem actual_paths (hs : slots es ⊆ L) (hn : (slots es).Nodup)
    (hp : es.Perm (ts ++ us)) (eg : (region t (active es))ᶜ = G)
    (ends : t.tips 0 ⊆ G) :
    Nonempty (ArcSystem G (region t (active ts))ᶜ (Token us)) := by
  have hh := perm_active hp
  rw [show slots (ts++us) = slots ts ++ slots us by simp [slots]] at hh
  have nd := List.nodup_append.mp (hh.nodup_iff.mp hn)
  have u (i : Token us) : i.val ∈ slots us :=
    List.mem_flatMap.mpr ⟨i.val,i.property,by simp⟩
  let d := fun i : Token us => (⟨i.val,hs (hh.symm.subset
    (List.mem_append.mpr (.inr (u i))))⟩ : Token L)
  refine ⟨⟨fun i => slit t (d i),fun i => slit_cont t _,fun i a ha =>
      ends (slit_end t _ a ha),?_,fun i => slit_embedding t (d i),?_,?_⟩⟩
  · intro i a ha
    rw [← eg,mem_compl_iff,not_not]
    exact (slit_in t (active_symmetric c es) _ _ ha).mpr
      (hh.symm.subset (List.mem_append.mpr (.inr (u i))))
  · intro i j a b ha _ eq
    rcases slit_dart t (d i) (d j) a b ha eq with h|h
    · exact Subtype.ext (congrArg (fun a : Token L => a.val) h.symm)
    · exact Subtype.ext (paired_distinct nd.2.1 i.property j.property
        (congrArg (fun d : Token L => d.val) h)).symm
  · intro s
    rw [← eg,mem_compl_iff,mem_compl_iff]
    constructor
    · intro ht
      by_cases h : s ∈ region t (active es)
      · right
        obtain ⟨x,v,rfl,ha⟩ := h
        have off := mt (member t (active_symmetric c ts) x v).mpr ht
        have hz : v.val 2 = 0 :=
          le_antisymm (not_lt.mp (fun p => off (.inl p))) (Tri.nn v 2)
        obtain ⟨hp',hd⟩ := ha.resolve_left (by rw [hz]; exact lt_irrefl _)
        have hu : x.1.val ∈ slots us := (List.mem_append.mp (hh.subset hd)).resolve_left
          (fun e => off (.inr ⟨hp',e⟩))
        obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp hu
        have hx : OnEdge c.ribbon (d ⟨i,hi⟩) x := by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at he
          exact he.imp Subtype.ext Subtype.ext
        exact ⟨⟨i,hi⟩,slit_hits t hx hz hp'⟩
      · exact .inl h
    · rintro (hs'|⟨i,a,ha,rfl⟩) q
      · obtain ⟨x,v,rfl,hv⟩ := q
        apply hs'
        refine ⟨x,v,rfl,?_⟩
        exact hv.imp id (fun h => ⟨h.1,hh.symm.subset (List.mem_append.mpr (.inl h.2))⟩)
      · exact nd.2.2 _ ((slit_in t (active_symmetric c ts) _ _ ha).mp q) _ (u i) rfl


open GridGenus.Thin GridGenus.Surface
variable {L K es ts us : List Dart} {f : Dart → Dart} {S : Type} [TopologicalSpace S]
  [T2Space S] (c : Code L f) (t : Tiling c.ribbon.pattern S)

open Patch

def DiskCuts {S : Type} [TopologicalSpace S] (G : Set S) : Prop :=
  ∃ H : Set S, G ⊆ H ∧ Cellular H ∧ Nonseparating G H ∧
    (∀ s ∈ Gᶜ, ∃ u ∈ Hᶜ, u ∈ connectedComponentIn Gᶜ s) ∧
      ∃ (I : Type) (_ : Fintype I), Nonempty (ArcSystem G H I)

theorem cut_to_disks {G : Set S} (he : L = K ++ slots es)
    (image : G = Ribbon.draw t (Code.retained K)) (ends : t.tips 0 ⊆ G) :
    DiskCuts G := by
  have eg := region_graph c t he image ends
  have hs : slots es ⊆ L := by rw [he];exact List.subset_append_right ..
  have nd := c.valid.2.sublist (show (slots es).Sublist L by
    rw [he]; exact List.sublist_append_right ..)
  obtain ⟨ts,us,hp,hf,hn⟩ := cutting_nonseparating c t hs
  have ht : slots ts ⊆ L := by
    exact List.Subset.trans (show slots ts ⊆ slots es by
      intro d hd
      apply (perm_active hp).symm.subset
      simpa only [slots,List.flatMap_append,List.mem_append] using
        (show d ∈ slots ts ∨ d ∈ slots us from .inl hd)) hs
  obtain ⟨q⟩ := actual_paths c t hs nd hp eg ends
  rw [eg] at hn
  refine ⟨_,fun s h => (q.union s).mpr (.inl h),forest_cellular c t ht hf,hn,?_,
    Token us,inferInstance,⟨q⟩⟩
  rw [←eg,compl_compl,compl_compl]
  rintro _ ⟨x,v,rfl,hv⟩
  have pos : 0 < (tip 2).val 2 := by rw [tip_val]; norm_num
  refine ⟨t.tile (x,tip 2),⟨_,_,rfl,.inl pos⟩,?_⟩
  rw [component_tip t hv]
  exact mem_connectedComponentIn ⟨_,_,rfl,.inl pos⟩

end GridGenus.Top


end
end

-- CollapseMap
section



noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000
/-- A property determined by the complement as a topological space. -/
def FromComplement {S : Type} [TopologicalSpace S] (P : Set S → Prop) : Prop :=
  ∀ {G H : Set S}, IsClosed G → IsClosed H → (↥(Gᶜ) ≃ₜ ↥(Hᶜ)) → P H → P G

theorem cellular_invariant {S : Type} [TopologicalSpace S] :
    FromComplement (S:=S) Cellular := by
  intro G H hg hh e h
  simpa only [compl_compl] using transport_cellular hg.isOpen_compl hh.isOpen_compl e
    (by simpa only [compl_compl] using h)


/-- A continuous map taking the larger graph H to G and restricting
to a homeomorphism off those two graphs. -/
structure Collapse {S : Type} [TopologicalSpace S] (G H : Set S) where
  F : S → S
  cont : Continuous F
  mem : ∀ x, F x ∈ G ↔ x ∈ H
  onto : ∀ y ∈ Gᶜ, ∃ x, F x = y
  inj : ∀ x y, x ∈ Hᶜ → y ∈ Hᶜ → F x = F y → x = y

def FromCollapse {S : Type} [TopologicalSpace S] (P : Set S → Prop) : Prop :=
  ∀ {G H : Set S}, IsClosed G → IsClosed H → Collapse G H → P H → P G

namespace Collapse
variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] {G H : Set S}
    (c : Collapse G H)

theorem homeo : ∃ e : ↥(Hᶜ) ≃ₜ ↥(Gᶜ), ∀ x, (e x).val = c.F x.val := by
  obtain ⟨e,h⟩ := fan_homeo_spec id c.F continuous_id c.cont (Hᶜ) (Gᶜ)
    (fun y _ => ⟨y,rfl⟩) c.onto (fun x => (not_congr (c.mem x)).symm)
    (fun x y hx hy => ⟨fun u => congrArg _ u,
      c.inj x y (mt (c.mem x).mpr hx) (mt (c.mem y).mpr hy)⟩)
  exact ⟨e,fun x => h x.val x.property⟩

theorem comp_iff {x y : S} (hx : x ∈ Hᶜ) (hy : y ∈ Hᶜ) :
    c.F y ∈ connectedComponentIn Gᶜ (c.F x) ↔ y ∈ connectedComponentIn Hᶜ x := by
  obtain ⟨e,h⟩ := c.homeo
  let a : ↥(Hᶜ) := ⟨x,hx⟩
  let b : ↥(Hᶜ) := ⟨y,hy⟩
  have tr {U : Set S} (v w : U) :
      w.val ∈ connectedComponentIn U v.val ↔ w ∈ connectedComponent v := by
    rw [connectedComponentIn_eq_image v.property]
    exact ⟨fun ⟨z,hz,e⟩ => (Subtype.ext e : z = w) ▸ hz, fun u => ⟨w,u,rfl⟩⟩
  rw [← show (e a).val = c.F x from h a,← show (e b).val = c.F y from h b,tr]
  change _ ↔ b.val ∈ connectedComponentIn _ a.val
  rw [tr]
  constructor
  · intro v
    have u := e.symm.continuous.image_connectedComponent_subset (e a)
      (mem_image_of_mem e.symm v)
    simpa using u
  · exact fun v => e.continuous.image_connectedComponent_subset a (mem_image_of_mem _ v)

theorem toInvariant {P : Set S → Prop} (h : FromComplement P) : FromCollapse P := by
  intro G H hg hh u hp
  obtain ⟨e,-⟩ := u.homeo
  exact h hg hh e.symm hp
end Collapse


open Patch
namespace Collapse
variable {S I : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  {G H W : Set S} (c : Collapse G H)

def plus (W : Set S) := G ∪ c.F '' W

omit [T2Space S] [CompactSpace S] in
theorem more (sub : H ⊆ W) : ∀ x, c.F x ∈ c.plus W ↔ x ∈ W := by
  intro x
  refine ⟨?_,fun h => .inr ⟨x,h,rfl⟩⟩
  rintro (u|⟨z,hz,e⟩)
  · exact sub ((c.mem x).mp u)
  · by_cases hx : x ∈ H
    · exact sub hx
    · have hn : z ∈ Hᶜ := fun v => hx ((c.mem x).mp (e ▸ (c.mem z).mpr v))
      exact c.inj z x hn hx e ▸ hz

def expanded (sub : H ⊆ W) : Collapse (c.plus W) W where
  F := c.F
  cont := c.cont
  mem := c.more sub
  onto := fun y h => c.onto y (fun v => h (.inl v))
  inj := fun x y hx hy => c.inj x y (mt (@sub x) hx) (mt (@sub y) hy)

theorem push_embed (a : ArcSystem H W I) (i : I) :
    IsEmbedding fun u : {u // Interior u} => c.F (a.path i u.val) := by
  obtain ⟨e,h⟩ := c.homeo
  let k : {u // Interior u} → ↥(Hᶜ) := fun u => ⟨_,a.outside i u.val u.property⟩
  have hk : IsEmbedding k := (a.embeds i).codRestrict _ (fun u => a.outside i u.val u.property)
  rw [show (fun u : {u // Interior u} => c.F (a.path i u.val)) =
        Subtype.val ∘ e ∘ k from funext fun u => (h (k u)).symm]
  exact IsEmbedding.subtypeVal.comp (e.isEmbedding.comp hk)

def push (a : ArcSystem H W I) : ArcSystem G (c.plus W) I where
  path i := c.F ∘ a.path i
  cont i := c.cont.comp (a.cont i)
  ends i u h := (c.mem _).mpr (a.ends i u h)
  outside i u h := mt (c.mem _).mp (a.outside i u h)
  embeds := c.push_embed a
  separate i j u v hu hv e :=
    a.separate i j u v hu hv (c.inj _ _ (a.outside i u hu) (a.outside j v hv) e)
  union := by
    intro s
    refine ⟨?_,?_⟩
    · rintro (h|⟨x,hx,rfl⟩)
      · exact .inl h
      rcases (a.union x).mp hx with h|⟨i,u,hu,rfl⟩
      · exact .inl ((c.mem x).mpr h)
      · exact .inr ⟨i,u,hu,rfl⟩
    · rintro (h|⟨i,u,hu,rfl⟩)
      · exact .inl h
      · exact .inr ⟨_,(a.union _).mpr (.inr ⟨i,u,hu,rfl⟩),rfl⟩

omit [CompactSpace S] in
theorem closed_arcs [Fintype I] (a : ArcSystem H W I) (closed : IsClosed H) :
    IsClosed W := by
  have e : W = H ∪ ⋃ i, range (a.path i) := by
    ext s
    rw [a.union]
    constructor
    · rintro (h|⟨i,u,_,rfl⟩)
      · exact .inl h
      · exact .inr (mem_iUnion.mpr ⟨i,u,rfl⟩)
    · rintro (h|h)
      · exact .inl h
      obtain ⟨i,u,rfl⟩ := mem_iUnion.mp h
      by_cases hu : Interior u
      · exact .inr ⟨i,u,hu,rfl⟩
      · exact .inl (a.ends i u hu)
  rw [e]
  exact closed.union (isClosed_iUnion_of_finite fun i => (isCompact_range (a.cont i)).isClosed)
end Collapse


open Patch
namespace Collapse
variable {S I : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  {G H W : Set S} (c : Collapse G H)

include c in
theorem push_cuts (g : IsClosed G) (h : IsClosed H) (cuts : DiskCuts H) :
    DiskCuts G := by
  obtain ⟨V,sub,cell,ns,hit,I,fI,⟨a⟩⟩ := cuts
  have hv := closed_arcs a h
  have hu : IsClosed (c.plus V) := g.union (hv.isCompact.image c.cont).isClosed
  have mem (x : S) : c.F x ∈ (c.plus V)ᶜ ↔ x ∈ Vᶜ := not_congr (c.more sub x)
  refine ⟨c.plus V,subset_union_left,toInvariant cellular_invariant hu hv
    (c.expanded sub) cell,?_,?_,I,fI,⟨c.push a⟩⟩
  · intro x hx y hy u
    obtain ⟨x,rfl⟩ := c.onto x (fun v => hx (.inl v))
    obtain ⟨y,rfl⟩ := c.onto y (fun v => hy (.inl v))
    have h₁ := (mem x).mp hx
    have h₂ := (mem y).mp hy
    apply ((c.expanded sub).comp_iff h₁ h₂).mpr
    exact ns x h₁ y h₂ ((c.comp_iff (mt (@sub x) h₁) (mt (@sub y) h₂)).mp u)
  · intro x hx
    obtain ⟨x,rfl⟩ := c.onto x hx
    have xh : x ∈ Hᶜ := mt (c.mem x).mpr hx
    obtain ⟨y,hv,hy⟩ := hit x xh
    exact ⟨c.F y,(mem y).mpr hv,(c.comp_iff xh (mt (@sub y) hv)).mpr hy⟩
end Collapse


def Stable {S : Type} [TopologicalSpace S] (P : Set S → Prop) : Prop :=
  ∀ [T2Space S] [CompactSpace S], FromCollapse P

theorem FromComplement.stable {S : Type} [TopologicalSpace S] {P : Set S → Prop}
    (hp : FromComplement P) : Stable P := by
  intro _ _
  exact Collapse.toInvariant hp

theorem cuts_stable {S : Type} [TopologicalSpace S] : Stable (S:=S) DiskCuts := by
  intro _ _ G H g h c
  exact c.push_cuts g h

end GridGenus.Top


end
end

-- RadialSlit
section


noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Radial
open Polygon Rectangle

def radius (p : Box) : ℝ := 1 - p.2.val

theorem rad_nn (p : Box) : 0 ≤ radius p := sub_nonneg.mpr p.2.property.2
theorem rad_le (p : Box) : radius p ≤ 1 := sub_le_self _ p.2.property.1
theorem turn_low (p : Box) : 0 ≤ radius p * p.1.val := mul_nonneg (rad_nn p) p.1.property.1
theorem turn_high (p : Box) : radius p * p.1.val ≤ radius p :=
  mul_le_of_le_one_right (rad_nn p) p.1.property.2

def openUp (p : Box) : Disk :=
  ⟨ray 1 0 (radius p) (radius p*p.1.val), by
    rw [ray_norm (by decide) 0 (rad_nn p) (turn_low p) (turn_high p)];exact rad_le p⟩

theorem norm_open (p : Box) : ‖(openUp p).val‖ = radius p :=
  ray_norm (by decide) 0 (rad_nn p) (turn_low p) (turn_high p)

theorem open_cont : Continuous openUp := by
  have h : Continuous radius := continuous_const.sub continuous_snd.subtype_val
  exact ((ray_cont 1 0).comp (h.prodMk (h.mul continuous_fst.subtype_val))).subtype_mk _

theorem open_onto : Surjective openUp := by
  intro z
  obtain ⟨i,hi,t,ht,ht',e⟩ := ray_cover (by decide : 0 < 1) z.val
  have ie : i = 0 := by omega
  subst i
  have nn := norm_nonneg z.val
  have le : ‖z.val‖ ≤ 1 := z.property
  let y : unitInterval := ⟨1-‖z.val‖,by constructor <;> linarith⟩
  obtain ⟨u,he⟩ : ∃ u : unitInterval, ‖z.val‖ * u.val = t := by
    rcases nn.eq_or_lt with h|h
    · exact ⟨0,by rw [← h,zero_mul]; linarith⟩
    · exact ⟨⟨t/‖z.val‖,div_nonneg ht nn,(div_le_one h).mpr ht'⟩,mul_div_cancel₀ _ h.ne'⟩
  refine ⟨(u,y),Subtype.ext ?_⟩
  have hr : radius (u,y) = ‖z.val‖ := sub_sub_cancel _ _
  change ray 1 0 (radius _) (radius _ * u.val) = _
  rw [hr,he,e]

def slitPoint (r : unitInterval) : Disk :=
  ⟨ray 1 0 r.val 0,by
    rw [ray_norm (by decide) 0 r.property.1 le_rfl r.property.1]
    exact r.property.2⟩

theorem wrap (r : ℝ) (hr : 0 ≤ r) : ray 1 0 r r = ray 1 0 r 0 := by
  rcases hr.eq_or_lt with h|h
  · rw [←h]
  · exact (ray_eq (by decide) (by decide) (by decide) h hr le_rfl le_rfl hr).mpr
      (.inr (.inl ⟨rfl,rfl,rfl⟩))

theorem lower (p : Box) (hz : p.2.val = 0) : Rectangle.map 2 le_rfl p = openUp p := by
  obtain ⟨u,v⟩ := p
  have h : v = 0 := Subtype.ext hz
  subst v
  apply Subtype.ext
  rw [Rectangle.bottom]
  change ray 1 0 1 (2*u.val/(↑(2:ℕ):ℝ)) = ray 1 0 (1-0) ((1-0)*u.val)
  norm_num

theorem collapsed (p : Box) (hp : ¬Rectangle.inside p) (hz : p.2.val ≠ 0) :
    Rectangle.map 2 le_rfl p = slitPoint 1 := by
  exact Subtype.ext ((monogon p hp hz).trans (wrap 1 zero_le_one))

theorem side_slit (p : Box) (hp : ¬Rectangle.inside p) (hz : p.2.val ≠ 0) :
    openUp p = slitPoint ⟨radius p,rad_nn p,rad_le p⟩ := by
  apply Subtype.ext
  change ray 1 0 (radius p) (radius p*p.1.val) = ray 1 0 (radius p) 0
  rcases p.1.property.1.eq_or_lt with h|h
  · rw [← h,mul_zero]
  rcases p.1.property.2.eq_or_lt with u|u
  · rw [u,mul_one,wrap _ (rad_nn p)]
  have w : radius p = 0 := sub_eq_zero.mpr (le_antisymm
    (not_lt.mp (fun e => hp ⟨h,u,p.2.property.1.lt_of_ne hz.symm,e⟩)) p.2.property.2)
  rw [w,zero_mul]
end Radial


namespace Radial
open Polygon Rectangle

theorem radial_lt {p : Box} (hp : Rectangle.inside p) : ‖(openUp p).val‖ < 1 := by
  rw [norm_open,radius]
  exact sub_lt_self _ hp.2.2.1

theorem open_inj {p q : Box} (hp : Rectangle.inside p) (e : openUp p = openUp q) : p = q := by
  have hr : radius p = radius q := by rw [←norm_open,←norm_open,e]
  have hp0 : 0 < radius p := sub_pos.mpr hp.2.2.2
  have h1 := mul_pos hp0 hp.1
  have h2 := mul_lt_of_lt_one_right hp0 hp.2.1
  have k : ray 1 0 (radius p) (radius p*p.1.val) =
      ray 1 0 (radius q) (radius q*q.1.val) := congrArg Subtype.val e
  rw [← hr] at k
  have s := turn_low q
  have s' := turn_high q
  rw [← hr] at s s'
  rcases (ray_eq (by decide) (by decide) (by decide) hp0 (turn_low p) (turn_high p) s s').mp k
    with ⟨-,h⟩|⟨h,-⟩|⟨-,h,-⟩
  · exact Prod.ext (Subtype.ext (mul_left_cancel₀ hp0.ne' h)) (Subtype.ext (sub_right_inj.mp hr))
  · exact (h2.ne h).elim
  · exact (h1.ne' h).elim

theorem avoid {p : Box} (hp : Rectangle.inside p) (r : unitInterval) :
    openUp p ≠ slitPoint r := by
  intro h
  let q : Box := (0,⟨1-r.val,sub_nonneg.mpr r.property.2,sub_le_self _ r.property.1⟩)
  have eq : openUp q = slitPoint r := by
    apply Subtype.ext
    change ray 1 0 (1-(1-r.val)) ((1-(1-r.val))*0) = ray 1 0 r.val 0
    rw [sub_sub_cancel,mul_zero]
  have he : p.1.val = 0 := congrArg (fun u : Box => u.1.val) (open_inj hp (h.trans eq.symm))
  exact hp.1.ne' he

variable {S : Type} [TopologicalSpace S] {U G : Set S}

/-- Closed disk parametrization. The boundary may be identified in S. -/
structure StarDisk (U : Set S) where
  F : Disk → S
  cont : Continuous F
  covers : U ⊆ range F
  interior : ∀ z, F z ∈ U ↔ ‖z.val‖ < 1
  inj : ∀ z w, ‖z.val‖ < 1 → F z = F w → z = w

namespace StarDisk
variable (c : StarDisk U)

def cut := range (c.F ∘ slitPoint)

theorem cut_near {s : S} (h : s ∈ c.cut) : s ∈ U ∨ s = c.F (slitPoint 1) := by
  obtain ⟨r,rfl⟩ := h
  rcases r.property.2.eq_or_lt with h|h
  · right
    have eq : r = 1 := Subtype.ext h
    rw [eq]; rfl
  · left
    apply (c.interior _).mpr
    change ‖ray 1 0 r.val 0‖ < 1
    rw [ray_norm (by decide) 0 r.property.1 le_rfl r.property.1]
    exact h

theorem avoids_cut {p : Box} (hp : Rectangle.inside p) : c.F (openUp p) ∉ c.cut := by
  rintro ⟨r,e⟩
  exact avoid hp r (c.inj _ _ (radial_lt hp) e.symm)
end StarDisk
end Radial


namespace Radial
open Polygon Rectangle

namespace StarDisk
variable {S : Type} [TopologicalSpace S] {U G : Set S} (c : StarDisk U)

abbrev Index (U : Set S) := Box ⊕ ↥(Uᶜ)

def original : Index U → S := Sum.elim (c.F ∘ Rectangle.map 2 le_rfl) Subtype.val
def opened : Index U → S := Sum.elim (c.F ∘ openUp) Subtype.val

theorem full (w : Box → Disk) (hw : Surjective w) :
    Surjective (Sum.elim (c.F ∘ w) (Subtype.val : ↥(Uᶜ) → S)) := by
  intro s
  by_cases e : s ∈ U
  · obtain ⟨z,rfl⟩ := c.covers e
    obtain ⟨p,rfl⟩ := hw z
    exact ⟨.inl p,rfl⟩
  · exact ⟨.inr ⟨s,e⟩,rfl⟩

def Core : Index U → Prop := Sum.elim Rectangle.inside (fun _ => False)

theorem dichotomy (i : Index U) :
    (Core i ∧ c.original i ∈ U ∧ c.opened i ∈ U ∧ c.opened i ∉ c.cut) ∨
    (¬ Core i ∧ c.original i ∉ U ∧
      (c.original i = c.opened i ∨
       (c.original i = c.F (slitPoint 1) ∧ c.opened i ∈ c.cut))) := by
  rcases i with p|s
  · by_cases hp : Rectangle.inside p
    · exact .inl ⟨hp,(c.interior _).mpr ((Rectangle.inside_iff _ _ _).mpr hp),
        (c.interior _).mpr (radial_lt hp),c.avoids_cut hp⟩
    refine .inr ⟨hp,mt (c.interior _).mp (mt (Rectangle.inside_iff 2 le_rfl p).mp hp),?_⟩
    by_cases hz : p.2.val = 0
    · exact .inl (congrArg c.F (lower p hz))
    exact .inr ⟨congrArg c.F (collapsed p hp hz),
      ⟨_,congrArg c.F (side_slit p hp hz).symm⟩⟩
  · exact .inr ⟨id,s.property,.inl rfl⟩

theorem match_mem (off : Disjoint U G) (endp : c.F (slitPoint 1) ∈ G) (i : Index U) :
    c.original i ∈ Gᶜ ↔ c.opened i ∈ (G ∪ c.cut)ᶜ := by
  rcases c.dichotomy i with ⟨_,a,b,h⟩|⟨_,a,e|⟨e,b⟩⟩
  · exact iff_of_true (disjoint_left.mp off a)
      (fun z => z.elim (disjoint_left.mp off b) h)
  · rw [← e]
    exact ⟨fun u z => z.elim u (fun w => (c.cut_near w).elim a (fun k => u (k.symm ▸ endp))),
      fun u z => u (.inl z)⟩
  · exact iff_of_false (fun z => z (e.symm ▸ endp)) (fun z => z (.inr b))

theorem same (i j : Index U) (hi : c.opened i ∈ (G ∪ c.cut)ᶜ)
    (hj : c.opened j ∈ (G ∪ c.cut)ᶜ) :
    c.original i = c.original j ↔ c.opened i = c.opened j := by
  have alt (k : Index U) (h : c.opened k ∈ (G ∪ c.cut)ᶜ) :
      (Core k ∧ c.original k ∈ U ∧ c.opened k ∈ U) ∨
      (c.original k ∉ U ∧ c.original k = c.opened k) := by
    rcases c.dichotomy k with ⟨a,b,u,-⟩|⟨-,b,e⟩
    · exact .inl ⟨a,b,u⟩
    · exact .inr ⟨b,e.resolve_right (fun v => h (.inr v.2))⟩
  rcases alt i hi with ⟨a,b,h⟩|⟨b,h⟩ <;> rcases alt j hj with ⟨d,e,k⟩|⟨e,k⟩
  · rcases i with p|s
    · rcases j with q|s
      · change Rectangle.inside p at a
        constructor
        · intro u
          have eq := Rectangle.injective 2 le_rfl p q a
            (c.inj _ _ ((Rectangle.inside_iff 2 le_rfl p).mpr a) u)
          rw [eq]
        · intro u
          have eq : p = q := open_inj a (c.inj _ _ (radial_lt a) u)
          rw [eq]
      · exact False.elim d
    · exact False.elim a
  · rw [← k]
    exact iff_of_false (fun u => e (u ▸ b)) (fun u => e (u ▸ h))
  · rw [← h]
    exact iff_of_false (fun u => b (u.symm ▸ e)) (fun u => b (u.symm ▸ k))
  · rw [h,k]
end StarDisk
end Radial


namespace Radial
open Polygon Rectangle

namespace StarDisk
variable {S : Type} [TopologicalSpace S] {U G : Set S} (c : StarDisk U)

theorem collapsed_at {i : Index U} (h : c.opened i ∈ c.cut) :
    c.original i = c.F (slitPoint 1) := by
  rcases c.dichotomy i with ⟨_,_,_,v⟩|⟨_,b,e|⟨e,_⟩⟩
  · exact (v h).elim
  · rw [←e] at h
    exact (c.cut_near h).resolve_left b
  · exact e

theorem collapse [T2Space S] [CompactSpace S] (ho : IsOpen U)
    (off : Disjoint U G) (endp : c.F (slitPoint 1) ∈ G) :
    Nonempty (Collapse G (G ∪ c.cut)) := by
  haveI : CompactSpace ↥(Uᶜ) := isCompact_iff_compactSpace.mp ho.isClosed_compl.isCompact
  have hq : Continuous c.original :=
    (c.cont.comp (Rectangle.continuous 2 le_rfl)).sumElim continuous_subtype_val
  have hf : Continuous c.opened := (c.cont.comp open_cont).sumElim continuous_subtype_val
  have fs : Surjective c.opened := c.full _ open_onto
  have qs : Surjective c.original := c.full _ (Rectangle.onto 2 le_rfl)
  have same (i j : Index U) (e : c.opened i = c.opened j) : c.original i = c.original j := by
    by_cases h : c.opened i ∈ c.cut
    · exact (c.collapsed_at h).trans (c.collapsed_at (e ▸ h : c.opened j ∈ c.cut)).symm
    have h₁ : c.opened i ∈ ((∅ : Set S) ∪ c.cut)ᶜ := fun v => (v.elim id h)
    exact (c.same i j h₁ (e ▸ h₁)).mpr e
  let F := fun s => c.original (fs s).choose
  have eq (i : Index U) : F (c.opened i) = c.original i := same _ i (fs _).choose_spec
  refine ⟨⟨F,?_,?_,?_,?_⟩⟩
  · rw [(hf.isClosedMap.isQuotientMap hf fs).continuous_iff,show F ∘ c.opened = c.original from
        funext eq]
    exact hq
  · intro x
    obtain ⟨i,rfl⟩ := fs x
    rw [eq]
    exact not_iff_not.mp (c.match_mem off endp i)
  · intro s _
    obtain ⟨i,rfl⟩ := qs s
    exact ⟨_,eq i⟩
  · intro x y hx hy e
    obtain ⟨i,rfl⟩ := fs x
    obtain ⟨j,rfl⟩ := fs y
    rw [eq,eq] at e
    exact (c.same i j hx hy).mp e
end StarDisk
end Radial


namespace Radial
open Polygon Rectangle

namespace StarDisk
variable {S : Type} [TopologicalSpace S] {U G : Set S} (c : StarDisk U)

theorem cut_closed [T2Space S] : IsClosed c.cut := by
  have h : Continuous slitPoint :=
    ((ray_cont 1 0).comp (continuous_subtype_val.prodMk continuous_const)).subtype_mk _
  exact (isCompact_range (c.cont.comp h)).isClosed

theorem restore {P : Set S → Prop} (keep : Stable P) [T2Space S] [CompactSpace S] (ho : IsOpen U) (hc : IsClosed G)
    (off : Disjoint U G) (endp : c.F (slitPoint 1) ∈ G) (h : P (G ∪ c.cut)) :
    P G := by
  obtain ⟨u⟩ := c.collapse ho off endp
  exact keep hc (hc.union c.cut_closed) u h

end StarDisk
variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
  [Fintype X] [DiscreteTopology X] {p : Pattern X} (t : Tiling p S)
  {i : Fin 3} {a : X}

theorem make (N : Numbering p i a) :
    ∃ c : StarDisk (t.star i a), ∀ (z : Disk) (x : X) (v : Tri), p.link i a x →
      N.plot (x,v) = z.val → c.F z = t.tile (x,v) := by
  obtain ⟨F,hF,h⟩ := LeafChart.fan t N
  have interior (z : Disk) : F z ∈ t.star i a ↔ ‖z.val‖ < 1 := by
    obtain ⟨⟨x,v⟩,hx,e⟩ := N.plot_onto z.val z.property
    rw [h _ x v hx e,t.star_tile,and_iff_right hx,←e,N.plot_norm,Pattern.rad]
    change 0 < v.val i ↔ 1-v.val i < 1
    constructor <;> intro u <;> linarith
  refine ⟨⟨F,hF,?_,interior,?_⟩,h⟩
  · rintro _ ⟨⟨x,v⟩,rfl,hx,_⟩
    have le : ‖N.plot (x,v)‖ ≤ 1 := by
      rw [N.plot_norm]
      exact sub_le_self _ (Tri.nn v i)
    exact ⟨⟨_,le⟩,h _ x v hx rfl⟩
  · intro z w hz he
    obtain ⟨⟨x,v⟩,hx,e⟩ := N.plot_onto z.val z.property
    obtain ⟨⟨y,u⟩,hy,k⟩ := N.plot_onto w.val w.property
    have hv : 0 < v.val i := by
      have h' := (interior z).mpr hz
      rw [h _ x v hx e,t.star_tile] at h'
      exact h'.2
    rw [h _ _ _ hx e,h _ _ _ hy k] at he
    exact Subtype.ext (e.symm.trans
      (((N.interior_eq hx hy hv).mp (p.proj_eq.mpr ((t.seams _ _).mp he))).trans k))
end Radial


namespace Radial
open Polygon Rectangle

variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
  [Fintype X] [DiscreteTopology X] {p : Pattern X} (t : Tiling p S)
  {i : Fin 3} {a : X}

theorem slit_eq {n : ℕ} (r : unitInterval) : ray n 0 r.val 0 = (slitPoint r).val := by
  change _ = ray 1 0 r.val 0
  simp [ray]

def half (x : X) := {s | ∃ v : Tri, v.val 2 = 0 ∧ t.tile (x,v) = s}

omit [Fintype X] [DiscreteTopology X] in
theorem half_closed [T2Space S] (x : X) : IsClosed (half t x) := by
  have e : half t x = (fun v => t.tile (x,v)) '' {v | v.val 2 = 0} := rfl
  rw [e]
  exact ((isClosed_eq (Tri.coord 2) continuous_const).isCompact.image
    (t.cont.comp (continuous_const.prodMk continuous_id))).isClosed

theorem restore_half {P : Set S → Prop} (keep : Stable P) [T2Space S] {G : Set S} (hc : IsClosed G)
    (entry : p.entrySide i a = 2) (off : Disjoint (t.star i a) G)
    (endp : ∀ v : Tri, v.val 2 = 0 → v.val i = 0 → t.tile (a,v) ∈ G)
    (h : P (G ∪ half t a)) : P G := by
  haveI : CompactSpace S := ⟨by
    rw [← t.onto.range_eq]
    exact isCompact_range t.cont⟩
  obtain ⟨N,hN⟩ := LeafChart.anchored p i a
  obtain ⟨c,F⟩ := make t N
  have k (r : unitInterval) (v : Tri) (h₁ : v.val 2 = 0) (h₂ : 1-v.val i = r.val) :
      c.F (slitPoint r) = t.tile (a,v) := by
    apply F _ _ _ (p.link_refl i a)
    rw [Numbering.plot,hN,Pattern.turnCoord,entry,h₁,Pattern.rad,h₂,slit_eq]
  have rep (r : unitInterval) : ∃ v : Tri, v.val 2 = 0 ∧ 1-v.val i = r.val ∧
      c.F (slitPoint r) = t.tile (a,v) := by
    obtain ⟨v,hv,hv'⟩ := p.realize i a r.property.2 le_rfl r.property.1
    rw [Pattern.turnCoord,entry] at hv'
    exact ⟨v,hv',hv,k _ _ hv' hv⟩
  have he : c.cut = half t a := by
    ext s
    constructor
    · rintro ⟨r,rfl⟩
      obtain ⟨v,hv,_,hh⟩ := rep r
      exact ⟨v,hv,hh.symm⟩
    · rintro ⟨v,hv,rfl⟩
      exact ⟨⟨_,sub_nonneg.mpr (Tri.bound v i),sub_le_self _ (Tri.nn v i)⟩,k _ v hv rfl⟩
  obtain ⟨v,hv,u,h'⟩ := rep 1
  change 1-v.val i = 1 at u
  exact c.restore keep (t.open_star _ _) hc off (h'.symm ▸ endp _ hv (by linarith)) (he.symm ▸ h)
end Radial

end GridGenus.Top


end
end

-- YoungsTiled
section



noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Patch
open scoped Classical
variable {D S : Type} [TopologicalSpace D] [TopologicalSpace S]
  {r : Ribbon D} (t : Tiling r.pattern S)
variable [Fintype D] {d : D} {A B : Set D} {x y : D × Bool} {v w : Tri}

open Radial

theorem draw_closed [DiscreteTopology D] [T2Space S] (A : Set D) : IsClosed (Ribbon.draw t A) := by
  have e : Ribbon.draw t A = ⋃ d ∈ A, half t (d,true) := by
    ext s
    simp only [Ribbon.draw,mem_setOf_eq,mem_iUnion,Radial.half]
    exact ⟨fun ⟨d,u,p⟩ => ⟨d,u,p⟩,fun ⟨d,u,p⟩ => ⟨d,u,p⟩⟩
  rw [e]
  exact (Set.toFinite A).isClosed_biUnion (fun d _ => half_closed _ _)

theorem tip_draw (d e : D) (he : e ∈ A) (h : r.pattern.link 0 (d,true) (e,true)) :
    t.tile ((d,true),tip 0) ∈ Ribbon.draw t A :=
  ⟨e,he,tip 0,tip_other (by decide : (2:Fin 3) ≠ 0),((t.tip_eq 0 _ _).mpr h).symm⟩

theorem pendant {P : Set S → Prop} (keep : Stable P) [DiscreteTopology D] [T2Space S]
    (old : ∃ e ∈ A, r.pattern.link 0 (d,true) (e,true))
    (fresh : ∀ e ∈ A, ¬r.pattern.link 0 (r.rev d,true) (e,true))
    (out : d ∉ A) (revout : r.rev d ∉ A)
    (cell : P ((Ribbon.draw t A ∪ half t (d,true)) ∪ half t (r.rev d,true))) :
    P (Ribbon.draw t A) := by
  have mid : P (Ribbon.draw t A ∪ half t (d,true)) := by
    apply restore_half t keep ((draw_closed t A).union (half_closed t (d,true)))
      (i:=0) (a:=(r.rev d,true)) rfl _ _ cell
    · apply disjoint_left.mpr
      rintro s hs (⟨e,he,v,hv,rfl⟩|⟨v,hv,rfl⟩)
      · exact fresh e he ((t.star_tile _ _ _).mp hs).1
      · obtain ⟨e,he,link⟩ := old
        exact fresh e he (r.pattern.link_trans ((t.star_tile _ _ _).mp hs).1 link)
    · intro v hv z
      right
      refine ⟨v,hv,(t.seams _ _).mpr ⟨rfl,?_⟩⟩
      exact (r.pattern.seam (l:=0) z (d,true)).trans
        (r.pattern.seam (l:=2) hv (r.rev d,false))
  have hm : half t (d,true) = half t (d,false) := by
    ext s
    exact ⟨fun ⟨v,hv,e⟩ => ⟨v,hv,(mirror t d false true hv).trans e⟩,
      fun ⟨v,hv,e⟩ => ⟨v,hv,(mirror t d true false hv).trans e⟩⟩
  rw [hm] at mid
  apply restore_half t keep (draw_closed t A) (i:=1) (a:=(d,false)) rfl _ _ mid
  · apply disjoint_left.mpr
    rintro _ hs ⟨e,he,v,hv,rfl⟩
    have u : r.pattern.link 1 (d,true) (d,false) :=
      r.pattern.link_wall (by decide : (2:Fin 3) ≠ 1) (d,true)
    rcases (r.link_one_iff d e).mp
      (r.pattern.link_trans u ((t.star_tile _ _ _).mp hs).1) with rfl|rfl
    · exact out he
    · exact revout he
  · intro v hv z
    obtain ⟨e,he,link⟩ := old
    rw [mirror t d false true hv,tip_of_zero hv z]
    exact tip_draw t d e he link

end Patch


open GridGenus.Thin GridGenus.Surface
variable {L K es ts us : List Dart} {f : Dart → Dart} {S : Type} [TopologicalSpace S]
  [T2Space S] (c : Code L f) (t : Tiling c.ribbon.pattern S)

open Patch Radial

omit [T2Space S] in
theorem split_draw {e d : Dart} (side : d = e ∨ d = e.swap) (hd : d ∈ L) :
    Ribbon.draw t (Code.retained (K ++ slots (ts ++ [e]))) =
      (Ribbon.draw t (Code.retained (K ++ slots ts)) ∪ half t (⟨d,hd⟩,true)) ∪
        half t (c.ribbon.rev ⟨d,hd⟩,true) := by
  let a : Token L := ⟨d,hd⟩
  have h (x : Token L) : x ∈ Code.retained (K ++ slots (ts ++ [e])) ↔
      x ∈ Code.retained (K ++ slots ts) ∨ x = a ∨ x = c.ribbon.rev a := by
    rw [Subtype.ext_iff,Subtype.ext_iff]
    change x.val ∈ K ++ slots (ts ++ [e]) ↔ x.val ∈ K ++ slots ts ∨ x.val = d ∨ x.val = d.swap
    rcases side with rfl|rfl <;> simp [slots,or_left_comm,or_comm,or_assoc]
  ext s
  constructor
  · rintro ⟨x,hx,v,hv,rfl⟩
    rcases (h x).mp hx with u|rfl|rfl
    · exact .inl (.inl ⟨x,u,v,hv,rfl⟩)
    · exact .inl (.inr ⟨v,hv,rfl⟩)
    · exact .inr ⟨v,hv,rfl⟩
  · rintro ((⟨x,hx,v,hv,rfl⟩|⟨v,hv,rfl⟩)|⟨v,hv,rfl⟩)
    · exact ⟨x,(h x).mpr (.inl hx),v,hv,rfl⟩
    · exact ⟨a,(h a).mpr (.inr (.inl rfl)),v,hv,rfl⟩
    · exact ⟨_,(h _).mpr (.inr (.inr rfl)),v,hv,rfl⟩

theorem strip_forest {P : Set S → Prop} (keep : Stable P) (rev : ∀ d ∈ K, d.swap ∈ K) (hs : K ++ slots ts ⊆ L) (order : GrowsByTips f K ts)
    (cell : P (Ribbon.draw t (Code.retained (K ++ slots ts)))) :
    P (Ribbon.draw t (Code.retained K)) := by
  induction order with
  | nil => simpa [slots] using cell
  | @snoc ts e prev side ih =>
    obtain ⟨d,side,⟨y,hy,old⟩,fresh⟩ := side
    rw [slots_cat] at hs
    have hshort : K ++ slots ts ⊆ L := fun _ h => hs (by
      rw [← List.append_assoc]
      exact List.mem_append.mpr (.inl h))
    have hd := hs (List.mem_append.mpr (.inr (List.mem_append.mpr (.inr
      (show d ∈ slots [e] by simpa [slots] using side)))))
    let a : Token L := ⟨d,hd⟩
    rw [split_draw c t side hd] at cell
    apply ih hshort
    apply pendant t keep (d:=a) _ _ _ _ cell
    · exact ⟨⟨y,hshort hy⟩,hy,(c.link_zero _ _).mpr old⟩
    · exact fun b hb h => fresh b.val hb ((c.link_zero _ _).mp h)
    · intro he
      apply fresh d.swap _ (orbit_refl ..)
      change d ∈ K ++ slots ts at he
      rcases List.mem_append.mp he with h|h
      · exact List.mem_append.mpr (.inl (rev d h))
      · obtain ⟨b,hb,eq⟩ := List.mem_flatMap.mp h
        apply List.mem_append.mpr
        right
        apply List.mem_flatMap.mpr
        refine ⟨b,hb,?_⟩
        simp at eq
        rcases eq with rfl|rfl <;> simp
    · exact fun h => fresh d.swap h (orbit_refl ..)


open GridGenus.Thin GridGenus.Surface
variable {L K es ts us : List Dart} {f : Dart → Dart} {S : Type} [TopologicalSpace S]
  [T2Space S] (c : Code L f) (t : Tiling c.ribbon.pattern S)

open Patch
omit [T2Space S] in
theorem recovered_graph (he : L = K ++ slots es) (hp : es.Perm (ts ++ us))
    (reach : conn L K f ts) :
    (region t (active us))ᶜ = Ribbon.draw t (Code.retained (K ++ slots ts)) := by
  have perm : L.Perm ((K ++ slots ts) ++ slots us) := by
    have p := perm_active hp
    rw [slots_cat] at p
    rw [he,List.append_assoc]
    exact p.append_left _
  have eq : (active (L:=L) us)ᶜ = Code.retained (K ++ slots ts) := by
    have nd := List.nodup_append.mp (perm.nodup_iff.mp c.valid.2)
    ext d
    have h := List.mem_append.mp (perm.subset d.property)
    exact ⟨fun u => h.resolve_right u,fun u k => nd.2.2 _ u _ k rfl⟩
  have ends : t.tips 0 ⊆ Ribbon.draw t (active us)ᶜ := by
    rw [eq]
    rintro _ ⟨⟨d,b⟩,rfl⟩
    obtain ⟨y,hy,o⟩ := conn_hits c.valid reach _ d.property
    let e : Token L := ⟨y,perm.symm.subset (List.mem_append.mpr (.inl hy))⟩
    have hh := tip_draw t (A:=Code.retained (K ++ slots ts)) d e hy ((c.link_zero d e).mpr o)
    cases b
    · change t.tile ((d,false),tip 0) ∈ _
      rw [mirror t d false true (tip_other (by decide : (2:Fin 3) ≠ 0))]
      exact hh
    · exact hh
  rw [region_draw t (active_symmetric c us) ends,compl_compl,eq]

theorem youngs_by_bound (he : L = K ++ slots es) (rev : ∀ d ∈ K, d.swap ∈ K)
    (hc : conn L K f es) (bound : eulerDeficit L f ≤ eulerDeficit K (rtr K f)) :
    Cellular (Ribbon.draw t (Code.retained K)) := by
  have hs : K ⊆ L := by rw [he]; exact List.subset_append_left ..
  have hn := c.valid.2.sublist (show K.Sublist L by rw [he]; exact List.sublist_append_left ..)
  obtain ⟨ts,us,hp,_,reach,hf,order⟩ := minimum_ordered c.valid hs hn rev he hc bound
  have perm : L.Perm ((K ++ slots ts) ++ slots us) := by
    have p := perm_active hp
    rw [slots_cat] at p
    rw [he,List.append_assoc]
    exact p.append_left _
  refine strip_forest c t cellular_invariant.stable rev (List.Subset.trans (List.subset_append_left ..) perm.symm.subset) order ?_
  rw [← recovered_graph c t he hp reach]
  exact forest_cellular c t (List.Subset.trans (List.subset_append_right ..) perm.symm.subset) hf

theorem connected_relative [ConnectedSpace S] (he : L = K ++ slots es)
    (rev : ∀ d ∈ K, d.swap ∈ K) (conn : IsConnected (Ribbon.draw t (Code.retained K))) :
    Surface.conn L K f es := by
  intro P hK rot pair
  obtain ⟨s,d,hd,_⟩ := conn.nonempty
  apply GeometryBridge.transitive c t.chambers_of_preconnected P ⟨d.val,d.property,hK _ hd⟩ rot
  intro a ha
  rw [he,List.mem_append] at ha
  rcases ha with h|h
  · exact iff_of_true (hK _ h) (hK _ (rev _ h))
  obtain ⟨e,he',u⟩ := List.mem_flatMap.mp h
  simp at u
  rcases u with rfl|rfl
  · exact pair _ he'
  · simpa using (pair _ he').symm

/-- Arbitrary auxiliary vertices, arbitrary auxiliary edges and no
assumption on the cut arcs or the complementary components. -/
theorem youngs_tiled [ConnectedSpace S] {G : Set S} (he : L = K ++ slots es)
    (rev : ∀ d ∈ K, d.swap ∈ K) (image : G = Ribbon.draw t (Code.retained K))
    (conn : IsConnected G) (minimal : MinimalRank G) :
    Cellular G := by
  subst G
  have hs : K ⊆ L := by rw [he]; exact List.subset_append_left ..
  have hn := c.valid.2.sublist (show K.Sublist L by rw [he]; exact List.sublist_append_left ..)
  exact youngs_by_bound c t he rev (connected_relative c t he rev conn)
    (competitor_bound c t hs hn rev rfl conn (minimal.no_better t c.ribbon.fourAround))

end GridGenus.Top


end
end

-- ActualFaces
section


noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000

open GridGenus.Thin GridGenus.Surface
variable {L K es ts us : List Dart} {f : Dart → Dart} {S : Type} [TopologicalSpace S]
  [T2Space S] (c : Code L f) (t : Tiling c.ribbon.pattern S)

omit [T2Space S] in
theorem regions_image (G : Set S) :
    regionsOf G = Set.image (Subtype.val : ↥(Gᶜ) → S) '' range connectedComponent := by
  ext s
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,⟨⟨x,hx⟩,rfl⟩,(connectedComponentIn_eq_image hx).symm⟩
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨x.val,x.property,connectedComponentIn_eq_image x.property⟩

theorem components_range {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] (e : Y ≃ₜ Z) :
    range connectedComponent = Set.image e '' range connectedComponent := by
  have he (x : Y) : e '' connectedComponent x = connectedComponent (e x) := by
    refine Subset.antisymm (e.continuous.image_connectedComponent_subset x) ?_
    intro y hy
    refine ⟨e.symm y,?_,e.apply_symm_apply y⟩
    have h := e.symm.continuous.image_connectedComponent_subset (e x)
    rw [e.symm_apply_apply] at h
    exact h ⟨y,hy,rfl⟩
  ext T
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨_,⟨x,rfl⟩,he x⟩
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_,(he x).symm⟩

omit [T2Space S] in
theorem counted (n : ℕ) : FromComplement (S:=S)
    (fun G => (regionsOf G).Finite ∧ (regionsOf G).ncard = n) := by
  intro G H _ _ e h
  have hi : ∀ {U : Set S}, Injective (Set.image (Subtype.val : U → S)) :=
    fun {_} => image_injective.mpr Subtype.val_injective
  rw [regions_image,ncard_image_of_injective _ hi,finite_image_iff hi.injOn] at h ⊢
  rw [components_range e.symm,ncard_image_of_injective _ (image_injective.mpr e.symm.injective),
    finite_image_iff (image_injective.mpr e.symm.injective).injOn]
  exact h


open GridGenus.Thin GridGenus.Surface
variable {L K es ts us : List Dart} {f : Dart → Dart} {S : Type} [TopologicalSpace S]
  [T2Space S] (c : Code L f) (t : Tiling c.ribbon.pattern S)

open Patch

def tileComp (es : List Dart) (d : Token L) :=
  connectedComponentIn (region t (active es)) (t.tile ((d,true),tip 2))

omit [T2Space S] in
theorem tip_allowed (es : List Dart) (d : Token L) :
    t.tile ((d,true),tip 2) ∈ region t (active es) :=
  ⟨_,_,rfl,.inl (by rw [tip_val];norm_num)⟩

omit [T2Space S] in
theorem regions_range (es : List Dart) :
    regionsOf (region t (active es))ᶜ = range (tileComp c t es) := by
  unfold regionsOf
  rw [compl_compl]
  ext s
  constructor
  · rintro ⟨_,⟨⟨d,b⟩,v,rfl,hv⟩,rfl⟩
    change connectedComponentIn _ _ ∈ _
    rw [component_tip t hv]
    cases b
    · have h : t.tile ((d,false),tip 2) = t.tile ((c.ribbon.rev d,true),tip 2) :=
        (t.tip_eq _ _ _).mpr (c.ribbon.pattern.link_wall (by decide : (0:Fin 3) ≠ 2) (d,false))
      rw [h]
      exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
  · rintro ⟨d,rfl⟩
    exact ⟨_,tip_allowed c t es d,rfl⟩

theorem forest_count (hs : slots es ⊆ L) (hf : ¬DualCycle (facePerm f) es) :
    (regionsOf (region t (active es))ᶜ).Finite ∧
      (regionsOf (region t (active es))ᶜ).ncard + es.length = cycles L (facePerm f) := by
  have hv := code_face_valid c
  rw [regions_range]
  refine ⟨Set.finite_range _,?_⟩
  rw [CellCount.ncard_of_orbits (turn_valid hv hs) _ (by
    intro d e
    rw [forest_orbit_iff hv hs hf,←dual_component_iff c t hs d e]
    exact ⟨fun h => (show t.tile ((e,true),tip 2) ∈ tileComp c t es d by
      rw [h]
      exact mem_connectedComponentIn (tip_allowed c t es e)),connectedComponentIn_eq⟩)]
  exact dual_forest_count hv hs hf

theorem faces_by_bound (he : L = K ++ slots es) (rev : ∀ d ∈ K, d.swap ∈ K)
    (hc : conn L K f es) (bound : eulerDeficit L f ≤ eulerDeficit K (rtr K f)) :
    (regionsOf (Ribbon.draw t (Code.retained K))).Finite ∧
    (regionsOf (Ribbon.draw t (Code.retained K))).ncard + es.length =
      cycles L (facePerm f) + extra L K f := by
  have hs : K ⊆ L := by rw [he]; exact List.subset_append_left ..
  have hn := c.valid.2.sublist (show K.Sublist L by rw [he]; exact List.sublist_append_left ..)
  obtain ⟨ts,us,hp,len,reach,hf,order⟩ := minimum_ordered c.valid hs hn rev he hc bound
  have perm : L.Perm ((K ++ slots ts) ++ slots us) := by
    have p := perm_active hp
    rw [slots_cat] at p
    rw [he,List.append_assoc]
    exact p.append_left _
  obtain ⟨fin,eq⟩ := forest_count c t (List.Subset.trans (List.subset_append_right ..) perm.symm.subset) hf
  have h := strip_forest c t (FromComplement.stable (counted (S:=S) (regionsOf (region t (active us))ᶜ).ncard)) rev
    (List.Subset.trans (List.subset_append_left ..) perm.symm.subset) order (by
      rw [← recovered_graph c t he hp reach]
      exact ⟨fin,rfl⟩)
  refine ⟨h.1,?_⟩
  rw [h.2,hp.length_eq,List.length_append,len]
  omega


open GridGenus.Thin GridGenus.Surface
variable {A B C g : ℕ} {es : List Dart} {S : Type} [TopologicalSpace S] [T2Space S]

/-- The original image, for every finite marked completion at the
minimum. The number of complementary components counts neither
auxiliary vertices nor auxiliary edges. -/
theorem grid_presented_min (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C)
    {G : Set S} (h : Presented A B C (genus A B C) G) :
    Cellular G ∧ (regionsOf G).Finite ∧
      2*genus A B C + A*B*C + (regionsOf G).ncard = 2 + edges A B C := by
  obtain ⟨es,f,c,t,rfl,eu⟩ := h
  have eq := (tiling_euler_iff c t ha hb hc _).mp eu
  have bound := min_euler_grid c ha hb hc eq
  have con := c.attached ha hb hc
  rw [Grid.image]
  have rev : ∀ x ∈ darts A B C, x.swap ∈ darts A B C := fun _ hx => grid_rev hx
  have s := youngs_by_bound (gridCode c) t rfl rev con bound
  obtain ⟨fin,n⟩ := faces_by_bound (gridCode c) t rfl rev con bound
  obtain ⟨_,_,_,v,_⟩ := restriction c ha hb hc
  refine ⟨s,fin,?_⟩
  refine Nat.add_right_cancel (show _ + es.length = _ + es.length from ?_)
  rw [Nat.add_assoc (2*genus A B C + A*B*C)]
  refine (congrArg (fun t => 2*genus A B C + A*B*C + t) n).trans ?_
  omega

namespace GeometryBridge
variable [ConnectedSpace S] {p : Pattern (Flag A B C es × Bool)}
  (t : Tiling p S) (m : ↥(gridLines A B C) → S)

theorem marked_genus (hm : IsEmbedding m) (h : Marked t m) (hg : Polygon.HasGenus S g) :
    Presented A B C g (range m) := by
  obtain ⟨f,c,rfl⟩ := extract t m hm h
  exact ⟨es,f,c,t,congrArg range (map_unique m c t h.graph),hg.euler t (flagRibbon c).fourAround⟩

theorem youngs_marked (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C)
    (hm : IsEmbedding m) (h : Marked t m) (hg : Polygon.HasGenus S g)
    (minimal : ∀ k, Attainable A B C k → g ≤ k) :
    g = genus A B C ∧ Cellular (range m) ∧ (regionsOf (range m)).Finite ∧
      2*g + A*B*C + (regionsOf (range m)).ncard = 2 + edges A B C := by
  have presented := marked_genus t m hm h hg
  have he := le_antisymm (minimal _ (exact_minimum ha hb hc).1)
    (lower_continuous ha hb hc presented)
  subst g
  exact ⟨rfl,grid_presented_min ha hb hc presented⟩
end GeometryBridge

end GridGenus.Top


end
end

-- ArcCharts
section


noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Charts
open Patch
variable {D S : Type} [TopologicalSpace S] {n : ℕ}

def step (k : Fin n) (u : unitInterval) : unitInterval :=
  ⟨((k.val:ℝ)+u.val)/n, by
    have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt k.isLt)
    refine ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) u.property.1) hn.le,(div_le_one hn).mpr ?_⟩
    have hk : (k.val:ℝ)+1 ≤ n := by exact_mod_cast k.isLt
    linarith [u.property.2]⟩

theorem step_cont (k : Fin n) : Continuous (step k) :=
  ((continuous_const.add continuous_subtype_val).div_const _).subtype_mk _

theorem step_same (i : Fin n) (u v : unitInterval) (e : step i u = step i v) : u = v := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have h : ((i.val:ℝ)+u.val)/n = ((i.val:ℝ)+v.val)/n := congrArg Subtype.val e
  exact Subtype.ext (add_left_cancel ((div_left_inj' hn.ne').mp h))

theorem step_inside (i : Fin n) {u : unitInterval} (hu : Interior u) : Interior (step i u) := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hh : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
  exact ⟨div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hu.1) hn,
    (div_lt_one hn).mpr ((add_lt_add_right hu.2 _).trans_le hh)⟩

theorem step_unique (i j : Fin n) (u v : unitInterval) (hu : Interior u)
    (e : step i u = step j v) : i = j := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have h : ((i.val:ℝ)+u.val)/n = ((j.val:ℝ)+v.val)/n := congrArg Subtype.val e
  have eq := (div_left_inj' hn.ne').mp h
  rcases lt_trichotomy i.val j.val with a|a|a
  · have b : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast a
    linarith [hu.2,v.property.1]
  · exact Fin.ext a
  · have b : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast a
    linarith [hu.1,v.property.2]

theorem step_onto (hn : 0 < n) (u : unitInterval) : ∃ i : Fin n, ∃ z, step i z = u := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rcases u.property.2.eq_or_lt with e|e
  · let i : Fin n := ⟨n-1,by omega⟩
    refine ⟨i,1,Subtype.ext ?_⟩
    have he : (i.val:ℝ)+1 = n := by exact_mod_cast Nat.sub_add_cancel hn
    change ((i.val:ℝ)+1)/n = u.val
    rw [he,div_self hp.ne',e]
  · have nn := mul_nonneg u.property.1 hp.le
    let i : Fin n := ⟨⌊u.val*n⌋₊,(Nat.floor_lt nn).mpr (mul_lt_of_lt_one_left hp e)⟩
    let v : unitInterval := ⟨u.val*n-i.val,sub_nonneg.mpr (Nat.floor_le nn),
      (sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one _).le)⟩
    refine ⟨i,v,Subtype.ext ?_⟩
    change ((i.val:ℝ)+(u.val*n-i.val))/n = u.val
    rw [add_sub_cancel, mul_div_cancel_right₀ _ hp.ne']

theorem distance (i : Fin n) (u : unitInterval) :
    dist (step i u) (step i 0) ≤ 1/(n:ℝ) := by
  rw [Subtype.dist_eq,Real.dist_eq]
  change |((i.val:ℝ)+u.val)/n-((i.val:ℝ)+0)/n| ≤ _
  rw [← sub_div,add_zero,add_sub_cancel_left,abs_of_nonneg
    (div_nonneg u.property.1 (Nat.cast_nonneg _))]
  exact div_le_div_of_nonneg_right u.property.2 (Nat.cast_nonneg _)

end Charts


namespace Charts
open Patch
variable {D S : Type} [TopologicalSpace S] {n : ℕ}

open Skeleton
variable {R : D → D → Prop} {rev : D → D} [TopologicalSpace D] (f : Space R rev → S)

def line (d : D) (u : unitInterval) := f (proj R rev (d,u))

theorem line_cont (hf : IsEmbedding f) (d : D) : Continuous (line f d) :=
  hf.continuous.comp ((quotient R rev).continuous.comp (continuous_const.prodMk continuous_id))

omit [TopologicalSpace D] [TopologicalSpace S] in
theorem param_eq {a b : D × Segment} (h : proj R rev a = proj R rev b) :
    a.2 = b.2 ∧ (Interior a.2 → a.1 = b.1) := by
  have g : Relation.EqvGen (join R rev) a b := Quotient.exact h
  clear h
  induction g with
  | rel a b h =>
    rcases h with ⟨ha,hb,-⟩|⟨ha,hb,-⟩
    · exact ⟨Subtype.ext (ha.trans hb.symm),fun hi => (hi.1.ne' ha).elim⟩
    · exact ⟨Subtype.ext (ha.trans hb.symm),fun hi => (hi.2.ne ha).elim⟩
  | refl => exact ⟨rfl,fun _ => rfl⟩
  | symm a b _ ih => exact ⟨ih.1.symm, fun h => (ih.2 (ih.1.symm ▸ h)).symm⟩
  | trans a b c _ _ i j =>
    exact ⟨i.1.trans j.1,fun h => (i.2 h).trans (j.2 (i.1 ▸ h))⟩

def piece (a : D × Fin n) (u : unitInterval) := line f a.1 (step a.2 u)

theorem embedded [T2Space S] (hf : IsEmbedding f) (a : D × Fin n) :
    IsEmbedding (piece f a) := by
  have hc := (line_cont f hf a.1).comp (step_cont a.2)
  exact (hc.isClosedEmbedding fun u v h =>
    step_same a.2 u v (param_eq (hf.injective h)).1).isEmbedding

theorem distinct (hf : IsEmbedding f) (a b : D × Fin n) (u v : unitInterval)
    (hu : Interior u) (e : piece f a u = piece f b v) : a = b ∧ u = v := by
  have h := param_eq (R:=R) (rev:=rev)
    (a:=(a.1,step a.2 u)) (b:=(b.1,step b.2 v)) (hf.injective e)
  have k := step_unique a.2 b.2 u v hu h.1
  exact ⟨Prod.ext (h.2 (step_inside _ hu)) k,step_same a.2 u v
    (h.1.trans (congrArg (fun i => step i v) k.symm))⟩

omit [TopologicalSpace D] [TopologicalSpace S] in
theorem exact_image (hn : 0 < n) :
    range f = ⋃ a : D × Fin n, range (piece f a) := by
  ext s
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨⟨d,u⟩,rfl⟩ := onto R rev z
    obtain ⟨i,v,rfl⟩ := step_onto hn u
    exact mem_iUnion.mpr ⟨(d,i),v,rfl⟩
  · intro h
    obtain ⟨⟨d,i⟩,v,rfl⟩ := mem_iUnion.mp h
    exact ⟨_,rfl⟩

theorem small_pieces [Fintype D] {ι : Type} (hf : IsEmbedding f)
    (C : ι → Set S) (op : ∀ i, IsOpen (C i)) (covers : ∀ x, ∃ i, x ∈ C i) :
    ∃ n : ℕ, 0 < n ∧ ∀ a : D × Fin n, ∃ i, range (piece f a) ⊆ C i := by
  classical
  let V := fun g : D → ι => ⋂ d, line f d ⁻¹' (C (g d))
  have ov : ∀ g, IsOpen (V g) := fun g =>
    isOpen_iInter_of_finite fun d => (op _).preimage (line_cont f hf d)
  have cover : univ ⊆ ⋃ g, V g := by
    intro u _
    exact mem_iUnion.mpr ⟨fun d => (covers (line f d u)).choose,mem_iInter.mpr
      fun d => (covers (line f d u)).choose_spec⟩
  obtain ⟨δ,hδ,h⟩ := lebesgue_number_lemma_of_metric isCompact_univ ov cover
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hδ
  refine ⟨m+1,Nat.succ_pos _,?_⟩
  rintro ⟨d,k⟩
  obtain ⟨g,hg⟩ := h (step k 0) (mem_univ _)
  refine ⟨g d,?_⟩
  rintro _ ⟨u,rfl⟩
  have dist := distance k u
  rw [Nat.cast_add_one] at dist
  exact mem_iInter.mp (hg (Metric.mem_ball.mpr (dist.trans_lt hm))) d
end Charts


namespace Charts
open Patch
variable {D S : Type} [TopologicalSpace S] {n : ℕ}

/-- Choose all neighbourhoods at once. Nonincident arcs receive disjoint
open sets even when the arcs are arbitrarily close to each other. -/
theorem separate [T2Space S] {I : Type} [Fintype I] (K : I → Set S)
    (ck : ∀ i, IsCompact (K i)) (A : I → Set S) (oa : ∀ i, IsOpen (A i))
    (ha : ∀ i, K i ⊆ A i) :
    ∃ U : I → Set S, (∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ U i ⊆ A i) ∧
      ∀ i j, Disjoint (K i) (K j) → Disjoint (U i) (U j) := by
  have pair (i j : I) : ∃ V W : Set S, IsOpen V ∧ IsOpen W ∧ K i ⊆ V ∧ K j ⊆ W ∧
      (Disjoint (K i) (K j) → Disjoint V W) := by
    by_cases h : Disjoint (K i) (K j)
    · obtain ⟨u,v,a,b,c,d,e⟩ := SeparatedNhds.of_isCompact_isCompact (ck i) (ck j) h
      exact ⟨u,v,a,b,c,d,fun _ => e⟩
    · exact ⟨univ,univ,isOpen_univ,isOpen_univ,subset_univ _,subset_univ _,fun e => (h e).elim⟩
  choose V W hp using pair
  let U := fun i => A i ∩ ⋂ j, V i j ∩ W j i
  refine ⟨U,?_,?_⟩
  · intro i
    exact ⟨(oa i).inter (isOpen_iInter_of_finite fun j =>
        (hp i j).1.inter (hp j i).2.1),
      fun x hx => ⟨ha i hx,mem_iInter.mpr fun j =>
        ⟨(hp i j).2.2.1 hx,(hp j i).2.2.2.1 hx⟩⟩,inter_subset_left⟩
  · intro i j h
    exact disjoint_left.mpr fun _ hi hj =>
      disjoint_left.mp ((hp i j).2.2.2.2 h) (mem_iInter.mp hi.2 j).1 (mem_iInter.mp hj.2 i).2

open Skeleton
variable [TopologicalSpace D] [Fintype D] {R : D → D → Prop} {rev : D → D}
  [T2Space S] (f : Space R rev → S)

/-- No rotation, tiling, piecewise linearity, or local flatness assumed. -/
theorem chart_subdivision [ChartedSpace Plane S] (hf : IsEmbedding f) :
    ∃ n : ℕ, 0 < n ∧ range f = ⋃ a : D × Fin n, range (piece f a) ∧
      (∀ a : D × Fin n, IsEmbedding (piece f a)) ∧
      (∀ (a b : D × Fin n) u v, Interior u → piece f a u = piece f b v → a = b ∧ u = v) ∧
      ∃ U : D × Fin n → Set S,
        (∀ i, IsOpen (U i) ∧ range (piece f i) ⊆ U i ∧
          ∃ c : OpenPartialHomeomorph S Plane, U i ⊆ c.source) ∧
        ∀ i j, Disjoint (range (piece f i)) (range (piece f j)) → Disjoint (U i) (U j) := by
  obtain ⟨n,hn,h⟩ := small_pieces f hf (fun x => (chartAt Plane x).source)
    (fun x => (chartAt Plane x).open_source) (fun x => ⟨x,mem_chart_source Plane x⟩)
  choose b hb using h
  obtain ⟨U,hu,hd⟩ := separate _ (fun a => isCompact_range (embedded f hf a).continuous)
    (fun i => (chartAt Plane (b i)).source) (fun i => (chartAt Plane _).open_source) hb
  exact ⟨n,hn,exact_image f hn,embedded f hf,distinct f hf,U,fun i => ⟨(hu i).1,
    (hu i).2.1,_,(hu i).2.2⟩,hd⟩
end Charts

end GridGenus.Top


end
end

-- Subcomplex
section


noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000

open GridGenus.Thin GridGenus.Surface
namespace NumberDarts
variable {D : Type} [Fintype D] (r : Ribbon D) (A : Set D)
open scoped Classical

def label (d : D) : Point := ⟨(Fintype.equivFin D d).val,0,0⟩
def name (d : D) : Dart := (label d,label (r.rev d))

theorem label_inj : Injective (label (D:=D)) := by
  intro a b e
  exact (Fintype.equivFin D).injective (Fin.ext (congrArg Point.x e))

theorem name_inj : Injective (name r) :=
  fun _ _ e => label_inj (congrArg Prod.fst e)

theorem name_rev (d : D) : name r (r.rev d) = (name r d).swap := by
  simp [name,r.flip]

def selected (A : Set D) := ((Set.toFinite A).toFinset.toList).map (name r)
def reps := {d : D | d ∉ A ∧ (label d).x < (label (r.rev d)).x}
def extras := selected r (reps r A)

theorem mem (d : D) : name r d ∈ selected r A ↔ d ∈ A := by
  simp [selected,List.mem_map,name_inj r |>.eq_iff]

theorem all_names {x : Dart} (h : x ∈ selected r A) : ∃ d, d ∈ A ∧ name r d = x := by
  simpa [selected] using h

theorem nd : (selected r A).Nodup :=
  List.Nodup.map (name_inj r) (Finset.nodup_toList _)

theorem both {x : Dart} :
    x ∈ slots (extras r A) ↔ ∃ d ∈ reps r A, x = name r d ∨ x = name r (r.rev d) := by
  constructor
  · intro h
    obtain ⟨e,he,h'⟩ := List.mem_flatMap.mp h
    obtain ⟨d,hd,rfl⟩ := all_names r _ he
    exact ⟨d,hd,by simpa [name_rev] using h'⟩
  · rintro ⟨d,hd,e⟩
    exact List.mem_flatMap.mpr ⟨name r d,(mem r _ _).mpr hd,by simpa [name_rev] using e⟩

theorem ea (h : Patch.Symmetric r A) (d : D) :
    name r d ∈ slots (extras r A) ↔ d ∉ A := by
  rw [both]
  constructor
  · rintro ⟨a,ha,e|e⟩
    · exact (name_inj r e).symm ▸ ha.1
    · rw [name_inj r e,h a]
      exact ha.1
  · intro hd
    rcases lt_trichotomy (label d).x (label (r.rev d)).x with u|u|u
    · exact ⟨d,⟨hd,u⟩,.inl rfl⟩
    · exact (r.free d ((Fintype.equivFin D).injective (Fin.ext u.symm))).elim
    · exact ⟨r.rev d,⟨mt (h d).mp hd,by rwa [r.flip]⟩,.inr (by rw [r.flip])⟩

theorem unique_side (d e : D) (hd : d ∈ reps r A) (he : e ∈ reps r A)
    (en : name r d ≠ name r e) : List.Disjoint [name r d,(name r d).swap]
      [name r e,(name r e).swap] := by
  have off : d ≠ r.rev e := by
    intro eq
    have hh := hd.2
    rw [eq,r.flip] at hh
    exact not_le.mpr hh he.2.le
  have off' : r.rev d ≠ e := by
    intro eq
    exact off ((r.flip d).symm.trans (congrArg r.rev eq))
  rw [←name_rev,←name_rev]
  have hne : d ≠ e := fun z => en (congrArg _ z)
  intro x hx hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with h|h
  · exact en h
  · exact off (name_inj r h)
  · exact off' (name_inj r h)
  · exact hne (r.rev.injective (name_inj r h))
end NumberDarts


open GridGenus.Thin GridGenus.Surface
namespace NumberDarts
variable {D : Type} [Fintype D] (r : Ribbon D) (A : Set D)
open scoped Classical

def names := selected r A ++ slots (extras r A)
theorem simple (h : Patch.Symmetric r A) : (names r A).Nodup := by
  refine List.nodup_append.mpr ⟨nd r A,List.nodup_flatMap.mpr ⟨?_,?_⟩,?_⟩
  · intro e he
    obtain ⟨d,-,rfl⟩ := all_names r _ he
    rw [←name_rev]
    simp [name_inj r |>.eq_iff,Ne.symm (r.free d)]
  · refine (nd r (reps r A)).pairwise_of_forall_ne ?_
    intro a ha b hb en
    obtain ⟨d,hd,rfl⟩ := all_names r _ ha
    obtain ⟨e,he,rfl⟩ := all_names r _ hb
    exact unique_side r A d e hd he en
  · intro x hs y hu e
    subst y
    obtain ⟨d,hd,rfl⟩ := all_names r _ hs
    exact (ea r A h d).mp hu hd

theorem srev (h : Patch.Symmetric r A) : ∀ d ∈ selected r A, d.swap ∈ selected r A := by
  intro x hx
  obtain ⟨d,hd,rfl⟩ := all_names r A hx
  rw [←name_rev,mem,h]
  exact hd

def ontoLabels (h : Patch.Symmetric r A) : D ≃ Token (names r A) := by
  let g : D → Token (names r A) := fun d => ⟨name r d,by
    rw [names,List.mem_append,mem,ea r A h]
    exact em _⟩
  refine Equiv.ofBijective g ⟨fun a b e => name_inj r
    (congrArg (fun u : Token (names r A) => u.val) e),?_⟩
  intro a
  rcases List.mem_append.mp a.property with u|u
  · obtain ⟨d,-,e⟩ := all_names r _ u
    exact ⟨d,Subtype.ext e⟩
  · obtain ⟨d,-,hd|hd⟩ := (both r A).mp u
    · exact ⟨d,Subtype.ext hd.symm⟩
    · exact ⟨r.rev d,Subtype.ext hd.symm⟩

variable {E : Type} (b : E ≃ D)

def relabel : Ribbon E where
  turn := (b.trans r.turn).trans b.symm
  rev := (b.trans r.rev).trans b.symm
  flip := by intro e; simp [r.flip]
  free := by
    intro e h
    exact r.free (b e) (by simpa using congrArg b h)

omit [Fintype D] in
theorem natural : (relabel r b).intertwines r b := by
  simp [Ribbon.intertwines,relabel]

theorem encode (h : Patch.Symmetric r A) :
    ∃ f, ∃ c : Code (names r A) f, c.ribbon.intertwines r (ontoLabels r A h).symm := by
  let b := (ontoLabels r A h).symm
  obtain ⟨f,c,e⟩ := GeometryBridge.encode (relabel r b) (simple r A h) (by
    intro a
    obtain ⟨d,rfl⟩ := b.symm.surjective a
    change (b.symm (r.rev (b (b.symm d)))).val = (b.symm d).val.swap
    rw [Equiv.apply_symm_apply]
    exact name_rev r d)
  exact ⟨f,c,e.symm ▸ natural r b⟩

end NumberDarts


open GridGenus.Thin GridGenus.Surface
namespace NumberDarts
variable {D : Type} [Fintype D] (r : Ribbon D) (A : Set D)
open scoped Classical

variable [TopologicalSpace D] [DiscreteTopology D] {S : Type}
    [TopologicalSpace S] (t : Tiling r.pattern S)

omit [DiscreteTopology D] in
theorem identified (h : Patch.Symmetric r A) {f : Dart → Dart} (c : Code (names r A) f)
    (e : c.ribbon.intertwines r (ontoLabels r A h).symm) :
    Ribbon.draw (Ribbon.pull t e) (Code.retained (selected r A)) = Ribbon.draw t A := by
  let b := ontoLabels r A h
  ext s
  constructor
  · rintro ⟨a,ha,v,hv,rfl⟩
    obtain ⟨d,rfl⟩ := b.surjective a
    refine ⟨d,(mem r A d).mp ha,v,hv,?_⟩
    change t.tile ((d,true),v) = t.tile ((b.symm (b d),true),v)
    rw [Equiv.symm_apply_apply]
  · rintro ⟨d,hd,v,hv,rfl⟩
    refine ⟨b d,(mem r A d).mpr hd,v,hv,?_⟩
    change t.tile ((b.symm (b d),true),v) = t.tile ((d,true),v)
    rw [Equiv.symm_apply_apply]

omit [DiscreteTopology D] in
theorem minimum [T2Space S] [ConnectedSpace S] (h : Patch.Symmetric r A)
    (conn : IsConnected (Ribbon.draw t A)) (minim : MinimalRank (Ribbon.draw t A)) :
    Cellular (Ribbon.draw t A) := by
  obtain ⟨f,c,e⟩ := encode r A h
  exact youngs_tiled c (Ribbon.pull t e) (es:=extras r A) rfl (srev r A h)
    (identified r A t h c e).symm conn minim
end NumberDarts

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X]
    [Fintype X] [DiscreteTopology X] {p : Pattern X}

/-- The graph is a union of whole edges. Only the image set is used, so
the choice of parametrization and vertex subdivision is unrestricted. -/
def Tiling.Subcomplex (t : Tiling p S) (G : Set S) :=
  ∀ s, s ∈ G ↔ ∃ (x : X) (v : Tri), v.val 2 = 0 ∧
      t.tile (x,tip 1) ∈ G ∧ t.tile (x,v) = s

theorem Tiling.Subcomplex.normalize {G : Set S} {t : Tiling p S} (h : t.Subcomplex G)
    (four : p.FourAround) : (t.normalize four).Subcomplex G := by
  intro s
  rw [h s]
  constructor
  · rintro ⟨x,v,hv,hm,eq⟩
    obtain ⟨a,rfl⟩ := p.unpair.surjective x
    exact ⟨a,v,hv,hm,eq⟩
  · rintro ⟨a,v,hv,hm,eq⟩
    exact ⟨p.unpair a,v,hv,hm,eq⟩

theorem Ribbon.of_subcomplex {D : Type} [TopologicalSpace D] [Fintype D]
    {r : Ribbon D} {t : Tiling r.pattern S} {G : Set S} (h : t.Subcomplex G) :
    ∃ A, Patch.Symmetric r A ∧ G = Ribbon.draw t A := by
  let A := {d | t.tile ((d,true),tip 1) ∈ G}
  refine ⟨A,?_,?_⟩
  · intro d
    have a := (t.tip_eq 1 (d,true) (r.rev d,true)).mpr ((r.link_one_iff ..).mpr (.inr rfl))
    simp only [A,mem_setOf_eq,a]
  · ext s
    rw [h s]
    constructor
    · rintro ⟨⟨d,b⟩,v,hv,hm,rfl⟩
      rw [Patch.mirror t d b true (tip_other (by decide : (2:Fin 3) ≠ 1))] at hm
      exact ⟨d,hm,v,hv,Patch.mirror t d true b hv⟩
    · rintro ⟨d,hd,v,hv,rfl⟩
      exact ⟨(d,true),v,hv,hd,rfl⟩

def Compatible (G : Set S) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (_ : TopologicalSpace Y) (_ : DiscreteTopology Y)
    (q : Pattern Y), q.FourAround ∧ ∃ u : Tiling q S, u.Subcomplex G

theorem youngs_subcomplex [T2Space S] [ConnectedSpace S] {G : Set S}
    (finite : Compatible G) (conn : IsConnected G) (minim : MinimalRank G) :
    Cellular G := by
  obtain ⟨Y,fy,ty,dy,q,four,u,h⟩ := finite
  obtain ⟨A,rev,rfl⟩ := Ribbon.of_subcomplex (h.normalize four)
  exact NumberDarts.minimum _ A _ rev conn minim

end GridGenus.Top


end
end

-- SubcomplexCuts
section


noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000

open GridGenus.Thin GridGenus.Surface
variable {L K es ts us : List Dart} {f : Dart → Dart} {S : Type} [TopologicalSpace S]
  [T2Space S] (c : Code L f) (t : Tiling c.ribbon.pattern S)

open Patch

theorem cuts_omitted (hs : slots es ⊆ L) (nd : (slots es).Nodup) :
    DiskCuts (region t (active es))ᶜ := by
  have ends : t.tips 0 ⊆ (region t (active es))ᶜ := by
    rintro _ ⟨x,rfl⟩
    change t.tile (x,tip 0) ∉ _
    rw [member t (active_symmetric c es),Allowed,
      tip_other (by decide : (2:Fin 3) ≠ 0),tip_other (by decide : (1:Fin 3) ≠ 0)]
    simp
  let G := (region t (active es))ᶜ
  have eg : (region t (active es))ᶜ = G := rfl
  obtain ⟨ts,us,hp,hf,hn⟩ := cutting_nonseparating c t hs
  have ht : slots ts ⊆ L := by
    exact List.Subset.trans (show slots ts ⊆ slots es by
      intro d hd
      apply (perm_active hp).symm.subset
      simpa only [slots,List.flatMap_append,List.mem_append] using
        (show d ∈ slots ts ∨ d ∈ slots us from .inl hd)) hs
  obtain ⟨q⟩ := actual_paths c t hs nd hp eg ends
  refine ⟨_,fun s h => (q.union s).mpr (.inl h),forest_cellular c t ht hf,hn,?_,
    Token us,inferInstance,⟨q⟩⟩
  rw [compl_compl,compl_compl]
  rintro _ ⟨x,v,rfl,hv⟩
  have pos : 0 < (tip 2).val 2 := by rw [tip_val]; norm_num
  refine ⟨t.tile (x,tip 2),⟨_,_,rfl,.inl pos⟩,?_⟩
  rw [component_tip t hv]
  exact mem_connectedComponentIn ⟨_,_,rfl,.inl pos⟩

theorem cuts_tiled [ConnectedSpace S] (he : L = K ++ slots es)
    (rev : ∀ d ∈ K, d.swap ∈ K) (h : IsConnected (Ribbon.draw t (Code.retained K))) :
    DiskCuts (Ribbon.draw t (Code.retained K)) := by
  have hs : K ⊆ L := by rw [he]; exact List.subset_append_left ..
  have hn := c.valid.2.sublist (show K.Sublist L by rw [he]; exact List.sublist_append_left ..)
  have su : slots es ⊆ L := by rw [he]; exact List.subset_append_right ..
  have hc := connected_relative c t he rev h
  obtain ⟨rs,us,p,len,hr⟩ := rooted_forest c.valid hs hn su hc
  obtain ⟨ts,u,order⟩ := order_by_tips c.valid hs hn hr len.le
  have hp := p.trans (u.append_right us)
  have reach : Surface.conn L K f ts := by
    intro P old stable edges
    exact hr P old stable (fun d hd => edges d (u.subset hd))
  have perm : L.Perm ((K ++ slots ts) ++ slots us) := by
    have pp := perm_active hp
    rw [slots_cat] at pp
    rw [he,List.append_assoc]
    exact pp.append_left _
  refine strip_forest c t cuts_stable rev (List.Subset.trans (List.subset_append_left ..) perm.symm.subset) order ?_
  rw [← recovered_graph c t he hp reach]
  exact cuts_omitted c t (List.Subset.trans (List.subset_append_right ..) perm.symm.subset)
    (List.nodup_append.mp (perm.nodup_iff.mp c.valid.2)).2.1

theorem cuts_subcomplex [ConnectedSpace S] {G : Set S}
    (compatible : Compatible G) (conn : IsConnected G) : DiskCuts G := by
  obtain ⟨Y,fy,ty,dy,q,four,u,h⟩ := compatible
  obtain ⟨A,rev,rfl⟩ := Ribbon.of_subcomplex (h.normalize four)
  let r := four.ribbon
  obtain ⟨f,c,e⟩ := NumberDarts.encode r A rev
  rw [← NumberDarts.identified r A (u.normalize four) rev c e] at conn ⊢
  exact cuts_tiled c (Ribbon.pull (u.normalize four) e) (es:=NumberDarts.extras r A)
      rfl (NumberDarts.srev r A rev) conn

end GridGenus.Top


end
end

-- SphereCheck
section

/-!
Independent genus-zero check. The two sides of the square bigon identify
each boundary point (x,y) with (y,x). At fixed s=(x+y)/2, traverse a square
of radius 1-|s| exactly once. The resulting double cone is explicitly
homeomorphic by radial projection to the usual round unit sphere in R^3.
-/
noncomputable section
namespace GridGenus.Top.Polygon
open Set Function Topology
set_option autoImplicit false
set_option maxHeartbeats 1300000

abbrev RoundSphere := {z : ℝ × Plane // z.1^2 + z.2.1^2 + z.2.2^2 = 1}

namespace Bigon
private def clamp (a b : ℝ) := min 1 (max (-1) (max a b))
private def outline (t : ℝ) := (clamp (3-t) (t-7),clamp (1-t) (t-5))

private theorem high {a b : ℝ} (h : 1 ≤ a ∨ 1 ≤ b) : clamp a b = 1 :=
  min_eq_left (le_max_iff.mpr (.inr (le_max_iff.mpr h)))

private theorem low {a b : ℝ} (ha : a ≤ -1) (hb : b ≤ -1) : clamp a b = -1 := by
  unfold clamp
  rw [max_eq_left (max_le ha hb),min_eq_right (by norm_num)]

private theorem front {a b : ℝ} (ha : -1 ≤ a) (ha' : a ≤ 1) (hb : b ≤ a) :
    clamp a b = a := by
  unfold clamp
  rw [max_eq_left hb,max_eq_right ha,min_eq_right ha']

private theorem back {a b : ℝ} (hb : -1 ≤ b) (hb' : b ≤ 1) (ha : a ≤ b) :
    clamp a b = b := by
  unfold clamp
  rw [max_eq_right ha,max_eq_right hb,min_eq_right hb']

private theorem calc_arc (i : ℕ) (hi : i < 4) (u : unitInterval) :
    (arc 2 i u).val = outline (2*((i:ℝ)+u.val)) := by
  let t := 8*((↑(i%4):ℝ)*1 + u.val) / (↑(4:ℕ):ℝ)
  change (clamp (3*1-t) (t-7*1),clamp (1-t) (t-5*1)) = _
  have h : t = 2*((i:ℝ)+u.val) := by
    unfold t
    rw [Nat.mod_eq_of_lt hi]
    norm_num
    ring
  simp only [h,mul_one,outline]

private theorem arc0 (u : unitInterval) :
    (arc 2 0 u).val = (1,1-2*u.val) := by
  have lo := u.property.1
  have hi := u.property.2
  rw [calc_arc _ (by decide),Nat.cast_zero,zero_add,outline]
  exact Prod.ext (high (.inl (by linarith))) (front (by linarith) (by linarith) (by linarith))

private theorem arc1 (u : unitInterval) :
    (arc 2 1 u).val = (1-2*u.val,-1) := by
  have lo := u.property.1
  have hi := u.property.2
  rw [calc_arc _ (by decide),Nat.cast_one,outline]
  apply Prod.ext
  · exact (front (by linarith) (by linarith) (by linarith)).trans (by dsimp;ring)
  · exact low (by linarith) (by linarith)

private theorem arc2 (u : unitInterval) :
    (arc 2 2 u).val = (-1,2*u.val-1) := by
  have lo := u.property.1
  have hi := u.property.2
  rw [calc_arc _ (by decide),outline]
  norm_num
  constructor
  · exact low (by linarith) (by linarith)
  · exact (back (by linarith) (by linarith) (by linarith)).trans (by ring)

private theorem arc3 (u : unitInterval) :
    (arc 2 3 u).val = (2*u.val-1,1) := by
  have lo := u.property.1
  have hi := u.property.2
  rw [calc_arc _ (by decide),outline]
  norm_num
  constructor
  · exact (back (by linarith) (by linarith) (by linarith)).trans (by ring)
  · exact high (.inr (by linarith))

def ht (z : Disk) : ℝ := (z.val.1 + z.val.2)/2
def rad (z : Disk) : ℝ := 1 - |ht z|
def arg (z : Disk) : ℝ := (z.val.1 - z.val.2 + 2*rad z)/4

private theorem bounds (z : Disk) :
    0 ≤ rad z ∧ 0 ≤ arg z ∧ arg z ≤ rad z := by
  have hh := z.property
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le,abs_le] at hh
  unfold arg rad ht
  rcases le_total 0 ((z.val.1+z.val.2)/2) with h|h
  · rw [abs_of_nonneg h];exact ⟨by linarith,by linarith,by linarith⟩
  · rw [abs_of_nonpos h];exact ⟨by linarith,by linarith,by linarith⟩

private theorem unique {a b : Disk} (s : ht a = ht b) (u : arg a = arg b) : a=b := by
  have e : rad a = rad b := by rw [rad,rad,s]
  unfold ht at s
  unfold arg at u
  exact Subtype.ext (Prod.ext (by linarith) (by linarith))

def Across (a b : Disk) := ht a = ht b ∧ arg a = rad a ∧ arg b = 0

private theorem paired_arcs {a b : Disk} (h : (standard 0).pair a b) :
    Across a b ∨ Across b a := by
  obtain ⟨i,u,rfl,rfl⟩ := h
  have hu := u.property.2
  have small : i.val = 0 ∨ i.val = 1 := by have hh : i.val < 2 := i.isLt;omega
  rcases small with e|e
  · have eq : i = ⟨0,by decide⟩ := Fin.ext e
    subst i
    change Across (arc 2 0 u) (arc 2 3 (unitInterval.symm u)) ∨ _
    left
    unfold Across arg rad ht
    rw [arc0,arc3,unitInterval.coe_symm_eq]
    dsimp
    rw [abs_of_nonneg (by linarith : 0 ≤ (1+(1-2*u.val))/2),
      abs_of_nonneg (by linarith : 0 ≤ (2*(1-u.val)-1+1)/2)]
    exact ⟨by ring,by ring,by ring⟩
  · have eq : i = ⟨1,by decide⟩ := Fin.ext e
    subst i
    right
    change Across (arc 2 1 (unitInterval.symm u)) (arc 2 2 u)
    unfold Across arg rad ht
    rw [arc1,arc2,unitInterval.coe_symm_eq]
    dsimp
    rw [abs_of_nonpos (by linarith : (1-2*(1-u.val)+ -1)/2 ≤ 0),
      abs_of_nonpos (by linarith : (-1+(2*u.val-1))/2 ≤ 0)]
    exact ⟨by ring,by ring,by ring⟩


private theorem across_pair {a b : Disk} (h : Across a b) :
    Relation.EqvGen (standard 0).pair a b := by
  obtain ⟨same,ha,hb⟩ := h
  have pos := (bounds a).1
  have eq : rad b = rad a := by rw [rad,rad,same]
  unfold arg at ha hb
  rcases le_total 0 (ht a) with side | side
  · have r : rad a = 1-ht a := by rw [rad,abs_of_nonneg side]
    let u : unitInterval := ⟨1-ht a,by constructor <;> linarith⟩
    refine .rel _ _ ⟨⟨0,by decide⟩,u,?_,?_⟩
    · change a = arc 2 0 u
      apply Subtype.ext
      rw [arc0]
      dsimp only [u]
      unfold ht at *
      exact Prod.ext (by linarith) (by linarith)
    · change b = arc 2 3 (unitInterval.symm u)
      apply Subtype.ext
      rw [arc3,unitInterval.coe_symm_eq]
      dsimp only [u]
      unfold ht at *
      exact Prod.ext (by linarith) (by linarith)
  · have r : rad a = 1+ht a := by rw [rad,abs_of_nonpos side];ring
    let u : unitInterval := ⟨1+ht a,by constructor <;> linarith⟩
    refine .symm _ _ (.rel _ _ ⟨⟨1,by decide⟩,u,?_,?_⟩)
    · change b = arc 2 2 u
      apply Subtype.ext
      rw [arc2]
      dsimp only [u]
      unfold ht at *
      exact Prod.ext (by linarith) (by linarith)
    · change a = arc 2 1 (unitInterval.symm u)
      apply Subtype.ext
      rw [arc1,unitInterval.coe_symm_eq]
      dsimp only [u]
      unfold ht at *
      exact Prod.ext (by linarith) (by linarith)

abbrev Cone := {z : ℝ × Plane // |z.1| + ‖z.2‖ = 1}

def wrap (z : Disk) : Cone :=
  ⟨(ht z,ray 1 0 (rad z) (arg z)),by
    obtain ⟨hr,hl,hu⟩ := bounds z
    change |ht z| + ‖ray 1 0 (rad z) (arg z)‖ = 1
    rw [ray_norm (by decide) 0 hr hl hu,rad]
    ring⟩

theorem wrap_cont : Continuous wrap := by
  have ch : Continuous ht := by unfold ht;fun_prop
  have cr : Continuous rad := continuous_const.sub ch.abs
  have ca : Continuous arg := by unfold arg rad ht;fun_prop
  exact (ch.prodMk ((ray_cont 1 0).comp (cr.prodMk ca))).subtype_mk _

private theorem across_wrap {a b : Disk} (h : Across a b) : wrap a = wrap b := by
  obtain ⟨s,u,v⟩ := h
  have r : rad b = rad a := by rw [rad,rad,s]
  apply Subtype.ext
  refine Prod.ext s ?_
  change ray 1 0 (rad a) (arg a) = ray 1 0 (rad b) (arg b)
  rw [r,u,v]
  rcases (bounds a).1.eq_or_lt with eq | pos
  · rw [← eq]
  exact (ray_eq (by decide : 0 < 1) (by decide : 0 < 1) (by decide : 0 < 1)
    pos pos.le le_rfl le_rfl pos.le).mpr (.inr (.inl ⟨rfl,rfl,rfl⟩))

theorem wrap_iff (a b : Disk) :
    wrap a = wrap b ↔ Relation.EqvGen (standard 0).pair a b := by
  constructor
  · intro e
    have s : ht a = ht b := congrArg (fun x : Cone => x.val.1) e
    have r : rad b = rad a := by rw [rad,rad,s]
    have he : ray 1 0 (rad a) (arg a) = ray 1 0 (rad b) (arg b) :=
      congrArg (fun x : Cone => x.val.2) e
    rw [r] at he
    obtain ⟨hr,ha,ha'⟩ := bounds a
    obtain ⟨_,hb,hb'⟩ := bounds b
    rcases hr.eq_or_lt with eq | pos
    · have same := unique s (by linarith)
      subst b;exact .refl _
    rcases (ray_eq (by decide : 0 < 1) (by decide : 0 < 1) (by decide : 0 < 1)
      pos ha ha' hb (hb'.trans_eq r)).mp he with ⟨_,h⟩|⟨u,v,_⟩|⟨u,v,_⟩
    · have same := unique s h
      subst b;exact .refl _
    · exact across_pair ⟨s,u,v⟩
    · exact .symm _ _ (across_pair ⟨s.symm,u.trans r.symm,v⟩)
  · intro h
    induction h with
    | rel a b e => exact (paired_arcs e).elim across_wrap (fun h' => (across_wrap h').symm)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

theorem wrap_onto : Surjective wrap := by
  rintro ⟨⟨s,v⟩,hv⟩
  change |s| + ‖v‖ = 1 at hv
  obtain ⟨i,hi,t,ht₀,ht',he⟩ := ray_cover (by decide : 0 < 1) v
  obtain rfl : i = 0 := by omega
  let z : Disk := ⟨(s+2*t-‖v‖,s-2*t+‖v‖),by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le,abs_le]
    dsimp only
    have h₁ := le_abs_self s
    have h₂ := neg_le_abs s
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩⟩
  have h : ht z = s := by unfold ht;dsimp only [z];ring
  have r : rad z = ‖v‖ := by rw [rad,h];linarith
  have a : arg z = t := by rw [arg,r];dsimp only [z];ring
  refine ⟨z,Subtype.ext (Prod.ext h ?_)⟩
  change ray 1 0 (rad z) (arg z) = v
  rwa [r,a]

def unwrap : Surface 0 → Cone :=
  Quotient.lift wrap (fun _ _ h => (wrap_iff _ _).mpr h)

theorem unwrap_bijective : Bijective unwrap := by
  constructor
  · intro x y
    obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
    obtain ⟨b,rfl⟩ := Quotient.mk_surjective y
    exact fun e => Quotient.sound ((wrap_iff a b).mp e)
  · intro z
    obtain ⟨a,rfl⟩ := wrap_onto z
    exact ⟨Quotient.mk _ a,rfl⟩

def coneHomeo : Surface 0 ≃ₜ Cone :=
  Continuous.homeoOfEquivCompactToT2
    (f:=Equiv.ofBijective unwrap unwrap_bijective)
    (show Continuous unwrap from
      (isQuotientMap_quotient_mk' (s:=Relation.EqvGen.setoid (standard 0).pair)).continuous_iff.mpr
        wrap_cont)


def gauge (x : ℝ × Plane) : ℝ := |x.1| + ‖x.2‖
def euclid (x : ℝ × Plane) : ℝ := Real.sqrt (x.1^2 + x.2.1^2 + x.2.2^2)

private theorem gauge_cont : Continuous gauge := continuous_fst.abs.add continuous_snd.norm
private theorem euclid_cont : Continuous euclid :=
  (((continuous_fst.pow 2).add (continuous_snd.fst.pow 2)).add (continuous_snd.snd.pow 2)).sqrt

private theorem gauge_scale {c : ℝ} (hc : 0 ≤ c) (x : ℝ × Plane) :
    gauge (c • x) = c * gauge x := by
  unfold gauge
  rw [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,abs_mul,abs_of_nonneg hc,
    norm_smul,Real.norm_of_nonneg hc,mul_add]

private theorem euclid_scale {c : ℝ} (hc : 0 ≤ c) (x : ℝ × Plane) :
    euclid (c • x) = c * euclid x := by
  simp only [euclid,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  rw [show (c*x.1)^2 + (c*x.2.1)^2 + (c*x.2.2)^2 =
    c^2 * (x.1^2 + x.2.1^2 + x.2.2^2) by ring,Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc]

private theorem gauge_pos (x : RoundSphere) : 0 < gauge x.val := by
  have hx := x.property
  by_contra! he
  unfold gauge at he
  have h₁ := abs_nonneg x.val.1
  have h₂ := norm_nonneg x.val.2
  have y : x.val.1 = 0 := abs_eq_zero.mp (by linarith)
  have z : x.val.2 = 0 := norm_eq_zero.mp (by linarith)
  simp [y,z] at hx

private theorem euclid_pos (x : Cone) : 0 < euclid x.val := by
  apply Real.sqrt_pos.mpr
  have hx := x.property
  by_contra! he
  have s := sq_nonneg x.val.1
  have t := sq_nonneg x.val.2.1
  have u := sq_nonneg x.val.2.2
  have a : x.val.1=0 := sq_eq_zero_iff.mp (by linarith)
  have b : x.val.2.1=0 := sq_eq_zero_iff.mp (by linarith)
  have c : x.val.2.2=0 := sq_eq_zero_iff.mp (by linarith)
  have z : x.val.2 = 0 := Prod.ext b c
  simp [a,z] at hx

def toSphere (x : Cone) : RoundSphere :=
  ⟨(euclid x.val)⁻¹ • x.val,by
    apply Real.sqrt_eq_one.mp
    change euclid ((euclid x.val)⁻¹ • x.val) = 1
    rw [euclid_scale (inv_nonneg.mpr (euclid_pos x).le),inv_mul_cancel₀ (euclid_pos x).ne']⟩

def fromSphere (x : RoundSphere) : Cone :=
  ⟨(gauge x.val)⁻¹ • x.val,by
    change gauge ((gauge x.val)⁻¹ • x.val) = 1
    rw [gauge_scale (inv_nonneg.mpr (gauge_pos x).le),inv_mul_cancel₀ (gauge_pos x).ne']⟩

def radial : Cone ≃ₜ RoundSphere where
  toFun := toSphere
  invFun := fromSphere
  left_inv := by
    intro x
    apply Subtype.ext
    change (gauge ((euclid x.val)⁻¹ • x.val))⁻¹ • ((euclid x.val)⁻¹ • x.val) = x.val
    rw [gauge_scale (inv_nonneg.mpr (euclid_pos x).le),show gauge x.val=1 from x.property,
      mul_one,inv_inv,smul_smul,mul_inv_cancel₀ (euclid_pos x).ne',one_smul]
  right_inv := by
    intro x
    apply Subtype.ext
    change (euclid ((gauge x.val)⁻¹ • x.val))⁻¹ • ((gauge x.val)⁻¹ • x.val) = x.val
    rw [euclid_scale (inv_nonneg.mpr (gauge_pos x).le),
      show euclid x.val=1 from Real.sqrt_eq_one.mpr x.property,
      mul_one,inv_inv,smul_smul,mul_inv_cancel₀ (gauge_pos x).ne',one_smul]
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    exact ((euclid_cont.comp continuous_subtype_val).inv₀
      (fun x => (euclid_pos x).ne')).smul continuous_subtype_val
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    exact ((gauge_cont.comp continuous_subtype_val).inv₀
      (fun x => (gauge_pos x).ne')).smul continuous_subtype_val

end Bigon

/-- The classical zero-genus polygon quotient is the ordinary unit sphere
    in R^3, with its subspace topology, without invoking surface classification. -/
def sphereHomeo : Surface 0 ≃ₜ RoundSphere := Bigon.coneHomeo.trans Bigon.radial

theorem roundSphere_genus : HasGenus RoundSphere 0 := ⟨sphereHomeo.symm⟩

theorem roundSphere_iff (g : ℕ) : HasGenus RoundSphere g ↔ g = 0 :=
  ⟨fun h => genus_unique h roundSphere_genus, fun e => e.symm ▸ roundSphere_genus⟩

#print axioms sphereHomeo
#print axioms roundSphere_genus
#print axioms roundSphere_iff
end GridGenus.Top.Polygon
end

end

-- Bridge
section





noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000

open GridGenus.Thin GridGenus.Surface NumberDarts
variable {S : Type} [TopologicalSpace S]

/-- This is intrinsic to the topology of S. No cell counts enter. -/
def periodGenus (S : Type) [TopologicalSpace S] : ℕ := finrank ℝ (Periods.H S) / 2

theorem OrientableSurface.rank_even (h : OrientableSurface S) :
    finrank ℝ (Periods.H S) = 2 * periodGenus S := by
  obtain ⟨surf,X,fx,tx,dx,p,four,t,_⟩ := h
  letI := surf.1
  letI := surf.2.2.1
  let r := four.ribbon
  obtain ⟨f,c,e⟩ := encode r ∅ (by intro; rfl)
  let u := Ribbon.pull (t.normalize four) e
  obtain ⟨z,-⟩ := u.onto (Classical.arbitrary S)
  haveI : Nonempty (Token (names r ∅) × Bool) := ⟨z.1⟩
  have count := Periods.euler_periods u u.chambers_of_preconnected c.ribbon.fourAround
  rw [c.count_deficit,eulerDeficit] at count
  have eq : names r ∅ = slots (extras r ∅) := by
    have a : selected r ∅ = [] := by simp [selected]
    rw [names,a,List.nil_append]
  have sub : slots (extras r ∅) ⊆ names r ∅ := by rw [eq]; exact List.Subset.refl _
  have nd : (slots (extras r ∅)).Nodup := eq ▸ c.valid.2
  have par := turn_parity c.valid sub nd
  have agree : ∀ x ∈ names r ∅, turn f (extras r ∅) x = facePerm f x := by
    rw [eq]
    exact fun x hx => turn_on nd hx
  rw [cycles_agree (turn_valid c.valid sub) agree] at par
  have len := congrArg List.length eq
  rw [slots_length] at len
  unfold periodGenus
  omega

theorem period_euler [T2Space S] [ConnectedSpace S] {X : Type}
    [TopologicalSpace X] [Fintype X] [DiscreteTopology X] {p : Pattern X}
    (t : Tiling p S) (four : p.FourAround) (k : ℕ) :
    t.eulerEquation k ↔ k = periodGenus S := by
  obtain ⟨z,-⟩ := t.onto (Classical.arbitrary S)
  letI : Nonempty X := ⟨z.1⟩
  obtain ⟨surf,o⟩ := t.surface t.chambers_of_preconnected
  have h : OrientableSurface S := ⟨surf,X,inferInstance,inferInstance,inferInstance,p,four,t,o⟩
  have e := h.rank_even
  rw [Tiling.euler_iff,Periods.euler_periods t t.chambers_of_preconnected four]
  omega

theorem Polygon.HasGenus.period [T2Space S] {g : ℕ} (h : Polygon.HasGenus S g) :
    periodGenus S = g := by
  unfold periodGenus
  rw [h.rank]
  omega


open Skeleton
variable {S : Type} [TopologicalSpace S] {G : Set S} {g : ℕ}

/-- Arbitrary continuous embeddings of G, with no tiling required to
respect any of the competing maps. -/
def PeriodMinimum (G : Set S) : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y], OrientableSurface Y →
    ∀ f : ↥G → Y, IsEmbedding f → periodGenus S ≤ periodGenus Y

theorem PeriodMinimum.iff_rank (h : OrientableSurface S) :
    PeriodMinimum G ↔ MinimalRank G := by
  have lhs := h.rank_even
  constructor
  · intro minimal Y ty u f hf
    rw [lhs,u.rank_even]
    exact Nat.mul_le_mul_left _ (minimal u f hf)
  · intro minimal Y ty u f hf
    have b := minimal u f hf
    rw [lhs,u.rank_even] at b
    omega

theorem compatible_orientable [T2Space S] [ConnectedSpace S] (comp : Compatible G) :
    OrientableSurface S := by
  obtain ⟨X,fx,tx,dx,p,four,t,h⟩ := comp
  obtain ⟨z,-⟩ := t.onto (Classical.arbitrary S)
  letI : Nonempty X := ⟨z.1⟩
  obtain ⟨surf,o⟩ := t.surface t.chambers_of_preconnected
  exact ⟨surf,_,fx,tx,dx,p,four,t,o⟩

theorem youngs_period [T2Space S] [ConnectedSpace S] (comp : Compatible G)
    (conn : IsConnected G) (minimal : PeriodMinimum G) : Cellular G :=
  youngs_subcomplex comp conn ((PeriodMinimum.iff_rank (compatible_orientable comp)).mp minimal)


open Skeleton
variable {S : Type} [TopologicalSpace S] {G : Set S} {g : ℕ}

/-- Connected graphs with at least one edge can be presented as a finite
family of half intervals glued at the two ends. The embedding is an
arbitrary map on the quotient. -/
def FiniteGraphImage (G : Set S) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (_ : TopologicalSpace D) (_ : DiscreteTopology D)
    (R : D → D → Prop) (rev : D → D), Equivalence R ∧ Involutive rev ∧
    (∀ d, rev d ≠ d) ∧ ∃ f : Space R rev → S, IsEmbedding f ∧ range f = G

/-- Finite arcs in actual surface charts. Each arc is parametrized on
a closed interval and meets the others only at endpoints. -/
def ArcNetwork (G : Set S) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (a : I → unitInterval → S),
    G = ⋃ i, range (a i) ∧ (∀ i, IsEmbedding (a i)) ∧
    (∀ i j u v, Patch.Interior u → a i u = a j v → i = j ∧ u = v) ∧
    ∃ U : I → Set S, (∀ i, IsOpen (U i) ∧ range (a i) ⊆ U i ∧
      ∃ c : OpenPartialHomeomorph S Plane, U i ⊆ c.source) ∧
      ∀ i j, Disjoint (range (a i)) (range (a j)) → Disjoint (U i) (U j)

theorem FiniteGraphImage.arcs [T2Space S] [ChartedSpace Plane S]
    (fg : FiniteGraphImage G) : ArcNetwork G := by
  obtain ⟨D,d,t,w,R,rev,_,_,_,f,hf,rfl⟩ := fg
  obtain ⟨n,-,eq,em,meet,nb⟩ := Charts.chart_subdivision f hf
  exact ⟨D × Fin n,inferInstance,Charts.piece f,eq,em,meet,nb⟩

theorem graph_in_charts [T2Space S] (hg : Polygon.HasGenus S g)
    (fg : FiniteGraphImage G) : ArcNetwork G := by
  obtain ⟨_,_,_,surf⟩ := hg.tiled
  obtain ⟨c⟩ := surf.2.2.2.2
  exact fg.arcs

/-- Minimality measured against every continuous embedding in every
surface of standard polygon genus k. No condition on the image in Y. -/
def ClassicalMinimum (G : Set S) (g : ℕ) : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] {k : ℕ},
    Polygon.HasGenus Y k → ∀ f : ↥G → Y, IsEmbedding f → g ≤ k

/-- Remaining relative triangulation problem, separately stated as
a proposition. A finite cover by charts alone does not assert this. -/
def RelativeTriangulation : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] {k : ℕ},
    Polygon.HasGenus Y k → ∀ A : Set Y, IsConnected A → ArcNetwork A → Compatible A

/-- The existence part of oriented surface classification for signed
finite triangulations, separate from uniqueness and numerical invariance. -/
def PolygonClassification : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y], OrientableSurface Y → ∃ k, Polygon.HasGenus Y k

theorem minimum_iff [T2Space S] (classify : PolygonClassification)
    (hg : Polygon.HasGenus S g) : MinimalRank G ↔ ClassicalMinimum G g := by
  constructor
  · exact fun h _ _ _ _ hy m hm => h.compare hg hy m hm
  · intro h Y ty surf m hm
    letI := surf.1.1
    obtain ⟨k,hk⟩ := classify surf
    rw [hg.rank,hk.rank]
    exact Nat.mul_le_mul_left _ (h hk m hm)

theorem finite_youngs [T2Space S] (hg : Polygon.HasGenus S g) (conn : IsConnected G)
    (comp : Compatible G) (minim : MinimalRank G) : Cellular G ∧ DiskCuts G := by
  obtain ⟨_,_,_,surf⟩ := hg.tiled
  letI := surf.2.2.1
  exact ⟨youngs_subcomplex comp conn minim,cuts_subcomplex comp conn⟩

theorem finite_sphere {G : Set Polygon.RoundSphere} (conn : IsConnected G)
    (comp : Compatible G) : Cellular G :=
  (finite_youngs Polygon.roundSphere_genus conn comp (by
    intro Y ty surf f hf
    rw [Polygon.roundSphere_genus.rank]
    exact Nat.zero_le _)).1


open Skeleton
variable {S : Type} [TopologicalSpace S] {G : Set S} {g : ℕ}

/-- Target with the ordinary topological quantifiers, with no tiling
data and no additional restrictions on the continuous embedding. -/
def YoungsStatement : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] {k : ℕ},
    Polygon.HasGenus Y k → ∀ A : Set Y, IsConnected A →
      FiniteGraphImage A → ClassicalMinimum A k → Cellular A

theorem relative_cuts [T2Space S] (triangulate : RelativeTriangulation)
    (hg : Polygon.HasGenus S g) (conn : IsConnected G) (fg : FiniteGraphImage G) :
    Compatible G ∧ DiskCuts G := by
  have h := triangulate hg G conn (graph_in_charts hg fg)
  obtain ⟨_,_,_,surf⟩ := hg.tiled
  letI := surf.2.2.1
  exact ⟨h,cuts_subcomplex h conn⟩

theorem youngs_reduction (triangulate : RelativeTriangulation)
    (classify : PolygonClassification) : YoungsStatement := by
  intro Y ty hy k hk A conn fg minimal
  have h := (relative_cuts triangulate hk conn fg).1
  exact (finite_youngs hk conn h ((minimum_iff classify hk).mpr minimal)).1

/-- A noncellular compatible embedding has an actual strictly lower
rank competitor. -/
theorem lower_embedding [T2Space S] [ConnectedSpace S] (conn : IsConnected G)
    (comp : Compatible G) (bad : ¬Cellular G) :
    ∃ (Y : Type) (_ : TopologicalSpace Y), OrientableSurface Y ∧
      ∃ f : ↥G → Y, IsEmbedding f ∧
        finrank ℝ (Periods.H Y) < finrank ℝ (Periods.H S) := by
  have h : ¬ MinimalRank G := fun min => bad (youngs_subcomplex comp conn min)
  unfold MinimalRank at h
  push Not at h
  exact h

end GridGenus.Top


end
end

-- AllGraphs
section


noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Puncture
open Polygon
abbrev V := ℝ × Plane
def north : RoundSphere := ⟨(1,0,0),by norm_num⟩
def len (u : V) := u.1^2 + u.2.1^2 + u.2.2^2
def dot (u v : V) := u.1*v.1 + u.2.1*v.2.1 + u.2.2*v.2.2

theorem polar (x w : V) (s : ℝ) :
    len (x - s • w) = len x - 2*s*dot w x + s^2*len w := by
  simp [dot,len]
  ring

theorem dot_sub (x w : V) (s : ℝ) :
    dot w (x - s • w) = dot w x - s*len w := by
  simp [dot,len]
  ring

def project (w x : V) := 2*dot w x / len w
def reflect (w x : V) := x - project w x • w

theorem len_pos (w : V) (h : w ≠ 0) : 0 < len w := by
  by_contra! hh
  apply h
  unfold len at hh
  have a : w.1 = 0 := by nlinarith [sq_nonneg w.2.1,sq_nonneg w.2.2]
  have b : w.2.1 = 0 := by nlinarith [sq_nonneg w.1,sq_nonneg w.2.2]
  have c : w.2.2 = 0 := by nlinarith [sq_nonneg w.1,sq_nonneg w.2.1]
  exact Prod.ext a (Prod.ext b c)

theorem preserve (w x : V) (hw : w ≠ 0) : len (reflect w x) = len x := by
  rw [reflect,polar,project]
  have ne := (len_pos w hw).ne'
  field_simp
  ring

theorem twice (w x : V) (hw : w ≠ 0) : reflect w (reflect w x) = x := by
  have eq : project w (reflect w x) = - project w x := by
    rw [reflect,project,dot_sub,project,div_mul_cancel₀ _ (len_pos w hw).ne']
    ring
  rw [reflect,eq,reflect,neg_smul]
  abel

def mirror (w : V) (hw : w ≠ 0) : RoundSphere ≃ₜ RoundSphere := by
  let b : RoundSphere → RoundSphere := fun x => ⟨reflect w x.val,
    (preserve w _ hw).trans x.property⟩
  have c : Continuous b := by
    apply Continuous.subtype_mk
    unfold reflect project dot
    fun_prop
  have inv : Involutive b := fun x => Subtype.ext (twice w _ hw)
  exact ⟨⟨b,b,inv,inv⟩,c,c⟩

theorem rotate (p : RoundSphere) : ∃ e : RoundSphere ≃ₜ RoundSphere, e p = north := by
  by_cases h : p = north
  · exact ⟨Homeomorph.refl _,h⟩
  let w := p.val-north.val
  have hw : w ≠ 0 := fun he => h (Subtype.ext (sub_eq_zero.mp he))
  have eq : 2 * dot w p.val = len w := by
    simp [w,north,dot,len]
    nlinarith [p.property]
  refine ⟨mirror w hw,Subtype.ext ?_⟩
  change reflect w p.val = north.val
  rw [reflect,project,eq,div_self (len_pos _ hw).ne',one_smul]
  exact sub_sub_cancel _ _
end Puncture


namespace Puncture
open Polygon

abbrev Away := {x : RoundSphere // x ≠ north}

theorem den (x : Away) : 1 - x.val.val.1 ≠ 0 := by
  intro h
  have a := x.val.property
  have ha := (sub_eq_zero.mp h).symm
  rw [ha] at a
  have hb : x.val.val.2.1 = 0 := by nlinarith [sq_nonneg x.val.val.2.2]
  have hc : x.val.val.2.2 = 0 := by nlinarith [sq_nonneg x.val.val.2.1]
  exact x.property (Subtype.ext (Prod.ext ha (Prod.ext hb hc)))

def proj (x : Away) : Plane :=
  (x.val.val.2.1 / (1-x.val.val.1), x.val.val.2.2 / (1-x.val.val.1))

def scale (u : Plane) := 2 / (1 + u.1^2 + u.2^2)

theorem scale_pos (u : Plane) : 0 < scale u := by
  unfold scale
  positivity

def back (u : Plane) : Away := by
  refine ⟨⟨(1-scale u,scale u*u.1,scale u*u.2),?_⟩,?_⟩
  · change (1-scale u)^2 + (scale u*u.1)^2 + (scale u*u.2)^2 = 1
    unfold scale
    have p : 0 < 1 + u.1^2 + u.2^2 := by positivity
    field_simp
    ring
  · intro e
    have h : 1-scale u = 1 := congrArg (fun z : RoundSphere => z.val.1) e
    linarith [scale_pos u]

theorem scale_proj (x : Away) : scale (proj x) = 1-x.val.val.1 := by
  have h : 1 + (proj x).1^2 + (proj x).2^2 = 2 / (1-x.val.val.1) := by
    unfold proj
    dsimp only
    have ne := den x
    field_simp
    nlinarith [x.val.property]
  rw [scale,h,div_div_eq_mul_div]
  ring

def stereo : Away ≃ₜ Plane where
  toFun := proj
  invFun := back
  left_inv := by
    intro x
    apply Subtype.ext
    apply Subtype.ext
    change (1-scale (proj x),scale (proj x)*(proj x).1,scale (proj x)*(proj x).2) = x.val.val
    rw [scale_proj,sub_sub_cancel]
    exact Prod.ext rfl (Prod.ext (mul_div_cancel₀ _ (den x)) (mul_div_cancel₀ _ (den x)))
  right_inv := by
    intro u
    change (scale u*u.1/(1-(1-scale u)),scale u*u.2/(1-(1-scale u))) = u
    rw [sub_sub_cancel,mul_div_cancel_left₀ _ (scale_pos u).ne',
      mul_div_cancel_left₀ _ (scale_pos u).ne']
  continuous_toFun := by unfold proj; fun_prop (disch := exact den)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have p : Continuous scale := by unfold scale;fun_prop (disch := intro u; positivity)
    exact (continuous_const.sub p).prodMk ((p.mul continuous_fst).prodMk (p.mul continuous_snd))
end Puncture


namespace Puncture
open Polygon

variable {S : Type} [TopologicalSpace S]

theorem puncture (hg : HasGenus S 0) (x : S) : Nonempty (↥({x}ᶜ : Set S) ≃ₜ roundDisk) := by
  obtain ⟨f⟩ := hg
  let a := f.trans sphereHomeo
  obtain ⟨b,hb⟩ := rotate (a x)
  let e := a.trans b
  have hx : e x = north := hb
  have off (z : S) : z ∈ ({x}ᶜ : Set S) ↔ e z ≠ north := by
    rw [←hx]
    exact not_congr (e.injective.eq_iff.symm)
  let q : ↥({x}ᶜ : Set S) ≃ₜ Away := e.subtype off
  exact ⟨q.trans (stereo.trans roundDiskHomeo.symm)⟩

theorem cellular_point [T2Space S] (hg : HasGenus S 0) (x : S) :
    Cellular ({x} : Set S) := by
  obtain ⟨e⟩ := puncture hg x
  have h : IsPreconnected ({x}ᶜ : Set S) := by
    rw [isPreconnected_iff_preconnectedSpace]
    constructor
    haveI := isPreconnected_iff_preconnectedSpace.mp preconnected_disk
    let u := (e.trans diskToRound.symm).symm
    rw [← u.surjective.range_eq]
    exact isPreconnected_range u.continuous
  intro z hz
  have eq := Subset.antisymm (connectedComponentIn_subset _ _)
    (h.subset_connectedComponentIn hz (Subset.refl _))
  rw [eq]
  exact ⟨isClosed_singleton.isOpen_compl,⟨e⟩⟩

theorem youngs_singleton [T2Space S] {k : ℕ} (h : HasGenus S k) (x : S)
    (minimal : ClassicalMinimum {x} k) : k = 0 ∧ Cellular ({x} : Set S) := by
  let f : ↥({x} : Set S) → RoundSphere := fun _ => north
  have hf : IsEmbedding f := (continuous_const.isClosedEmbedding
    (f:=f) (fun a b _ => Subsingleton.elim a b)).isEmbedding
  have eq := Nat.eq_zero_of_le_zero (minimal roundSphere_genus f hf)
  subst k
  exact ⟨rfl,cellular_point h x⟩
end Puncture


variable {S : Type} [TopologicalSpace S] {G : Set S}

theorem DiskCuts.one_disk (cuts : DiskCuts G) :
    ∃ H : Set S, G ⊆ H ∧ (∃ (I : Type) (_ : Fintype I), Nonempty (ArcSystem G H I)) ∧
      ∀ U ∈ regionsOf G, IsOpen (U \ H) ∧ Nonempty (↥(U \ H) ≃ₜ roundDisk) := by
  obtain ⟨H,sub,cell,ns,hit,arcs⟩ := cuts
  refine ⟨H,sub,arcs,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨u,hu,h⟩ := hit x hx
  have eq : connectedComponentIn Gᶜ x \ H = connectedComponentIn Hᶜ u := by
    rw [connectedComponentIn_eq h]
    exact Subset.antisymm (fun y hy => ns _ hu _ hy.2 hy.1)
      (fun y hy => ⟨connectedComponentIn_mono u (compl_subset_compl.mpr sub) hy,
        connectedComponentIn_subset _ _ hy⟩)
  change IsOpen (connectedComponentIn Gᶜ x \ H) ∧ Nonempty (↥(connectedComponentIn Gᶜ x \ H) ≃ₜ roundDisk)
  rw [eq]
  exact cell u hu

/-- Includes the connected graph with no edges. -/
def FullYoungsStatement : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] {k : ℕ},
    Polygon.HasGenus Y k → ∀ A : Set Y, IsConnected A →
      (FiniteGraphImage A ∨ ∃ p, A = {p}) → ClassicalMinimum A k → Cellular A

theorem full_iff : FullYoungsStatement ↔ YoungsStatement := by
  constructor
  · intro h Y ty hy k hk A conn fg min
    exact h hk A conn (.inl fg) min
  · intro h Y ty hy k hk A conn input min
    rcases input with fg|⟨p,rfl⟩
    · exact h hk A conn fg min
    · exact (Puncture.youngs_singleton hk p min).2

theorem full_reduction (triangulate : RelativeTriangulation)
    (classify : PolygonClassification) : FullYoungsStatement :=
  full_iff.mpr (youngs_reduction triangulate classify)

end GridGenus.Top


end
end

-- LocalStars
section


/-!
Local stars of a finite embedded arc network. The open neighbourhood is
obtained by deleting compact tails. The arms are subarcs with their original
parametrizations, up to affine reparametrization. Neither a disk boundary
meeting each arm exactly once nor any simultaneous straightening is assumed.
-/
noncomputable section
open Set Topology Function
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {S : Type} [TopologicalSpace S] {G : Set S} {x : S}

/-- The closed arms live in a single chart. The open set U contains all
the arm points except their outer endpoints, and no other graph points. -/
structure LocalStar (G : Set S) (x : S) where
  U : Set S
  isOpen : IsOpen U
  center_mem : x ∈ U
  chart : OpenPartialHomeomorph S Plane
  within_chart : U ⊆ chart.source
  Index : Type
  finite : Fintype Index
  nonempty : Nonempty Index
  arm : Index → unitInterval → S
  embedded : ∀ i, IsEmbedding (arm i)
  center : ∀ i, arm i 0 = x
  on_graph : ∀ i u, arm i u ∈ G
  in_chart : ∀ i u, arm i u ∈ chart.source
  meets : ∀ i j u v, arm i u = arm j v ↔ (i = j ∧ u = v) ∨ (u = 0 ∧ v = 0)
  retained : ∀ i u, arm i u ∈ U ↔ u.val < 1
  trace_eq : G ∩ U = ⋃ i, arm i '' {u | u.val < 1}

namespace StarParam

/-- Available directions from a point on an interval. Both are available
at an interior point, and just one at either endpoint. -/
def available (s : unitInterval) (b : Bool) : Prop :=
  if b then s.val < 1 else 0 < s.val

theorem some_direction (s : unitInterval) : ∃ b, available s b := by
  by_cases h : s.val < 1
  · exact ⟨true,h⟩
  · exact ⟨false,show 0 < s.val by linarith⟩

structure Width (s : unitInterval) (δ : ℝ) : Prop where
  pos : 0 < δ
  left : 0 < s.val → δ < s.val
  right : s.val < 1 → s.val + δ < 1

theorem radius (s : unitInterval) (V : Set unitInterval) (ho : IsOpen V) (hv : s ∈ V) :
    ∃ δ : ℝ, Width s δ ∧ ∀ u : unitInterval, |u.val - s.val| ≤ δ → u ∈ V := by
  obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp ho s hv
  let l := if 0 < s.val then s.val else 1
  let k := if s.val < 1 then 1 - s.val else 1
  have hl : 0 < l := by unfold l; split <;> linarith
  have hk : 0 < k := by unfold k; split <;> linarith
  let m := min r (min l k)
  have hm := lt_min hr (lt_min hl hk)
  have a : m ≤ r := min_le_left _ _
  have b : m ≤ l := (min_le_right _ _).trans (min_le_left _ _)
  have c : m ≤ k := (min_le_right _ _).trans (min_le_right _ _)
  have hp : 0 < m := hm
  refine ⟨m/2,⟨by linarith,?_,?_⟩,?_⟩
  · intro hx
    rw [show l = s.val from if_pos hx] at b
    linarith
  · intro hx
    rw [show k = 1 - s.val from if_pos hx] at c
    linarith
  · intro u hu
    apply h
    rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq]
    linarith

variable {s : unitInterval} {δ : ℝ} {b c : Bool} (h : Width s δ) (d : available s b)

def shift (u : unitInterval) : unitInterval :=
  ⟨if b then s.val + δ * u.val else s.val - δ * u.val,by
    have hu := mul_le_of_le_one_right h.pos.le u.property.2
    have hl := mul_nonneg h.pos.le u.property.1
    have hs := unitInterval.nonneg s
    have he := unitInterval.le_one s
    cases b
    · have := h.left d
      change 0 ≤ s.val - δ * u.val ∧ s.val - δ * u.val ≤ 1
      constructor <;> linarith
    · have := h.right d
      change 0 ≤ s.val + δ * u.val ∧ s.val + δ * u.val ≤ 1
      constructor <;> linarith⟩

theorem shift_cont : Continuous (shift h d) := by
  apply Continuous.subtype_mk
  cases b
  · exact continuous_const.sub (continuous_const.mul continuous_subtype_val)
  · exact continuous_const.add (continuous_const.mul continuous_subtype_val)

@[simp] theorem shift_zero : shift h d 0 = s := by
  apply Subtype.ext
  simp [shift]

theorem shift_dist (u : unitInterval) : |(shift h d u).val - s.val| = δ*u.val := by
  have hl := mul_nonneg h.pos.le u.property.1
  cases b
  · change |s.val - δ*u.val - s.val| = δ*u.val
    rw [abs_of_nonpos (by linarith)]
    ring
  · change |s.val + δ*u.val - s.val| = δ*u.val
    rw [abs_of_nonneg (by linarith)]
    ring

theorem shift_interior {u : unitInterval} (hu : u ≠ 0) : Patch.Interior (shift h d u) := by
  have hp := mul_pos h.pos (u.property.1.lt_of_ne (fun e => hu (Subtype.ext e.symm)))
  have hl := mul_le_of_le_one_right h.pos.le u.property.2
  have hs := unitInterval.nonneg s
  have he := unitInterval.le_one s
  cases b
  · have := h.left d
    change 0 < s.val - δ*u.val ∧ s.val - δ*u.val < 1
    constructor <;> linarith
  · have := h.right d
    change 0 < s.val + δ*u.val ∧ s.val + δ*u.val < 1
    constructor <;> linarith

theorem shift_param {e : available s c} {u v : unitInterval}
    (he : shift h d u = shift h e v) : u = v := by
  have hd := shift_dist h d u
  rw [he,shift_dist] at hd
  exact Subtype.ext (mul_left_cancel₀ h.pos.ne' hd.symm)

theorem shift_direction {e : available s c} {u v : unitInterval} (hu : u ≠ 0)
    (he : shift h d u = shift h e v) : b = c := by
  have hp := mul_pos h.pos (u.property.1.lt_of_ne (fun a => hu (Subtype.ext a.symm)))
  have hv := mul_nonneg h.pos.le v.property.1
  have eq := congrArg Subtype.val he
  cases b <;> cases c
  · rfl
  · change s.val - δ*u.val = s.val + δ*v.val at eq
    linarith
  · change s.val + δ*u.val = s.val - δ*v.val at eq
    linarith
  · rfl

theorem shift_onto (w : unitInterval) (hw : |w.val - s.val| < δ) :
    ∃ (b : Bool) (e : available s b) (u : unitInterval), u.val < 1 ∧ shift h e u = w := by
  rcases lt_trichotomy w.val s.val with hl|he|hr
  · have hn : available s false := lt_of_le_of_lt w.property.1 hl
    have hu : (s.val - w.val)/δ < 1 := (div_lt_one h.pos).mpr (by linarith [(abs_lt.mp hw).1])
    refine ⟨false,hn,⟨_,div_nonneg (sub_nonneg.mpr hl.le) h.pos.le,hu.le⟩,hu,Subtype.ext ?_⟩
    change s.val - δ*((s.val - w.val)/δ) = w.val
    rw [mul_div_cancel₀ _ h.pos.ne']
    ring
  · obtain ⟨b,hb⟩ := some_direction s
    exact ⟨b,hb,0,zero_lt_one,(shift_zero h hb).trans (Subtype.ext he.symm)⟩
  · have hn : available s true := lt_of_lt_of_le hr w.property.2
    have hu : (w.val - s.val)/δ < 1 := (div_lt_one h.pos).mpr (abs_lt.mp hw).2
    refine ⟨true,hn,⟨_,div_nonneg (sub_nonneg.mpr hr.le) h.pos.le,hu.le⟩,hu,Subtype.ext ?_⟩
    change s.val + δ*((w.val - s.val)/δ) = w.val
    rw [mul_div_cancel₀ _ h.pos.ne']
    ring

end StarParam

namespace ArcNetwork
open StarParam
variable [T2Space S]

/-- A local star in any prescribed neighbourhood, in any prescribed chart
at its centre. Compact discarded tails prevent late returns of an arc into
the neighbourhood. There is no metric restriction on the image arcs. -/
theorem local_star_at (net : ArcNetwork G) (hx : x ∈ G)
    (c : OpenPartialHomeomorph S Plane) (hc : x ∈ c.source)
    (W : Set S) (hW : IsOpen W) (hw : x ∈ W) :
    ∃ L : LocalStar G x, L.chart = c ∧ L.U ⊆ W ∧ ∀ i u, L.arm i u ∈ W := by
  classical
  obtain ⟨I,fi,a,g,emb,meet,-⟩ := net
  let V := W ∩ c.source
  have vo : IsOpen V := hW.inter c.open_source
  have xv : x ∈ V := ⟨hw,hc⟩
  let hit := fun i => x ∈ range (a i)
  let s := fun i => if h : x ∈ range (a i) then h.choose else (0 : unitInterval)
  have at_center (i : I) (hi : hit i) : a i (s i) = x := by
    unfold s
    rw [dif_pos hi]
    exact Exists.choose_spec hi
  have widths (i : I) : ∃ δ : ℝ, Width (s i) δ ∧
      ∀ t : unitInterval, |t.val - (s i).val| ≤ δ → hit i → a i t ∈ V := by
    by_cases hi : hit i
    · obtain ⟨δ,hδ,hv⟩ := radius (s i) (a i ⁻¹' V) (vo.preimage (emb i).continuous)
        (by rw [mem_preimage,at_center i hi]; exact xv)
      exact ⟨δ,hδ,fun u hu _ => hv u hu⟩
    · obtain ⟨δ,hδ,-⟩ := radius (s i) univ isOpen_univ (mem_univ _)
      exact ⟨δ,hδ,fun _ _ h => (hi h).elim⟩
  choose δ hδ near using widths
  let keep := fun i => {u : unitInterval | hit i ∧ |u.val - (s i).val| < δ i}
  have ok (i : I) : IsOpen (keep i) := by
    by_cases hi : hit i
    · rw [show keep i = {u : unitInterval | |u.val - (s i).val| < δ i} by
        ext u; exact and_iff_right hi]
      exact isOpen_lt (continuous_subtype_val.sub continuous_const).abs continuous_const
    · rw [show keep i = ∅ by ext u; simp [keep,hi]]
      exact isOpen_empty
  let tails := ⋃ i, a i '' (keep i)ᶜ
  have closed : IsClosed tails := isClosed_iUnion_of_finite fun i =>
    ((ok i).isClosed_compl.isCompact.image (emb i).continuous).isClosed
  let U := V ∩ tailsᶜ
  have uo : IsOpen U := vo.inter closed.isOpen_compl
  have xu : x ∈ U := by
    refine ⟨xv,?_⟩
    intro h
    obtain ⟨i,t,ht,e⟩ := mem_iUnion.mp h
    have hi : hit i := ⟨t,e⟩
    have he := (emb i).injective (e.trans (at_center i hi).symm)
    exact ht ⟨hi,by rw [he,sub_self,abs_zero];exact (hδ i).pos⟩
  have kept (i : I) (u : unitInterval) (hu : a i u ∈ U) : u ∈ keep i := by
    by_contra h
    exact hu.2 (mem_iUnion.mpr ⟨i,u,h,rfl⟩)
  let J := {j : I × Bool // hit j.1 ∧ available (s j.1) j.2}
  have has : Nonempty J := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (g ▸ hx : x ∈ ⋃ i, range (a i))
    obtain ⟨b,hb⟩ := some_direction (s i)
    exact ⟨⟨(i,b),hi,hb⟩⟩
  let arm := fun (j : J) (u : unitInterval) => a j.val.1 (shift (hδ j.val.1) j.property.2 u)
  have center (j : J) : arm j 0 = x := by
    unfold arm
    rw [shift_zero,at_center _ j.property.1]
  have vis (j : J) (u : unitInterval) : arm j u ∈ V := by
    apply near _ _ _ j.property.1
    rw [shift_dist]
    exact mul_le_of_le_one_right (hδ _).pos.le u.property.2
  have unique (j k : J) (u w : unitInterval) (hu : u ≠ 0) (he : arm j u = arm k w) :
      j = k ∧ u = w := by
    obtain ⟨⟨i,b⟩,hi,hb⟩ := j
    obtain ⟨⟨l,d⟩,hl,hd⟩ := k
    obtain ⟨e,h⟩ := meet i l _ _ (shift_interior (hδ i) hb hu) he
    subst l
    exact ⟨Subtype.ext (Prod.ext rfl (shift_direction (hδ i) hb hu h)),shift_param (hδ i) hb h⟩
  have cross (j k : J) (u w : unitInterval) :
      arm j u = arm k w ↔ (j = k ∧ u = w) ∨ (u = 0 ∧ w = 0) := by
    constructor
    · intro he
      by_cases hu : u = 0
      · by_cases hw' : w = 0
        · exact .inr ⟨hu,hw'⟩
        · obtain ⟨e,h⟩ := unique k j w u hw' he.symm
          exact .inl ⟨e.symm,h.symm⟩
      · exact .inl (unique j k u w hu he)
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · rfl
      · rw [center,center]
  have on_g (j : J) (u : unitInterval) : arm j u ∈ G := by
    rw [g]
    exact mem_iUnion.mpr ⟨j.val.1,_,rfl⟩
  have seen (j : J) (u : unitInterval) : arm j u ∈ U ↔ u.val < 1 := by
    constructor
    · intro h
      have e := (kept _ _ h).2
      rw [shift_dist] at e
      exact lt_of_mul_lt_mul_left (by rwa [mul_one]) (hδ _).pos.le
    · intro hu
      by_cases h : u = 0
      · rw [h,center]
        exact xu
      refine ⟨vis j u,?_⟩
      intro bad
      obtain ⟨i,w,hw',e⟩ := mem_iUnion.mp bad
      obtain ⟨eq,he⟩ := meet j.val.1 i _ _ (shift_interior (hδ j.val.1) j.property.2 h) e.symm
      subst i
      apply hw'
      refine ⟨j.property.1,?_⟩
      rw [← he,shift_dist]
      exact mul_lt_of_lt_one_right (hδ _).pos hu
  have trace : G ∩ U = ⋃ i, arm i '' {u | u.val < 1} := by
    ext y
    constructor
    · rintro ⟨hy,hy'⟩
      rw [g] at hy
      obtain ⟨i,w,rfl⟩ := mem_iUnion.mp hy
      have h := kept i w hy'
      obtain ⟨b,hb,u,hu,e⟩ := shift_onto (hδ i) w h.2
      exact mem_iUnion.mpr ⟨⟨(i,b),h.1,hb⟩,u,hu,congrArg (a i) e⟩
    · intro h
      obtain ⟨j,u,hu,rfl⟩ := mem_iUnion.mp h
      exact ⟨on_g j u,(seen j u).mpr hu⟩
  have embed (j : J) : IsEmbedding (arm j) := by
    have con : Continuous (arm j) := (emb j.val.1).continuous.comp
      (shift_cont (hδ j.val.1) j.property.2)
    exact (con.isClosedEmbedding (fun u v e =>
      shift_param (hδ j.val.1) j.property.2 ((emb j.val.1).injective e))).isEmbedding
  exact ⟨⟨U,uo,xu,c,fun _ h => h.1.2,J,inferInstance,has,arm,embed,center,on_g,
    fun j u => (vis j u).2,cross,seen,trace⟩,rfl,fun _ h => h.1.1,fun j u => (vis j u).1⟩

theorem local_star_within (net : ArcNetwork G) (hx : x ∈ G)
    (W : Set S) (hW : IsOpen W) (hw : x ∈ W) :
    ∃ L : LocalStar G x, L.U ⊆ W ∧ ∀ i u, L.arm i u ∈ W := by
  have chart : ∃ c : OpenPartialHomeomorph S Plane, x ∈ c.source := by
    obtain ⟨I,_,a,g,_,_,U,hU,_⟩ := net
    rw [g] at hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨_,hi',c,h⟩ := hU i
    exact ⟨c,h (hi' hi)⟩
  obtain ⟨c,hc⟩ := chart
  obtain ⟨L,-,h⟩ := net.local_star_at hx c hc W hW hw
  exact ⟨L,h⟩

theorem local_star (net : ArcNetwork G) (hx : x ∈ G) : Nonempty (LocalStar G x) := by
  obtain ⟨L,-⟩ := net.local_star_within hx univ isOpen_univ (mem_univ _)
  exact ⟨L⟩

end ArcNetwork

namespace LocalStar
variable (L : LocalStar G x)

def planar (i : L.Index) := L.chart ∘ L.arm i

theorem planar_embedding (i : L.Index) : IsEmbedding (L.planar i) := by
  have con : Continuous (L.planar i) :=
    L.chart.continuousOn.comp_continuous (L.embedded i).continuous (L.in_chart i)
  exact (con.isClosedEmbedding (fun u v e => (L.embedded i).injective
    (L.chart.injOn (L.in_chart i u) (L.in_chart i v) e))).isEmbedding

theorem planar_meets (i j : L.Index) (u v : unitInterval) :
    L.planar i u = L.planar j v ↔ (i = j ∧ u = v) ∨ (u = 0 ∧ v = 0) := by
  rw [← L.meets]
  exact ⟨L.chart.injOn (L.in_chart i u) (L.in_chart j v),congrArg L.chart⟩

theorem planar_trace : L.chart '' (G ∩ L.U) =
    ⋃ i, L.planar i '' {u | u.val < 1} := by
  rw [L.trace_eq,image_iUnion]
  simp only [planar,image_comp]

end LocalStar

#print axioms ArcNetwork.local_star_at
#print axioms ArcNetwork.local_star
#print axioms LocalStar.planar_embedding
#print axioms LocalStar.planar_meets
#print axioms LocalStar.planar_trace
end GridGenus.Top
end

end

