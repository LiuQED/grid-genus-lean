import FullYoungs

/-! Suppressing auxiliary vertices in arbitrary embeddings of the box grid.
Part I. Match the edge intervals of the two topological realizations. -/

noncomputable section
namespace GridGenus.Top.Suppression
open Set Function Topology Filter GridGenus.Thin GridGenus.Surface
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.all false
abbrev I := ↥unitInterval
abbrev σ := unitInterval.symm

theorem flip_lt {a b : I} : σ a < σ b ↔ b < a := by
  change (1:ℝ) - a.val < 1 - b.val ↔ b.val < a.val
  exact sub_lt_sub_iff_left 1

theorem inner_flip {u : I} (h : u ∈ Ioo (0:I) 1) : σ u ∈ Ioo (0:I) 1 :=
  Mosaic.inner_flip h

/-- An oriented edge is traversed from the vertex of the given dart.
The two endpoint values may coincide. Interior parameters are unique
up to the specified reversal. -/
structure Book (D X : Type) [TopologicalSpace X] where
  rev : D → D
  flip : Involutive rev
  free : ∀ d, rev d ≠ d
  run : D → I → X
  cont : ∀ d, Continuous (run d)
  back : ∀ d t, run (rev d) (σ t) = run d t
  meet : ∀ {d e t u}, t ∈ Ioo (0:I) 1 → run d t = run e u →
    (d = e ∧ t = u) ∨ (rev d = e ∧ σ t = u)
  cover : ∀ x, ∃ d t, run d t = x

variable {D E X : Type} [TopologicalSpace X]

namespace Book
variable (b : Book D X)

def pt (d : D) := b.run d 0

theorem last (d : D) : b.run d 1 = b.pt (b.rev d) :=
  by simpa [pt,σ] using (b.back d 1).symm

theorem back' (d : D) (t : I) : b.run (b.rev d) t = b.run d (σ t) := by
  rw [← b.back d (σ t),show σ (σ t) = t from unitInterval.symm_symm t]

theorem away {d t} (h : t ∈ Ioo (0:I) 1) : b.run d t ∉ range b.pt := by
  rintro ⟨e,he⟩
  rcases b.meet h he.symm with ⟨_,u⟩ | ⟨_,u⟩
  · exact h.1.ne' u
  · exact (inner_flip h).1.ne' u

theorem unique {d t u} (h : t ∈ Ioo (0:I) 1) (e : b.run d t = b.run d u) : t = u :=
  ((b.meet h e).resolve_right (fun f => b.free d f.1)).2

theorem ends (t : I) : t = 0 ∨ t = 1 ∨ t ∈ Ioo (0:I) 1 := by
  rcases (show 0 ≤ t from t.property.1).eq_or_lt with h|h
  · exact .inl h.symm
  rcases (show t ≤ 1 from t.property.2).eq_or_lt with k|k
  · exact .inr (.inl k)
  exact .inr (.inr ⟨h,k⟩)

theorem embedding [T2Space X] (d : D) (h : b.pt d ≠ b.pt (b.rev d)) :
    IsEmbedding (b.run d) := by
  apply IsClosedEmbedding.isEmbedding
  apply (b.cont d).isClosedEmbedding
  intro t u eq
  rcases ends t with rfl|rfl|a <;> rcases ends u with rfl|rfl|c
  · rfl
  · exact (h (eq.trans (b.last d))).elim
  · exact (b.unique c eq.symm).symm
  · exact (h (eq.symm.trans (b.last d))).elim
  · rfl
  · exact (b.unique c eq.symm).symm
  all_goals exact b.unique a eq

end Book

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

namespace Join
open Skeleton
variable {R : D → D → Prop} {v : D → D}

theorem joined (er : Equivalence R) (iv : Involutive v)
    {x y : D × Segment} (e : proj R v x = proj R v y) :
    x.2 = y.2 ∧ (x.2 = 0 → R x.1 y.1) ∧
      (x.2 ≠ 0 → x.1 = y.1 ∨ x.2 = 1 ∧ v x.1 = y.1) := by
  have h : Relation.EqvGen (join R v) x y := Quotient.exact e
  clear e
  induction h with
  | rel a b h =>
    rcases h with ⟨l,r,s⟩ | ⟨l,r,s⟩
    · exact ⟨Subtype.ext (l.trans r.symm),fun _ => s,fun n => (n (Subtype.ext l)).elim⟩
    · have k : a.2 = 1 := Subtype.ext l
      exact ⟨Subtype.ext (l.trans r.symm), fun m => (one_ne_zero (k.symm.trans m)).elim,
        fun _ => .inr ⟨k,s⟩⟩
  | refl => exact ⟨rfl,fun _ => er.refl _,fun _ => .inl rfl⟩
  | symm a b _ ih =>
    refine ⟨ih.1.symm,fun h => er.symm (ih.2.1 (ih.1.trans h)),fun h => ?_⟩
    rcases ih.2.2 (fun e => h (ih.1.symm.trans e)) with g|⟨l,k⟩
    · exact .inl g.symm
    · exact .inr ⟨ih.1.symm.trans l, (congrArg v k.symm).trans (iv _)⟩
  | trans a b c _ _ i j =>
    refine ⟨i.1.trans j.1,fun h => er.trans (i.2.1 h) (j.2.1 (i.1.symm.trans h)),fun h => ?_⟩
    rcases i.2.2 h with l|⟨k,l⟩ <;> rcases j.2.2 (fun e => h (i.1.trans e)) with r|⟨t,r⟩
    · exact .inl (l.trans r)
    · exact .inr ⟨i.1.trans t,(congrArg v l).trans r⟩
    · exact .inr ⟨k,l.trans r⟩
    · exact .inl (((iv _).symm.trans (congrArg v l)).trans r)

variable [TopologicalSpace D] (m : Space R v ≃ₜ X)

theorem center (d : D) : Charts.line m d 1 = Charts.line m (v d) 1 :=
  congrArg m (Quotient.sound (Relation.EqvGen.rel _ _
    (show join R v (d,1) (v d,1) from .inr ⟨rfl,rfl,rfl⟩)))

def first (d : D) : Path (Charts.line m d 0) (Charts.line m d 1) :=
  ⟨⟨Charts.line m d,Charts.line_cont m m.isEmbedding d⟩,rfl,rfl⟩

def second (d : D) : Path (Charts.line m d 1) (Charts.line m (v d) 0) :=
  ⟨⟨fun u => Charts.line m (v d) (σ u),
    (Charts.line_cont m m.isEmbedding _).comp unitInterval.symmHomeomorph.continuous⟩,
    by simpa [σ] using (center m d).symm,by simp [σ]⟩

def edge (d : D) := (first m d).trans (second m d)

theorem left (d : D) (t : I) (h : t.val ≤ 1/2) :
    edge m d t = Charts.line m d ⟨2*t.val,by constructor <;> linarith [t.property.1]⟩ := by
  rw [edge,Path.trans_apply,dif_pos h]
  rfl

theorem right (d : D) (t : I) (h : 1/2 ≤ t.val) :
    edge m d t = Charts.line m (v d) ⟨2*(1-t.val),by constructor <;> linarith [t.property.2]⟩ := by
  rw [edge,Path.trans_apply]
  split_ifs with l
  · convert center m d using 1
    · apply congrArg (Charts.line m d); apply Subtype.ext
      change 2*t.val = 1
      linarith
    · apply congrArg (Charts.line m (v d)); apply Subtype.ext
      change 2*(1-t.val) = 1
      linarith
  · apply congrArg (Charts.line m (v d))
    apply Subtype.ext
    change 1-(2*t.val-1) = 2*(1-t.val)
    ring

end Join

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

namespace Join
open Skeleton
variable {R : D → D → Prop} {v : D → D}
variable [TopologicalSpace D] (m : Space R v ≃ₜ X)

theorem back (iv : Involutive v) (d : D) (t : I) : edge m (v d) (σ t) = edge m d t := by
  rcases le_total t.val (1/2) with h|h
  · rw [left m d _ h,right m _ _ (by change 1/2 ≤ 1-t.val;linarith),iv]
    apply congrArg (Charts.line m d); apply Subtype.ext
    change 2*(1-(1-t.val)) = 2*t.val
    ring
  · rw [right m d _ h,left m _ _ (by change 1-t.val ≤ 1/2;linarith)]
    rfl

theorem cases_edge (d : D) (t : I) :
    ∃ a u, edge m d t = Charts.line m a u ∧
      ((a = d ∧ u.val = 2*t.val) ∨ (a = v d ∧ u.val = 2*(1-t.val))) := by
  rcases le_total t.val (1/2) with h|h
  · exact ⟨_,_,left m d t h,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨_,_,right m d t h,.inr ⟨rfl,rfl⟩⟩

theorem meet (er : Equivalence R) (iv : Involutive v) {d e : D} {t u : I}
    (ht : t ∈ Ioo (0:I) 1) (eq : edge m d t = edge m e u) :
    (d = e ∧ t = u) ∨ (v d = e ∧ σ t = u) := by
  obtain ⟨a,s,h,p⟩ := cases_edge m d t
  obtain ⟨b,w,k,q⟩ := cases_edge m e u
  have j := joined er iv (x:=(a,s)) (y:=(b,w))
    (m.injective (h.symm.trans (eq.trans k)))
  have lt : 0 < t.val := ht.1
  have gt : t.val < 1 := ht.2
  have sw : s.val = w.val := congrArg Subtype.val j.1
  have nz : s ≠ 0 := by
    intro hz
    have z : s.val = 0 := congrArg Subtype.val hz
    rcases p with ⟨_,l⟩|⟨_,l⟩ <;> linarith
  have a' : a = b ∨ s = 1 ∧ v a = b := j.2.2 nz
  rcases a' with l | ⟨ls,l⟩
  · rcases p with ⟨rfl,hp⟩|⟨rfl,hp⟩ <;> rcases q with ⟨rfl,hq⟩|⟨rfl,hq⟩
    · exact .inl ⟨l,Subtype.ext (by linarith)⟩
    · exact .inr ⟨(congrArg v l).trans (iv _),Subtype.ext (by change 1-t.val = u.val;linarith)⟩
    · exact .inr ⟨l,Subtype.ext (by change 1-t.val = u.val;linarith)⟩
    · exact .inl ⟨iv.injective l,Subtype.ext (by linarith)⟩
  · have s1 : s.val = 1 := congrArg Subtype.val ls
    rcases p with ⟨rfl,hp⟩|⟨rfl,hp⟩ <;> rcases q with ⟨rfl,hq⟩|⟨rfl,hq⟩
    · exact .inr ⟨l,Subtype.ext (by change 1-t.val = u.val;linarith)⟩
    · exact .inl ⟨iv.injective l,Subtype.ext (by linarith)⟩
    · exact .inl ⟨(iv _).symm.trans l,Subtype.ext (by linarith)⟩
    · exact .inr ⟨iv.injective l,Subtype.ext (by change 1-t.val = u.val;linarith)⟩

def book (er : Equivalence R) (iv : Involutive v) (fr : ∀ d, v d ≠ d) : Book D X where
  rev := v
  flip := iv
  free := fr
  run := fun d => edge m d
  cont := fun d => (edge m d).continuous
  back := back m iv
  meet := meet m er iv
  cover := by
    intro x
    obtain ⟨y,rfl⟩ := m.surjective x
    obtain ⟨⟨d,t⟩,rfl⟩ := Skeleton.onto R v y
    let s : I := ⟨t.val/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
    refine ⟨d,s,(left m d s (by change t.val/2 ≤ 1/2;linarith [t.property.2])).trans ?_⟩
    apply congrArg (Charts.line m d)
    apply Subtype.ext
    change 2*(t.val/2) = t.val
    ring

theorem pt_eq (er : Equivalence R) (iv : Involutive v) (fr : ∀ d, v d ≠ d) (d e : D) :
    (book m er iv fr).pt d = (book m er iv fr).pt e ↔ R d e := by
  change edge m d 0 = edge m e 0 ↔ _
  rw [Path.source,Path.source]
  constructor
  · intro h
    exact (joined er iv (x:=(d,0)) (y:=(e,0)) (m.injective h)).2.1 rfl
  · intro h
    exact congrArg m (Quotient.sound (Relation.EqvGen.rel _ _
      (show join R v (d,0) (e,0) from .inl ⟨rfl,rfl,h⟩)))

end Join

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
theorem right_interval {s : Set I} {t : I} (h : t < 1) (m : s ∈ 𝓝 t) :
    ∃ u, t < u ∧ u < 1 ∧ Icc t u ⊆ s := by
  obtain ⟨b,hb,hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset' h).mp (nhdsWithin_le_nhds m)
  obtain ⟨u,a,c⟩ := exists_between (lt_min (show t < b from hb) h)
  exact ⟨u,a,c.trans_le (min_le_right ..),fun x e =>
    hsub ⟨e.1,e.2.trans_lt (c.trans_le (min_le_left ..))⟩⟩

namespace Book
variable [T2Space X] (b : Book D X)

/-- A closed segment of an edge contains every intermediate parameter of a
connected set it carries. This works on a subinterval of a loop as well. -/
theorem interval {a b' : I} {d : D} (inj : InjOn (b.run d) (Icc a b'))
    {S : Set X} (conn : IsPreconnected S) (sub : S ⊆ b.run d '' Icc a b')
    {x y z : I} (sx : x ∈ Icc a b') (sy : y ∈ Icc a b')
    (px : b.run d x ∈ S) (py : b.run d y ∈ S) (l : x ≤ z) (h : z ≤ y) :
    b.run d z ∈ S := by
  have az := sx.1.trans l
  have zb := h.trans sy.2
  obtain ⟨w,hw,⟨i,hi,pi⟩,j,hj,pj⟩ := isPreconnected_closed_iff.mp conn
    (b.run d '' Icc a z) (b.run d '' Icc z b')
    ((b.cont d).isClosedMap _ isClosed_Icc) ((b.cont d).isClosedMap _ isClosed_Icc)
    (by rw [← image_union,Icc_union_Icc_eq_Icc az zb];exact sub)
    ⟨_,px,x,⟨sx.1,l⟩,rfl⟩ ⟨_,py,y,⟨h,sy.2⟩,rfl⟩
  have ij : i = j := inj ⟨hi.1,hi.2.trans zb⟩ ⟨az.trans hj.1,hj.2⟩ (pi.trans pj.symm)
  have iz := le_antisymm hi.2 (ij.symm ▸ hj.1 : z ≤ i)
  rwa [←iz,pi]

variable [Finite D]

theorem neighborhood {d : D} {u a c : I} (hu : u ∈ Ioo (0:I) 1)
    (h : a < u) (k : u < c) : b.run d '' Icc a c ∈ 𝓝 (b.run d u) := by
  let M := ⋃ i ∈ ({d,b.rev d} : Set D)ᶜ, range (b.run i)
  have hm : IsClosed M := (Set.toFinite _).isClosed_biUnion
    (fun i _ => (b.cont i).isClosedMap.isClosed_range)
  have hc := (b.cont d).isClosedMap (Ioo a c)ᶜ isOpen_Ioo.isClosed_compl
  have out : b.run d u ∉ M ∪ b.run d '' (Ioo a c)ᶜ := by
    rintro (m|⟨v,hv,e⟩)
    · obtain ⟨i,hi,⟨v,e⟩⟩ := mem_iUnion₂.mp m
      apply hi
      rcases b.meet hu e.symm with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp
    · exact hv (b.unique hu e.symm ▸ (show u ∈ Ioo a c from ⟨h,k⟩))
  apply mem_of_superset ((hm.union hc).isOpen_compl.mem_nhds out)
  intro x hx
  obtain ⟨i,v,rfl⟩ := b.cover x
  have p : i ∈ ({d,b.rev d} : Set D) := by
    by_contra bad
    exact hx (.inl (mem_iUnion₂.mpr ⟨i,bad,v,rfl⟩))
  have w : ∃ t, b.run d t = b.run i v := by
    rcases (show i = d ∨ i = b.rev d by simpa using p) with rfl|rfl
    · exact ⟨_,rfl⟩
    · exact ⟨_,(b.back' _ _).symm⟩
  obtain ⟨t,ht⟩ := w
  refine ⟨t,Ioo_subset_Icc_self ?_,ht⟩
  by_contra j
  exact hx (.inr ⟨t,j,ht⟩)
end Book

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

def Branched (g : Book E X) : Prop :=
  ∀ i, ∃ a b c, g.pt a = g.pt i ∧ g.pt b = g.pt i ∧ g.pt c = g.pt i ∧
    a ≠ b ∧ a ≠ c ∧ b ≠ c

def Simple (g : Book E X) : Prop := ∀ e, g.pt e ≠ g.pt (g.rev e)

variable [T2Space X] [Finite D] (b : Book D X) (g : Book E X)

private theorem triple {a b c x : I} (ha : a ≠ x) (hb : b ≠ x) (hc : c ≠ x) :
    (a ≤ x ∧ b ≤ x ∨ x ≤ a ∧ x ≤ b) ∨ (a ≤ x ∧ c ≤ x ∨ x ≤ a ∧ x ≤ c) ∨
      (b ≤ x ∧ c ≤ x ∨ x ≤ b ∧ x ≤ c) := by
  rcases lt_or_gt_of_ne ha with h|h <;> rcases lt_or_gt_of_ne hb with k|k
  · exact .inl (.inl ⟨h.le,k.le⟩)
  · rcases lt_or_gt_of_ne hc with j|j
    · exact .inr (.inl (.inl ⟨h.le,j.le⟩))
    · exact .inr (.inr (.inr ⟨k.le,j.le⟩))
  · rcases lt_or_gt_of_ne hc with j|j
    · exact .inr (.inr (.inl ⟨k.le,j.le⟩))
    · exact .inr (.inl (.inr ⟨h.le,j.le⟩))
  · exact .inl (.inr ⟨h.le,k.le⟩)

/-- An open interval cannot carry a triod. In particular a homeomorphism
cannot hide any of the original branch vertices inside a subdivided edge. -/
theorem branch (sg : Simple g) (br : Branched g) : range g.pt ⊆ range b.pt := by
  rintro _ ⟨i,rfl⟩
  obtain ⟨d,t,e⟩ := b.cover (g.pt i)
  rcases Book.ends t with rfl|rfl|h
  · exact ⟨d,e⟩
  · exact ⟨_,(b.last d).symm.trans e⟩
  obtain ⟨l,pl,lt'⟩ := exists_between h.1
  obtain ⟨r,tr,r1⟩ := exists_between h.2
  let Q := Icc l r
  have ht : t ∈ Q := ⟨lt'.le,tr.le⟩
  have inj : InjOn (b.run d) Q := fun x hx _ _ eq =>
    b.unique ⟨pl.trans_le hx.1,hx.2.trans_lt r1⟩ eq
  let arm (a : E) (z : I) := z ∈ Q ∧ z ≠ t ∧
    ∃ u ∈ Ioo (0:I) 1, g.run a u = b.run d z ∧ g.run a '' Icc 0 u ⊆ b.run d '' Q
  have near (a : E) (p : g.pt a = g.pt i) : ∃ z, arm a z := by
    have nh : b.run d '' Q ∈ 𝓝 (g.run a 0) := by
      rw [show g.run a 0 = b.run d t from p.trans e.symm]
      exact b.neighborhood h lt' tr
    obtain ⟨u,hu,u1,sub⟩ := right_interval zero_lt_one ((g.cont a).continuousAt.preimage_mem_nhds nh)
    obtain ⟨z,hz,hzu⟩ := sub (right_mem_Icc.mpr hu.le)
    refine ⟨z,hz,fun eq => ?_,u,⟨hu,u1⟩,hzu.symm,image_subset_iff.mpr sub⟩
    subst z
    exact g.away ⟨hu,u1⟩ ⟨i,e.symm.trans hzu⟩
  have inside {a c : E} {x y : I} (pa : g.pt a = g.pt i) (pc : g.pt c = g.pt i)
      (ax : arm a x) (cy : arm c y) (ord : t ≤ x ∧ x ≤ y ∨ y ≤ x ∧ x ≤ t) : a = c := by
    obtain ⟨_,_,u,hu,ex,_⟩ := ax
    obtain ⟨hy,_,v,hv,ey,sub⟩ := cy
    have con := (isPreconnected_Icc (a:=(0:I)) (b:=v)).image _ (g.cont c).continuousOn
    have p : b.run d t ∈ g.run c '' Icc (0:I) v := ⟨0,left_mem_Icc.mpr hv.1.le,pc.trans e.symm⟩
    have q : b.run d y ∈ g.run c '' Icc (0:I) v := ⟨v,right_mem_Icc.mpr hv.1.le,ey⟩
    have z : b.run d x ∈ g.run c '' Icc (0:I) v := by
      rcases ord with ⟨h1,h2⟩|⟨h1,h2⟩
      · exact b.interval inj con sub ht hy p q h1 h2
      · exact b.interval inj con sub hy ht q p h1 h2
    obtain ⟨w,_,ew⟩ := z
    rcases g.meet hu (ex.trans ew.symm) with h|⟨rfl,_⟩
    · exact h.1
    · exact (sg a (pa.trans pc.symm)).elim
  have same {a c : E} {x y : I} (pa : g.pt a = g.pt i) (pc : g.pt c = g.pt i)
      (ax : arm a x) (cy : arm c y) (ord : x ≤ t ∧ y ≤ t ∨ t ≤ x ∧ t ≤ y) : a = c := by
    rcases le_total x y with s|s <;> rcases ord with h|h
    · exact (inside pc pa cy ax (.inr ⟨s,h.2⟩)).symm
    · exact inside pa pc ax cy (.inl ⟨h.1,s⟩)
    · exact inside pa pc ax cy (.inr ⟨s,h.1⟩)
    · exact (inside pc pa cy ax (.inl ⟨h.2,s⟩)).symm
  obtain ⟨a,c,f,pa,pc,pf,ac,af,cf⟩ := br i
  obtain ⟨x,ax⟩ := near a pa
  obtain ⟨y,cy⟩ := near c pc
  obtain ⟨z,fz⟩ := near f pf
  rcases triple ax.2.1 cy.2.1 fz.2.1 with o|o|o
  · exact (ac (same pa pc ax cy o)).elim
  · exact (af (same pa pf ax fz o)).elim
  · exact (cf (same pc pf cy fz o)).elim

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

theorem along (sg : Simple g) (br : Branched g) (d : D) :
    ∃ e, range (b.run d) ⊆ range (g.run e) := by
  let s := b.run d '' Ioo (0:I) 1
  have con : IsPreconnected s := isPreconnected_Ioo.image _ (b.cont d).continuousOn
  obtain ⟨u,hu⟩ := Set.nonempty_Ioo.mpr (show (0:I) < 1 from zero_lt_one)
  obtain ⟨e,v,eq⟩ := g.cover (b.run d u)
  let K := ⋃ i ∈ ({e,g.rev e} : Set E)ᶜ, range (g.run i)
  have closed : IsClosed K := (Set.toFinite _).isClosed_biUnion
    (fun i _ => (g.cont i).isClosedMap.isClosed_range)
  have cover : s ⊆ range (g.run e) ∪ K := by
    intro x _
    obtain ⟨i,w,rfl⟩ := g.cover x
    by_cases p : i ∈ ({e,g.rev e} : Set E)
    · left
      rcases (show i = e ∨ i = g.rev e by simpa using p) with rfl|rfl
      · exact mem_range_self _
      · exact ⟨_,(g.back' _ _).symm⟩
    · exact .inr (mem_iUnion₂.mpr ⟨i,p,w,rfl⟩)
  have sub : s ⊆ range (g.run e) := by
    intro x hx
    by_contra h
    obtain ⟨z,⟨y,hy,rfl⟩,⟨w,hw⟩,hk⟩ := isPreconnected_closed_iff.mp con _ _
      (g.cont e).isClosedMap.isClosed_range closed cover ⟨_,⟨u,hu,rfl⟩,v,eq⟩
      ⟨x,hx,(cover hx).resolve_left h⟩
    obtain ⟨i,hi,⟨j,hj⟩⟩ := mem_iUnion₂.mp hk
    have out := b.away (d:=d) hy
    rcases Book.ends w with rfl|rfl|H
    · exact out (branch b g sg br ⟨e,hw⟩)
    · exact out (branch b g sg br ⟨_,(g.last e).symm.trans hw⟩)
    · apply hi
      rcases g.meet H (hw.trans hj.symm) with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp
  refine ⟨e,?_⟩
  rintro _ ⟨t,rfl⟩
  have cc := (g.cont e).isClosedMap.isClosed_range.preimage (b.cont d)
  have incl : Ioo (0:I) 1 ⊆ b.run d ⁻¹' range (g.run e) := image_subset_iff.mp sub
  apply closure_minimal incl cc
  rw [closure_Ioo zero_ne_one]
  exact ⟨t.property.1,t.property.2⟩

theorem between (sg : Simple g) {e : E} {d : D}
    (sub : range (b.run d) ⊆ range (g.run e))
    {l r x t : I} (a : g.run e l = b.pt d) (z : g.run e r = b.pt (b.rev d))
    (ht : t ∈ Ioo (0:I) 1) (eq : g.run e x = b.run d t) :
    l < x ∧ x < r ∨ r < x ∧ x < l := by
  have ax : x ≠ l := by
    intro h;subst x;exact b.away ht ⟨_,a.symm.trans eq⟩
  have zx : x ≠ r := by
    intro h;subst x;exact b.away ht ⟨_,z.symm.trans eq⟩
  have r0 (s : Set I) : b.run d '' s ⊆ g.run e '' Icc 0 1 := by
    rintro _ ⟨i,_,rfl⟩
    obtain ⟨j,k⟩ := sub (mem_range_self i)
    exact ⟨j,⟨j.property.1,j.property.2⟩,k⟩
  have inj := (g.embedding e (sg e)).injective.injOn (s:=Icc 0 1)
  have iv (i : I) : i ∈ Icc (0:I) 1 := ⟨i.property.1,i.property.2⟩
  have il : g.run e l ∈ b.run d '' Icc (0:I) t :=
    ⟨0,left_mem_Icc.mpr ht.1.le,a.symm⟩
  have ir : g.run e r ∈ b.run d '' Icc t (1:I) :=
    ⟨1,right_mem_Icc.mpr ht.2.le,(b.last d).trans z.symm⟩
  have tl : g.run e x ∈ b.run d '' Icc (0:I) t :=
    ⟨t,right_mem_Icc.mpr ht.1.le,eq.symm⟩
  have tr : g.run e x ∈ b.run d '' Icc t (1:I) :=
    ⟨t,left_mem_Icc.mpr ht.2.le,eq.symm⟩
  have cl := (isPreconnected_Icc (a:=(0:I)) (b:=t)).image _ (b.cont d).continuousOn
  have cr := (isPreconnected_Icc (a:=t) (b:=(1:I))).image _ (b.cont d).continuousOn
  have bad {y : I} (yx : y ≠ x) (yl : y ≠ l) (left : g.run e y ∈ b.run d '' Icc (0:I) t)
      (right : g.run e y ∈ b.run d '' Icc t (1:I)) : False := by
    obtain ⟨i,hi,u⟩ := left
    obtain ⟨j,hj,v⟩ := right
    have ne : i ≠ 0 := by
      intro he;subst i; exact yl ((g.embedding e (sg e)).injective (u.symm.trans a.symm))
    have ij := b.unique ⟨hi.1.lt_of_ne (Ne.symm ne),hi.2.trans_lt ht.2⟩ (u.trans v.symm)
    have it := le_antisymm hi.2 (ij.symm ▸ hj.1 : t ≤ i)
    rw [it] at u
    exact yx ((g.embedding e (sg e)).injective (u.symm.trans eq.symm))
  rcases lt_or_gt_of_ne ax with o|o <;> rcases lt_or_gt_of_ne zx with k|k
  · obtain ⟨y,h,q⟩ := exists_between (lt_min o k)
    exact (bad h.ne' (q.trans_le (min_le_left ..)).ne
      (g.interval inj cl (r0 _) (iv x) (iv l) tl il h.le (q.le.trans (min_le_left ..)))
      (g.interval inj cr (r0 _) (iv x) (iv r) tr ir h.le (q.le.trans (min_le_right ..)))).elim
  · exact .inr ⟨k,o⟩
  · exact .inl ⟨o,k⟩
  · obtain ⟨y,h,q⟩ := exists_between (max_lt o k)
    exact (bad q.ne ((le_max_left ..).trans_lt h).ne'
      (g.interval inj cl (r0 _) (iv l) (iv x) il tl ((le_max_left ..).trans h.le) q.le)
      (g.interval inj cr (r0 _) (iv r) (iv x) ir tr ((le_max_right ..).trans h.le) q.le)).elim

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

structure Piece (b : Book D X) (g : Book E X) (d : D) (e : E) (l h : I) : Prop where
  lt : l < h
  start : g.run e l = b.pt d
  finish : g.run e h = b.pt (b.rev d)
  sub : range (b.run d) ⊆ range (g.run e)

namespace Piece
variable {d j : D} {e f : E} {l h u v : I} (p : Piece b g d e l h)

omit [T2Space X] [Finite D] [Finite E] in
theorem reverse (p : Piece b g d e l h) : Piece b g (b.rev d) (g.rev e) (σ h) (σ l) := by
  refine ⟨flip_lt.mpr p.lt,(g.back _ _).trans p.finish,?_,?_⟩
  · rw [b.flip];exact (g.back _ _).trans p.start
  rintro _ ⟨s,rfl⟩
  obtain ⟨t,ht⟩ := p.sub (mem_range_self (σ s))
  exact ⟨σ t,(g.back _ _).trans (ht.trans (b.back' d s).symm)⟩

theorem within (p : Piece b g d e l h) (sg : Simple g) {s : I} (hs : s ∈ Ioo (0:I) 1) :
    ∃ t ∈ Ioo l h, g.run e t = b.run d s := by
  obtain ⟨t,ht⟩ := p.sub (mem_range_self s)
  have h' := between sg p.sub p.start p.finish hs ht
  exact ⟨t,h'.resolve_right (fun k => p.lt.not_ge (k.1.trans k.2).le),ht⟩

theorem fills (p : Piece b g d e l h) (sg : Simple g) {t : I} (ht : t ∈ Ioo l h) :
    ∃ s ∈ Ioo (0:I) 1, b.run d s = g.run e t := by
  have inj := (g.embedding e (sg e)).injective
  have sub : range (b.run d) ⊆ g.run e '' Icc (0:I) 1 := by
    intro x hx
    obtain ⟨s,hs⟩ := p.sub hx
    exact ⟨s,⟨s.property.1,s.property.2⟩,hs⟩
  have pm : g.run e l ∈ range (b.run d) := ⟨0,p.start.symm⟩
  have pn : g.run e h ∈ range (b.run d) := ⟨1,(b.last d).trans p.finish.symm⟩
  obtain ⟨s,hs⟩ := g.interval inj.injOn (isPreconnected_range (b.cont d)) sub
    ⟨l.property.1,l.property.2⟩ ⟨h.property.1,h.property.2⟩ pm pn ht.1.le ht.2.le
  rcases Book.ends s with rfl|rfl|k
  · exact (ht.1.ne (inj (p.start.trans hs))).elim
  · exact (ht.2.ne' (inj (p.finish.trans ((b.last d).symm.trans hs)))).elim
  · exact ⟨s,k,hs⟩

omit [T2Space X] [Finite D] [Finite E] in
theorem in01 (p : Piece b g d e l h) {x : I} (hx : x ∈ Ioo l h) :
    x ∈ Ioo (0:I) 1 :=
  ⟨lt_of_le_of_lt l.property.1 hx.1,hx.2.trans_le h.property.2⟩

theorem unique (p : Piece b g d e l h) (q : Piece b g d f u v) (sg : Simple g) :
    e = f ∧ l = u ∧ h = v := by
  obtain ⟨z,hz⟩ := Set.nonempty_Ioo.mpr p.lt
  obtain ⟨s,hs,k⟩ := p.fills sg hz
  obtain ⟨w,hw,m⟩ := q.within sg hs
  rcases g.meet (p.in01 hz) (k.symm.trans m.symm) with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · have inj := (g.embedding e (sg e)).injective
    exact ⟨rfl,inj (p.start.trans q.start.symm),inj (p.finish.trans q.finish.symm)⟩
  · have inj := (g.embedding (g.rev e) (sg _)).injective
    have a := inj ((g.back e l).trans (p.start.trans q.start.symm))
    have c := inj ((g.back e h).trans (p.finish.trans q.finish.symm))
    have k' := flip_lt.mpr p.lt
    rw [a,c] at k'
    exact (q.lt.not_ge k'.le).elim

theorem out (p : Piece b g d e l h) (q : Piece b g j e l v) (sg : Simple g) : d = j := by
  obtain ⟨y,hy,hh⟩ := exists_between (lt_min p.lt q.lt)
  obtain ⟨t,ht,et⟩ := p.fills sg ⟨hy,hh.trans_le (min_le_left ..)⟩
  obtain ⟨s,hs,es⟩ := q.fills sg ⟨hy,hh.trans_le (min_le_right ..)⟩
  rcases b.meet ht (et.trans es.symm) with k | ⟨rfl,_⟩
  · exact k.1
  · exact (p.lt.ne ((g.embedding e (sg e)).injective (q.start.trans p.finish.symm))).elim

theorem exists_piece (sg : Simple g) (br : Branched g) (d : D) :
    ∃ e l h, Piece b g d e l h := by
  obtain ⟨e,sub⟩ := along (b:=b) sg br d
  obtain ⟨l,a⟩ := sub (mem_range_self 0)
  obtain ⟨h,h'⟩ := sub (mem_range_self 1)
  have z := h'.trans (b.last d)
  obtain ⟨u,hu⟩ := Set.nonempty_Ioo.mpr (show (0:I) < 1 from zero_lt_one)
  obtain ⟨v,k⟩ := sub (mem_range_self u)
  rcases between sg sub a z hu k with ⟨p,q⟩ | ⟨p,q⟩
  · exact ⟨e,l,h,p.trans q,a,z,sub⟩
  · refine ⟨g.rev e,σ l,σ h,flip_lt.mpr (p.trans q),(g.back _ _).trans a,(g.back _ _).trans z,?_⟩
    intro x hx
    obtain ⟨t,ht⟩ := sub hx
    exact ⟨σ t,(g.back _ _).trans ht⟩

end Piece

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

/-- There is a first subdivided dart along every original outgoing direction
at every marked point, including points that were not original vertices. -/
theorem outgoing (sg : Simple g) (br : Branched g) {e : E} {t : I} (ht : t < 1)
    (atPt : g.run e t ∈ range b.pt) : ∃ d h, Piece b g d e t h := by
  let V := g.run e ⁻¹' range b.pt
  have fin : V.Finite := (Set.finite_range b.pt).preimage (g.embedding e (sg e)).injective.injOn
  obtain ⟨r,tr,_,sub⟩ := right_interval ht ((fin.diff (t:={t})).isClosed.isOpen_compl.mem_nhds
    (show t ∉ V \ {t} from fun k => k.2 rfl))
  have gap (q : I) (l : t < q) (h : q ≤ r) : g.run e q ∉ range b.pt :=
    fun j => sub ⟨l.le,h⟩ ⟨j,l.ne'⟩
  obtain ⟨s,ts,sr⟩ := exists_between tr
  obtain ⟨d,u,eq⟩ := b.cover (g.run e s)
  have out := gap s ts sr.le
  have inner : u ∈ Ioo (0:I) 1 := by
    rcases Book.ends u with rfl|rfl|p
    · exact (out ⟨d,eq⟩).elim
    · exact (out ⟨_,(b.last d).symm.trans eq⟩).elim
    · exact p
  obtain ⟨f,l,h,p⟩ := Piece.exists_piece (b:=b) sg br d
  obtain ⟨x,hx,k⟩ := p.within sg inner
  have take {a y z} (w : Piece b g a e y z) (hs : s ∈ Ioo y z) :
      ∃ i j, Piece b g i e t j := by
    have same : y = t := by
      rcases lt_trichotomy y t with lt|et|gt
      · obtain ⟨q,hq,wq⟩ := w.fills sg ⟨lt,ts.trans hs.2⟩
        exact (b.away hq (wq.symm ▸ atPt)).elim
      · exact et
      · exact (gap _ gt (hs.1.trans sr).le ⟨a,w.start.symm⟩).elim
    subst y
    exact ⟨_,_,w⟩
  rcases g.meet (p.in01 hx) (k.trans eq) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact take p hx
  · exact take p.reverse ⟨flip_lt.mpr hx.2,flip_lt.mpr hx.1⟩

/-- The direction and initial coordinate of each oriented segment determine
it uniquely. A head is the segment starting at coordinate zero. -/
structure Chain (b : Book D X) (g : Book E X) where
  simple : Simple g
  branch : Branched g
  dir : D → E
  lo : D → I
  hi : D → I
  seg : ∀ d, Piece b g d (dir d) (lo d) (hi d)
  head : E → D
  first : ∀ e, dir (head e) = e ∧ lo (head e) = 0

theorem chain (b : Book D X) (sg : Simple g) (br : Branched g) : Nonempty (Chain b g) := by
  choose dir l h seg using (Piece.exists_piece (b:=b) sg br)
  have each (e : E) : ∃ d, dir d = e ∧ l d = 0 := by
    obtain ⟨d,k,p⟩ := outgoing sg br (e:=e) zero_lt_one (branch b g sg br ⟨e,rfl⟩)
    have q := (seg d).unique p sg
    exact ⟨d,q.1,q.2.1⟩
  choose a ha using each
  exact ⟨⟨sg,br,dir,l,h,seg,a,ha⟩⟩

end GridGenus.Top.Suppression
end

