import Quilt

/-!
Realization of an undirected graph from its darts. Each dart parametrizes a
half-edge by the closed unit interval. Gluing at 0 records the incident vertex,
and gluing at 1 joins opposite darts at the edge midpoint. Neither the domain
nor its quotient relation uses a surface, its faces or a rotation.
-/

noncomputable section
open Set Topology Function
namespace GridGenus.Top.Skeleton
set_option autoImplicit false
set_option maxHeartbeats 1000000

abbrev Segment := Icc (0 : ℝ) 1

variable {D X : Type}

def join (endRel : D → D → Prop) (rev : D → D) (a b : D × Segment) : Prop :=
  (a.2.val = 0 ∧ b.2.val = 0 ∧ endRel a.1 b.1) ∨
  (a.2.val = 1 ∧ b.2.val = 1 ∧ rev a.1 = b.1)

def glue (endRel : D → D → Prop) (rev : D → D) : Setoid (D × Segment) :=
  Relation.EqvGen.setoid (join endRel rev)

abbrev Space (endRel : D → D → Prop) (rev : D → D) := Quotient (glue endRel rev)

def proj (endRel : D → D → Prop) (rev : D → D) : D × Segment → Space endRel rev :=
  Quotient.mk (glue endRel rev)

theorem onto (endRel : D → D → Prop) (rev : D → D) : Surjective (proj endRel rev) :=
  Quotient.mk_surjective

theorem quotient [TopologicalSpace D] (endRel : D → D → Prop) (rev : D → D) :
    IsQuotientMap (proj endRel rev) := isQuotientMap_quotient_mk'

def seg (t : Segment) : Tri := by
  let u : Fin 3 → ℝ := fun i => if i = 0 then 1-t.val else if i = 1 then t.val else 0
  refine ⟨u,?_,?_⟩
  · intro i
    obtain ⟨h₀,h₁⟩ : 0 ≤ t.val ∧ t.val ≤ 1 := t.property
    unfold u
    split_ifs <;> linarith
  · change 1-t.val + t.val + 0 = 1
    ring

@[simp] theorem seg₀ (t : Segment) : (seg t).val 0 = 1-t.val := rfl
@[simp] theorem seg₁ (t : Segment) : (seg t).val 1 = t.val := rfl
@[simp] theorem seg₂ (t : Segment) : (seg t).val 2 = 0 := rfl

theorem seg_cont : Continuous seg := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  fin_cases i
  · exact (continuous_const.sub continuous_subtype_val :
      Continuous (fun t : Segment => 1 - t.val))
  · exact continuous_subtype_val
  · exact continuous_const

theorem seg_injective : Injective seg :=
  fun _ _ e => Subtype.ext (congrArg (fun v : Tri => v.val 1) e)

theorem seg_onto {v : Tri} (h : v.val 2 = 0) : ∃ t : Segment, seg t = v := by
  let t : Segment := ⟨v.val 1,Tri.nn v 1,Tri.bound v 1⟩
  refine ⟨t,Subtype.ext ?_⟩
  funext i
  fin_cases i
  · change 1-v.val 1 = v.val 0
    linarith [v.property.2]
  · rfl
  · exact h.symm

/-- Only the two endpoint links and the absence of a fold in half-edge
interiors are required. No distinct-neighbour or simple-face assumption. -/
structure Fits (p : Pattern X) (endRel : D → D → Prop) (rev : D → D) (inc : D → X) : Prop where
  inj : Injective inc
  zero : ∀ d e, p.link 0 (inc d) (inc e) ↔ endRel d e
  one : ∀ d e, p.link 1 (inc d) (inc e) ↔ d = e ∨ rev d = e
  seam : ∀ d e, p.wall 2 (inc d) = inc e → d = e

namespace Fits
variable {p : Pattern X} {endRel : D → D → Prop} {rev : D → D} {inc : D → X}

theorem of_positive (hinj : Injective inc)
    (hzero : ∀ d e, p.link 0 (inc d) (inc e) ↔ endRel d e)
    (hone : ∀ d e, p.link 1 (inc d) (inc e) ↔ d = e ∨ rev d = e)
    (hpos : ∀ d, p.sign (inc d) = true) : Fits p endRel rev inc := by
  refine ⟨hinj,hzero,hone,?_⟩
  intro d e he
  have h := p.opposite 2 (inc d)
  rw [he,hpos,hpos] at h
  contradiction

variable [Fintype X] (h : Fits p endRel rev inc)

include h in
private theorem respects {a b : D × Segment} (he : join endRel rev a b) :
    p.proj (inc a.1,seg a.2) = p.proj (inc b.1,seg b.2) := by
  apply p.proj_eq.mpr
  rcases he with ⟨ha,hb,e⟩ | ⟨ha,hb,e⟩
  · have ht : a.2 = b.2 := Subtype.ext (ha.trans hb.symm)
    exact ⟨congrArg seg ht,p.tied_corner (i := 0) (by simp [ha]) ((h.zero _ _).mpr e)⟩
  · have ht : a.2 = b.2 := Subtype.ext (ha.trans hb.symm)
    exact ⟨congrArg seg ht,p.tied_corner (i := 1) (by simp [ha]) ((h.one _ _).mpr (.inr e))⟩

include h in
private theorem congr {a b : D × Segment} (he : Relation.EqvGen (join endRel rev) a b) :
    p.proj (inc a.1,seg a.2) = p.proj (inc b.1,seg b.2) := by
  induction he with
  | rel _ _ e => exact h.respects e
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def embed : Space endRel rev → p.Space :=
  Quotient.lift (fun a => p.proj (inc a.1,seg a.2)) (fun _ _ e => h.congr e)

@[simp] theorem embed_proj (a : D × Segment) :
    h.embed (proj endRel rev a) = p.proj (inc a.1,seg a.2) := rfl

include h in
private theorem equal_half {d e : D} {t : Segment}
    (tie : p.Tied (seg t) (inc d) (inc e)) :
    proj endRel rev (d,t) = proj endRel rev (e,t) := by
  by_cases a : t.val = 0
  · have l := p.link_at (i := 0) tie (by simp [a])
    apply Quotient.sound
    exact Relation.EqvGen.rel _ _
      (show join endRel rev (d,t) (e,t) from .inl ⟨a,a,(h.zero d e).mp l⟩)
  by_cases b : t.val = 1
  · have l := p.link_at (i := 1) tie (by simp [b])
    rcases (h.one d e).mp l with rfl | re
    · rfl
    · apply Quotient.sound
      exact Relation.EqvGen.rel _ _
        (show join endRel rev (d,t) (e,t) from .inr ⟨b,b,re⟩)
  have de : d = e := by
    rcases p.normal.mp tie with eq | ⟨l,hl,eq⟩ | ⟨m,hm,_⟩
    · exact h.inj eq
    · fin_cases l
      · change 1-t.val = 0 at hl
        exact (b (by linarith)).elim
      · exact (a hl).elim
      · exact h.seam d e eq
    · fin_cases m
      · change 1-t.val = 1 at hm
        exact (a (by linarith)).elim
      · exact (b hm).elim
      · change (0:ℝ) = 1 at hm
        linarith
  rw [de]

theorem injective : Injective h.embed := by
  intro x y e
  obtain ⟨⟨d,t⟩,rfl⟩ := onto endRel rev x
  obtain ⟨⟨d',u⟩,rfl⟩ := onto endRel rev y
  rw [embed_proj,embed_proj] at e
  obtain ⟨s,tie⟩ := p.proj_eq.mp e
  have eq : t = u := seg_injective s
  subst u
  exact h.equal_half tie

theorem range_embed : Set.range h.embed =
    {s | ∃ (d : D) (v : Tri), v.val 2 = 0 ∧ p.proj (inc d,v) = s} := by
  ext s
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨⟨d,t⟩,rfl⟩ := onto endRel rev z
    exact ⟨d,seg t,rfl,rfl⟩
  · rintro ⟨d,v,hv,rfl⟩
    obtain ⟨t,rfl⟩ := seg_onto hv
    exact ⟨proj endRel rev (d,t),rfl⟩

theorem range_all (cover : ∀ x, ∃ d, x = inc d ∨ x = p.wall 2 (inc d)) :
    Set.range h.embed = {s | p.weight 2 s = 0} := by
  rw [h.range_embed]
  ext s
  constructor
  · rintro ⟨d,v,hv,rfl⟩
    exact hv
  · intro hs
    obtain ⟨⟨x,v⟩,rfl⟩ := p.onto s
    change v.val 2 = 0 at hs
    obtain ⟨d,rfl | rfl⟩ := cover x
    · exact ⟨d,v,hs,rfl⟩
    · exact ⟨d,v,hs,p.proj_eq.mpr ⟨rfl,p.seam hs (inc d)⟩⟩

variable [TopologicalSpace D] [DiscreteTopology D] [TopologicalSpace X]

theorem continuous : Continuous h.embed := by
  apply (quotient endRel rev).continuous_iff.mpr
  have hi : Continuous inc := continuous_of_discreteTopology
  exact p.quotient.continuous.comp ((hi.comp continuous_fst).prodMk (seg_cont.comp continuous_snd))

variable [Fintype D] [DiscreteTopology X]

theorem closed_embedding : IsClosedEmbedding h.embed :=
  h.continuous.isClosedEmbedding h.injective

theorem embedding : IsEmbedding h.embed := h.closed_embedding.isEmbedding

theorem embedding_comp {S : Type} [TopologicalSpace S] {g : p.Space → S} (hg : IsEmbedding g) :
    IsEmbedding (g ∘ h.embed) := hg.comp h.embedding

end Fits
end GridGenus.Top.Skeleton
end
