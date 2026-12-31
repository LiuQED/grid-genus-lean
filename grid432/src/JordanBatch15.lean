import JordanBatch02
import JordanBatch03
import JordanBatch04
import JordanBatch05
import JordanBatch08
import JordanBatch09
import JordanBatch13
import JordanBatch14

-- Schoenflies.BoundaryContinuity2
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/



/-!
# Continuity at the Jordan curve, and `thm:square-extension`

The last three statements of the manuscript: `lem:crosscut-side-correspondence`,
`prop:boundary-continuity`, and the assembly of `thm:square-extension` from them.

`Schoenflies/BoundaryContinuity.lean` proves the statement with the real combinatorial content,
`lem:skeleton-crosscuts` (`Graph.IsStageOn.exists_crosscut`), for one finite
plane graph. This module takes the crosscuts as given and finishes the section.

## The construction inputs

This module isolates the construction-dependent data as explicit hypotheses. They are supplied
for the quantitative stage recursion in `Schoenflies/InteriorHomeomorphism.lean` and
`Schoenflies/BoundaryAnchors.lean`. Nothing else is assumed: `thm:jordan` and
`thm:general-crosscut` are used through `Schoenflies/JordanClosed.lean`, where their hypotheses
are supplied.

* **`prop:interior-homeomorphism`** enters as `IsHomeoOn F F' (inside C) (Plane.openSquare 0 1)`
  — the `Schoenflies.IsHomeoOn` shape of `Schoenflies/Inversion.lean`: a map, a named inverse,
  and the continuity and inverse laws on the two sets.
* **`lem:skeleton-crosscuts` + `prop:skeleton-agreement`** enter as
  `Schoenflies.HasAnchorCrosscuts`: for two distinct anchors `a, b` a crosscut `P` of `C` from
  `a` to `b`, a crosscut `P'` of `Q°` from `u a` to `u b`, and the agreement
  `F '' (P ∖ {a,b}) = P' ∖ {u a, u b}`. This is exactly what the finite skeleton homeomorphism
  produces once `Graph.IsStageOn.exists_crosscut` has been run in the stage containing `a`
  and `b` (see `Graph.IsStageOn.exists_isCrosscut` below, which does the packaging).
* **`lem:anchor-density`** enters as the two clauses `𝒜 ⊆ C` and `C ⊆ closure 𝒜`, plus its
  "incident with a nonboundary edge" clause in the germ form `Schoenflies.HasSpokes`: at an
  anchor `c`, arbitrarily small connected pieces `J` of the Jordan domain which cling to `c`
  and whose `F`-images cling to `u c`. That is the initial subarc of the spoke at `c`, and its
  image, which is the initial subarc of the target spoke — the *only* use the blueprint makes
  of the spokes, in the paragraph of `lem:crosscut-side-correspondence` beginning "Choose
  `c ∈ 𝒜` in the relative interior of `Aᵢ`".

`Schoenflies.HasLimitHomeomorphism` bundles the four over all curves, and
`Schoenflies.squareExtension_of_hasLimitHomeomorphism` derives
`Schoenflies.SquareExtension` — the exact `def` of
`Schoenflies/Endgame.lean` — from it. The proof of `HasLimitHomeomorphism` assembled in
`Schoenflies/JordanSchoenflies.lean` closes the full theorem.

## The two arguments

*Which side maps to which side* is `Schoenflies.crosscut_side_correspondence`. The homeomorphism
of the interiors carries `Int(C) ∖ P` onto `Q° ∖ P'` (`Schoenflies.image_inside_sdiff`), hence
carries each of the two components onto one of the two; the labels are pinned by a spoke germ
`J` at an anchor `c` in the relative interior of `A₁`. `J` is connected, misses `P` because it
is small and `c ∉ P`, so it lies in one side; `c ∈ closure J` and `closure(Uᵢ) ∩ C = Aᵢ` force
that side to be `U₁`. The same two facts on the target, applied to `F '' J`, force `F '' U₁` to
be `U'₁`.

*Boundary continuity* is `Schoenflies.tendsto_nhdsWithin_inside`. The blueprint argues on a
subsequence; the filter form of the same argument avoids extracting one. If `F` does not tend
to `u p` along `𝓝[Int C] p`, then `l' = 𝓝[Int C] p ⊓ 𝓟 (F⁻¹ Wᶜ)` is a nonzero filter for some
open `W ∋ u p`, and compactness of `Q` gives a cluster point `q ∈ Wᶜ` of `F` along `l'`. If
`q ∈ Q°` then pushing `l'` through `F'` shows `p = F' q ∈ Int(C)`, impossible. Otherwise
`q ∈ S`; anchors `a, b` separating `p` from `r = u⁻¹ q` give a crosscut whose `p`-side contains
every point of `Int(C)` near `p`, so `l'` sits on that side, so `q` lies in the closure of the
corresponding target side, whose trace on `S` is `u(A₁)` — and `r ∉ A₁`.

## Blueprint

* `Graph.IsStageOn.exists_isCrosscut` — **`lem:skeleton-crosscuts`** repackaged as
  `Schoenflies.IsCrosscut`, the form `thm:general-crosscut` consumes.
* `Schoenflies.IsCutPair.separates`, `Schoenflies.exists_separating_anchors` — the selection
  step of `prop:boundary-continuity`: two anchors putting two prescribed points of the curve on
  opposite arcs. Uses **`lem:anchor-density`** through the density hypothesis alone.
* `Schoenflies.IsCrosscut.image_of_injOn`, `Schoenflies.image_sdiff_eq_of_eqOn` — the two
  steps a consumer performs to discharge `Schoenflies.HasAnchorCrosscuts` from a finite skeleton
  homeomorphism. No blueprint statement of their own; they are the second paragraph of the
  proof of **`lem:skeleton-crosscuts`**, "the finite skeleton homeomorphism sends `P` to a
  simple path `P'`".
* `Schoenflies.crosscut_side_correspondence` — **`lem:crosscut-side-correspondence`**.
* `Schoenflies.extendByBoundary`, `Schoenflies.tendsto_nhdsWithin_inside`,
  `Schoenflies.boundary_continuity` — **`prop:boundary-continuity`**.
* `Schoenflies.isHomeoOn_extendByBoundary`,
  `Schoenflies.squareExtension_of_hasLimitHomeomorphism` —
  **`thm:square-extension`**.
-/

open Bornology Filter Metric Schoenflies Set Topology
open scoped Graph

namespace Graph

/-- **`lem:skeleton-crosscuts`, packaged for `thm:general-crosscut`.** The crosscut that
`Graph.IsStageOn.exists_crosscut` extracts from a stage drawn in the closed Jordan domain is a
`Schoenflies.IsCrosscut` of `C`, which is the configuration every consumer downstream takes.

This is only a repackaging; all the work is in `Schoenflies/BoundaryContinuity.lean`. -/
theorem IsStageOn.exists_isCrosscut {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane}
    {C : Set Plane} [G.Finite] (h : IsStageOn G drawing C (Schoenflies.inside C))
    (hC : Schoenflies.IsJordanCurve C) {a b : Plane} (hab : a ≠ b) (haC : a ∈ C) (hbC : b ∈ C)
    (ha : ∃ e, G.Inc e a ∧ Nonboundary drawing C e)
    (hb : ∃ e, G.Inc e b ∧ Nonboundary drawing C e) :
    ∃ P ⊆ pointSet G drawing, Schoenflies.IsCrosscut C P a b := by
  obtain ⟨P, hPsub, hPpoly, hParc, -, hPD⟩ := h.exists_crosscut hab haC hbC ha hb
  exact ⟨P, hPsub, ⟨hC, hParc, hPpoly, haC, hbC, hPD⟩⟩

end Graph

namespace Schoenflies

variable {C 𝒜 A₁ A₂ B₁ B₂ P P' : Set Plane} {u v F F' : Plane → Plane} {a b p r : Plane}

/-! ### Two elementary facts about the model square

`Q° = Int(S)`: the open square is the Jordan domain of the model curve. This is the bridge
between the shape `prop:interior-homeomorphism` is stated in (a homeomorphism onto
`Plane.openSquare 0 1`) and the shape `thm:general-crosscut` speaks in (`inside modelCurve`). -/

/-- The Jordan domain of the model curve is the open square. -/
theorem inside_modelCurve : inside modelCurve = Plane.openSquare 0 1 := by
  rw [modelCurve_eq_frontier]
  exact inside_frontier_closedSquare 0 1

/-- The closed square is compact. -/
theorem isCompact_closedSquare (c : Plane) (r : ℝ) : IsCompact (Plane.closedSquare c r) :=
  Metric.isCompact_of_isClosed_isBounded (Plane.isClosed_closedSquare c r)
    (Plane.isBounded_closedSquare c r)

/-! ### Pushing arcs forward

`lem:crosscut-side-correspondence` labels the target sides by `u(A₁)` and `u(A₂)`, so the two
target arcs have to be produced as images. Nothing here is specific to the square. -/

/-- The image of an arc under a map continuous and injective on a set containing it. -/
theorem IsArcBetween.image_of_injOn {A S : Set Plane} {p q : Plane} {f : Plane → Plane}
    (h : IsArcBetween A p q) (hAS : A ⊆ S) (hcont : ContinuousOn f S) (hinj : InjOn f S) :
    IsArcBetween (f '' A) (f p) (f q) := by
  obtain ⟨g, hg, hgi, hgim, hg0, hg1⟩ := h
  have hmem : ∀ t ∈ unitInterval, g t ∈ S := by
    intro t ht
    exact hAS (hgim ▸ mem_image_of_mem g ht)
  refine ⟨f ∘ g, hcont.comp hg hmem, ?_, ?_, by simp [hg0], by simp [hg1]⟩
  · intro s hs t ht hst
    exact hgi hs ht (hinj (hmem s hs) (hmem t ht) hst)
  · rw [← hgim, image_comp]

/-- The image of a cut pair. -/
theorem IsCutPair.image {f : Plane → Plane} (h : IsCutPair C a b A₁ A₂)
    (hcont : ContinuousOn f C) (hinj : InjOn f C) :
    IsCutPair (f '' C) (f a) (f b) (f '' A₁) (f '' A₂) where
  fst := h.fst.image_of_injOn h.fst_subset hcont hinj
  snd := h.snd.image_of_injOn h.snd_subset hcont hinj
  union_eq := by rw [← image_union, h.union_eq]
  inter_eq := by
    rw [← hinj.image_inter h.fst_subset h.snd_subset, h.inter_eq, image_pair]

/-- The image of a cut pair under a restricted homeomorphism, in the form the target side of
`lem:crosscut-side-correspondence` needs it. -/
theorem IsCutPair.image_of_isHomeoOn {T : Set Plane} (h : IsCutPair C a b A₁ A₂)
    (hu : IsHomeoOn u v C T) : IsCutPair T (u a) (u b) (u '' A₁) (u '' A₂) := by
  have h' := h.image hu.continuousOn hu.injOn
  rwa [hu.image_eq] at h'

/-! ### Anchors that separate

The selection step of `prop:boundary-continuity`. Given two distinct points `p, r` of the curve
and a dense set `𝒜` of anchors, we need anchors `a, b` with `p` and `r` on opposite arcs of `C`
from `a` to `b`. Density produces one anchor on each of the two open arcs of `C` from `p` to
`r`; the separation is then automatic, because an arc from `a` to `b` avoiding `p` and `r`
would be a connected subset of `C ∖ {p, r}` meeting both of its two (relatively open) halves. -/

/-- **A dense set meets the relative interior of either arc of a cut pair.** The one use
`lem:anchor-density` is put to. -/
theorem exists_anchor_mem_arc (hsub : 𝒜 ⊆ C) (hdense : C ⊆ closure 𝒜)
    (hcut : IsCutPair C a b A₁ A₂) : ∃ c ∈ 𝒜, c ∈ A₁ ∧ c ∉ A₂ := by
  -- an arc is more than its two endpoints, and the two endpoints are all that `A₂` shares
  obtain ⟨z, hzA, hz⟩ := not_subset.1 hcut.fst.not_subset_pair
  have hzA2 : z ∉ A₂ := fun h => hz (by rw [← hcut.inter_eq]; exact ⟨hzA, h⟩)
  have hA2closed : IsClosed A₂ := hcut.snd.isArc.isClosed
  obtain ⟨c, hcmem, hc⟩ :=
    mem_closure_iff.1 (hdense (hcut.fst_subset hzA)) _ hA2closed.isOpen_compl hzA2
  have hcC : c ∈ A₁ ∪ A₂ := by rw [hcut.union_eq]; exact hsub hc
  exact ⟨c, hc, hcC.resolve_right hcmem, hcmem⟩

/-- **Two anchors on opposite open arcs separate.** If `a` lies on the open arc `B₁ ∖ {p, r}`
and `b` on the opposite one, then any pair of arcs cutting `C` at `a` and `b` puts `p` and `r`
on different arcs.

The proof is the one separation argument of the section: an arc from `a` to `b` missing both
`p` and `r` is a connected subset of `C ∖ {p, r} = (C ∖ B₂) ∪ (C ∖ B₁)`, a union of two
relatively open pieces, and it meets both — because `a` is in the first and `b` in the
second. -/
theorem IsCutPair.separates (hB : IsCutPair C p r B₁ B₂) (hA : IsCutPair C a b A₁ A₂)
    (ha' : a ∉ B₂) (hb' : b ∉ B₁) :
    (p ∈ A₁ ∧ r ∈ A₂) ∨ (p ∈ A₂ ∧ r ∈ A₁) := by
  have hpB : p ∈ B₁ ∩ B₂ := by rw [hB.inter_eq]; exact Or.inl rfl
  have hrB : r ∈ B₁ ∩ B₂ := by rw [hB.inter_eq]; exact Or.inr rfl
  -- no arc of the pair can hold both `p` and `r`
  have key : ∀ A : Set Plane, IsArcBetween A a b → A ⊆ C → p ∉ A → r ∉ A → False := by
    intro A hAarc hAC hpA hrA
    have hcov : A ⊆ B₂ᶜ ∪ B₁ᶜ := by
      intro z hz
      by_contra hcon
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hcon
      have : z ∈ ({p, r} : Set Plane) := by rw [← hB.inter_eq]; exact ⟨hcon.2, hcon.1⟩
      rcases this with rfl | rfl
      · exact hpA hz
      · exact hrA hz
    have hempty : ∀ z ∈ A, z ∈ B₂ᶜ → z ∉ B₁ᶜ := by
      intro z hz hz2 hz1
      have : z ∈ B₁ ∪ B₂ := by rw [hB.union_eq]; exact hAC hz
      exact this.elim hz1 hz2
    obtain ⟨z, hzA, hz2, hz1⟩ :=
      hAarc.isArc.isConnected.2 _ _ (hB.snd.isArc.isClosed.isOpen_compl)
        (hB.fst.isArc.isClosed.isOpen_compl) hcov ⟨a, hAarc.left_mem, ha'⟩
        ⟨b, hAarc.right_mem, hb'⟩
    exact hempty z hzA hz2 hz1
  -- `p` and `r` are each on exactly one of the two arcs
  have hpne : p ≠ a ∧ p ≠ b := ⟨fun h => ha' (h ▸ hpB.2), fun h => hb' (h ▸ hpB.1)⟩
  have hrne : r ≠ a ∧ r ≠ b := ⟨fun h => ha' (h ▸ hrB.2), fun h => hb' (h ▸ hrB.1)⟩
  have hone : ∀ z : Plane, z ∈ C → z ≠ a → z ≠ b → (z ∈ A₁ ∧ z ∉ A₂) ∨ (z ∈ A₂ ∧ z ∉ A₁) := by
    intro z hzC hza hzb
    have hboth : ¬ (z ∈ A₁ ∧ z ∈ A₂) := by
      intro h
      have : z ∈ ({a, b} : Set Plane) := by rw [← hA.inter_eq]; exact h
      rcases this with h' | h'
      · exact hza h'
      · exact hzb h'
    have : z ∈ A₁ ∪ A₂ := by rw [hA.union_eq]; exact hzC
    rcases this with h | h
    · exact Or.inl ⟨h, fun h' => hboth ⟨h, h'⟩⟩
    · exact Or.inr ⟨h, fun h' => hboth ⟨h', h⟩⟩
  have hpC : p ∈ C := by rw [← hB.union_eq]; exact Or.inl hpB.1
  have hrC : r ∈ C := by rw [← hB.union_eq]; exact Or.inl hrB.1
  rcases hone p hpC hpne.1 hpne.2 with ⟨hp1, hp2⟩ | ⟨hp2, hp1⟩ <;>
    rcases hone r hrC hrne.1 hrne.2 with ⟨hr1, hr2⟩ | ⟨hr2, hr1⟩
  · exact absurd (key A₂ hA.snd hA.snd_subset hp2 hr2) not_false
  · exact Or.inl ⟨hp1, hr2⟩
  · exact Or.inr ⟨hp2, hr1⟩
  · exact absurd (key A₁ hA.fst hA.fst_subset hp1 hr1) not_false

/-- **The selection step of `prop:boundary-continuity`.** Two distinct points of the curve are
separated by two anchors of any dense set of anchors. -/
theorem exists_separating_anchors (hC : IsJordanCurve C) (hsub : 𝒜 ⊆ C) (hdense : C ⊆ closure 𝒜)
    (hp : p ∈ C) (hr : r ∈ C) (hpr : p ≠ r) :
    ∃ a ∈ 𝒜, ∃ b ∈ 𝒜, ∃ A₁ A₂ : Set Plane, a ≠ b ∧ IsCutPair C a b A₁ A₂ ∧
      p ∈ A₁ ∧ p ∉ A₂ ∧ r ∈ A₂ ∧ r ∉ A₁ := by
  obtain ⟨B₁, B₂, hB⟩ := exists_isCutPair hC hp hr hpr
  obtain ⟨a, ha𝒜, haB, haB'⟩ := exists_anchor_mem_arc hsub hdense hB
  obtain ⟨b, hb𝒜, hbB, hbB'⟩ := exists_anchor_mem_arc hsub hdense hB.symm
  have hab : a ≠ b := fun h => haB' (h ▸ hbB)
  obtain ⟨A₁, A₂, hA⟩ := exists_isCutPair hC (hsub ha𝒜) (hsub hb𝒜) hab
  -- the two points are not the anchors, so each lies on exactly one arc
  have hpB : p ∈ B₁ ∩ B₂ := by rw [hB.inter_eq]; exact Or.inl rfl
  have hrB : r ∈ B₁ ∩ B₂ := by rw [hB.inter_eq]; exact Or.inr rfl
  have hsplit : ∀ (D₁ D₂ : Set Plane), IsCutPair C a b D₁ D₂ → ∀ z : Plane,
      z ∈ B₁ ∩ B₂ → z ∈ D₁ → z ∉ D₂ := by
    intro D₁ D₂ hD z hz hzD hzD'
    have : z ∈ ({a, b} : Set Plane) := by rw [← hD.inter_eq]; exact ⟨hzD, hzD'⟩
    rcases this with rfl | rfl
    · exact haB' hz.2
    · exact hbB' hz.1
  rcases hB.separates hA haB' hbB' with ⟨hp1, hr2⟩ | ⟨hp2, hr1⟩
  · exact ⟨a, ha𝒜, b, hb𝒜, A₁, A₂, hab, hA, hp1, hsplit A₁ A₂ hA p hpB hp1, hr2,
      hsplit A₂ A₁ hA.symm r hrB hr2⟩
  · exact ⟨a, ha𝒜, b, hb𝒜, A₂, A₁, hab, hA.symm, hp2, hsplit A₂ A₁ hA.symm p hpB hp2, hr1,
      hsplit A₁ A₂ hA r hrB hr1⟩

/-! ### The hypotheses

Two predicates, one for each thing that is still being built. Both are *statements about one
curve*, so a consumer can discharge them curve by curve. -/

/-- **`lem:skeleton-crosscuts` together with `prop:skeleton-agreement`**, as
`lem:crosscut-side-correspondence` consumes them: any two distinct anchors are joined by a
crosscut `P` of `C`, whose image under the limit map is a crosscut `P'` of the open square from
`u a` to `u b`.

The agreement clause is stated on `P ∖ {a, b}`, which by `IsCrosscut.inter_eq` is exactly
`P ∩ Int(C)` — the part of the crosscut on which `F` is defined at all. -/
def HasAnchorCrosscuts (C 𝒜 : Set Plane) (u F : Plane → Plane) : Prop :=
  ∀ ⦃a b : Plane⦄, a ∈ 𝒜 → b ∈ 𝒜 → a ≠ b → ∃ P P' : Set Plane,
    IsCrosscut C P a b ∧ IsCrosscut modelCurve P' (u a) (u b) ∧
      F '' (P \ {a, b}) = P' \ {u a, u b}

/-- **The spokes at the anchors.** At an anchor `c` there are arbitrarily small connected
pieces `J` of the Jordan domain clinging to `c` whose `F`-images cling to `u c`.

This is the germ of the nonboundary edge that `lem:anchor-density` attaches to `c`: `J` is an
initial subarc of that edge with the endpoint `c` removed, and `F '' J` is the corresponding
initial subarc of the target edge, which ends at `u c` because the finite skeleton
homeomorphism sends `c` to `u c`. Nothing else about the spokes is used anywhere. -/
def HasSpokes (C 𝒜 : Set Plane) (u F : Plane → Plane) : Prop :=
  ∀ c ∈ 𝒜, ∀ ε > 0, ∃ J : Set Plane, J ⊆ inside C ∧ IsPreconnected J ∧ J ⊆ ball c ε ∧
    c ∈ closure J ∧ u c ∈ closure (F '' J)

/-! ### Discharging `HasAnchorCrosscuts` from a skeleton homeomorphism

The two steps a consumer has to perform, isolated so that they need not be reinvented: the
image of a crosscut under the finite skeleton homeomorphism is again a crosscut, and the
agreement clause follows from agreement of the limit map with that homeomorphism on the
crosscut. Neither says anything about the square, so both apply to the source and the target
side of any of the stages. -/

/-- **The image of a crosscut is a crosscut.** All that is asked of the map is continuity and
injectivity on a set containing the crosscut, plus the two clauses that are genuinely about the
target configuration: the image is polygonal, and everything but its two endpoints lies in the
target Jordan domain. -/
theorem IsCrosscut.image_of_injOn {C' Sk : Set Plane} {g : Plane → Plane}
    (hP : IsCrosscut C P a b) (hPSk : P ⊆ Sk) (hcont : ContinuousOn g Sk) (hinj : InjOn g Sk)
    (hC' : IsJordanCurve C') (hpoly : IsPolygonal (g '' P)) (ha : g a ∈ C') (hb : g b ∈ C')
    (hint : g '' (P \ {a, b}) ⊆ inside C') : IsCrosscut C' (g '' P) (g a) (g b) := by
  refine ⟨hC', hP.arc.image_of_injOn hPSk hcont hinj, hpoly, ha, hb, ?_⟩
  rintro z ⟨⟨w, hwP, rfl⟩, hz⟩
  refine hint ⟨w, ⟨hwP, ?_⟩, rfl⟩
  rintro (rfl | rfl)
  · exact hz (Or.inl rfl)
  · exact hz (Or.inr rfl)

/-- **The agreement clause of `Schoenflies.HasAnchorCrosscuts`**, from agreement of the limit
map with the skeleton homeomorphism on the part of the crosscut that lies in the domain. -/
theorem image_sdiff_eq_of_eqOn {Sk : Set Plane} {g : Plane → Plane} (hPSk : P ⊆ Sk)
    (hinj : InjOn g Sk) (ha : a ∈ P) (hb : b ∈ P) (hFg : EqOn F g (P \ {a, b})) :
    F '' (P \ {a, b}) = g '' P \ {g a, g b} := by
  rw [hFg.image_eq, (hinj.mono hPSk).image_sdiff_subset (pair_subset ha hb), image_pair]

/-! ### `lem:crosscut-side-correspondence` -/

/-- Removing a crosscut from the Jordan domain is the same as removing its interior: the two
endpoints are on the curve and so are not in the domain to begin with. -/
theorem inside_sdiff_crosscut (h : IsCrosscut C P a b) :
    inside C \ P = inside C \ (P \ {a, b}) := by
  refine Set.ext fun z => ⟨fun hz => ⟨hz.1, fun h' => hz.2 h'.1⟩, fun hz => ⟨hz.1, fun h' => ?_⟩⟩
  have hzab : z ∈ ({a, b} : Set Plane) := by
    by_contra hcon
    exact hz.2 ⟨h', hcon⟩
  rcases hzab with rfl | rfl
  · exact inside_subset_compl hz.1 h.left_mem
  · exact inside_subset_compl hz.1 h.right_mem

/-- **The limit map carries `Int(C) ∖ P` onto `Q° ∖ P'`.** This is the whole use made of
`prop:skeleton-agreement`: it turns a homeomorphism of the interiors into a homeomorphism of
the cut interiors. -/
theorem image_inside_sdiff (hF : IsHomeoOn F F' (inside C) (Plane.openSquare 0 1))
    (hP : IsCrosscut C P a b) (hP' : IsCrosscut modelCurve P' (u a) (u b))
    (hagree : F '' (P \ {a, b}) = P' \ {u a, u b}) :
    F '' (inside C \ P) = inside modelCurve \ P' := by
  have hFin : F '' inside C = inside modelCurve := by rw [hF.image_eq, inside_modelCurve]
  rw [inside_sdiff_crosscut hP, hF.injOn.image_sdiff_subset hP.sdiff_subset, hagree, hFin,
    ← inside_sdiff_crosscut hP']

/-- **`lem:crosscut-side-correspondence`, one inclusion.** The side of the crosscut whose
closure meets `C` in `A₁` is carried into the side of the target crosscut whose closure meets
`S` in `u(A₁)`.

This is where the spokes are used, and the only place. -/
theorem image_crosscut_side_subset (hu : IsHomeoOn u v C modelCurve)
    (hF : IsHomeoOn F F' (inside C) (Plane.openSquare 0 1))
    (hsub : 𝒜 ⊆ C) (hdense : C ⊆ closure 𝒜) (hspoke : HasSpokes C 𝒜 u F)
    (hcut : IsCutPair C a b A₁ A₂) (hP : IsCrosscut C P a b)
    (hP' : IsCrosscut modelCurve P' (u a) (u b)) (hagree : F '' (P \ {a, b}) = P' \ {u a, u b}) :
    F '' inside (A₁ ∪ P) ⊆ inside (u '' A₁ ∪ P') := by
  classical
  have hcut' : IsCutPair modelCurve (u a) (u b) (u '' A₁) (u '' A₂) :=
    hcut.image_of_isHomeoOn hu
  obtain ⟨hsrc1, hsrc2, -, -, -, -, -, -, hsrc9, hsrc10⟩ := crosscut_theorem hP hcut
  obtain ⟨htgt1, htgt2, -, -, -, -, -, -, htgt9, htgt10⟩ := crosscut_theorem hP' hcut'
  have hdiff := image_inside_sdiff hF hP hP' hagree
  -- the four sides, and their openness
  have hopenS : ∀ A : Set Plane, IsArcBetween A a b → IsOpen (inside (A ∪ P)) := fun A hA =>
    isOpen_inside (hA.isArc.isCompact.union hP.arc.isArc.isCompact).isClosed
  have hopenT : ∀ A : Set Plane, IsArcBetween A (u a) (u b) → IsOpen (inside (A ∪ P')) :=
    fun A hA => isOpen_inside (hA.isArc.isCompact.union hP'.arc.isArc.isCompact).isClosed
  have hS1 := hopenS A₁ hcut.fst
  have hS2 := hopenS A₂ hcut.snd
  have hT1 := hopenT _ hcut'.fst
  have hT2 := hopenT _ hcut'.snd
  -- the image of the first side is connected and lands in the union of the two target sides
  have hW1sub : inside (A₁ ∪ P) ⊆ inside C \ P := by rw [hsrc1]; exact subset_union_left
  have hconn : IsPreconnected (F '' inside (A₁ ∪ P)) := by
    refine IsPreconnected.image ?_ F (hF.continuousOn.mono fun z hz => (hW1sub hz).1)
    exact ((jordan_curve_theorem (hP.isJordanCurve_union hcut)).isConnected_inside).2
  have himsub : F '' inside (A₁ ∪ P) ⊆ inside (u '' A₁ ∪ P') ∪ inside (u '' A₂ ∪ P') := by
    rw [← htgt1, ← hdiff]
    exact image_mono hW1sub
  -- it therefore lands in one of the two; the spoke germ says which
  by_cases hmeet : (F '' inside (A₁ ∪ P) ∩ inside (u '' A₁ ∪ P')).Nonempty
  · exact hconn.subset_left_of_subset_union hT1 hT2 htgt2 himsub hmeet
  rw [not_nonempty_iff_eq_empty] at hmeet
  exfalso
  have hother : F '' inside (A₁ ∪ P) ⊆ inside (u '' A₂ ∪ P') := by
    intro w hw
    refine (himsub hw).resolve_left fun h' => ?_
    exact (eq_empty_iff_forall_notMem.1 hmeet w) ⟨hw, h'⟩
  -- an anchor in the relative interior of `A₁`
  obtain ⟨c, hc𝒜, hcA1, hcA2⟩ := exists_anchor_mem_arc hsub hdense hcut
  have hcC : c ∈ C := hsub hc𝒜
  have hca : c ≠ a := fun h => hcA2 (h ▸ hcut.snd.left_mem)
  have hcb : c ≠ b := fun h => hcA2 (h ▸ hcut.snd.right_mem)
  -- the anchor is off the crosscut, so a small ball around it misses the crosscut
  have hcP : c ∉ P := by
    intro h
    have : c ∈ ({a, b} : Set Plane) := by rw [← hP.inter_eq]; exact ⟨h, hcC⟩
    rcases this with h' | h'
    · exact hca h'
    · exact hcb h'
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.1 hP.arc.isArc.isClosed.isOpen_compl c hcP
  obtain ⟨J, hJin, hJconn, hJball, hJc, hJuc⟩ := hspoke c hc𝒜 ε hε
  have hJsub : J ⊆ inside C \ P := fun z hz => ⟨hJin hz, hball (hJball hz)⟩
  have hJcov : J ⊆ inside (A₁ ∪ P) ∪ inside (A₂ ∪ P) := by rw [← hsrc1]; exact hJsub
  -- the germ lies on the `A₁` side, because it clings to `c ∈ A₁ ∖ A₂`
  have hJ1 : J ⊆ inside (A₁ ∪ P) := by
    by_cases hJ1 : (J ∩ inside (A₁ ∪ P)).Nonempty
    · exact hJconn.subset_left_of_subset_union hS1 hS2 hsrc2 hJcov hJ1
    · rw [not_nonempty_iff_eq_empty] at hJ1
      have hJ2 : J ⊆ inside (A₂ ∪ P) := fun z hz =>
        (hJcov hz).resolve_left fun h' => (eq_empty_iff_forall_notMem.1 hJ1 z) ⟨hz, h'⟩
      have : c ∈ A₂ := by
        rw [← hsrc10]
        exact ⟨closure_mono hJ2 hJc, hcC⟩
      exact absurd this hcA2
  -- so its image lies on the `u(A₁)` side, contradicting `hother`
  have : u c ∈ u '' A₂ := by
    rw [← htgt10]
    refine ⟨closure_mono (subset_trans (image_mono hJ1) hother) hJuc, hu.mapsTo hcC⟩
  obtain ⟨w, hwA2, hw⟩ := this
  exact hcA2 (hu.injOn (hcut.snd_subset hwA2) hcC hw ▸ hwA2)

/-- **`lem:crosscut-side-correspondence`.** The limit map carries each side of a crosscut onto
the side of the target crosscut carrying the corresponding boundary arc.

The sides are named the way `Schoenflies.crosscut_theorem` names them: `inside (Aᵢ ∪ P)` is the
component of `Int(C) ∖ P` whose closure meets `C` exactly in `Aᵢ`. -/
theorem crosscut_side_correspondence (hu : IsHomeoOn u v C modelCurve)
    (hF : IsHomeoOn F F' (inside C) (Plane.openSquare 0 1))
    (hsub : 𝒜 ⊆ C) (hdense : C ⊆ closure 𝒜) (hspoke : HasSpokes C 𝒜 u F)
    (hcut : IsCutPair C a b A₁ A₂) (hP : IsCrosscut C P a b)
    (hP' : IsCrosscut modelCurve P' (u a) (u b)) (hagree : F '' (P \ {a, b}) = P' \ {u a, u b}) :
    F '' inside (A₁ ∪ P) = inside (u '' A₁ ∪ P') ∧
      F '' inside (A₂ ∪ P) = inside (u '' A₂ ∪ P') := by
  have hcut' : IsCutPair modelCurve (u a) (u b) (u '' A₁) (u '' A₂) :=
    hcut.image_of_isHomeoOn hu
  have h1 := image_crosscut_side_subset hu hF hsub hdense hspoke hcut hP hP' hagree
  have h2 := image_crosscut_side_subset hu hF hsub hdense hspoke hcut.symm hP hP' hagree
  obtain ⟨hsrc1, -⟩ := crosscut_theorem hP hcut
  obtain ⟨htgt1, htgt2, -⟩ := crosscut_theorem hP' hcut'
  have hdiff := image_inside_sdiff hF hP hP' hagree
  -- the two images cover the two target sides, so each inclusion is an equality
  have hcover : F '' inside (A₁ ∪ P) ∪ F '' inside (A₂ ∪ P) =
      inside (u '' A₁ ∪ P') ∪ inside (u '' A₂ ∪ P') := by
    rw [← image_union, ← hsrc1, hdiff, htgt1]
  constructor
  · refine subset_antisymm h1 fun w hw => ?_
    have : w ∈ F '' inside (A₁ ∪ P) ∪ F '' inside (A₂ ∪ P) := by
      rw [hcover]; exact Or.inl hw
    exact this.resolve_right fun h' => Set.disjoint_left.1 htgt2 hw (h2 h')
  · refine subset_antisymm h2 fun w hw => ?_
    have : w ∈ F '' inside (A₁ ∪ P) ∪ F '' inside (A₂ ∪ P) := by
      rw [hcover]; exact Or.inr hw
    exact this.resolve_left fun h' => Set.disjoint_left.1 htgt2 (h1 h') hw

/-! ### `prop:boundary-continuity` -/

/-- The blueprint's `F̄`: the limit map on the Jordan domain and the boundary homeomorphism on
the curve. It is `Schoenflies.paste`, which comes with its two evaluation lemmas. -/
noncomputable def extendByBoundary (C : Set Plane) (u F : Plane → Plane) : Plane → Plane :=
  paste C u F

theorem extendByBoundary_of_mem {z : Plane} (hz : z ∈ C) : extendByBoundary C u F z = u z :=
  paste_of_mem hz

theorem extendByBoundary_of_notMem {z : Plane} (hz : z ∉ C) : extendByBoundary C u F z = F z :=
  paste_of_notMem hz

/-- **`prop:boundary-continuity`, the substance.** Approaching a point `p` of the curve from
inside, the limit map tends to `u p`.

The blueprint extracts a subsequence; the same argument runs on the filter
`l' = 𝓝[Int C] p ⊓ 𝓟 (F⁻¹ Wᶜ)` without extracting one. -/
theorem tendsto_nhdsWithin_inside (hC : IsJordanCurve C) (hu : IsHomeoOn u v C modelCurve)
    (hF : IsHomeoOn F F' (inside C) (Plane.openSquare 0 1))
    (hsub : 𝒜 ⊆ C) (hdense : C ⊆ closure 𝒜)
    (hcross : HasAnchorCrosscuts C 𝒜 u F) (hspoke : HasSpokes C 𝒜 u F) (hp : p ∈ C) :
    Tendsto F (𝓝[inside C] p) (𝓝 (u p)) := by
  classical
  by_contra hcon
  rw [Filter.tendsto_def] at hcon
  push Not at hcon
  obtain ⟨s, hs, hsnot⟩ := hcon
  obtain ⟨W, hWs, hWopen, hWmem⟩ := _root_.mem_nhds_iff.1 hs
  have hWnot : F ⁻¹' W ∉ 𝓝[inside C] p := fun h =>
    hsnot (mem_of_superset h (preimage_mono hWs))
  -- the filter of approach that stays away from `W`
  set l' : Filter Plane := 𝓝[inside C] p ⊓ 𝓟 (F ⁻¹' Wᶜ) with hl'
  haveI : l'.NeBot := by
    refine ⟨fun h => hWnot ?_⟩
    rw [hl', Filter.inf_principal_eq_bot] at h
    simpa using h
  have hl'in : inside C ∈ l' := mem_inf_of_left self_mem_nhdsWithin
  have hl'W : F ⁻¹' Wᶜ ∈ l' := mem_inf_of_right (mem_principal_self _)
  have hl'p : l' ≤ 𝓝 p := le_trans inf_le_left nhdsWithin_le_nhds
  -- compactness of the square gives a cluster point of the image
  have hmapK : map F l' ≤ 𝓟 (Plane.closedSquare 0 1) := by
    rw [le_principal_iff, mem_map]
    filter_upwards [hl'in] with z hz using Plane.openSquare_subset_closedSquare 0 1 (hF.mapsTo hz)
  obtain ⟨q, hqK, hqcl⟩ := (isCompact_closedSquare 0 1).exists_clusterPt hmapK
  have hqW : q ∈ Wᶜ := by
    have hle : map F l' ≤ 𝓟 Wᶜ := by rw [le_principal_iff]; exact hl'W
    have := mem_closure_iff_clusterPt.2 (hqcl.mono hle)
    rwa [hWopen.isClosed_compl.closure_eq] at this
  have hqne : q ≠ u p := fun h => hqW (h ▸ hWmem)
  -- the cluster point lies on the boundary of the square: otherwise the inverse map would
  -- send it back to `p`, which is not an interior point
  have hqcurve : q ∈ modelCurve := by
    by_contra hq
    have hqopen : q ∈ Plane.openSquare 0 1 := by
      rw [← closedSquare_sdiff_modelCurve]; exact ⟨hqK, hq⟩
    have hmapO : map F l' ≤ 𝓟 (Plane.openSquare 0 1) := by
      rw [le_principal_iff, mem_map]
      filter_upwards [hl'in] with z hz using hF.mapsTo hz
    set m : Filter Plane := 𝓝 q ⊓ map F l' with hm
    haveI : m.NeBot := hqcl
    have hm1 : m ≤ 𝓝[Plane.openSquare 0 1] q :=
      le_inf inf_le_left (le_trans inf_le_right hmapO)
    have h1 : Tendsto F' m (𝓝 (F' q)) := (hF.continuousOn_inv q hqopen).mono_left hm1
    have h2 : Tendsto F' m (𝓝 p) := by
      refine le_trans (map_mono (inf_le_right : m ≤ map F l')) ?_
      rw [Filter.map_map]
      have heq : (F' ∘ F) =ᶠ[l'] id := by
        filter_upwards [hl'in] with z hz using hF.invOn.1 hz
      rw [Filter.map_congr heq, Filter.map_id]
      exact hl'p
    have hpin : p ∈ inside C := tendsto_nhds_unique h1 h2 ▸ hF.mapsTo_inv hqopen
    exact inside_subset_compl hpin hp
  -- the boundary case: separate `p` from the preimage of `q` by two anchors
  have hrC : v q ∈ C := hu.mapsTo_inv hqcurve
  have hur : u (v q) = q := hu.invOn.2 hqcurve
  have hpr : p ≠ v q := fun h => hqne (by rw [← hur, ← h])
  obtain ⟨a, ha𝒜, b, hb𝒜, A₁, A₂, hab, hcut, hpA1, hpA2, hrA2, hrA1⟩ :=
    exists_separating_anchors hC hsub hdense hp hrC hpr
  obtain ⟨P, P', hP, hP', hagree⟩ := hcross ha𝒜 hb𝒜 hab
  have hcut' : IsCutPair modelCurve (u a) (u b) (u '' A₁) (u '' A₂) :=
    hcut.image_of_isHomeoOn hu
  have hside := image_crosscut_side_subset hu hF hsub hdense hspoke hcut hP hP' hagree
  obtain ⟨hsrc1, -, -, -, -, -, -, -, -, hsrc10⟩ := crosscut_theorem hP hcut
  obtain ⟨-, -, -, -, -, -, -, -, htgt9, -⟩ := crosscut_theorem hP' hcut'
  -- `p` is off the crosscut and off the closure of the far side
  have hpa : p ≠ a := fun h => hpA2 (h ▸ hcut.snd.left_mem)
  have hpb : p ≠ b := fun h => hpA2 (h ▸ hcut.snd.right_mem)
  have hpP : p ∉ P := by
    intro h
    have : p ∈ ({a, b} : Set Plane) := by rw [← hP.inter_eq]; exact ⟨h, hp⟩
    rcases this with h' | h'
    · exact hpa h'
    · exact hpb h'
  have hpfar : p ∉ closure (inside (A₂ ∪ P)) := fun h => hpA2 (hsrc10 ▸ ⟨h, hp⟩)
  -- hence every nearby point of the domain is on the `p` side
  have hV : IsOpen (Pᶜ ∩ (closure (inside (A₂ ∪ P)))ᶜ) :=
    hP.arc.isArc.isClosed.isOpen_compl.inter isClosed_closure.isOpen_compl
  have hnear : inside (A₁ ∪ P) ∈ 𝓝[inside C] p := by
    refine mem_nhdsWithin.2 ⟨_, hV, ⟨hpP, hpfar⟩, ?_⟩
    rintro z ⟨⟨hz1, hz2⟩, hzin⟩
    have : z ∈ inside (A₁ ∪ P) ∪ inside (A₂ ∪ P) := by rw [← hsrc1]; exact ⟨hzin, hz1⟩
    exact this.resolve_right fun h' => hz2 (subset_closure h')
  -- so the cluster point sits in the closure of the corresponding target side
  have hmapW : map F l' ≤ 𝓟 (inside (u '' A₁ ∪ P')) := by
    rw [le_principal_iff, mem_map]
    filter_upwards [mem_inf_of_left hnear] with z hz using hside ⟨z, hz, rfl⟩
  have hqclos : q ∈ closure (inside (u '' A₁ ∪ P')) :=
    mem_closure_iff_clusterPt.2 (hqcl.mono hmapW)
  have hqA1 : q ∈ u '' A₁ := by rw [← htgt9]; exact ⟨hqclos, hqcurve⟩
  obtain ⟨w, hwA1, hw⟩ := hqA1
  have : v q = w := by
    rw [← hw, hu.invOn.1 (hcut.fst_subset hwA1)]
  exact hrA1 (this ▸ hwA1)

/-- **`prop:boundary-continuity`.** The glued map is continuous on the closed Jordan domain. -/
theorem boundary_continuity (hC : IsJordanCurve C) (hu : IsHomeoOn u v C modelCurve)
    (hF : IsHomeoOn F F' (inside C) (Plane.openSquare 0 1))
    (hsub : 𝒜 ⊆ C) (hdense : C ⊆ closure 𝒜)
    (hcross : HasAnchorCrosscuts C 𝒜 u F) (hspoke : HasSpokes C 𝒜 u F) :
    ContinuousOn (extendByBoundary C u F) (C ∪ inside C) := by
  have heqC : EqOn (extendByBoundary C u F) u C := fun _ hz => extendByBoundary_of_mem hz
  have heqD : EqOn (extendByBoundary C u F) F (inside C) := fun _ hz =>
    extendByBoundary_of_notMem (inside_subset_compl hz)
  intro z hz
  rcases hz with hzC | hzin
  · -- at a point of the curve: split the approach into the boundary part and the inner part
    rw [ContinuousWithinAt, extendByBoundary_of_mem hzC, nhdsWithin_union, Filter.tendsto_sup]
    constructor
    · exact Tendsto.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin heqC).symm
        (hu.continuousOn z hzC)
    · exact Tendsto.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin heqD).symm
        (tendsto_nhdsWithin_inside hC hu hF hsub hdense hcross hspoke hzC)
  · -- at an interior point the map is `F` on a neighbourhood
    have hopen : IsOpen (inside C) := isOpen_inside hC.isClosed
    have hmem : inside C ∈ 𝓝 z := hopen.mem_nhds hzin
    have hFat : ContinuousAt F z := hF.continuousOn.continuousAt hmem
    exact (hFat.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hmem heqD)).continuousWithinAt

/-! ### `thm:square-extension` -/

/-- **`thm:square-extension`, for one curve.** The glued map restricts to a homeomorphism of the
closed Jordan domain onto the closed square, and extends `u`.

Continuity of the inverse is not proved directly: the domain is compact and the square is
Hausdorff, so the continuous bijection `F̄` is a closed map, which is exactly what
`continuousOn_iff_isClosed` asks of the inverse. -/
theorem isHomeoOn_extendByBoundary (hC : IsJordanCurve C) (hu : IsHomeoOn u v C modelCurve)
    (hF : IsHomeoOn F F' (inside C) (Plane.openSquare 0 1))
    (hsub : 𝒜 ⊆ C) (hdense : C ⊆ closure 𝒜)
    (hcross : HasAnchorCrosscuts C 𝒜 u F) (hspoke : HasSpokes C 𝒜 u F) :
    IsHomeoOn (extendByBoundary C u F) (extendByBoundary modelCurve v F')
      (C ∪ inside C) (Plane.closedSquare 0 1) := by
  have hsep : IsSeparating C := jordan_curve_theorem hC
  have hcont : ContinuousOn (extendByBoundary C u F) (C ∪ inside C) :=
    boundary_continuity hC hu hF hsub hdense hcross hspoke
  have hK : IsCompact (C ∪ inside C) :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_union_inside hsep)
      (hC.isCompact.isBounded.union hsep.isBounded_inside)
  -- the two `MapsTo` clauses
  have hmaps : MapsTo (extendByBoundary C u F) (C ∪ inside C) (Plane.closedSquare 0 1) := by
    rintro z (hz | hz)
    · rw [extendByBoundary_of_mem hz]
      exact modelCurve_subset_closedSquare (hu.mapsTo hz)
    · rw [extendByBoundary_of_notMem (inside_subset_compl hz)]
      exact Plane.openSquare_subset_closedSquare 0 1 (hF.mapsTo hz)
  have hmaps' : MapsTo (extendByBoundary modelCurve v F') (Plane.closedSquare 0 1)
      (C ∪ inside C) := by
    intro w hw
    by_cases hwc : w ∈ modelCurve
    · rw [extendByBoundary_of_mem hwc]
      exact Or.inl (hu.mapsTo_inv hwc)
    · have hwo : w ∈ Plane.openSquare 0 1 := by
        rw [← closedSquare_sdiff_modelCurve]; exact ⟨hw, hwc⟩
      rw [extendByBoundary_of_notMem hwc]
      exact Or.inr (hF.mapsTo_inv hwo)
  -- the two inverse laws
  have hleft : LeftInvOn (extendByBoundary modelCurve v F') (extendByBoundary C u F)
      (C ∪ inside C) := by
    rintro z (hz | hz)
    · rw [extendByBoundary_of_mem hz, extendByBoundary_of_mem (hu.mapsTo hz)]
      exact hu.invOn.1 hz
    · have hFz : F z ∈ Plane.openSquare 0 1 := hF.mapsTo hz
      have : F z ∉ modelCurve := by
        rw [← inside_modelCurve] at hFz
        exact inside_subset_compl hFz
      rw [extendByBoundary_of_notMem (inside_subset_compl hz),
        extendByBoundary_of_notMem this]
      exact hF.invOn.1 hz
  have hright : RightInvOn (extendByBoundary modelCurve v F') (extendByBoundary C u F)
      (Plane.closedSquare 0 1) := by
    intro w hw
    by_cases hwc : w ∈ modelCurve
    · rw [extendByBoundary_of_mem hwc, extendByBoundary_of_mem (hu.mapsTo_inv hwc)]
      exact hu.invOn.2 hwc
    · have hwo : w ∈ Plane.openSquare 0 1 := by
        rw [← closedSquare_sdiff_modelCurve]; exact ⟨hw, hwc⟩
      have : F' w ∉ C := inside_subset_compl (hF.mapsTo_inv hwo)
      rw [extendByBoundary_of_notMem hwc, extendByBoundary_of_notMem this]
      exact hF.invOn.2 hwo
  -- continuity of the inverse, by compactness
  refine ⟨hmaps, hmaps', hcont, ?_, hleft, hright⟩
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨extendByBoundary C u F '' (t ∩ (C ∪ inside C)), ?_, ?_⟩
  · exact ((hK.inter_left ht).image_of_continuousOn
      (hcont.mono inter_subset_right)).isClosed
  · ext w
    simp only [mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨hwt, hw⟩
      exact ⟨⟨_, ⟨hwt, hmaps' hw⟩, hright hw⟩, hw⟩
    · rintro ⟨⟨z, ⟨hzt, hzK⟩, rfl⟩, hw⟩
      exact ⟨by rw [hleft hzK]; exact hzt, hw⟩

/-! ### The assembled hypothesis, and `Schoenflies.SquareExtension` -/

/-- **Everything this section assumes**, for every Jordan curve and every boundary
homeomorphism onto the model square: a dense set of anchors, the limit homeomorphism of the
interiors (`prop:interior-homeomorphism`), the anchor crosscuts with their target images
(`lem:skeleton-crosscuts` and `prop:skeleton-agreement`), and the spokes at the anchors
(`lem:anchor-density`).

`Schoenflies.squareExtension_of_hasLimitHomeomorphism` turns this into
`Schoenflies.SquareExtension`, which is the input required by the final reduction. -/
def HasLimitHomeomorphism : Prop :=
  ∀ (C : Set Plane) (u v : Plane → Plane), IsJordanCurve C → IsHomeoOn u v C modelCurve →
    ∃ (𝒜 : Set Plane) (F F' : Plane → Plane), 𝒜 ⊆ C ∧ C ⊆ closure 𝒜 ∧
      IsHomeoOn F F' (inside C) (Plane.openSquare 0 1) ∧
      HasAnchorCrosscuts C 𝒜 u F ∧ HasSpokes C 𝒜 u F

/-- **`thm:square-extension`.** Every homeomorphism of a Jordan curve onto the model square
boundary extends to a homeomorphism of the closed Jordan domain onto the closed square. -/
theorem squareExtension_of_hasLimitHomeomorphism (h : HasLimitHomeomorphism) :
    SquareExtension := by
  intro C u v hC hu
  obtain ⟨𝒜, F, F', hsub, hdense, hF, hcross, hspoke⟩ := h C u v hC hu
  exact ⟨extendByBoundary C u F, extendByBoundary modelCurve v F',
    isHomeoOn_extendByBoundary hC hu hF hsub hdense hcross hspoke,
    fun _ hz => extendByBoundary_of_mem hz⟩

end Schoenflies

end

-- Schoenflies.MatchedSplit
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/



/-!
# The skeleton homeomorphism across a 2-cell split

`Schoenflies/RealizeSplit.lean` builds **one** realization of `S.splitFace d` from a realization
`R` of `S` and a drawing of the ear as a polygonal crosscut. A *matched* cellulation is two
realizations of one abstract structure together with the skeleton homeomorphism between them
(`def:matched-pair` clause 3), so the split has to be performed on both sides at once and the
skeleton homeomorphism has to be carried across. That is what this module does.

## Blueprint

* `def:matched-pair`, clause 3 — the chosen homeomorphism `g : |Γ| → |Γ'|`, recorded as
  `Schoenflies.CellStructure.SkeletonHomeo`, extended across one split.
* `def:generated-structure`, operation 2 — the 2-cell split, whose two realizations are the
  output of `Schoenflies.CellStructure.SplitData.realize`.

## What is constructed

* `Schoenflies.CellStructure.SplitData.skeletonSet_realize` — **the split's realized 1-skeleton
  is the old one together with the drawn ear**, as a point set. Everything else rests on this.
* `Schoenflies.CellStructure.SplitData.EarHomeo` — the chosen homeomorphism between the two
  drawn ears (see the next section).
* `Schoenflies.CellStructure.SplitData.EarHomeo.symm` — the same chosen matching with source
  and target reversed, used by finite-transfer direction (b).
* `Schoenflies.CellStructure.SplitData.splitMap` / `splitInvMap` — the transported map and its
  inverse, as plain functions `Plane → Plane`: `g` on the old skeleton, the ear map off it.
* `Schoenflies.CellStructure.SplitData.splitHomeo` — the `SkeletonHomeo` between the two split
  realizations. A `def` with lemmas, not an `∃`-packaged bundle.
* `Schoenflies.CellStructure.SplitData.splitHomeo_eqOn` — **the transported map agrees with `g`
  on the whole old skeleton.** This is exactly `Schoenflies.StageSequence.skelHomeo_succ` at a
  split step, and it is the reason the construction is "extend `g` by the ear map" rather than
  "rebuild a homeomorphism from scratch".

## How the ear map is presented, and why

Two shapes were available.

(a) **As data**: a map `Plane → Plane` (with an inverse) carrying the drawn source ear onto the
drawn target ear, vertex to corresponding vertex and edge arc to corresponding edge arc.

(b) **Built edge by edge** from the two `EarCrosscut`s, by composing one edge's parametrization
with the inverse of the other's.

This module takes **(a)**, as `EarHomeo`. The reason is the consumer, not the construction:
`def:matched-pair` clause 3 says that `g` *restricts to a fixed chosen homeomorphism* on each
corresponding pair of cells, so a caller assembling a matched pair is holding such a chosen
homeomorphism already — for the old cells it is `g` itself, and for the ear's cells it is
whatever the producer of the two crosscuts chose. Shape (b) would manufacture a second,
different homeomorphism from the two parametrizations, and the caller would then have to prove
that its own choice agrees with the manufactured one. It would also silently fix an orientation
of every ear edge: `Graph.IsDrawing.edge_param` is orientation-free, so `earDraw₁ f 0` and
`earDraw₂ f 0` need not be the ends that correspond, and (b) would need the `SubdivData.leftParam`
trick of `Schoenflies/RealizeSubdiv.lean` replayed per edge.

Every field of `EarHomeo` is therefore something the caller supplies, and none of them mentions
`R₁`, `R₂` or `g`: the ear map is a statement about the two drawn ears alone. In particular
**no compatibility hypothesis between `m` and `g` is asked for**, because none is needed: at the
ear's two ends `m.toFun` and `g.toFun` are *forced* to agree, both being pinned to
`R₂.pos d.source` and `R₂.pos d.target` — `m` by `earPos_apply` together with the two `pos_source`
/ `pos_target` clauses of the two `EarCrosscut`s, and `g` by its own `pos_apply`. That is
`EarHomeo.toFun_pos_source` / `toFun_pos_target` below.

## The proof, in one paragraph

The new skeleton is a union of two **closed** sets — the old realized skeleton
(`Realization.isCompact_skeletonSet`) and the drawn ear, which is an arc
(`EarCrosscut.isArcBetween_earSet`) and hence compact. Continuity of the transported map is the
pasting lemma `Schoenflies.Plane.continuousOn_union_of_isClosed` on those two pieces; the two
pieces meet exactly in the ear's two ends (`EarCrosscut.earSet_inter_skeletonSet`, which is
`SplitData.vertexSet_inter` made geometric), and there the two prescriptions agree. Injectivity
and the two inverse laws are injectivity on each piece plus the fact that the *images* also meet
only in the two images of the ends — for which the target-side
`EarCrosscut.earSet_inter_skeletonSet` is again what is spent. `pos_apply` and `edgeArc_image`
split into the old cells, where `g`'s own fields serve verbatim, and the ear's cells, where
`EarHomeo`'s two matching clauses are the statement.

## What is *not* here

The **subdivision** analogue — the transported skeleton homeomorphism across an edge
subdivision — is deliberately absent. It is being built concurrently on branch
`wt/arc-monotone`, where the missing ingredient (a homeomorphism between two arcs fixing their
ends is monotone, hence carries initial subarcs to initial subarcs — see the section
"What is *not* here" of `Schoenflies/RealizeSubdiv.lean`) is the actual content. Nothing below
depends on it, and nothing below should be duplicated there: this module is the split case only.

## The general lemma this needed

`Graph.pointSet_congr` — the point set of a plane graph depends on the drawing only through the
arcs of the graph's own edges. It is stated in the root `Graph` namespace next to
`Graph.pointSet_union` (which lives in `Schoenflies/FaceCycles.lean`); if a second consumer
appears it belongs there or in `Schoenflies/Graph/Drawing.lean`.
-/

open Set Schoenflies
open scoped Graph

namespace Graph

variable {β : Type*} {G : Graph Plane β}

/-- **The point set of a plane graph only sees the arcs of its own edges.** Two drawings that
agree, arc for arc, on `E(G)` give `G` the same point set. This is what makes the split's
`splitDrawing` — which is `R.drawing` on the old edges and `earDraw` on the ear's — restrict on
each half of the union to the drawing that half came with. -/
theorem pointSet_congr {drw drw' : β → ℝ → Plane}
    (h : ∀ ⦃e⦄, e ∈ E(G) → edgeArc drw e = edgeArc drw' e) :
    pointSet G drw = pointSet G drw' := by
  rw [pointSet, pointSet]
  exact congrArg _ (Set.iUnion₂_congr fun e he => h he)

end Graph

namespace Schoenflies

namespace CellStructure

variable {γ : Type*} {S : CellStructure γ}

/-- **A realized 0-cell is a point of the realized 1-skeleton.** The inlined form of this
appears at least four times on `main` (`SkeletonHomeo.symm`, `Realization.disjoint_skeleton`
arguments in `Schoenflies/RealizeSplit.lean`, …); it belongs next to
`Realization.skeletonSet` in `Schoenflies/CombinatorialInvariance.lean`. -/
theorem Realization.pos_mem_skeletonSet (R : S.Realization) {v : γ} (hv : v ∈ V(S.skel)) :
    R.pos v ∈ R.skeletonSet :=
  Graph.vertexSet_subset_pointSet (by rw [Realization.vertexSet_graph]; exact ⟨v, hv, rfl⟩)

namespace SplitData

variable {d : S.SplitData}

/-! ## The realized 1-skeleton of a split

A 2-cell split adds the drawn ear to the drawn 1-skeleton and changes nothing else. This is the
geometric statement the whole module rests on: it turns every clause of `SkeletonHomeo`, which
quantifies over the *new* skeleton, into a pair of clauses over the two closed pieces. -/

/-- **The realized 1-skeleton after a 2-cell split is the old one together with the drawn ear.**

`EarCrosscut.splitGraph_eq` says the new drawn graph is the union of the old one with the drawn
ear; `Graph.pointSet_union` splits the point set of that union; and `Graph.pointSet_congr`
replaces the split drawing by the drawing each half came with. -/
theorem skeletonSet_realize {R : S.Realization} {earPos : γ → Plane} {earDraw : γ → ℝ → Plane}
    (hE : d.EarCrosscut R earPos earDraw) :
    (d.realize R earPos earDraw hE).skeletonSet = R.skeletonSet ∪ d.earSet earPos earDraw := by
  have hstep : (d.realize R earPos earDraw hE).skeletonSet =
      Graph.pointSet (R.graph.union (d.earGraph earPos)) (d.splitDrawing R earDraw) := by
    rw [← hE.splitGraph_eq]
    rfl
  rw [hstep, Graph.pointSet_union]
  congr 1
  · exact Graph.pointSet_congr fun e he =>
      edgeArc_splitDrawing_of_mem_skel (by rwa [Realization.edgeSet_graph] at he)
  · exact Graph.pointSet_congr fun e he =>
      edgeArc_splitDrawing_of_mem_ear (by rwa [d.edgeSet_earGraph] at he)

/-- **A 2-cell split only grows the realized 1-skeleton.** This is the field
`Schoenflies.StageSequence.skeletonSet_mono` at a split step. -/
theorem skeletonSet_subset_realize {R : S.Realization} {earPos : γ → Plane}
    {earDraw : γ → ℝ → Plane} (hE : d.EarCrosscut R earPos earDraw) :
    R.skeletonSet ⊆ (d.realize R earPos earDraw hE).skeletonSet :=
  (skeletonSet_realize hE).symm ▸ Set.subset_union_left

/-- The drawn ear is closed: it is a simple arc, hence compact. -/
theorem isClosed_earSet {R : S.Realization} {earPos : γ → Plane} {earDraw : γ → ℝ → Plane}
    (hE : d.EarCrosscut R earPos earDraw) : IsClosed (d.earSet earPos earDraw) :=
  hE.isArcBetween_earSet.isArc.isCompact.isClosed

/-! ## The chosen homeomorphism between the two drawn ears -/

/-- **The chosen homeomorphism between two drawings of one abstract ear.**

This is `def:matched-pair` clause 3 restricted to the cells the split creates: a homeomorphism
between the two drawn ears which matches corresponding vertices and corresponding edges. It is
data, not a proposition, and it mentions neither realization: everything it says is a statement
about the two drawings of `d.ear`.

`earPos_apply` and `edgeArc_image` are the two matching clauses. Together they force
`toFun '' (source ear) = (target ear)` (`EarHomeo.image_earSet`), which is why no separate
surjectivity clause is asked for. The inverse is supplied as data, exactly as in
`CellStructure.SkeletonHomeo`, so that no compactness argument is needed to speak of a
homeomorphism. -/
structure EarHomeo (d : S.SplitData) (earPos₁ : γ → Plane) (earDraw₁ : γ → ℝ → Plane)
    (earPos₂ : γ → Plane) (earDraw₂ : γ → ℝ → Plane) where
  /-- The map. -/
  toFun : Plane → Plane
  /-- Its inverse. -/
  invFun : Plane → Plane
  /-- The map is continuous on the source ear. -/
  continuousOn_toFun : ContinuousOn toFun (d.earSet earPos₁ earDraw₁)
  /-- The inverse is continuous on the target ear. -/
  continuousOn_invFun : ContinuousOn invFun (d.earSet earPos₂ earDraw₂)
  /-- The inverse undoes the map. -/
  leftInvOn : LeftInvOn invFun toFun (d.earSet earPos₁ earDraw₁)
  /-- The map undoes the inverse. -/
  rightInvOn : RightInvOn invFun toFun (d.earSet earPos₂ earDraw₂)
  /-- Corresponding vertices of the ear correspond. -/
  earPos_apply : ∀ ⦃z⦄, z ∈ V(d.ear) → toFun (earPos₁ z) = earPos₂ z
  /-- Corresponding edges of the ear correspond. -/
  edgeArc_image : ∀ ⦃f⦄, f ∈ E(d.ear) →
    toFun '' Graph.edgeArc earDraw₁ f = Graph.edgeArc earDraw₂ f

namespace EarHomeo

variable {earPos₁ earPos₂ : γ → Plane} {earDraw₁ earDraw₂ : γ → ℝ → Plane}
  (m : d.EarHomeo earPos₁ earDraw₁ earPos₂ earDraw₂)

/-- **The chosen map carries the source ear onto the target ear.** The point set of a drawn
graph is its vertices together with its edge arcs, and the two matching clauses handle those
two halves. -/
theorem image_earSet :
    m.toFun '' d.earSet earPos₁ earDraw₁ = d.earSet earPos₂ earDraw₂ := by
  rw [earSet, earSet, Graph.pointSet, Graph.pointSet, Set.image_union, Set.image_iUnion₂]
  congr 1
  · rw [d.vertexSet_earGraph, d.vertexSet_earGraph, ← Set.image_comp]
    exact Set.image_congr fun z hz => m.earPos_apply hz
  · rw [d.edgeSet_earGraph, d.edgeSet_earGraph]
    exact Set.iUnion₂_congr fun f hf => m.edgeArc_image hf

theorem injOn : InjOn m.toFun (d.earSet earPos₁ earDraw₁) := m.leftInvOn.injOn

theorem mapsTo :
    MapsTo m.toFun (d.earSet earPos₁ earDraw₁) (d.earSet earPos₂ earDraw₂) :=
  fun _ hx => m.image_earSet ▸ Set.mem_image_of_mem _ hx

/-- The inverse carries the target ear back into the source ear. Not a field: every point of
the target ear is the image of a point of the source ear, and there the inverse is a left
inverse. -/
theorem mapsTo_invFun :
    MapsTo m.invFun (d.earSet earPos₂ earDraw₂) (d.earSet earPos₁ earDraw₁) := by
  intro y hy
  rw [← m.image_earSet] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  rw [m.leftInvOn hx]
  exact hx

/-- Reverse a chosen matching of two realized ears.  Direction (b) of finite transfer first
constructs the ear on the target side, so it naturally obtains the matching in the opposite
direction from the one consumed by `GeneratedPair.split`. -/
def symm : d.EarHomeo earPos₂ earDraw₂ earPos₁ earDraw₁ where
  toFun := m.invFun
  invFun := m.toFun
  continuousOn_toFun := m.continuousOn_invFun
  continuousOn_invFun := m.continuousOn_toFun
  leftInvOn := m.rightInvOn
  rightInvOn := m.leftInvOn
  earPos_apply := by
    intro z hz
    rw [← m.earPos_apply hz]
    apply m.leftInvOn
    exact Graph.vertexSet_subset_pointSet (by
      rw [d.vertexSet_earGraph]
      exact ⟨z, hz, rfl⟩)
  edgeArc_image := by
    intro f hf
    rw [← m.edgeArc_image hf]
    exact m.leftInvOn.image_image'
      (Graph.edgeArc_subset_pointSet (by rw [d.edgeSet_earGraph]; exact hf))

@[simp] theorem symm_toFun : m.symm.toFun = m.invFun := rfl

@[simp] theorem symm_invFun : m.symm.invFun = m.toFun := rfl

variable {R₁ R₂ : S.Realization}

/-- **At the ear's source end the chosen map is pinned to the old 0-cell's target position.**
This — with `SkeletonHomeo.pos_apply` — is why no compatibility hypothesis between the ear map
and `g` has to be asked for. -/
theorem toFun_pos_source (hE₁ : d.EarCrosscut R₁ earPos₁ earDraw₁)
    (hE₂ : d.EarCrosscut R₂ earPos₂ earDraw₂) :
    m.toFun (R₁.pos d.source) = R₂.pos d.source := by
  rw [← hE₁.pos_source, m.earPos_apply d.source_mem_ear, hE₂.pos_source]

theorem toFun_pos_target (hE₁ : d.EarCrosscut R₁ earPos₁ earDraw₁)
    (hE₂ : d.EarCrosscut R₂ earPos₂ earDraw₂) :
    m.toFun (R₁.pos d.target) = R₂.pos d.target := by
  rw [← hE₁.pos_target, m.earPos_apply d.target_mem_ear, hE₂.pos_target]

theorem invFun_pos_source (hE₁ : d.EarCrosscut R₁ earPos₁ earDraw₁)
    (hE₂ : d.EarCrosscut R₂ earPos₂ earDraw₂) :
    m.invFun (R₂.pos d.source) = R₁.pos d.source := by
  rw [← m.toFun_pos_source hE₁ hE₂, m.leftInvOn hE₁.pos_source_mem_earSet]

theorem invFun_pos_target (hE₁ : d.EarCrosscut R₁ earPos₁ earDraw₁)
    (hE₂ : d.EarCrosscut R₂ earPos₂ earDraw₂) :
    m.invFun (R₂.pos d.target) = R₁.pos d.target := by
  rw [← m.toFun_pos_target hE₁ hE₂, m.leftInvOn hE₁.pos_target_mem_earSet]

end EarHomeo

/-! ## The transported map -/

variable {R₁ R₂ : S.Realization} {earPos₁ earPos₂ : γ → Plane}
  {earDraw₁ earDraw₂ : γ → ℝ → Plane}

open scoped Classical in
/-- **The transported skeleton map**: `g` on the old realized skeleton, the chosen ear map off
it. Written with a test on the old skeleton rather than on the ear so that agreement with `g`
— `splitHomeo_eqOn`, i.e. `StageSequence.skelHomeo_succ` — holds by definition. -/
noncomputable def splitMap (g : SkeletonHomeo R₁ R₂)
    (m : d.EarHomeo earPos₁ earDraw₁ earPos₂ earDraw₂) : Plane → Plane :=
  fun x => if x ∈ R₁.skeletonSet then g.toFun x else m.toFun x

open scoped Classical in
/-- The transported inverse, by the same recipe on the target side. -/
noncomputable def splitInvMap (g : SkeletonHomeo R₁ R₂)
    (m : d.EarHomeo earPos₁ earDraw₁ earPos₂ earDraw₂) : Plane → Plane :=
  fun y => if y ∈ R₂.skeletonSet then g.invFun y else m.invFun y

variable {g : SkeletonHomeo R₁ R₂} {m : d.EarHomeo earPos₁ earDraw₁ earPos₂ earDraw₂}

theorem splitMap_of_mem_skeletonSet {x : Plane} (hx : x ∈ R₁.skeletonSet) :
    splitMap g m x = g.toFun x := by
  classical
  simp only [splitMap, if_pos hx]

theorem splitMap_eqOn_skeletonSet : EqOn (splitMap g m) g.toFun R₁.skeletonSet :=
  fun _ hx => splitMap_of_mem_skeletonSet hx

theorem splitInvMap_of_mem_skeletonSet {y : Plane} (hy : y ∈ R₂.skeletonSet) :
    splitInvMap g m y = g.invFun y := by
  classical
  simp only [splitInvMap, if_pos hy]

theorem splitInvMap_of_notMem_skeletonSet {y : Plane} (hy : y ∉ R₂.skeletonSet) :
    splitInvMap g m y = m.invFun y := by
  classical
  simp only [splitInvMap, if_neg hy]

variable (hE₁ : d.EarCrosscut R₁ earPos₁ earDraw₁) (hE₂ : d.EarCrosscut R₂ earPos₂ earDraw₂)

include hE₁ hE₂

/-- **On the drawn ear the transported map is the chosen ear map** — including at the two ends,
where the two prescriptions agree because both are pinned to the target position of the old
0-cell. -/
theorem splitMap_of_mem_earSet {x : Plane} (hx : x ∈ d.earSet earPos₁ earDraw₁) :
    splitMap g m x = m.toFun x := by
  classical
  by_cases hs : x ∈ R₁.skeletonSet
  · rw [splitMap, if_pos hs]
    have hends := hE₁.earSet_inter_skeletonSet ⟨hx, hs⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hends
    rcases hends with rfl | rfl
    · rw [g.pos_apply d.source_mem_skel, m.toFun_pos_source hE₁ hE₂]
    · rw [g.pos_apply d.target_mem_skel, m.toFun_pos_target hE₁ hE₂]
  · rw [splitMap, if_neg hs]

theorem splitMap_eqOn_earSet : EqOn (splitMap g m) m.toFun (d.earSet earPos₁ earDraw₁) :=
  fun _ hx => splitMap_of_mem_earSet hE₁ hE₂ hx

/-- On the drawn target ear the transported inverse is the chosen ear map's inverse. -/
theorem splitInvMap_eqOn_earSet :
    EqOn (splitInvMap g m) m.invFun (d.earSet earPos₂ earDraw₂) := by
  classical
  intro y hy
  by_cases hs : y ∈ R₂.skeletonSet
  · rw [splitInvMap, if_pos hs]
    have hends := hE₂.earSet_inter_skeletonSet ⟨hy, hs⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hends
    rcases hends with rfl | rfl
    · have h : g.invFun (R₂.pos d.source) = R₁.pos d.source := g.symm.pos_apply d.source_mem_skel
      rw [h, m.invFun_pos_source hE₁ hE₂]
    · have h : g.invFun (R₂.pos d.target) = R₁.pos d.target := g.symm.pos_apply d.target_mem_skel
      rw [h, m.invFun_pos_target hE₁ hE₂]
  · rw [splitInvMap, if_neg hs]

/-- **A point of the source ear off the old skeleton is carried off the old target skeleton.**
The image lies on the target ear, and the target ear meets the target skeleton only in the two
ends — whose preimages under the (injective) ear map are the two ends on the source side, which
*are* on the source skeleton. -/
theorem toFun_notMem_skeletonSet {x : Plane} (hx : x ∈ d.earSet earPos₁ earDraw₁)
    (hs : x ∉ R₁.skeletonSet) : m.toFun x ∉ R₂.skeletonSet := by
  intro hcon
  have hends := hE₂.earSet_inter_skeletonSet ⟨m.mapsTo hx, hcon⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hends
  rcases hends with heq | heq
  · rw [← m.toFun_pos_source hE₁ hE₂] at heq
    exact hs (m.injOn hx hE₁.pos_source_mem_earSet heq ▸ R₁.pos_mem_skeletonSet d.source_mem_skel)
  · rw [← m.toFun_pos_target hE₁ hE₂] at heq
    exact hs (m.injOn hx hE₁.pos_target_mem_earSet heq ▸ R₁.pos_mem_skeletonSet d.target_mem_skel)

/-- The mirror statement on the target side, for the inverse. -/
theorem invFun_notMem_skeletonSet {y : Plane} (hy : y ∈ d.earSet earPos₂ earDraw₂)
    (hs : y ∉ R₂.skeletonSet) : m.invFun y ∉ R₁.skeletonSet := by
  intro hcon
  have hx : m.invFun y ∈ d.earSet earPos₁ earDraw₁ := m.mapsTo_invFun hy
  have hends := hE₁.earSet_inter_skeletonSet ⟨hx, hcon⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hends
  have hback : m.toFun (m.invFun y) = y := m.rightInvOn hy
  rcases hends with heq | heq
  · rw [heq, m.toFun_pos_source hE₁ hE₂] at hback
    exact hs (hback ▸ R₂.pos_mem_skeletonSet d.source_mem_skel)
  · rw [heq, m.toFun_pos_target hE₁ hE₂] at hback
    exact hs (hback ▸ R₂.pos_mem_skeletonSet d.target_mem_skel)

/-! ## The skeleton homeomorphism across the split -/

/-- **The skeleton homeomorphism, transported across a 2-cell split.**

Given two realizations of one abstract cell structure, the skeleton homeomorphism `g` between
them, a drawing of the ear as a polygonal crosscut on *each* side, and the chosen homeomorphism
between the two drawn ears, this is the skeleton homeomorphism between the two split
realizations — `def:matched-pair` clause 3 for the structure `S.splitFace d`.

It is an *extension* of `g`, not a new map: `splitHomeo_eqOn` says it agrees with `g` on the
whole old realized skeleton, which is precisely the field `StageSequence.skelHomeo_succ`. -/
noncomputable def splitHomeo (g : SkeletonHomeo R₁ R₂)
    (hE₁ : d.EarCrosscut R₁ earPos₁ earDraw₁) (hE₂ : d.EarCrosscut R₂ earPos₂ earDraw₂)
    (m : d.EarHomeo earPos₁ earDraw₁ earPos₂ earDraw₂) :
    SkeletonHomeo (d.realize R₁ earPos₁ earDraw₁ hE₁) (d.realize R₂ earPos₂ earDraw₂ hE₂) where
  toFun := splitMap g m
  invFun := splitInvMap g m
  continuousOn_toFun := by
    rw [skeletonSet_realize hE₁]
    refine Plane.continuousOn_union_of_isClosed R₁.isCompact_skeletonSet.isClosed
      (isClosed_earSet hE₁) (g.continuousOn_toFun.congr splitMap_eqOn_skeletonSet) ?_
    exact m.continuousOn_toFun.congr (splitMap_eqOn_earSet hE₁ hE₂)
  continuousOn_invFun := by
    rw [skeletonSet_realize hE₂]
    refine Plane.continuousOn_union_of_isClosed R₂.isCompact_skeletonSet.isClosed
      (isClosed_earSet hE₂) (g.continuousOn_invFun.congr fun _ hy =>
        splitInvMap_of_mem_skeletonSet hy) ?_
    exact m.continuousOn_invFun.congr (splitInvMap_eqOn_earSet hE₁ hE₂)
  leftInvOn := by
    rw [skeletonSet_realize hE₁]
    rintro x (hx | hx)
    · rw [splitMap_of_mem_skeletonSet hx,
        splitInvMap_of_mem_skeletonSet (g.image_skeletonSet ▸ Set.mem_image_of_mem _ hx),
        g.leftInvOn hx]
    · by_cases hs : x ∈ R₁.skeletonSet
      · rw [splitMap_of_mem_skeletonSet hs,
          splitInvMap_of_mem_skeletonSet (g.image_skeletonSet ▸ Set.mem_image_of_mem _ hs),
          g.leftInvOn hs]
      · rw [splitMap_of_mem_earSet hE₁ hE₂ hx,
          splitInvMap_of_notMem_skeletonSet (toFun_notMem_skeletonSet hE₁ hE₂ hx hs),
          m.leftInvOn hx]
  rightInvOn := by
    rw [skeletonSet_realize hE₂]
    rintro y (hy | hy)
    · rw [splitInvMap_of_mem_skeletonSet hy,
        splitMap_of_mem_skeletonSet (g.symm.image_skeletonSet ▸ Set.mem_image_of_mem _ hy),
        g.rightInvOn hy]
    · by_cases hs : y ∈ R₂.skeletonSet
      · rw [splitInvMap_of_mem_skeletonSet hs,
          splitMap_of_mem_skeletonSet (g.symm.image_skeletonSet ▸ Set.mem_image_of_mem _ hs),
          g.rightInvOn hs]
      · rw [splitInvMap_of_notMem_skeletonSet hs,
          splitMap_of_mem_earSet hE₁ hE₂ (m.mapsTo_invFun hy), m.rightInvOn hy]
  pos_apply := by
    intro v hv
    have hv' : v ∈ V(S.skel) ∪ V(d.ear) := hv
    rcases hv' with hv' | hv'
    · change splitMap g m (d.splitPos R₁ earPos₁ v) = d.splitPos R₂ earPos₂ v
      rw [hE₁.splitPos_eq hv', hE₂.splitPos_eq hv',
        splitMap_of_mem_skeletonSet (R₁.pos_mem_skeletonSet hv'), g.pos_apply hv']
    · change splitMap g m (d.splitPos R₁ earPos₁ v) = d.splitPos R₂ earPos₂ v
      rw [splitPos_of_mem_ear hv', splitPos_of_mem_ear hv',
        splitMap_of_mem_earSet hE₁ hE₂ (EarCrosscut.mem_earSet_of_mem_ear hv'),
        m.earPos_apply hv']
  edgeArc_image := by
    intro e he
    have he' : e ∈ E(S.skel) ∪ E(d.ear) := he
    rcases he' with he' | he'
    · change splitMap g m '' Graph.edgeArc (d.splitDrawing R₁ earDraw₁) e =
        Graph.edgeArc (d.splitDrawing R₂ earDraw₂) e
      rw [edgeArc_splitDrawing_of_mem_skel he', edgeArc_splitDrawing_of_mem_skel he',
        Set.image_congr (fun x hx => splitMap_of_mem_skeletonSet
          (Graph.edgeArc_subset_pointSet (by rwa [Realization.edgeSet_graph]) hx)),
        g.edgeArc_image he']
    · change splitMap g m '' Graph.edgeArc (d.splitDrawing R₁ earDraw₁) e =
        Graph.edgeArc (d.splitDrawing R₂ earDraw₂) e
      rw [edgeArc_splitDrawing_of_mem_ear he', edgeArc_splitDrawing_of_mem_ear he',
        Set.image_congr (fun x hx => splitMap_of_mem_earSet hE₁ hE₂
          (EarCrosscut.edgeArc_subset_earSet he' hx)),
        m.edgeArc_image he']

@[simp] theorem splitHomeo_toFun : (splitHomeo g hE₁ hE₂ m).toFun = splitMap g m := rfl

@[simp] theorem splitHomeo_invFun : (splitHomeo g hE₁ hE₂ m).invFun = splitInvMap g m := rfl

/-- **The transported map agrees with `g` on the whole old realized skeleton.**

This is the field `Schoenflies.StageSequence.skelHomeo_succ` at a 2-cell split step: consecutive
skeleton maps agree wherever both are defined. It holds by definition, which is the point of
building the map by extension rather than by rebuilding. -/
theorem splitHomeo_eqOn :
    EqOn (splitHomeo g hE₁ hE₂ m).toFun g.toFun R₁.skeletonSet :=
  splitMap_eqOn_skeletonSet

/-- On the drawn ear the transported map is the chosen ear map — the other half of
`def:matched-pair` clause 3 for a split. -/
theorem splitHomeo_eqOn_earSet :
    EqOn (splitHomeo g hE₁ hE₂ m).toFun m.toFun (d.earSet earPos₁ earDraw₁) :=
  splitMap_eqOn_earSet hE₁ hE₂

end SplitData

end CellStructure

end Schoenflies

end

-- Schoenflies.RealizeSubdivHomeo
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/



/-!
# Transporting a skeleton homeomorphism across an edge subdivision

`Schoenflies/RealizeSubdiv.lean` builds `SubdivData.realize`, the realization of a subdivided
cell structure, and closes with the observation that it does **not** move the realized
1-skeleton (`SubdivData.skeletonSet_realize`). It also names what was missing: a
`CellStructure.SkeletonHomeo` between two realizations does not, by itself, carry the *half*
arcs of a subdivided edge onto each other. That gap is what `Schoenflies/ArcMonotone.lean`
fills, and this module spends.

`SubdivData.realizeHomeo` is the transported homeomorphism. As a point map it is *unchanged* —
`realizeHomeo_toFun` is `rfl` — which is exactly what `CellStructure.LimitTower.skelHomeo_succ`
in `Schoenflies/LimitMap.lean` asks for ("an edge subdivision leaves the skeleton map unchanged
as a point map"), and through it `Schoenflies.StageSequence`.

## The target parameter, and the two orientations

Subdividing at parameter `t` on the source side means subdividing at the parameter on the
target side where `R₂.drawing d.edge` sits at `g.toFun (R₁.drawing d.edge t)`. That is
`SubdivData.targetParam`, a plain `def` built from `Schoenflies.transferParam`; a caller never
has to guess it, and `SubdivData.drawing_targetParam` is its defining property.

`RealizeSubdiv.lean` warns that `IsDrawing.edge_param` is orientation-free, so `drawing e 0` may
be either end of `e`, and reads the orientation off with `SubdivData.leftParam`. The same issue
arises here on the `R₂` side, **and it is not forced**: the two realizations are independent
data, so nothing prevents `R₁` from drawing `d.edge` from `d.left` and `R₂` from drawing it from
`d.right`. This module does not assume otherwise. It does not need a second case distinction
either, because the transfer map handles it:

  `SubdivData.targetParam_leftParam` : `targetParam (leftParam R₁) = leftParam R₂`

holds whatever the two orientations are — `g` carries `R₁.pos d.left` to `R₂.pos d.left`, and
`leftParam R₂` is by definition the parameter sitting there. Correspondingly the arc identity
imported from `ArcMonotone` is stated over `uIcc`, which is unordered, so the two halves match
up without either orientation ever being named. The one place the orientations do surface is
`SubdivData.targetParam_ends`, which records that the pair `(targetParam 0, targetParam 1)` is
`(0, 1)` or `(1, 0)` — the input `ArcMonotone.param_mem_Ioo_of_ends` needs to know the new
target parameter is interior.

## Blueprint

* `def:matched-pair`, clause 3 — the transported `edgeArc_image` at the two new 1-cells is
  precisely "on each corresponding pair of edges, `g` restricts to a chosen homeomorphism
  between them, matching endpoints", propagated through operation 1.
* `def:generated-structure`, operation 1 (edge subdivision) — "the corresponding point is
  inserted into the corresponding edge"; `SubdivData.targetParam` is "corresponding".

Declarations:

* `Schoenflies.CellStructure.SubdivData.arcMatch_edge` — the drawn subdivided edge, its image,
  and `g` between them, as an `ArcMatch`.
* `Schoenflies.CellStructure.SubdivData.targetParam` — the corresponding parameter on the target
  side, with `drawing_targetParam`, `targetParam_leftParam`, `targetParam_rightParam`,
  `targetParam_ends`, `targetParam_mem_Ioo`.
* `Schoenflies.CellStructure.SubdivData.realizeHomeo` — the transported skeleton homeomorphism,
  with `realizeHomeo_toFun` / `realizeHomeo_invFun` / `realizeHomeo_eqOn`.
-/

open Set unitInterval
open scoped Graph

namespace Schoenflies

open Graph

namespace CellStructure

namespace SubdivData

variable {γ : Type*} {S : CellStructure γ} {R₁ R₂ : S.Realization}
  (d : S.SubdivData) (g : SkeletonHomeo R₁ R₂) {t : ℝ}

/-! ### The drawn subdivided edge, on both sides -/

theorem edgeArc_subset_skeletonSet (R : S.Realization) :
    R.drawing d.edge '' I ⊆ R.skeletonSet :=
  edgeArc_subset_pointSet (d.edge_mem_edgeSet_graph R)

/-- **The subdivided edge is drawn on both sides, and `g` carries one drawing onto the other.**
Everything the arc-monotonicity machinery needs, assembled from fields of `R₁`, `R₂` and `g`;
no new hypothesis. -/
theorem arcMatch_edge : ArcMatch (R₁.drawing d.edge) (R₂.drawing d.edge) g.toFun where
  continuousOn_src := d.continuousOn_drawing_edge R₁
  injOn_src := d.injOn_drawing_edge R₁
  continuousOn_tgt := d.continuousOn_drawing_edge R₂
  injOn_tgt := d.injOn_drawing_edge R₂
  continuousOn_map := g.continuousOn_toFun.mono (d.edgeArc_subset_skeletonSet R₁)
  injOn_map := g.injOn.mono (d.edgeArc_subset_skeletonSet R₁)
  image_eq := g.edgeArc_image d.edge_mem_edgeSet

/-! ### The corresponding parameter on the target side -/

/-- **The parameter at which the target drawing sits at the image of the source point.**

A `def`, not an existential: the subdivided target realization is `d.realize R₂ (d.targetParam g
t) _`, and every lemma below refers to it by name. -/
noncomputable def targetParam (d : S.SubdivData) (g : SkeletonHomeo R₁ R₂) (t : ℝ) : ℝ :=
  transferParam (R₁.drawing d.edge) (R₂.drawing d.edge) g.toFun t

theorem targetParam_mem_I (ht : t ∈ I) : d.targetParam g t ∈ I :=
  (d.arcMatch_edge g).param_mem_I ht

/-- **The defining property of the target parameter.** -/
theorem drawing_targetParam (ht : t ∈ I) :
    R₂.drawing d.edge (d.targetParam g t) = g.toFun (R₁.drawing d.edge t) :=
  (d.arcMatch_edge g).apply_param ht

/-- The endpoint of the subdivided edge at `d.left` corresponds to the endpoint at `d.left`,
whichever way round either realization happens to draw the edge. -/
theorem targetParam_leftParam : d.targetParam g (d.leftParam R₁) = d.leftParam R₂ := by
  refine (d.arcMatch_edge g).param_eq (d.leftParam_mem_I R₂) ?_
  rw [d.drawing_leftParam R₂, d.drawing_leftParam R₁]
  exact (g.pos_apply d.isLink.left_mem).symm

/-- …and likewise at `d.right`. -/
theorem targetParam_rightParam : d.targetParam g (d.rightParam R₁) = d.rightParam R₂ := by
  refine (d.arcMatch_edge g).param_eq (d.rightParam_mem_I R₂) ?_
  rw [d.drawing_rightParam R₂, d.drawing_rightParam R₁]
  exact (g.pos_apply d.isLink.right_mem).symm

/-- **The two endpoint parameters go to the two endpoint parameters**, in one order or the
other. This is the only statement in the file that mentions the orientations at all, and it is
here only because interiority of the new target parameter needs it. -/
theorem targetParam_ends :
    (d.targetParam g 0 = 0 ∧ d.targetParam g 1 = 1) ∨
      (d.targetParam g 0 = 1 ∧ d.targetParam g 1 = 0) := by
  have hL := d.targetParam_leftParam g
  have hR := d.targetParam_rightParam g
  rw [rightParam, rightParam] at hR
  rcases d.leftParam_eq_zero_or_one R₁ with h1 | h1 <;>
      rcases d.leftParam_eq_zero_or_one R₂ with h2 | h2 <;>
      simp only [h1, h2, sub_zero, sub_self] at hL hR
  · exact Or.inl ⟨hL, hR⟩
  · exact Or.inr ⟨hL, hR⟩
  · exact Or.inr ⟨hR, hL⟩
  · exact Or.inl ⟨hR, hL⟩

/-- **An interior source parameter has an interior target parameter** — so the target
realization can be subdivided at it. -/
theorem targetParam_mem_Ioo (ht : t ∈ Ioo (0 : ℝ) 1) : d.targetParam g t ∈ Ioo (0 : ℝ) 1 :=
  (d.arcMatch_edge g).param_mem_Ioo_of_ends (d.targetParam_ends g) ht

/-- **`g` carries a piece of the drawn edge onto the corresponding piece.** The whole content of
`Schoenflies/ArcMonotone.lean`, specialized to the subdivided edge. -/
theorem image_edge_uIcc {s u : ℝ} (hs : s ∈ I) (hu : u ∈ I) :
    g.toFun '' (R₁.drawing d.edge '' uIcc s u) =
      R₂.drawing d.edge '' uIcc (d.targetParam g s) (d.targetParam g u) :=
  (d.arcMatch_edge g).image_image_uIcc hs hu

/-! ### The transported skeleton homeomorphism -/

/-- **The skeleton homeomorphism, transported across an edge subdivision.**

The point map is untouched: a subdivision does not move the realized 1-skeleton
(`skeletonSet_realize`), so six of the eight fields are the old ones read through that equality.
The two that are not — `pos_apply` at the new 0-cell and `edgeArc_image` at the two new 1-cells
— are `drawing_targetParam` and `image_edge_uIcc`. -/
noncomputable def realizeHomeo (d : S.SubdivData) (g : SkeletonHomeo R₁ R₂) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    SkeletonHomeo (d.realize R₁ t ht)
      (d.realize R₂ (d.targetParam g t) (d.targetParam_mem_Ioo g ht)) where
  toFun := g.toFun
  invFun := g.invFun
  continuousOn_toFun := by
    rw [skeletonSet_realize ht]; exact g.continuousOn_toFun
  continuousOn_invFun := by
    rw [skeletonSet_realize (d.targetParam_mem_Ioo g ht)]; exact g.continuousOn_invFun
  leftInvOn := by
    rw [skeletonSet_realize ht]; exact g.leftInvOn
  rightInvOn := by
    rw [skeletonSet_realize (d.targetParam_mem_Ioo g ht)]; exact g.rightInvOn
  pos_apply := by
    intro v hv
    rw [subdivideEdge_skel, d.skeleton_vertexSet, mem_insert_iff] at hv
    simp only [realize_pos]
    rcases hv with rfl | hv
    · rw [realizePos_newVertex, realizePos_newVertex]
      exact (d.drawing_targetParam g (Ioo_subset_Icc_self ht)).symm
    · rw [realizePos_of_mem_vertexSet hv, realizePos_of_mem_vertexSet hv]
      exact g.pos_apply hv
  edgeArc_image := by
    intro e he
    rw [subdivideEdge_skel, d.skeleton_edgeSet] at he
    simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff] at he
    simp only [realize_drawing]
    rcases he with rfl | rfl | ⟨heS, hee⟩
    · -- The first new edge: the half from `d.left` to the new point, on both sides.
      rw [edgeArc_newEdge₁, edgeArc_newEdge₁,
        d.image_edge_uIcc g (d.leftParam_mem_I R₁) (Ioo_subset_Icc_self ht),
        d.targetParam_leftParam g]
    · -- The second new edge: the half from the new point to `d.right`.
      rw [edgeArc_newEdge₂, edgeArc_newEdge₂,
        d.image_edge_uIcc g (Ioo_subset_Icc_self ht) (d.rightParam_mem_I R₁),
        d.targetParam_rightParam g]
    · -- An untouched edge: both drawings are the old ones.
      have hc := S.mem_cells_of_mem_edgeSet heS
      rw [edgeArc_of_ne (d.ne_newEdge₁_of_mem_cells hc) (d.ne_newEdge₂_of_mem_cells hc),
        edgeArc_of_ne (d.ne_newEdge₁_of_mem_cells hc) (d.ne_newEdge₂_of_mem_cells hc)]
      exact g.edgeArc_image heS

@[simp] theorem realizeHomeo_toFun (ht : t ∈ Ioo (0 : ℝ) 1) :
    (d.realizeHomeo g ht).toFun = g.toFun := rfl

@[simp] theorem realizeHomeo_invFun (ht : t ∈ Ioo (0 : ℝ) 1) :
    (d.realizeHomeo g ht).invFun = g.invFun := rfl

/-- **The transported map is the old one as a point map** — the form
`CellStructure.LimitTower.skelHomeo_succ` consumes. -/
theorem realizeHomeo_eqOn (ht : t ∈ Ioo (0 : ℝ) 1) {A : Set Plane} :
    EqOn (d.realizeHomeo g ht).toFun g.toFun A := fun _ _ => rfl

end SubdivData

end CellStructure

end Schoenflies

end

-- Schoenflies.FiniteTransfer
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/











/-!
# Finite transfer, direction (a): toward the square

`thm:finite-transfer` is the largest single statement of the manuscript. This module states it —
in full, with every hypothesis — for **direction (a)** only, and proves as much of its four-step
proof as is within reach of what is on `main`.

Direction (b) is deliberately absent: its extra accessibility problem at the wild source
boundary needs `lem:tangent-cone`, `lem:compact-separation`(c) and the fresh-point bookkeeping
of the target mesh, none of which enters (a).

## The statement, and how it is read

The blueprint's (a) reads: *let `(Γ, Γ')` be a generated matched cellulation; suppose `H` is a
finite 2-connected plane graph containing a subdivision of `Γ`, with outer cycle `C`, with every
nonboundary edge polygonal, and with `|H| ∖ C` connected; then the common subdivision can be
made on `Γ'`, and `H` can be transferred to an admissible target realization `H'`; the resulting
generated matched cellulation refines the old one by explicit parent maps.*

Four objects carry that sentence.

* `Schoenflies.CellStructure.Realization.IsWeaklyAdmissible` and
  `Schoenflies.CellStructure.Realization.IsAdmissible` — `def:admissible-graph`. The weak form
  is exactly the strong one with connectedness of the open nonboundary part waived, which is
  what `def:generated-structure` requires of an intermediate stage and what
  `rem:intermediate-disconnection` insists on.
* `Schoenflies.GeneratedPair` — a generated matched cell structure *with its geometry*: the
  abstract structure, its two realizations, the skeleton homeomorphism, and the two cell
  decompositions. This is the Lean form of "`(Γ, Γ')` is a generated matched cellulation".
  It is a bundle of **data**, not an existential: every consumer reads `.src`, `.tgt`, `.homeo`
  by name.
* `Schoenflies.IsSourceExtension` — the hypotheses on `H`.
* `Schoenflies.IsTransferOf` — the conclusion, relating the new pair to the old one by an
  explicit parent map.

The one place where the Lean statement is *weaker in form* than the prose, and deliberately so:
"`H` can be transferred" is recorded as `T.src.skeletonSet = pointSet H Hdraw`, an equality of
point sets, rather than as a graph isomorphism onto `H`. The reason is step 1: the common
subdivision inserts a vertex at every intersection of a new edge with an old one, so the source
realization of the transferred structure realizes a *subdivision* of `H`, never `H` itself. What
survives verbatim is what the construction uses downstream — the occupied set, the
2-connectivity (which `lem:combinatorial-invariance` moves to the target) and the refinement.

## What is proved here

* **Step 1, the overlay** — `Schoenflies.exists_overlay_of_biUnion_finite`: the union of
  finitely many nondegenerate polygonal sets is the point set of a finite plane graph drawn by
  straight segments. That is `lem:polygonal-overlay` in the form step 1 needs, bridging
  `Schoenflies.polygonal_overlay`, which is stated for a list of segments, to the finite family
  of polygonal *arcs* a skeleton stage arrives as.
* **Step 4, target side** — `Schoenflies.exists_target_crosscut` and
  `Schoenflies.exists_target_crosscut_split`. In direction (a) the target face `F*` is a
  polygonal Jordan region in the square by `lem:cellulation-invariants`(vii); every point of its
  boundary is polygonally accessible from its interior by `lem:polygonal-side-accessibility`
  (target half); and `lem:accessible-endpoints` gives a polygonal crosscut `P* ⊆ closure F*`
  from `v*` to `w*`, which by `thm:general-crosscut` splits `F*` into exactly the two Jordan
  regions bounded by `P*` and the two boundary paths. These constructions supply the complete
  target-side argument.
* **The second sentence of step 2** — `…IsCellDecomposition.exists_unique_face_subset_cell` and
  `…IsCellDecomposition.exists_face_of_ear`: the interior of an ear lies in one current face,
  because it is connected and disjoint from the current skeleton, and its two endpoints then lie
  on that face's boundary cycle. `IsCellDecomposition.cellsAbsorb` derives the formerly named
  `CellsAbsorb` premise from the maintained cell-decomposition and Jordan-face invariants, so
  this requires no additional interface.
* **One ear insertion, step 3** — `exists_sourceEarStepData`,
  `EarCrosscut.exists_matched_target`, `earStepConstruction`, and `earStep`. The ambient source
  path is given fresh abstract cell names, its face split is realized on both sides, and a
  parameter-matching homeomorphism divides the target polygonal crosscut into exactly the same
  abstract edges. Matching source and target crosscuts then produce the next pair, compose both
  refinement maps, preserve every bundle invariant, and enlarge the occupied source graph by
  exactly the supplied ear, under the necessary `[Infinite γ]` name supply.
* **The last paragraph of the proof** — `Schoenflies.GeneratedPair.src_isAdmissible` and
  `Schoenflies.GeneratedPair.tgt_isAdmissible`. Admissibility of the *final* object is
  recovered from `lem:combinatorial-invariance`: the reproduced realization has the same
  2-connectivity and the same connectedness of the open nonboundary part as the given one.
  This uses only the hypotheses of the finite-transfer statement.
* **The induction scheme, steps 2 and 3** — `Schoenflies.transfer_of_ears`. With `earStep`
  supplying each insertion, `lem:relative-ear` in its iterated form
  (`Graph.IsTwoConnected.ear_decomposition`) transfers the whole extension. This is the backbone
  of the induction, and it honours `rem:intermediate-disconnection`: the invariant carried
  through the induction, `Schoenflies.IsPartialTransferOf`, asks only for *weak* admissibility,
  and connectedness of the open nonboundary part is restored only at the very end.

## Completion of step 1

This module keeps `Schoenflies.CommonSubdivision` as the compositional interface consumed by the
ear induction.  `Schoenflies/CommonSubdivision.lean` constructs it: it traces the part of `H`
supported on the old skeleton, proves that trace 2-connected, and carries all of its finitely many
vertices through matched source/target edge subdivisions.  Consequently direction (a) is exposed
there as `Schoenflies.finite_transfer_toward_square`.

## Blueprint

* `Schoenflies.CellStructure.Realization.IsWeaklyAdmissible`,
  `Schoenflies.CellStructure.Realization.IsAdmissible` — `def:admissible-graph`.
* `Schoenflies.GeneratedPair` — `def:generated-structure` with its two realizations,
  `def:matched-pair` and `def:matched-cellulation` folded in.
* `Schoenflies.IsSourceExtension` — the hypotheses of `thm:finite-transfer`(a) on `H`.
* `Schoenflies.IsPartialTransferOf`, `Schoenflies.IsTransferOf` — the conclusion of
  `thm:finite-transfer`, at an intermediate stage and at the end.
* `Schoenflies.exists_target_crosscut`, `Schoenflies.exists_target_crosscut_split` —
  the fourth paragraph of the proof of `thm:finite-transfer`, direction (a):
  `lem:cellulation-invariants`(vii) + `lem:polygonal-side-accessibility` +
  `lem:accessible-endpoints` + `thm:general-crosscut`.
* `Schoenflies.CellStructure.Realization.IsCellDecomposition.exists_unique_face_subset_cell`,
  `…IsCellDecomposition.exists_face_of_ear`,
  `…IsCellDecomposition.sub_of_pos_mem_closure_cell` — "the interior of each ear lies in one
  current face", with the two supporting facts
  `Schoenflies.CellStructure.Realization.cell_subset_skeletonSet` (hoisted to
  `Schoenflies/CombinatorialInvariance.lean`) and
  `Schoenflies.CellStructure.Realization.mem_faces_of_notMem_skeletonSet`.
* `Schoenflies.CellStructure.Realization.pos_mem_closure_cell_congr`,
  `Schoenflies.exists_target_ear` — "let `F*, v*, w*` be the corresponding face and endpoints in
  the other realization", and the whole fourth paragraph assembled from the source-side data.
* `Schoenflies.GeneratedPair.src_isAdmissible`, `Schoenflies.GeneratedPair.tgt_isAdmissible` —
  the last paragraph of the proof, via `lem:combinatorial-invariance`.
* `Schoenflies.exists_overlay_of_biUnion_finite` — `lem:polygonal-overlay` and
  `rem:polygonal-overlay-convention`, for a finite family of polygonal sets: the first half of
  step 1.
* `Schoenflies.earStep` — step 3; `Schoenflies.CommonSubdivision` — the step-1 interface,
  discharged by `Schoenflies.commonSubdivision` in `CommonSubdivision.lean`.
* `Schoenflies.transfer_of_ears_of_commonSubdivision_of_earStep`,
  `Schoenflies.finite_transfer_toward_square_of_commonSubdivision_of_earStep` — the
  finite-transfer induction parametrized by its two construction interfaces.
-/

open Metric Set
open scoped Graph

namespace Schoenflies

open Graph

variable {γ : Type*}

/-! ### `def:admissible-graph`

An admissible graph in the closed Jordan domain is a finite 2-connected plane graph whose outer
cycle is `C`, whose edges not contained in `C` are polygonal arcs with interiors in `D`, and
whose open nonboundary part `|Γ| ∖ C` is connected. A *weakly* admissible graph satisfies
everything but the last clause.

`outer` is the realized outer cycle and `dom` the closed domain; the open domain is `dom ∖
outer`. On the source side that reads `C` and `C ∪ D`; on the target side `S` and `Q`. -/

namespace CellStructure

namespace Realization

variable {S : CellStructure γ}

/-- **A weakly admissible realization** — `def:admissible-graph` with connectedness of the open
nonboundary part waived, which is what `def:generated-structure` requires of every intermediate
stage (`rem:intermediate-disconnection`). -/
structure IsWeaklyAdmissible (R : S.Realization) (outer dom : Set Plane) : Prop where
  /-- The drawn skeleton is 2-connected. -/
  isTwoConnected : R.graph.IsTwoConnected
  /-- The realized outer cycle is the prescribed curve. -/
  outerSet_eq : R.outerSet = outer
  /-- Every nonboundary edge is a polygonal arc. -/
  isPolygonal : ∀ ⦃e⦄, e ∈ E(S.skel) → e ∉ E(S.outerGraph) → IsPolygonal (edgeArc R.drawing e)
  /-- Every nonboundary edge has its interior in the open domain. Endpoints may lie on the
  outer cycle, as for a crosscut. -/
  cell_subset : ∀ ⦃e⦄, e ∈ E(S.skel) → e ∉ E(S.outerGraph) → R.cell e ⊆ dom \ outer
  /-- The whole skeleton lies in the closed domain. -/
  skeletonSet_subset : R.skeletonSet ⊆ dom

/-- **An admissible realization** — `def:admissible-graph` in full. -/
structure IsAdmissible (R : S.Realization) (outer dom : Set Plane) : Prop
    extends R.IsWeaklyAdmissible outer dom where
  /-- The open nonboundary part `|Γ| ∖ C` is connected. -/
  isConnected_nonboundary : IsConnected R.nonboundary

end Realization

namespace SplitData.EarCrosscut

variable {S : CellStructure γ}
variable {d : S.SplitData} {R : S.Realization} {outer dom : Set Plane}
  {earPos : γ → Plane} {earDraw : γ → ℝ → Plane}

/-- Weak admissibility is preserved by adjoining a polygonal ear inside one old face.  This is
the geometric bookkeeping common to the source and target halves of every ear step. -/
theorem isWeaklyAdmissible_realize (hE : d.EarCrosscut R earPos earDraw)
    (hR : R.IsWeaklyAdmissible outer dom) (hcd : R.IsCellDecomposition dom)
    (hpoly : ∀ ⦃e⦄, e ∈ E(d.ear) → IsPolygonal (edgeArc earDraw e)) :
    (d.realize R earPos earDraw hE).IsWeaklyAdmissible outer dom where
  isTwoConnected := by
    change ((S.splitFace d).skel.map (d.splitPos R earPos)).IsTwoConnected
    rw [hE.splitGraph_eq]
    have hcompat : R.graph.Compatible (d.earGraph earPos) :=
      Graph.Compatible.of_disjoint_edgeSet (by
        rw [Realization.edgeSet_graph, d.edgeSet_earGraph]
        exact d.disjoint_edgeSet)
    exact hR.isTwoConnected.ear hcompat hE.isPathGraph_earGraph source_ne_target_pos
      (by rw [R.vertexSet_graph]; exact ⟨d.source, d.source_mem_skel, rfl⟩)
      (by rw [R.vertexSet_graph]; exact ⟨d.target, d.target_mem_skel, rfl⟩)
  outerSet_eq := by
    change Graph.pointSet ((S.splitFace d).outerGraph.map (d.splitPos R earPos))
      (d.splitDrawing R earDraw) = outer
    rw [CellStructure.splitFace_outerGraph]
    have hgraph : S.outerGraph.map (d.splitPos R earPos) = S.outerGraph.map R.pos :=
      Graph.map_eq_of_eqOn fun z hz => hE.splitPos_eq (S.outerGraph_le.vertexSet_mono hz)
    rw [hgraph]
    calc
      Graph.pointSet (S.outerGraph.map R.pos) (d.splitDrawing R earDraw) =
          Graph.pointSet (S.outerGraph.map R.pos) R.drawing := by
        apply Graph.pointSet_congr
        intro e he
        rw [Graph.edgeSet_map] at he
        exact d.edgeArc_splitDrawing_of_mem_skel (S.outerGraph_le.edgeSet_mono he)
      _ = R.outerSet := rfl
      _ = outer := hR.outerSet_eq
  isPolygonal := by
    intro e he houter
    change e ∈ E(d.skeleton) at he
    rw [CellStructure.splitFace_outerGraph] at houter
    rcases he with he | he
    · change IsPolygonal (edgeArc (d.splitDrawing R earDraw) e)
      rw [d.edgeArc_splitDrawing_of_mem_skel he]
      exact hR.isPolygonal he houter
    · change IsPolygonal (edgeArc (d.splitDrawing R earDraw) e)
      rw [d.edgeArc_splitDrawing_of_mem_ear he]
      exact hpoly he
  cell_subset := by
    intro e he houter
    change e ∈ E(d.skeleton) at he
    rw [CellStructure.splitFace_outerGraph] at houter
    rcases he with he | he
    · rw [CellStructure.SplitData.realize_cell,
        d.splitCell_of_mem_cells (S.mem_cells_of_mem_edgeSet he)]
      exact hR.cell_subset he houter
    · rw [CellStructure.SplitData.realize_cell, d.splitCell_earEdge he]
      intro x hx
      have hxEar : x ∈ d.earSet earPos earDraw :=
        edgeArc_subset_earSet he hx.1
      have hxEnds : x ∉ ({R.pos d.source, R.pos d.target} : Set Plane) := by
        rintro (rfl | rfl)
        · exact hx.2 ⟨d.source, d.source_mem_ear, hE.pos_source⟩
        · exact hx.2 ⟨d.target, d.target_mem_ear, hE.pos_target⟩
      have hxFace : x ∈ R.cell d.face := hE.subset_face ⟨hxEar, hxEnds⟩
      refine ⟨hcd.cell_subset_domain (S.mem_cells_of_mem_faces d.face_mem) hxFace, ?_⟩
      intro hxOuter
      have hxSkel : x ∈ R.skeletonSet := by
        apply R.outerSet_subset_skeletonSet
        rw [hR.outerSet_eq]
        exact hxOuter
      exact Set.disjoint_left.1 (R.disjoint_cell_skeletonSet hcd d.face_mem) hxFace hxSkel
  skeletonSet_subset := by
    rw [d.skeletonSet_realize hE]
    refine Set.union_subset hR.skeletonSet_subset ?_
    intro x hx
    by_cases hxEnds : x ∈ ({R.pos d.source, R.pos d.target} : Set Plane)
    · rcases hxEnds with rfl | rfl
      · exact hR.skeletonSet_subset (R.pos_mem_skeletonSet d.source_mem_skel)
      · exact hR.skeletonSet_subset (R.pos_mem_skeletonSet d.target_mem_skel)
    · exact hcd.cell_subset_domain (S.mem_cells_of_mem_faces d.face_mem)
        (hE.subset_face ⟨hx, hxEnds⟩)

end SplitData.EarCrosscut

namespace SplitData.EarCrosscut

variable {S : CellStructure γ} {d : S.SplitData} {R₁ R₂ : S.Realization}
  {srcPos : γ → Plane} {srcDraw : γ → ℝ → Plane}

/-- A set-level target crosscut can be divided into exactly the abstract edges of an already
drawn source ear.  The division is obtained by matching the parameters of the two whole arcs:
each target edge is the image of its source counterpart.  Closed subarcs of the polygonal
target crosscut are polygonal, so no relation between the number of straight segments on the
two sides is needed. -/
theorem exists_matched_target (hsrc : d.EarCrosscut R₁ srcPos srcDraw)
    {A : Set Plane} (hApoly : IsPolygonal A)
    (hAarc : IsArcBetween A (R₂.pos d.source) (R₂.pos d.target))
    (hAsub : A \ {R₂.pos d.source, R₂.pos d.target} ⊆ R₂.cell d.face)
    (hdisj : Disjoint (R₂.cell d.face) R₂.skeletonSet) :
    ∃ tgtPos : γ → Plane, ∃ tgtDraw : γ → ℝ → Plane,
      ∃ _ : d.EarHomeo srcPos srcDraw tgtPos tgtDraw,
      d.EarCrosscut R₂ tgtPos tgtDraw ∧
      ∀ ⦃e⦄, e ∈ E(d.ear) → IsPolygonal (Graph.edgeArc tgtDraw e) := by
  classical
  let m : ArcHomeo (d.earSet srcPos srcDraw) A
      (R₁.pos d.source) (R₁.pos d.target) (R₂.pos d.source) (R₂.pos d.target) :=
    Classical.choice (exists_arcHomeo hsrc.isArcBetween_earSet hAarc)
  let tgtPos : γ → Plane := fun z => m.toFun (srcPos z)
  let tgtDraw : γ → ℝ → Plane := Graph.mapDrawing m srcDraw
  have hgraph : d.earGraph tgtPos = (d.earGraph srcPos).map m.toFun := by
    change d.ear.map tgtPos = (d.ear.map srcPos).map m.toFun
    rw [Graph.map_map]
    rfl
  have hset : d.earSet tgtPos tgtDraw = A := by
    rw [CellStructure.SplitData.earSet, hgraph,
      Graph.pointSet_map_mapDrawing (G := d.earGraph srcPos)]
    exact m.image_eq
  have htgt : d.EarCrosscut R₂ tgtPos tgtDraw := {
    pos_source := by
      change m.toFun (srcPos d.source) = R₂.pos d.source
      rw [hsrc.pos_source]
      exact m.map_left
    pos_target := by
      change m.toFun (srcPos d.target) = R₂.pos d.target
      rw [hsrc.pos_target]
      exact m.map_right
    injOn := by
      intro x hx y hy hxy
      apply hsrc.injOn hx hy
      apply m.injOn (CellStructure.SplitData.EarCrosscut.mem_earSet_of_mem_ear hx)
        (CellStructure.SplitData.EarCrosscut.mem_earSet_of_mem_ear hy)
      exact hxy
    isDrawing := by
      rw [hgraph]
      exact hsrc.isDrawing.map_arcHomeo m rfl
    subset_face := by
      intro x hx
      apply hAsub
      exact ⟨hset ▸ hx.1, hx.2⟩
    disjoint_skeleton := hdisj
    polygonal := hset ▸ hApoly
  }
  have hhomeo : d.EarHomeo srcPos srcDraw tgtPos tgtDraw := {
    toFun := m.toFun
    invFun := m.invFun
    continuousOn_toFun := m.continuousOn_toFun
    continuousOn_invFun := by
      rw [hset]
      exact m.continuousOn_invFun
    leftInvOn := m.leftInvOn
    rightInvOn := by
      rw [hset]
      exact m.rightInvOn
    earPos_apply := by intro z _; rfl
    edgeArc_image := by
      intro e _
      exact (Graph.edgeArc_mapDrawing m e).symm
  }
  refine ⟨tgtPos, tgtDraw, hhomeo, htgt, ?_⟩
  intro e he
  obtain ⟨x, y, hxy⟩ := d.ear.exists_isLink_of_mem_edgeSet he
  have hedge : IsArcBetween (Graph.edgeArc tgtDraw e) (tgtPos x) (tgtPos y) :=
    htgt.isDrawing.edge_isArcBetween (hxy.map tgtPos)
  exact hedge.isPolygonal_of_subset_arc hAarc hApoly
    (hset ▸ CellStructure.SplitData.EarCrosscut.edgeArc_subset_earSet he)

end SplitData.EarCrosscut

namespace Realization

variable {S : CellStructure γ}

/-! #### Where an ear can lie

*The interior of each ear lies in one current face, because it is connected and disjoint from the
current skeleton.* That is the second sentence of step 2, and it is proved here for an arbitrary
connected subset of the closed domain missing the skeleton.

The only input beyond assertion (i) is `Schoenflies.CellsAbsorb` — assertion (i) in the
"a connected set disjoint from the skeleton that meets a 2-cell lies in it" reading, which
`Schoenflies/SkeletonAccess.lean` also carries as its single hypothesis and which
`Schoenflies.cellsAbsorb_of_isComponent_in` discharges on the target side. -/

variable {R : S.Realization} {D N Q : Set Plane} {F σ : γ} {z : Plane}

/-- A cell whose open part contains a point off the skeleton is a 2-cell. -/
theorem mem_faces_of_notMem_skeletonSet (R : S.Realization) (hσ : σ ∈ S.cells)
    (hz : z ∈ R.cell σ) (hznot : z ∉ R.skeletonSet) : σ ∈ S.faces := by
  rcases hσ with hσ | hσ
  · exact absurd (cell_subset_skeletonSet hσ hz) hznot
  · exact hσ

namespace IsCellDecomposition

/-- The frontier of a Jordan face is part of the realized 1-skeleton.  Assertion (i) writes the
frontier as the union of strict subcells; assertion (vii) rules out a second face among those
subcells, leaving only vertices and edges. -/
theorem frontier_cell_subset_skeletonSet (h : R.IsCellDecomposition D)
    (hJ : R.IsFaceJordan) (hF : F ∈ S.faces) : frontier (R.cell F) ⊆ R.skeletonSet := by
  rw [← hJ.faceBoundary_eq h hF, Realization.faceBoundary]
  rintro z hz
  obtain ⟨σ, ⟨⟨hσ, hσF⟩, hσne⟩, hz⟩ := Realization.mem_cellUnion_iff.1 hz
  rcases hσ with (hv | he) | hface
  · exact R.cell_subset_skeletonSet (Or.inl hv) hz
  · exact R.cell_subset_skeletonSet (Or.inr he) hz
  · exact absurd (h.sub_face_eq hJ hface hF hσF) hσne

/-- Assertions (i) and (vii) discharge the `CellsAbsorb` reading of the cellulation invariant:
a connected set missing the skeleton cannot cross the Jordan frontier of a face it meets. -/
theorem cellsAbsorb (h : R.IsCellDecomposition D) (hJ : R.IsFaceJordan) :
    CellsAbsorb R.skeletonSet {A | ∃ F ∈ S.faces, A = R.cell F} := by
  rintro N hN hNdisj A ⟨F, hF, rfl⟩ hmeet
  exact subset_of_isPreconnected_of_frontier_disjoint (hJ.isOpen hF) hN
    (hNdisj.mono_right (h.frontier_cell_subset_skeletonSet hJ hF)) hmeet

/-- A Jordan face contained in an ambient open set `Q` is a connected component of
`Q \ skeleton` as soon as its frontier belongs to the skeleton. -/
theorem face_eq_connectedComponentIn (h : R.IsCellDecomposition D) (hJ : R.IsFaceJordan)
    (hF : F ∈ S.faces) (hFQ : R.cell F ⊆ Q) (z : Plane)
    (hz : z ∈ R.cell F) :
    R.cell F = connectedComponentIn (Q \ R.skeletonSet) z := by
  symm
  refine Plane.connectedComponentIn_eq_of_frontier_disjoint (hJ.isOpen hF)
    (hJ.isConnected hF).isPreconnected ?_ ?_ hz
  · exact fun x hx => ⟨hFQ hx,
      Set.disjoint_left.1 (R.disjoint_cell_skeletonSet h hF) hx⟩
  · refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro x ⟨hxfr, -, hxskel⟩
    exact hxskel (h.frontier_cell_subset_skeletonSet hJ hF hxfr)

/-- A 0-cell in the closure of an open 2-cell is a subcell of it — assertion (ix) read at a
vertex. This is how an ear's endpoint is recognised as lying on the boundary cycle of the face
its interior occupies. -/
theorem sub_of_pos_mem_closure_cell (h : R.IsCellDecomposition D) {a F : γ}
    (ha : a ∈ V(S.skel)) (hF : F ∈ S.faces) (hmem : R.pos a ∈ closure (R.cell F)) :
    S.sub a F := by
  refine h.sub_of_subset_closure (S.mem_cells_of_mem_vertexSet ha)
    (S.mem_cells_of_mem_faces hF) ?_
  rw [R.cell_vertex ha]
  exact Set.singleton_subset_iff.2 hmem

/-- **An ear lies in a single current face.** A nonempty connected subset of the closed domain
disjoint from the realized skeleton lies inside one open 2-cell, and inside only that one. -/
theorem exists_unique_face_subset_cell (h : R.IsCellDecomposition D)
    (hcells : CellsAbsorb R.skeletonSet {A | ∃ F ∈ S.faces, A = R.cell F})
    (hN : IsPreconnected N) (hNne : N.Nonempty) (hND : N ⊆ D)
    (hNdisj : Disjoint N R.skeletonSet) :
    ∃ F ∈ S.faces, N ⊆ R.cell F ∧ ∀ T ∈ S.faces, N ⊆ R.cell T → T = F := by
  obtain ⟨z, hz⟩ := hNne
  obtain ⟨F, hFc, hzF⟩ := h.exists_cell (hND hz)
  have hznot : z ∉ R.skeletonSet := Set.disjoint_left.1 hNdisj hz
  have hFf : F ∈ S.faces := R.mem_faces_of_notMem_skeletonSet hFc hzF hznot
  refine ⟨F, hFf, hcells N hN hNdisj (R.cell F) ⟨F, hFf, rfl⟩ ⟨z, hz, hzF⟩, fun T hT hNT => ?_⟩
  by_contra hne
  exact Set.disjoint_left.1 (h.disjoint (S.mem_cells_of_mem_faces hT) hFc hne) (hNT hz) hzF

/-- **One ear, placed — the source-side input of the induction step.** The open part `N` of the
ear is connected, inside the closed domain and disjoint from the current skeleton, so it lies in
a unique current 2-cell `F`; and each endpoint of the ear, being a 0-cell in the closure of `N`,
is a subcell of `F`, i.e. lies on its boundary cycle.

Feeding the two `S.sub` conclusions back through `IsCellDecomposition.subset_closure` in the
*other* realization is exactly `Schoenflies.exists_target_ear`'s two closure hypotheses. -/
theorem exists_face_of_ear (h : R.IsCellDecomposition D)
    (hcells : CellsAbsorb R.skeletonSet {A | ∃ F ∈ S.faces, A = R.cell F})
    (hN : IsPreconnected N) (hNne : N.Nonempty) (hND : N ⊆ D)
    (hNdisj : Disjoint N R.skeletonSet) {a b : γ}
    (ha : a ∈ V(S.skel)) (hb : b ∈ V(S.skel))
    (hacl : R.pos a ∈ closure N) (hbcl : R.pos b ∈ closure N) :
    ∃ F ∈ S.faces, N ⊆ R.cell F ∧ S.sub a F ∧ S.sub b F ∧
      ∀ T ∈ S.faces, N ⊆ R.cell T → T = F := by
  obtain ⟨F, hF, hNF, huniq⟩ := h.exists_unique_face_subset_cell hcells hN hNne hND hNdisj
  exact ⟨F, hF, hNF,
    h.sub_of_pos_mem_closure_cell ha hF (closure_mono hNF hacl),
    h.sub_of_pos_mem_closure_cell hb hF (closure_mono hNF hbcl), huniq⟩

end IsCellDecomposition

end Realization

end CellStructure

/-! ### A generated matched cell structure, with its geometry

`def:generated-structure` says what the *abstract* object is; `GeneratedStructure` in
`Schoenflies/GeneratedStructure.lean` is that. What a transfer produces, and what the
finite-transfer theorem consumes, is the abstract object together with its two realizations, the
skeleton homeomorphism between them, and the two cell decompositions of
`lem:cellulation-invariants`(i). That bundle is `GeneratedPair`.

It is data, not a `Prop`: a consumer reads `.src`, `.tgt`, `.homeo`, `.str` by name. -/

/-- **A generated matched cell structure with its two realizations.** The Lean form of
"`(Γ, Γ')` is a generated matched cellulation", except that only *weak* admissibility is a
field — `rem:intermediate-disconnection` — with the connected form carried separately by the
consumers that have it. -/
structure GeneratedPair (S₀ : CellStructure γ) (srcOuter srcDom tgtOuter tgtDom : Set Plane)
    where
  /-- The abstract cell structure. -/
  str : CellStructure γ
  /-- It is generated from the base by a finite sequence of elementary operations. -/
  generated : GeneratedStructure S₀ str
  /-- The maintained combinatorial invariants of the current abstract structure. -/
  str_combInvariants : str.CombInvariants
  /-- Every current face has a simple cyclic abstract boundary. -/
  str_boundaryCycles : str.BoundaryCycles
  /-- The realization in the closed Jordan domain. -/
  src : str.Realization
  /-- The realization in the closed square. -/
  tgt : str.Realization
  /-- The skeleton homeomorphism `g : |Γ| → |Γ'|` of `def:matched-pair`. -/
  homeo : CellStructure.SkeletonHomeo src tgt
  /-- **Assertion (i)** on the source side. -/
  src_isCellDecomposition : src.IsCellDecomposition srcDom
  /-- **Assertion (i)** on the target side. -/
  tgt_isCellDecomposition : tgt.IsCellDecomposition tgtDom
  /-- **Assertion (vii)** on the source side: every face is the inside of its Jordan frontier. -/
  src_isFaceJordan : src.IsFaceJordan
  /-- **Assertion (vii)** on the target side.  A split needs this geometric information in
  addition to the cell-decomposition clauses. -/
  tgt_isFaceJordan : tgt.IsFaceJordan
  /-- The open part of the target domain. -/
  tgtInterior_isOpen : IsOpen (tgtDom \ tgtOuter)
  /-- Its frontier is already part of the target skeleton. -/
  tgtInterior_frontier_subset : frontier (tgtDom \ tgtOuter) ⊆ tgt.skeletonSet
  /-- Every target edge is polygonal, including the distinguished outer edges. -/
  tgt_isPolygonal : ∀ ⦃e⦄, e ∈ E(str.skel) → IsPolygonal (edgeArc tgt.drawing e)
  /-- The source realization is weakly admissible. -/
  src_isWeaklyAdmissible : src.IsWeaklyAdmissible srcOuter srcDom
  /-- The target realization is weakly admissible. -/
  tgt_isWeaklyAdmissible : tgt.IsWeaklyAdmissible tgtOuter tgtDom

namespace GeneratedPair

variable {S₀ : CellStructure γ} {srcOuter srcDom tgtOuter tgtDom : Set Plane}

/-- The combinatorial invariants hold at every generated stage, once they hold at the base —
`Schoenflies.GeneratedStructure.combInvariants`, read off the bundle. -/
theorem combInvariants (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (h₀ : S₀.CombInvariants) : P.str.CombInvariants :=
  P.generated.combInvariants h₀

/-- Every face of a generated pair has a simple cyclic boundary once this is true at the base.
This is the source of the two abstract boundary paths consumed by an ear split. -/
theorem boundaryCycles (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (hcycles : S₀.BoundaryCycles) (h₀ : S₀.CombInvariants) :
    P.str.BoundaryCycles :=
  P.generated.boundaryCycles hcycles h₀

/-- The open nonboundary part of the source realization, read off the two clauses that pin the
skeleton and the outer cycle. -/
theorem src_nonboundary_eq (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) :
    P.src.nonboundary = P.src.skeletonSet \ srcOuter := by
  rw [CellStructure.Realization.nonboundary, P.src_isWeaklyAdmissible.outerSet_eq]

/-- **The last paragraph of the proof of `thm:finite-transfer`, target half.** Once the source
realization's open nonboundary part is connected, so is the target's — this is part (b) of
`lem:combinatorial-invariance` — and the target realization, weakly admissible by construction,
is therefore admissible. -/
theorem tgt_isAdmissible (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (h : IsConnected P.src.nonboundary) : P.tgt.IsAdmissible tgtOuter tgtDom :=
  { P.tgt_isWeaklyAdmissible with
    isConnected_nonboundary := P.homeo.isConnected_nonboundary_iff.1 h }

/-- **The last paragraph of the proof, source half.** -/
theorem src_isAdmissible (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (h : IsConnected P.src.nonboundary) : P.src.IsAdmissible srcOuter srcDom :=
  { P.src_isWeaklyAdmissible with isConnected_nonboundary := h }

/-- Every target face lies in the open part of the prescribed target domain. -/
theorem tgt_face_subset_interior (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    {F : γ} (hF : F ∈ P.str.faces) : P.tgt.cell F ⊆ tgtDom \ tgtOuter := by
  intro x hx
  refine ⟨P.tgt_isCellDecomposition.cell_subset_domain
    (P.str.mem_cells_of_mem_faces hF) hx, ?_⟩
  intro hxOuter
  have hxSkel : x ∈ P.tgt.skeletonSet := by
    rw [← P.tgt_isWeaklyAdmissible.outerSet_eq] at hxOuter
    exact P.tgt.outerSet_subset_skeletonSet hxOuter
  exact Set.disjoint_left.1
    (P.tgt.disjoint_cell_skeletonSet P.tgt_isCellDecomposition hF) hx hxSkel

/-- Target faces have the component presentation consumed by polygonal side accessibility. -/
theorem tgt_face_isComponent (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    {F : γ} (hF : F ∈ P.str.faces) :
    P.tgt.cell F ⊆ tgtDom \ tgtOuter ∧
      ∃ z, P.tgt.cell F =
        connectedComponentIn ((tgtDom \ tgtOuter) \ P.tgt.skeletonSet) z := by
  have hne := P.tgt_isFaceJordan.nonempty hF
  obtain ⟨z, hz⟩ := hne
  exact ⟨P.tgt_face_subset_interior hF, z,
    P.tgt_isCellDecomposition.face_eq_connectedComponentIn P.tgt_isFaceJordan hF
      (P.tgt_face_subset_interior hF) z hz⟩

/-! #### The matched split constructor

`RealizeSplit` and `MatchedSplit` construct the two new realizations and their skeleton
homeomorphism.  The definition below is the missing bundle-level constructor: it installs those
objects in a `GeneratedPair` and records the propagated cell-decomposition and Jordan-face
invariants.  Weak admissibility is then derived from the old pair and the two polygonal ear
drawings by `EarCrosscut.isWeaklyAdmissible_realize`. -/

/-- Build the next generated pair from matching geometric realizations of one abstract face
split. -/
noncomputable def split (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (hS : P.str.CombInvariants) (d : P.str.SplitData)
    (srcPos : γ → Plane) (srcDraw : γ → ℝ → Plane)
    (tgtPos : γ → Plane) (tgtDraw : γ → ℝ → Plane)
    (hsrc : d.EarCrosscut P.src srcPos srcDraw)
    (htgt : d.EarCrosscut P.tgt tgtPos tgtDraw)
    (m : d.EarHomeo srcPos srcDraw tgtPos tgtDraw)
    (hsrcEdgePoly : ∀ ⦃e⦄, e ∈ E(d.ear) → IsPolygonal (edgeArc srcDraw e))
    (htgtEdgePoly : ∀ ⦃e⦄, e ∈ E(d.ear) → IsPolygonal (edgeArc tgtDraw e)) :
    GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom where
  str := P.str.splitFace d
  generated := .splitFace P.generated d
  str_combInvariants := d.combInvariants hS
  str_boundaryCycles := d.boundaryCycles P.str_boundaryCycles hS
  src := d.realize P.src srcPos srcDraw hsrc
  tgt := d.realize P.tgt tgtPos tgtDraw htgt
  homeo := d.splitHomeo P.homeo hsrc htgt m
  src_isCellDecomposition :=
    (d.isCellDecomposition_and_isFaceJordan_realize hsrc hS
      P.src_isCellDecomposition P.src_isFaceJordan).1
  tgt_isCellDecomposition :=
    (d.isCellDecomposition_and_isFaceJordan_realize htgt hS
      P.tgt_isCellDecomposition P.tgt_isFaceJordan).1
  src_isFaceJordan :=
    (d.isCellDecomposition_and_isFaceJordan_realize hsrc hS
      P.src_isCellDecomposition P.src_isFaceJordan).2.1
  tgt_isFaceJordan :=
    (d.isCellDecomposition_and_isFaceJordan_realize htgt hS
      P.tgt_isCellDecomposition P.tgt_isFaceJordan).2.1
  tgtInterior_isOpen := P.tgtInterior_isOpen
  tgtInterior_frontier_subset := P.tgtInterior_frontier_subset.trans
    (d.skeletonSet_subset_realize htgt)
  tgt_isPolygonal := by
    intro e he
    change e ∈ E(d.skeleton) at he
    rcases he with he | he
    · change IsPolygonal (edgeArc (d.splitDrawing P.tgt tgtDraw) e)
      rw [CellStructure.SplitData.edgeArc_splitDrawing_of_mem_skel he]
      exact P.tgt_isPolygonal he
    · change IsPolygonal (edgeArc (d.splitDrawing P.tgt tgtDraw) e)
      rw [CellStructure.SplitData.edgeArc_splitDrawing_of_mem_ear he]
      exact htgtEdgePoly he
  src_isWeaklyAdmissible := hsrc.isWeaklyAdmissible_realize P.src_isWeaklyAdmissible
    P.src_isCellDecomposition hsrcEdgePoly
  tgt_isWeaklyAdmissible := htgt.isWeaklyAdmissible_realize P.tgt_isWeaklyAdmissible
    P.tgt_isCellDecomposition htgtEdgePoly

@[simp] theorem split_str (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (hS : P.str.CombInvariants) (d : P.str.SplitData)
    (srcPos : γ → Plane) (srcDraw : γ → ℝ → Plane)
    (tgtPos : γ → Plane) (tgtDraw : γ → ℝ → Plane)
    (hsrc : d.EarCrosscut P.src srcPos srcDraw)
    (htgt : d.EarCrosscut P.tgt tgtPos tgtDraw)
    (m : d.EarHomeo srcPos srcDraw tgtPos tgtDraw)
    (hsrcEdgePoly : ∀ ⦃e⦄, e ∈ E(d.ear) → IsPolygonal (edgeArc srcDraw e))
    (htgtEdgePoly : ∀ ⦃e⦄, e ∈ E(d.ear) → IsPolygonal (edgeArc tgtDraw e)) :
    (P.split hS d srcPos srcDraw tgtPos tgtDraw hsrc htgt m hsrcEdgePoly
      htgtEdgePoly).str =
      P.str.splitFace d := rfl

end GeneratedPair

/-! ### The hypotheses of direction (a) on the given extension

*`H` is a finite 2-connected plane graph containing a subdivision of `Γ`, with outer cycle `C`,
with every nonboundary edge polygonal, and with `|H| ∖ C` connected.*

"Contains a subdivision of `Γ`" is recorded by three clauses: every old vertex is a vertex of
`H`; the old skeleton is inside `|H|`; and any edge of `H` whose nonvertex part meets an *open*
old edge lies inside that old edge. Together those say that each old edge is cut into a chain of
`H`-edges. A transverse crossing is allowed only at a vertex of `H`, exactly as produced by the
polygonal overlay.

"With outer cycle `C`, with every nonboundary edge polygonal" is `edge_dichotomy`: each edge of
`H` either lies inside the outer curve or is polygonal with its interior in the open domain.
Recording the outer cycle as a *subgraph* would put data inside a `Prop`; this reading is what
every step of the proof actually uses, and `outer ⊆ pointSet H Hdraw` comes for free from
`skeletonSet_subset`. -/

/-- **The hypotheses of `thm:finite-transfer`(a) on the extension `H`.** -/
structure IsSourceExtension {S : CellStructure γ} (R : S.Realization) (outer dom : Set Plane)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane) : Prop where
  /-- `H` is finite. -/
  finite : H.Finite
  /-- `H` is a plane graph. -/
  isDrawing : IsDrawing H Hdraw
  /-- `H` is 2-connected. -/
  isTwoConnected : H.IsTwoConnected
  /-- Every 0-cell of `Γ` is a vertex of `H`. -/
  vertexSet_subset : V(R.graph) ⊆ V(H)
  /-- `|Γ| ⊆ |H|`. -/
  skeletonSet_subset : R.skeletonSet ⊆ pointSet H Hdraw
  /-- An edge of `H` whose interior meets an open edge of `Γ` runs inside it.  Intersections at
  vertices of `H` are deliberately excluded: a transverse crossing is first made a vertex by
  the polygonal overlay, and does not make either of its two incident branches part of the old
  edge. -/
  edge_subset : ∀ ⦃e⦄, e ∈ E(S.skel) → ∀ ⦃f⦄, f ∈ E(H) →
    (edgeArc Hdraw f ∩ (R.cell e \ V(H))).Nonempty →
      edgeArc Hdraw f ⊆ edgeArc R.drawing e
  /-- `H` is drawn in the closed domain. -/
  pointSet_subset : pointSet H Hdraw ⊆ dom
  /-- Each edge of `H` is an outer edge or a polygonal nonboundary edge with interior in the
  open domain. -/
  edge_dichotomy : ∀ ⦃f⦄, f ∈ E(H) → edgeArc Hdraw f ⊆ outer ∨
    (IsPolygonal (edgeArc Hdraw f) ∧ edgeArc Hdraw f \ V(H) ⊆ dom \ outer)
  /-- `|H| ∖ C` is connected. -/
  isConnected : IsConnected (pointSet H Hdraw \ outer)

namespace IsSourceExtension

variable {S : CellStructure γ} {R : S.Realization} {outer dom : Set Plane}
  {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}

/-- A plane graph has no loops, so `lem:relative-ear` applies to `H`. -/
theorem not_isLoopAt (h : IsSourceExtension R outer dom H Hdraw) ⦃f : γ⦄ ⦃x : Plane⦄ :
    ¬ H.IsLoopAt f x := h.isDrawing.not_isLoopAt f x

end IsSourceExtension

/-! ### The conclusion

`IsPartialTransferOf T P B par` is the invariant the induction of steps 2–3 carries: `T` is a
generated pair refining `P` along `par` whose source realization occupies exactly what the
current subgraph `B` of `H` occupies. It asks for **no** connectedness of the open nonboundary
part — `rem:intermediate-disconnection` — because an ear with both endpoints on the outer cycle
really does disconnect it, and later ears reconnect it.

`IsTransferOf` is the same with admissibility of both final realizations added; that is the
theorem's conclusion, and `GeneratedPair.src_isAdmissible` / `GeneratedPair.tgt_isAdmissible`
are what produce it from the connectedness hypothesis on `H`. -/

variable {S₀ : CellStructure γ} {srcOuter srcDom tgtOuter tgtDom : Set Plane}

/-- A finite family of fresh names can be chosen injectively outside any finite used set.  This
is the name-supply lemma used by the concrete ear relabelling: vertex, edge, and face requests
are put in one finite sum type so their chosen names are automatically pairwise distinct. -/
theorem exists_injective_avoiding [Infinite γ] (used : Set γ) (hused : used.Finite)
    (ι : Type*) [Finite ι] :
    ∃ fresh : ι → γ, Function.Injective fresh ∧ ∀ i, fresh i ∉ used := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  let code : ι ↪ ℕ := (Fintype.equivFin ι).toEmbedding.trans Fin.valEmbedding
  let supply : ℕ ↪ {x // x ∈ (usedᶜ : Set γ)} :=
    hused.infinite_compl.natEmbedding (usedᶜ : Set γ)
  refine ⟨fun i => supply (code i), ?_, fun i => (supply (code i)).2⟩
  intro i j hij
  exact code.injective (supply.injective (Subtype.ext hij))

/-- Extend two prescribed, distinct names to an injection on a finite set, with every other
value fresh outside a prescribed finite set. -/
theorem exists_injective_pinned_avoiding [Infinite γ]
    {used : Set γ} (hused : used.Finite) {u v : γ}
    (hu : u ∈ used) (hv : v ∈ used) (huv : u ≠ v)
    {s : Set α} (hs : s.Finite) {a b : α} (hab : a ≠ b) :
    ∃ name : α → γ, name a = u ∧ name b = v ∧ InjOn name s ∧
      ∀ x ∈ s, x ≠ a → x ≠ b → name x ∉ used := by
  classical
  let inner := {x : α // x ∈ s ∧ x ≠ a ∧ x ≠ b}
  letI : Finite inner := Set.finite_coe_iff.mpr (hs.subset fun x hx => hx.1)
  obtain ⟨fresh, hfresh, havoid⟩ := exists_injective_avoiding used hused inner
  let name : α → γ := fun x =>
    if hxa : x = a then u else if hxb : x = b then v
    else if hx : x ∈ s then fresh ⟨x, hx, hxa, hxb⟩ else u
  have hnamea : name a = u := by simp [name]
  have hnameb : name b = v := by simp [name, Ne.symm hab]
  have hname_inner (x : α) (hx : x ∈ s) (hxa : x ≠ a) (hxb : x ≠ b) :
      name x = fresh (⟨x, hx, hxa, hxb⟩ : inner) := by
    simp [name, hxa, hxb, hx]
  refine ⟨name, hnamea, hnameb, ?_, ?_⟩
  · intro x hx y hy hxy
    by_cases hxa : x = a
    · subst x
      by_cases hya : y = a
      · exact hya.symm
      by_cases hyb : y = b
      · subst y
        exact absurd (hnamea.symm.trans (hxy.trans hnameb)) huv
      · exfalso
        apply havoid ⟨y, hy, hya, hyb⟩
        rw [← hname_inner y hy hya hyb, ← hxy, hnamea]
        exact hu
    · by_cases hxb : x = b
      · subst x
        by_cases hya : y = a
        · subst y
          exact absurd (hnameb.symm.trans (hxy.trans hnamea)) huv.symm
        by_cases hyb : y = b
        · exact hyb.symm
        · exfalso
          apply havoid ⟨y, hy, hya, hyb⟩
          rw [← hname_inner y hy hya hyb, ← hxy, hnameb]
          exact hv
      · by_cases hya : y = a
        · subst y
          exfalso
          apply havoid ⟨x, hx, hxa, hxb⟩
          rw [← hname_inner x hx hxa hxb, hxy, hnamea]
          exact hu
        by_cases hyb : y = b
        · subst y
          exfalso
          apply havoid ⟨x, hx, hxa, hxb⟩
          rw [← hname_inner x hx hxa hxb, hxy, hnameb]
          exact hv
        · have hsub : (⟨x, hx, hxa, hxb⟩ : inner) = ⟨y, hy, hya, hyb⟩ := by
            apply hfresh
            calc
            fresh (⟨x, hx, hxa, hxb⟩ : inner) = name x :=
              (hname_inner x hx hxa hxb).symm
            _ = name y := hxy
            _ = fresh (⟨y, hy, hya, hyb⟩ : inner) := hname_inner y hy hya hyb
          exact congrArg (fun z : inner => z.1) hsub
  · intro x hx hxa hxb
    rw [hname_inner x hx hxa hxb]
    exact havoid ⟨x, hx, hxa, hxb⟩

/-- **An intermediate stage of the transfer.** -/
structure IsPartialTransferOf (T P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (B : Graph Plane γ) (Hdraw : γ → ℝ → Plane) (par : γ → γ) : Prop where
  /-- The new source realization refines the old one along `par` — assertion (iv). -/
  refines_src : T.src.Refines P.src par
  /-- The new target realization refines the old one along the *same* parent map. That sharing
  is `lem:refinement-compatibility`(c). -/
  refines_tgt : T.tgt.Refines P.tgt par
  /-- The evolving source skeleton contains the original source skeleton. -/
  sourceSkeletonSet_subset : P.src.skeletonSet ⊆ T.src.skeletonSet
  /-- On the original source skeleton, the evolving skeleton map is still the original map. -/
  homeo_eqOn : Set.EqOn T.homeo.toFun P.homeo.toFun P.src.skeletonSet
  /-- The new source skeleton occupies exactly what the current subgraph occupies. -/
  skeletonSet_eq : T.src.skeletonSet = pointSet B Hdraw
  /-- Every vertex of the current subgraph is a 0-cell of the new structure: the new structure
  realizes a subdivision of `B`, so it has at least `B`'s vertices. -/
  vertexSet_subset : V(B) ⊆ V(T.src.graph)

/-! #### The output data of one realized ear

The former `EarStep` interface ended directly in an existential `GeneratedPair`.  That hid all
of the actual constructor data and made the last half of the proof impossible to reuse or
inspect.  `EarStepData` exposes the abstract split, its two geometric crosscuts, and the chosen
map between them.  Its `pair` and `isPartialTransferOf_pair` declarations below perform the
assembly. -/

/-- Complete constructor data for adjoining the geometric path `D` to a partial transfer. -/
structure EarStepData (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (B H : Graph Plane γ) (Hdraw : γ → ℝ → Plane) (a : Plane) (D : List γ) where
  /-- The abstract face split, including the freshly named copy of the ear. -/
  splitData : T.str.SplitData
  /-- The source positions and edge parametrizations of that abstract ear. -/
  srcPos : γ → Plane
  srcDraw : γ → ℝ → Plane
  /-- The target positions and edge parametrizations. -/
  tgtPos : γ → Plane
  tgtDraw : γ → ℝ → Plane
  /-- Both drawings are crosscuts of the corresponding old face. -/
  srcCrosscut : splitData.EarCrosscut T.src srcPos srcDraw
  tgtCrosscut : splitData.EarCrosscut T.tgt tgtPos tgtDraw
  /-- The cellwise homeomorphism used to extend the old skeleton homeomorphism. -/
  earHomeo : splitData.EarHomeo srcPos srcDraw tgtPos tgtDraw
  /-- Every edge of both realized ears is polygonal. -/
  srcEdgePolygonal : ∀ ⦃e⦄, e ∈ E(splitData.ear) →
    IsPolygonal (edgeArc srcDraw e)
  tgtEdgePolygonal : ∀ ⦃e⦄, e ∈ E(splitData.ear) →
    IsPolygonal (edgeArc tgtDraw e)
  /-- The relabelled source ear occupies exactly the path supplied by the ambient graph. -/
  srcEarSet_eq : splitData.earSet srcPos srcDraw = Graph.edgesCover Hdraw D
  /-- Every old or newly introduced graph vertex is a vertex of the new realization. -/
  vertexSet_subset :
    V(B.union (H.pathGraphOf a D)) ⊆
      V((splitData.realize T.src srcPos srcDraw srcCrosscut).graph)

namespace EarStepData

variable {T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
  {B H : Graph Plane γ} {Hdraw : γ → ℝ → Plane} {a : Plane} {D : List γ}

/-- The generated pair assembled from the data of one realized ear. -/
noncomputable def pair (w : EarStepData T B H Hdraw a D) :
    GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom :=
  T.split T.str_combInvariants w.splitData w.srcPos w.srcDraw w.tgtPos w.tgtDraw
    w.srcCrosscut w.tgtCrosscut w.earHomeo w.srcEdgePolygonal w.tgtEdgePolygonal

@[simp] theorem pair_src (w : EarStepData T B H Hdraw a D) :
    w.pair.src = w.splitData.realize T.src w.srcPos w.srcDraw w.srcCrosscut := rfl

@[simp] theorem pair_tgt (w : EarStepData T B H Hdraw a D) :
    w.pair.tgt = w.splitData.realize T.tgt w.tgtPos w.tgtDraw w.tgtCrosscut := rfl

/-- The exposed constructor data really performs one `EarStep`: the pair it builds refines the
original pair along the composite parent map, occupies the enlarged source graph, and contains
all of that graph's vertices as 0-cells. -/
theorem isPartialTransferOf_pair
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom} {b : Plane}
    {par : γ → γ} (w : EarStepData T B H Hdraw a D)
    (hdraw : H.IsDrawing Hdraw) (hpath : H.IsPath a D b) (hab : a ≠ b)
    (hT : IsPartialTransferOf T P B Hdraw par) :
    IsPartialTransferOf w.pair P (B.union (H.pathGraphOf a D)) Hdraw
      (par ∘ w.splitData.parent) where
  refines_src :=
    ((w.splitData.isCellDecomposition_and_isFaceJordan_realize w.srcCrosscut
      T.str_combInvariants T.src_isCellDecomposition T.src_isFaceJordan).2.2).trans hT.refines_src
  refines_tgt :=
    ((w.splitData.isCellDecomposition_and_isFaceJordan_realize w.tgtCrosscut
      T.str_combInvariants T.tgt_isCellDecomposition T.tgt_isFaceJordan).2.2).trans hT.refines_tgt
  sourceSkeletonSet_subset :=
    hT.sourceSkeletonSet_subset.trans
      (w.splitData.skeletonSet_subset_realize w.srcCrosscut)
  homeo_eqOn := by
    intro x hx
    calc
      w.pair.homeo.toFun x = T.homeo.toFun x :=
        w.splitData.splitHomeo_eqOn
          (g := T.homeo) (hE₁ := w.srcCrosscut) (hE₂ := w.tgtCrosscut)
          (m := w.earHomeo) (hT.sourceSkeletonSet_subset hx)
      _ = P.homeo.toFun x := hT.homeo_eqOn hx
  skeletonSet_eq := by
    change (w.splitData.realize T.src w.srcPos w.srcDraw w.srcCrosscut).skeletonSet = _
    rw [w.splitData.skeletonSet_realize, hT.skeletonSet_eq, w.srcEarSet_eq,
      Graph.pointSet_union, hdraw.pointSet_pathGraphOf hpath.isWalk (hpath.ne_nil hab)]
  vertexSet_subset := by
    change V(B.union (H.pathGraphOf a D)) ⊆
      V((w.splitData.realize T.src w.srcPos w.srcDraw w.srcCrosscut).graph)
    exact w.vertexSet_subset

end EarStepData

/-! #### Locating the source face of a graph-theoretic ear -/

/-- A nontrivial graph-theoretic ear determines two abstract endpoint vertices and a unique
source face containing its open arc.  This is the complete source-side input needed to choose
the boundary paths of `SplitData`; in particular `CellsAbsorb` is no longer an extra
hypothesis. -/
theorem exists_source_face_of_ear
    {P T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {B H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    {a b : Plane} {D : List γ} {par : γ → γ}
    (hH : IsSourceExtension P.src srcOuter srcDom H Hdraw)
    (hBH : B ≤ H) (hpath : H.IsPath a D b) (hab : a ≠ b)
    (haB : a ∈ V(B)) (hbB : b ∈ V(B))
    (hint : ∀ y ∈ H.walkVertices a D, y ≠ a → y ≠ b → y ∉ V(B))
    (hnew : ∀ g ∈ D, g ∉ E(B))
    (hT : IsPartialTransferOf T P B Hdraw par) :
    ∃ u v F, u ∈ V(T.str.skel) ∧ v ∈ V(T.str.skel) ∧ u ≠ v ∧
      T.src.pos u = a ∧ T.src.pos v = b ∧ F ∈ T.str.faces ∧
      Graph.edgesCover Hdraw D \ {a, b} ⊆ T.src.cell F ∧
      T.str.sub u F ∧ T.str.sub v F := by
  have haT := hT.vertexSet_subset haB
  have hbT := hT.vertexSet_subset hbB
  rw [CellStructure.Realization.vertexSet_graph] at haT hbT
  obtain ⟨u, hu, hua⟩ := haT
  obtain ⟨v, hv, hvb⟩ := hbT
  have huv : u ≠ v := by
    intro huv
    apply hab
    rw [← hua, ← hvb, huv]
  have harc : IsArcBetween (Graph.edgesCover Hdraw D) a b :=
    hH.isDrawing.path_isArcBetween hpath (hpath.ne_nil hab)
  let N := Graph.edgesCover Hdraw D \ {a, b}
  have hNconn : IsPreconnected N := harc.isConnected_diff.isPreconnected
  have hNne : N.Nonempty := harc.isConnected_diff.nonempty
  have hND : N ⊆ srcDom := by
    intro x hx
    exact hH.pointSet_subset
      (Graph.edgesCover_subset_pointSet (fun g hg => hpath.edge_mem hg) hx.1)
  have hNdisj : Disjoint N T.src.skeletonSet := by
    rw [hT.skeletonSet_eq]
    refine Set.disjoint_left.2 fun x hx hxB ↦ hx.2 ?_
    exact hH.isDrawing.edgesCover_inter_pointSet hBH hpath hint hnew ⟨hx.1, hxB⟩
  obtain ⟨F, hF, hNF, huF, hvF, -⟩ :=
    T.src_isCellDecomposition.exists_face_of_ear
      (T.src_isCellDecomposition.cellsAbsorb T.src_isFaceJordan)
      hNconn hNne hND hNdisj hu hv
      (hua ▸ harc.left_mem_closure_diff) (hvb ▸ harc.right_mem_closure_diff)
  exact ⟨u, v, F, hu, hv, huv, hua, hvb, hF, hNF, huF, hvF⟩

/-- Every edge of a genuine source ear is polygonal.  The source-extension dichotomy allows an
edge to be nonpolygonal only when its whole arc lies in the outer curve.  But that curve is in
the current skeleton, whereas the open ear lies in one current face and hence misses the
skeleton; a nondegenerate drawn edge cannot then remain. -/
theorem source_ear_edge_polygonal
    {P T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    {a b : Plane} {D : List γ} {F : γ}
    (hH : IsSourceExtension P.src srcOuter srcDom H Hdraw)
    (hpath : H.IsPath a D b) (hF : F ∈ T.str.faces)
    (hinside : Graph.edgesCover Hdraw D \ {a, b} ⊆ T.src.cell F) :
    ∀ e ∈ D, IsPolygonal (edgeArc Hdraw e) := by
  intro e he
  rcases hH.edge_dichotomy (hpath.edge_mem he) with houter | hpoly
  · exfalso
    have houterSkel : srcOuter ⊆ T.src.skeletonSet := by
      intro z hz
      apply T.src.outerSet_subset_skeletonSet
      rw [T.src_isWeaklyAdmissible.outerSet_eq]
      exact hz
    have harcPair : edgeArc Hdraw e ⊆ ({a, b} : Set Plane) := by
      intro z hz
      by_contra hzpair
      have hzCell : z ∈ T.src.cell F :=
        hinside ⟨Graph.mem_edgesCover he hz, hzpair⟩
      have hzSkel : z ∈ T.src.skeletonSet := houterSkel (houter hz)
      exact Set.disjoint_left.1
        (T.src.disjoint_cell_skeletonSet T.src_isCellDecomposition hF) hzCell hzSkel
    obtain ⟨x, y, hxy⟩ := H.exists_isLink_of_mem_edgeSet (hpath.edge_mem he)
    have harc := hH.isDrawing.edge_isArcBetween hxy
    have hxyne := hH.isDrawing.ne_of_isLink hxy
    rcases harcPair harc.left_mem with rfl | rfl <;>
      rcases harcPair harc.right_mem with rfl | rfl
    · exact hxyne rfl
    · exact harc.not_subset_pair harcPair
    · exact harc.not_subset_pair (by simpa [Set.pair_comm] using harcPair)
    · exact hxyne rfl
  · exact hpoly.1

/-- **The conclusion of `thm:finite-transfer`(a).** -/
structure IsTransferOf (T P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane) (par : γ → γ) : Prop
    extends IsPartialTransferOf T P H Hdraw par where
  /-- The transferred source realization is admissible. -/
  src_isAdmissible : T.src.IsAdmissible srcOuter srcDom
  /-- The transferred target realization is admissible — "`H` can be transferred to an
  admissible target realization `H'`". -/
  tgt_isAdmissible : T.tgt.IsAdmissible tgtOuter tgtDom

/-! ### The two assumed steps

Both are strictly weaker than `thm:finite-transfer`(a) itself, and both are statements a later
module can discharge without circularity.

`CommonSubdivision` is **step 1**: after overlaying the proposed polygonal nonboundary edges
with the old polygonal nonboundary skeleton and subdividing at every intersection — and
transferring each new point to the other realization along the chosen edge parametrization —
the old skeleton is literally a subgraph of the new one on both sides. In Lean that is: some
2-connected subgraph `K ≤ H` carries a generated pair refining the given one. It is not the
theorem: it makes only edge subdivisions, inserts no ear, and its conclusion is about a subgraph
of `H`, not about `H`.

`EarStep` is **step 3**: one ear insertion — at most two edge subdivisions followed by one
2-cell split — carries a partial transfer of `B` to a partial transfer of `B` with the ear glued
on. Its geometric core in direction (a) is `Schoenflies.exists_target_crosscut_split` below,
which is proved here; only the abstract-data bookkeeping around it is assumed.

**`EarStep` carries `[Infinite γ]`, and without it the hypothesis is false.** Every cell of
every structure in sight is a *name* drawn from the one type `γ`: `V(skel)`, `E(skel)` and
`faces` are three disjoint subsets of it. An ear insertion consumes fresh names — one per
interior vertex of the ear, one per ear edge, and two for the 2-cells the split creates
(`SplitData.edge_fresh`, `.vertex_fresh`, `.face₁_notMem`, `.face₂_notMem`) — while the
conclusion `IsPartialTransferOf T' P (B ∪ ear) Hdraw par'` forces `T'` to realize a subdivision
of the enlarged graph, so `V(B ∪ ear) ⊆ V(T'.src.graph) = T'.src.pos '' V(T'.str.skel)` and the
new skeleton must occupy strictly more of the plane than the old one. On a finite `γ` those
demands eventually exceed the supply: a structure realizing a subdivision of a 2-connected graph
with `e` edges needs at least `e` edge names, at least as many vertex names, and at least one
face name per complementary region, all pairwise distinct inside `γ`. A `γ` large enough to
carry the transfer of `B` and too small to carry the transfer of `B` with one more ear makes the
hypotheses of `EarStep` satisfiable and its conclusion unsatisfiable.

That argument is prose, not machine-checked: pinning it down needs a `GeneratedPair` over an
exactly-exhausted finite `γ`, which is a page of construction for a defect the type class
removes outright. What *is* machine-checked is that nothing below needs more than `Infinite γ`,
and the consumer instantiates `γ := ℕ`. The rule that found this is the standing one: a
hypothesis must be a statement one believes, and `EarStep` without a supply of fresh names is
not one. -/

/-- **Step 1, the common subdivision**, as an interface. -/
def CommonSubdivision (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane) : Prop :=
  ∃ (K : Graph Plane γ) (T₀ : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par₀ : γ → γ),
    K.IsTwoConnected ∧ K ≤ H ∧ IsPartialTransferOf T₀ P K Hdraw par₀

/-- **Step 3, one ear insertion**, as an interface.

The data handed to the step is exactly what `Graph.IsTwoConnected.ear_decomposition` supplies:
the current subgraph `B`, the ear `D` as a path of `H` between two distinct vertices of `B`, and
the freshness of the ear's interior — which is what makes the ear's interior lie in a single
current face, since it is connected and disjoint from the current skeleton.

`Infinite γ` is not decoration: the step consumes fresh cell names, and on a finite `γ` the
statement is false. See the section docstring above. -/
def EarStep [Infinite γ] (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane) : Prop :=
  ∀ (B : Graph Plane γ) (a b : Plane) (D : List γ), B.IsTwoConnected → B ≤ H →
    H.IsPath a D b → a ≠ b → a ∈ V(B) → b ∈ V(B) →
    (∀ y ∈ H.walkVertices a D, y ≠ a → y ≠ b → y ∉ V(B)) →
    ∀ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
      IsPartialTransferOf T P B Hdraw par →
      ∃ (T' : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par' : γ → γ),
        IsPartialTransferOf T' P (B.union (H.pathGraphOf a D)) Hdraw par'

/-- The constructive content needed in the nontrivial branch of `EarStep`: for an ear whose
edges are genuinely new, produce the explicit split and its two realized crosscuts.  The
degenerate branch in which the proposed path was already in `B` is handled by
`earStep_of_data`. -/
def EarStepConstruction [Infinite γ]
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane)
    (_hH : IsSourceExtension P.src srcOuter srcDom H Hdraw) : Prop :=
  ∀ (B : Graph Plane γ) (a b : Plane) (D : List γ), B.IsTwoConnected → B ≤ H →
    H.IsPath a D b → a ≠ b → a ∈ V(B) → b ∈ V(B) →
    (∀ y ∈ H.walkVertices a D, y ≠ a → y ≠ b → y ∉ V(B)) →
    (∀ g ∈ D, g ∉ E(B)) →
    ∀ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
      IsPartialTransferOf T P B Hdraw par → Nonempty (EarStepData T B H Hdraw a D)

structure SourceEarStepData (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (B H : Graph Plane γ) (Hdraw : γ → ℝ → Plane) (a : Plane) (D : List γ) where
  splitData : T.str.SplitData
  srcPos : γ → Plane
  srcDraw : γ → ℝ → Plane
  srcCrosscut : splitData.EarCrosscut T.src srcPos srcDraw
  srcEdgePolygonal : ∀ ⦃e⦄, e ∈ E(splitData.ear) → IsPolygonal (Graph.edgeArc srcDraw e)
  srcEarSet_eq : splitData.earSet srcPos srcDraw = Graph.edgesCover Hdraw D
  vertexSet_subset :
    V(B.union (H.pathGraphOf a D)) ⊆
      V((splitData.realize T.src srcPos srcDraw srcCrosscut).graph)

/-- The ambient path is injectively renamed with fresh abstract vertex and edge cells, two more
fresh names become the new faces, and the resulting abstract split is realized on the source. -/
theorem exists_sourceEarStepData [Infinite γ]
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane)
    (hH : IsSourceExtension P.src srcOuter srcDom H Hdraw) :
    ∀ (B : Graph Plane γ) (a b : Plane) (D : List γ), B.IsTwoConnected → B ≤ H →
      H.IsPath a D b → a ≠ b → a ∈ V(B) → b ∈ V(B) →
      (∀ y ∈ H.walkVertices a D, y ≠ a → y ≠ b → y ∉ V(B)) →
      (∀ g ∈ D, g ∉ E(B)) →
      ∀ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
        IsPartialTransferOf T P B Hdraw par → Nonempty (SourceEarStepData T B H Hdraw a D) := by
  classical
  intro B a b D hB hBH hpath hab haB hbB hint hnew T par hT
  obtain ⟨u, v, F, hu, hv, huv, hua, hvb, hF, hinside, huF, hvF⟩ :=
    exists_source_face_of_ear hH hBH hpath hab haB hbB hint hnew hT
  let paths := T.str_boundaryCycles.boundaryPaths F hF u v hu hv huF hvF huv
  let Q : Graph Plane γ := H.pathGraphOf a D
  have hQle : Q ≤ H := Graph.pathGraphOf_le hpath.isWalk
  have hQpath : Q.IsPathGraph a D b := hpath.isPathGraph_pathGraphOf
  have haQ : a ∈ V(Q) := Graph.mem_vertexSet_pathGraphOf_self
  have hbQ : b ∈ V(Q) := by
    rw [Graph.pathGraphOf_vertexSet]
    exact hpath.target_mem_walkVertices
  have hQfinV : V(Q).Finite := hpath.isWalk.finite_vertexSet_pathGraphOf
  have hQfinE : E(Q).Finite := hpath.isWalk.finite_edgeSet_pathGraphOf
  have huCell : u ∈ T.str.cells := T.str.mem_cells_of_mem_vertexSet hu
  have hvCell : v ∈ T.str.cells := T.str.mem_cells_of_mem_vertexSet hv
  obtain ⟨vname, vname_a, vname_b, vname_inj, vname_fresh⟩ :=
    exists_injective_pinned_avoiding T.str.finite_cells huCell hvCell huv
      hQfinV hab
  let newVertices : Set γ := vname '' (V(Q) \ {a, b})
  have hnewVertices_fin : newVertices.Finite := hQfinV.sdiff.image vname
  have hnewVertices_avoid : Disjoint newVertices T.str.cells := by
    rw [Set.disjoint_left]
    rintro z ⟨x, ⟨hxQ, hxab⟩, rfl⟩ hzCell
    exact vname_fresh x hxQ (fun h => hxab (Or.inl h)) (fun h => hxab (Or.inr h)) hzCell
  let edgeUsed : Set γ := T.str.cells ∪ newVertices
  have hedgeUsed_fin : edgeUsed.Finite := T.str.finite_cells.union hnewVertices_fin
  letI : Finite E(Q) := Set.finite_coe_iff.mpr hQfinE
  obtain ⟨freshEdge, freshEdge_inj, freshEdge_avoid⟩ :=
    exists_injective_avoiding edgeUsed hedgeUsed_fin E(Q)
  let ename : γ → γ := fun e => if he : e ∈ E(Q) then freshEdge ⟨e, he⟩ else u
  have ename_apply {e : γ} (he : e ∈ E(Q)) : ename e = freshEdge ⟨e, he⟩ := by
    simp [ename, he]
  have ename_inj : InjOn ename E(Q) := by
    intro e he f hf hef
    have hsub : (⟨e, he⟩ : E(Q)) = ⟨f, hf⟩ := by
      apply freshEdge_inj
      calc
        freshEdge ⟨e, he⟩ = ename e := (ename_apply he).symm
        _ = ename f := hef
        _ = freshEdge ⟨f, hf⟩ := ename_apply hf
    exact congrArg (fun z : E(Q) => z.1) hsub
  have ename_avoid {e : γ} (he : e ∈ E(Q)) : ename e ∉ edgeUsed := by
    rw [ename_apply he]
    exact freshEdge_avoid ⟨e, he⟩
  let newEdges : Set γ := ename '' E(Q)
  have hnewEdges_fin : newEdges.Finite := hQfinE.image ename
  have hnewEdges_avoid : Disjoint newEdges edgeUsed := by
    rw [Set.disjoint_left]
    rintro z ⟨e, he, rfl⟩
    exact ename_avoid he
  let faceUsed : Set γ := edgeUsed ∪ newEdges
  have hfaceUsed_fin : faceUsed.Finite := hedgeUsed_fin.union hnewEdges_fin
  obtain ⟨freshFace, freshFace_inj, freshFace_avoid⟩ :=
    exists_injective_avoiding faceUsed hfaceUsed_fin (Fin 2)
  let face₁ : γ := freshFace 0
  let face₂ : γ := freshFace 1
  let relabelled : Graph Plane γ := Q.relabelEdges ename ename_inj
  let ear : Graph γ γ := relabelled.map vname
  have hVear : V(ear) = vname '' V(Q) := by simp [ear, relabelled]
  have hEear : E(ear) = ename '' E(Q) := by simp [ear, relabelled]
  have hearPath : ear.IsPathGraph u (D.map ename) v := by
    have hrel := hQpath.relabelEdges ename_inj
    have hmap := hrel.map (by simpa [relabelled] using vname_inj)
    simpa [ear, relabelled, vname_a, vname_b] using hmap
  have hear_disjoint : Disjoint V(ear) E(ear) := by
    rw [Set.disjoint_left]
    rintro z hzV hzE
    rw [hVear] at hzV
    rw [hEear] at hzE
    obtain ⟨x, hxQ, rfl⟩ := hzV
    obtain ⟨e, heQ, heq⟩ := hzE
    have hedgeAvoid := ename_avoid heQ
    apply hedgeAvoid
    rcases eq_or_ne x a with rfl | hxa
    · exact Or.inl (by rw [heq, vname_a]; exact huCell)
    rcases eq_or_ne x b with rfl | hxb
    · exact Or.inl (by rw [heq, vname_b]; exact hvCell)
    · exact Or.inr ⟨x, ⟨hxQ, by simp [hxa, hxb]⟩, heq.symm⟩
  have hvertex_inter : V(ear) ∩ V(T.str.skel) = {u, v} := by
    apply Set.Subset.antisymm
    · rintro z ⟨hzEar, hzOld⟩
      rw [hVear] at hzEar
      obtain ⟨x, hxQ, rfl⟩ := hzEar
      rcases eq_or_ne x a with rfl | hxa
      · simp [vname_a]
      rcases eq_or_ne x b with rfl | hxb
      · simp [vname_b]
      exfalso
      exact vname_fresh x hxQ hxa hxb
        (T.str.mem_cells_of_mem_vertexSet hzOld)
    · rintro z (rfl | rfl)
      · exact ⟨hVear ▸ ⟨a, haQ, vname_a⟩, hu⟩
      · exact ⟨hVear ▸ ⟨b, hbQ, vname_b⟩, hv⟩
  have hface₁Avoid : face₁ ∉ faceUsed := freshFace_avoid 0
  have hface₂Avoid : face₂ ∉ faceUsed := freshFace_avoid 1
  let d : T.str.SplitData := {
    face := F
    face₁ := face₁
    face₂ := face₂
    ear := ear
    source := u
    target := v
    earWalk := D.map ename
    path₁ := paths.path₁
    path₂ := paths.path₂
    isPathGraph := hearPath
    isPath₁ := paths.isPath₁
    isPath₂ := paths.isPath₂
    ear_disjoint := hear_disjoint
    source_ne_target := huv
    face_mem := hF
    vertexSet_inter := hvertex_inter
    edge_fresh := by
      intro e he
      rw [hEear] at he
      obtain ⟨f, hf, rfl⟩ := he
      exact fun hmem => ename_avoid hf (Or.inl hmem)
    vertex_fresh := by
      intro z hz hzu hzv
      rw [hVear] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      have hxa : x ≠ a := fun h => hzu (h ▸ vname_a)
      have hxb : x ≠ b := fun h => hzv (h ▸ vname_b)
      exact vname_fresh x hx hxa hxb
    face₁_notMem := fun h => hface₁Avoid (Or.inl (Or.inl h))
    face₂_notMem := fun h => hface₂Avoid (Or.inl (Or.inl h))
    face₁_notMem_ear := by
      rintro (hz | hz)
      · rw [hVear] at hz
        obtain ⟨x, hx, heq⟩ := hz
        rcases eq_or_ne x a with rfl | hxa
        · apply hface₁Avoid (Or.inl (Or.inl (show face₁ ∈ T.str.cells by
            rw [← heq, vname_a]; exact huCell)))
        rcases eq_or_ne x b with rfl | hxb
        · apply hface₁Avoid (Or.inl (Or.inl (show face₁ ∈ T.str.cells by
            rw [← heq, vname_b]; exact hvCell)))
        · exact hface₁Avoid (Or.inl (Or.inr ⟨x, ⟨hx, by simp [hxa, hxb]⟩, heq⟩))
      · rw [hEear] at hz
        exact hface₁Avoid (Or.inr hz)
    face₂_notMem_ear := by
      rintro (hz | hz)
      · rw [hVear] at hz
        obtain ⟨x, hx, heq⟩ := hz
        rcases eq_or_ne x a with rfl | hxa
        · apply hface₂Avoid (Or.inl (Or.inl (show face₂ ∈ T.str.cells by
            rw [← heq, vname_a]; exact huCell)))
        rcases eq_or_ne x b with rfl | hxb
        · apply hface₂Avoid (Or.inl (Or.inl (show face₂ ∈ T.str.cells by
            rw [← heq, vname_b]; exact hvCell)))
        · exact hface₂Avoid (Or.inl (Or.inr ⟨x, ⟨hx, by simp [hxa, hxb]⟩, heq⟩))
      · rw [hEear] at hz
        exact hface₂Avoid (Or.inr hz)
    face_ne := fun h => Fin.zero_ne_one (freshFace_inj h)
    sub_face := paths.sub_face
    paths_meet := paths.paths_meet
  }
  let srcPos : γ → Plane := Function.invFunOn vname V(Q)
  let srcDraw : γ → ℝ → Plane := Graph.relabelDrawing Q ename Hdraw
  have hQdraw : Graph.IsDrawing Q Hdraw := hH.isDrawing.mono hQle
  have hrelDraw : Graph.IsDrawing relabelled srcDraw := by
    exact hQdraw.relabelEdges ename_inj
  have hearGraph : d.earGraph srcPos = relabelled := by
    change (relabelled.map vname).map srcPos = relabelled
    simpa [srcPos, relabelled] using
      (Graph.map_map_invFunOn (G := relabelled) (f := vname)
        (by simpa [relabelled] using vname_inj))
  have hsrcSet : d.earSet srcPos srcDraw = Graph.edgesCover Hdraw D := by
    rw [CellStructure.SplitData.earSet, hearGraph, Graph.pointSet_relabelEdges ename_inj]
    simpa [Q] using hH.isDrawing.pointSet_pathGraphOf hpath.isWalk (hpath.ne_nil hab)
  have hsrcEdgeOrig := source_ear_edge_polygonal hH hpath hF hinside
  have hsrcEdgePoly : ∀ ⦃e⦄, e ∈ E(d.ear) →
      IsPolygonal (Graph.edgeArc srcDraw e) := by
    intro e he
    change e ∈ E(ear) at he
    rw [hEear] at he
    obtain ⟨f, hfQ, rfl⟩ := he
    rw [Graph.edgeArc_relabelDrawing ename_inj hfQ]
    apply hsrcEdgeOrig f
    rwa [Graph.pathGraphOf_edgeSet hpath.isWalk] at hfQ
  have hsrcPoly : IsPolygonal (d.earSet srcPos srcDraw) := by
    rw [hsrcSet]
    exact hQdraw.isPolygonal_edgesCover
      (fun f hfQ => hsrcEdgeOrig f (by rwa [Graph.pathGraphOf_edgeSet hpath.isWalk] at hfQ))
      hpath.pathGraphOf.isWalk (hpath.ne_nil hab)
  have hsrc : d.EarCrosscut T.src srcPos srcDraw := {
    pos_source := by
      change srcPos u = T.src.pos u
      rw [hua]
      change Function.invFunOn vname V(Q) u = a
      rw [← vname_a, vname_inj.leftInvOn_invFunOn haQ]
    pos_target := by
      change srcPos v = T.src.pos v
      rw [hvb]
      change Function.invFunOn vname V(Q) v = b
      rw [← vname_b, vname_inj.leftInvOn_invFunOn hbQ]
    injOn := by
      change InjOn (Function.invFunOn vname V(Q)) V(ear)
      rw [hVear]
      exact Function.invFunOn_injOn_image vname V(Q)
    isDrawing := by rw [hearGraph]; exact hrelDraw
    subset_face := by
      rw [hsrcSet]
      simpa [d, hua, hvb] using hinside
    disjoint_skeleton := T.src.disjoint_cell_skeletonSet T.src_isCellDecomposition hF
    polygonal := hsrcPoly
  }
  refine ⟨{
    splitData := d
    srcPos := srcPos
    srcDraw := srcDraw
    srcCrosscut := hsrc
    srcEdgePolygonal := hsrcEdgePoly
    srcEarSet_eq := hsrcSet
    vertexSet_subset := ?_
  }⟩
  change V(B.union (H.pathGraphOf a D)) ⊆
    V((T.str.splitFace d).skel.map (d.splitPos T.src srcPos))
  rw [hsrc.splitGraph_eq]
  intro x hx
  rcases hx with hxB | hxQ
  · exact Or.inl (hT.vertexSet_subset hxB)
  · apply Or.inr
    rw [hearGraph, Graph.vertexSet_relabelEdges]
    exact hxQ

/-- **`EarStep`, assembled from explicit constructor data.**  This is the end-to-end
bookkeeping theorem: the nontrivial branch is realized by `EarStepData.pair`; if the proposed
ear contains an old edge, `Graph.ear_edges_notMem_or_union_eq` shows that the union did not
change and the current transfer itself is the answer. -/
theorem earStep_of_data [Infinite γ]
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.src srcOuter srcDom H Hdraw)
    (hbuild : EarStepConstruction P H Hdraw hH) :
    EarStep P H Hdraw := by
  intro B a b D hB hBH hpath hab haB hbB hint T par hT
  rcases Graph.ear_edges_notMem_or_union_eq hBH hpath hab haB hbB hint with hnew | hsame
  · obtain ⟨w⟩ := hbuild B a b D hB hBH hpath hab haB hbB hint hnew T par hT
    exact ⟨w.pair, par ∘ w.splitData.parent,
      w.isPartialTransferOf_pair hH.isDrawing hpath hab hT⟩
  · refine ⟨T, par, ?_⟩
    rw [hsame]
    exact hT

/-! ### Steps 2 and 3: the induction through the ear sequence -/

/-- **Steps 2 and 3 of the proof of `thm:finite-transfer`.** By `lem:relative-ear` the new finite
2-connected graph is obtained from the old subdivided graph by a finite sequence of ears; each
ear insertion is at most two edge subdivisions plus one 2-cell split, so every intermediate stage
is a generated matched cell structure. Given step 1 and one ear, the whole extension transfers.

The invariant carried through the induction is `IsPartialTransferOf`, which does **not** mention
connectedness of the open nonboundary part: `rem:intermediate-disconnection` says an
intermediate stage may genuinely have it disconnected, and nothing here assumes otherwise. -/
theorem transfer_of_ears_of_commonSubdivision_of_earStep [Infinite γ]
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.src srcOuter srcDom H Hdraw)
    (hsub : CommonSubdivision P H Hdraw) (hstep : EarStep P H Hdraw) :
    ∃ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
      IsPartialTransferOf T P H Hdraw par := by
  haveI := hH.finite
  obtain ⟨K, T₀, par₀, hK, hKH, hbase⟩ := hsub
  refine hH.isTwoConnected.ear_decomposition
    (motive := fun B => ∃ T par, IsPartialTransferOf T P B Hdraw par)
    (fun g x => hH.isDrawing.not_isLoopAt g x) hK hKH ⟨T₀, par₀, hbase⟩ ?_
  rintro B a b D hB - hBH ⟨T, par, hT⟩ hpath hab haB hbB hint
  exact hstep B a b D hB hBH hpath hab haB hbB hint T par hT

/-! ### `thm:finite-transfer`(a) -/

/-- **`thm:finite-transfer`, direction (a): transfer toward the square.**

Let `(Γ, Γ')` be a generated matched cellulation. Suppose `H` is a finite 2-connected plane graph
containing a subdivision of `Γ`, with outer cycle `C`, with every nonboundary edge polygonal, and
with `|H| ∖ C` connected. Then the common subdivision can be made on `Γ'`, and `H` can be
transferred to an admissible target realization `H'`; the resulting generated matched cellulation
refines the old one by an explicit parent map.

This compatibility form accepts both step interfaces as arguments. `earStep` discharges the
second, while `commonSubdivision` in `CommonSubdivision.lean` discharges the first. -/
theorem finite_transfer_toward_square_of_commonSubdivision_of_earStep [Infinite γ]
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.src srcOuter srcDom H Hdraw)
    (hsub : CommonSubdivision P H Hdraw) (hstep : EarStep P H Hdraw) :
    ∃ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
      IsTransferOf T P H Hdraw par := by
  obtain ⟨T, par, hT⟩ :=
    transfer_of_ears_of_commonSubdivision_of_earStep hH hsub hstep
  -- The final source realization occupies `|H|`, so its open nonboundary part is `|H| ∖ C`,
  -- which the hypothesis on `H` says is connected. Combinatorial invariance moves that to the
  -- target, and both realizations are then admissible.
  have hconn : IsConnected T.src.nonboundary := by
    rw [T.src_nonboundary_eq, hT.skeletonSet_eq]
    exact hH.isConnected
  exact ⟨T, par, hT, T.src_isAdmissible hconn, T.tgt_isAdmissible hconn⟩

/-! ### Step 4, direction (a): the target crosscut

*In part (a), `F*` is a polygonal Jordan region in the square, by
`lem:cellulation-invariants`(vii). Every point of its boundary is polygonally accessible from its
interior. `lem:accessible-endpoints` therefore gives a polygonal crosscut `P* ⊆ closure F*` from
`v*` to `w*`.* Then: *`thm:general-crosscut` says that the crosscut splits the face into exactly
the two Jordan regions bounded by the crosscut together with those two paths.*

That whole paragraph is proved below. It is stated for a *target* face — a
member of a family of components of `Q ∖ |G|` for an ambient open region `Q` whose frontier
belongs to the skeleton — because that is the shape
`Graph.polygonal_side_accessibility_target` consumes, and it is the shape a target realization
of a generated structure has: `Q` is the open square, `|G|` the target skeleton, and the family
is the set of realized open 2-cells. -/

section TargetEar

variable {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane}
  {Q F J P A₁ A₂ : Set Plane} {cells : Set (Set Plane)} {v w : Plane}

/-- A target 2-cell is an open connected set disjoint from the skeleton. Everything the crosscut
construction needs about it, read off the presentation as a component of `Q ∖ |G|`. -/
theorem isOpen_isPreconnected_disjoint_of_target_cell [G.Finite] (h : IsDrawing G drawing)
    (hQ : IsOpen Q)
    (hcell : ∀ R ∈ cells, R ⊆ Q ∧ ∃ z, R = connectedComponentIn (Q \ pointSet G drawing) z)
    (hF : F ∈ cells) :
    IsOpen F ∧ IsPreconnected F ∧ Disjoint F (pointSet G drawing) := by
  obtain ⟨-, z, rfl⟩ := hcell F hF
  have hopen : IsOpen (Q \ pointSet G drawing) := hQ.sdiff h.isClosed_pointSet
  exact ⟨hopen.connectedComponentIn, isPreconnected_connectedComponentIn,
    Set.disjoint_left.2 fun _ hx => (connectedComponentIn_subset _ _ hx).2⟩

/-- **The target crosscut of `thm:finite-transfer`(a), step 4.** Two distinct points of a curve
`J` inside the target skeleton, both in the closure of a target 2-cell `F`, are joined by a
simple polygonal arc lying in `F` apart from its two endpoints and meeting `J` exactly there.

The three inputs are the three the blueprint names: `lem:polygonal-side-accessibility` on the
target side for the accessibility of each endpoint, and `lem:accessible-endpoints` in its
crosscut form for the join. Nothing is assumed. -/
theorem exists_target_crosscut [G.Finite] (h : IsDrawing G drawing)
    (hpoly : ∀ e ∈ E(G), IsPolygonal (edgeArc drawing e))
    (hQ : IsOpen Q) (hQK : frontier Q ⊆ pointSet G drawing)
    (hcell : ∀ R ∈ cells, R ⊆ Q ∧ ∃ z, R = connectedComponentIn (Q \ pointSet G drawing) z)
    (hF : F ∈ cells) (hJ : J ⊆ pointSet G drawing)
    (hvw : v ≠ w) (hvJ : v ∈ J) (hwJ : w ∈ J)
    (hv : v ∈ closure F) (hw : w ∈ closure F) :
    ∃ P : Set Plane, IsPolygonal P ∧ IsArcBetween P v w ∧ P \ {v, w} ⊆ F ∧ P ∩ J = {v, w} := by
  obtain ⟨hopen, hconn, hdisj⟩ :=
    isOpen_isPreconnected_disjoint_of_target_cell h hQ hcell hF
  obtain ⟨ws, -, -, -, hsub, harc, hmeet⟩ :=
    exists_crosscut_of_polyAccessible hopen hconn (hdisj.mono_right hJ) hvw hvJ hwJ
      (Graph.polygonal_side_accessibility_target h hpoly hQ hQK hcell hF hv)
      (Graph.polygonal_side_accessibility_target h hpoly hQ hQK hcell hF hw)
  exact ⟨poly ws, ⟨ws, rfl⟩, harc, hsub, hmeet⟩

/-- **Step 4 in full: the target crosscut splits the target face into exactly two Jordan
regions.** By `lem:cellulation-invariants`(vii) the target 2-cell `F` is the bounded
complementary region of the Jordan curve `J` realizing its boundary walk; the crosscut of
`Schoenflies.exists_target_crosscut` is then a crosscut of `J` in the sense of
`thm:general-crosscut`, which decomposes `F` into the two Jordan regions bounded by the crosscut
together with the two boundary paths.

The conclusion is returned in the shape assertion (i) consumes at a 2-cell split
(`Schoenflies.crosscut_cell_partition`): the old open 2-cell is the disjoint union of the two new
open 2-cells and the open crosscut, each new 2-cell is open and nonempty, and the closure of each
is that open 2-cell together with its own boundary curve. -/
theorem exists_target_crosscut_split [G.Finite] (h : IsDrawing G drawing)
    (hpoly : ∀ e ∈ E(G), IsPolygonal (edgeArc drawing e))
    (hQ : IsOpen Q) (hQK : frontier Q ⊆ pointSet G drawing)
    (hcell : ∀ R ∈ cells, R ⊆ Q ∧ ∃ z, R = connectedComponentIn (Q \ pointSet G drawing) z)
    (hF : F ∈ cells) (hJ : J ⊆ pointSet G drawing) (hJc : IsJordanCurve J) (hFJ : F = inside J)
    (hvw : v ≠ w) (hvJ : v ∈ J) (hwJ : w ∈ J)
    (hv : v ∈ closure F) (hw : w ∈ closure F) (hcut : IsCutPair J v w A₁ A₂) :
    ∃ P : Set Plane, IsPolygonal P ∧ IsArcBetween P v w ∧ P \ {v, w} ⊆ F ∧ P ∩ J = {v, w} ∧
      IsCrosscut J P v w ∧
      F = inside (A₁ ∪ P) ∪ inside (A₂ ∪ P) ∪ (P \ {v, w}) ∧
      Disjoint (inside (A₁ ∪ P)) (inside (A₂ ∪ P)) ∧
      Disjoint (inside (A₁ ∪ P)) (P \ {v, w}) ∧
      Disjoint (inside (A₂ ∪ P)) (P \ {v, w}) ∧
      IsOpen (inside (A₁ ∪ P)) ∧ IsOpen (inside (A₂ ∪ P)) ∧
      (inside (A₁ ∪ P)).Nonempty ∧ (inside (A₂ ∪ P)).Nonempty ∧
      closure (inside (A₁ ∪ P)) = inside (A₁ ∪ P) ∪ (A₁ ∪ P) ∧
      closure (inside (A₂ ∪ P)) = inside (A₂ ∪ P) ∪ (A₂ ∪ P) := by
  obtain ⟨P, hPpoly, hParc, hPsub, hPmeet⟩ :=
    exists_target_crosscut h hpoly hQ hQK hcell hF hJ hvw hvJ hwJ hv hw
  have hcross : IsCrosscut J P v w :=
    ⟨hJc, hParc, hPpoly, hvJ, hwJ, by rw [← hFJ]; exact hPsub⟩
  have hpart := crosscut_cell_partition (fun _ hS => jordan_curve_theorem hS) hcross hcut
    hcross.hasArcCollars
  exact ⟨P, hPpoly, hParc, hPsub, hPmeet, hcross, by rw [hFJ]; exact hpart.1, hpart.2.1,
    hpart.2.2.1, hpart.2.2.2.1, hpart.2.2.2.2.1, hpart.2.2.2.2.2.1, hpart.2.2.2.2.2.2.1,
    hpart.2.2.2.2.2.2.2.1, hpart.2.2.2.2.2.2.2.2.1, hpart.2.2.2.2.2.2.2.2.2⟩

end TargetEar

/-- A face and two distinct boundary vertices of a generated pair admit the target polygonal
crosscut needed by an ear insertion.  All accessibility hypotheses are discharged from the
fields maintained by `GeneratedPair`. -/
theorem GeneratedPair.exists_target_crosscut
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    {u v F : γ} (hu : u ∈ V(P.str.skel)) (hv : v ∈ V(P.str.skel))
    (huv : u ≠ v) (hF : F ∈ P.str.faces) (huF : P.str.sub u F)
    (hvF : P.str.sub v F) :
    ∃ A : Set Plane, IsPolygonal A ∧
      IsArcBetween A (P.tgt.pos u) (P.tgt.pos v) ∧
      A \ {P.tgt.pos u, P.tgt.pos v} ⊆ P.tgt.cell F ∧
      A ∩ frontier (P.tgt.cell F) = {P.tgt.pos u, P.tgt.pos v} := by
  have hucl : P.tgt.pos u ∈ closure (P.tgt.cell F) := by
    have hsub := P.tgt_isCellDecomposition.subset_closure
      (P.str.mem_cells_of_mem_vertexSet hu) (P.str.mem_cells_of_mem_faces hF) huF
    rw [P.tgt.cell_vertex hu] at hsub
    exact hsub (Set.mem_singleton _)
  have hvcl : P.tgt.pos v ∈ closure (P.tgt.cell F) := by
    have hsub := P.tgt_isCellDecomposition.subset_closure
      (P.str.mem_cells_of_mem_vertexSet hv) (P.str.mem_cells_of_mem_faces hF) hvF
    rw [P.tgt.cell_vertex hv] at hsub
    exact hsub (Set.mem_singleton _)
  have huJ : P.tgt.pos u ∈ frontier (P.tgt.cell F) := by
    rw [(P.tgt_isFaceJordan.isOpen hF).frontier_eq]
    refine ⟨hucl, ?_⟩
    exact fun hmem => Set.disjoint_left.1
      (P.tgt.disjoint_cell_skeletonSet P.tgt_isCellDecomposition hF) hmem
      (P.tgt.pos_mem_skeletonSet hu)
  have hvJ : P.tgt.pos v ∈ frontier (P.tgt.cell F) := by
    rw [(P.tgt_isFaceJordan.isOpen hF).frontier_eq]
    refine ⟨hvcl, ?_⟩
    exact fun hmem => Set.disjoint_left.1
      (P.tgt.disjoint_cell_skeletonSet P.tgt_isCellDecomposition hF) hmem
      (P.tgt.pos_mem_skeletonSet hv)
  letI : (P.str.skel.map P.tgt.pos).Finite := {
    finite_vertexSet := by
      rw [Graph.vertexSet_map]
      exact P.str.finite_vertexSet.image _
    finite_edgeSet := by
      rw [Graph.edgeSet_map]
      exact P.str.finite_edgeSet
  }
  have hcell : ∀ A ∈ {A : Set Plane | ∃ T ∈ P.str.faces, A = P.tgt.cell T},
      A ⊆ tgtDom \ tgtOuter ∧
        ∃ z, A = connectedComponentIn ((tgtDom \ tgtOuter) \ P.tgt.skeletonSet) z := by
    rintro A ⟨T, hT, rfl⟩
    exact P.tgt_face_isComponent hT
  have hfaceMem : P.tgt.cell F ∈
      {A : Set Plane | ∃ T ∈ P.str.faces, A = P.tgt.cell T} := ⟨F, hF, rfl⟩
  exact Schoenflies.exists_target_crosscut P.tgt.isDrawing P.tgt_isPolygonal
    P.tgtInterior_isOpen P.tgtInterior_frontier_subset
    hcell hfaceMem
    (P.tgt_isCellDecomposition.frontier_cell_subset_skeletonSet P.tgt_isFaceJordan hF)
    (fun h => huv (P.tgt.injOn_pos hu hv h)) huJ hvJ hucl hvcl

/-! ### Completing the ear step -/

/-- **The constructive ear interface.** The source half is the freshly
renamed path supplied by `exists_sourceEarStepData`; the target half is a polygonal crosscut of
the corresponding face, divided edge-for-edge by `EarCrosscut.exists_matched_target`. -/
theorem earStepConstruction [Infinite γ]
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane)
    (hH : IsSourceExtension P.src srcOuter srcDom H Hdraw) :
    EarStepConstruction P H Hdraw hH := by
  intro B a b D hB hBH hpath hab haB hbB hint hnew T par hT
  obtain ⟨w⟩ := exists_sourceEarStepData P H Hdraw hH
    B a b D hB hBH hpath hab haB hbB hint hnew T par hT
  let d := w.splitData
  have hsourceSub : T.str.sub d.source d.face :=
    d.sub_face.2 (Or.inr (Or.inl d.source_mem_cells₁))
  have htargetSub : T.str.sub d.target d.face :=
    d.sub_face.2 (Or.inr (Or.inl d.target_mem_cells₁))
  obtain ⟨A, hApoly, hAarc, hAsub, -⟩ :=
    T.exists_target_crosscut d.source_mem_skel d.target_mem_skel d.source_ne_target
      d.face_mem hsourceSub htargetSub
  obtain ⟨tgtPos, tgtDraw, earHomeo, htgt, htgtEdgePoly⟩ :=
    w.srcCrosscut.exists_matched_target hApoly hAarc hAsub
      (T.tgt.disjoint_cell_skeletonSet T.tgt_isCellDecomposition d.face_mem)
  exact ⟨{
    splitData := d
    srcPos := w.srcPos
    srcDraw := w.srcDraw
    tgtPos := tgtPos
    tgtDraw := tgtDraw
    srcCrosscut := w.srcCrosscut
    tgtCrosscut := htgt
    earHomeo := earHomeo
    srcEdgePolygonal := w.srcEdgePolygonal
    tgtEdgePolygonal := htgtEdgePoly
    srcEarSet_eq := w.srcEarSet_eq
    vertexSet_subset := w.vertexSet_subset
  }⟩

/-- **One ear insertion, with no remaining hypothesis.** -/
theorem earStep [Infinite γ]
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane)
    (hH : IsSourceExtension P.src srcOuter srcDom H Hdraw) : EarStep P H Hdraw :=
  earStep_of_data hH (earStepConstruction P H Hdraw hH)

/-- Steps 2 and 3 of finite transfer, parametrized by the step-1 interface. -/
theorem transfer_of_ears_of_commonSubdivision [Infinite γ]
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.src srcOuter srcDom H Hdraw)
    (hsub : CommonSubdivision P H Hdraw) :
    ∃ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
      IsPartialTransferOf T P H Hdraw par :=
  transfer_of_ears_of_commonSubdivision_of_earStep hH hsub (earStep P H Hdraw hH)

/-- **Finite transfer toward the square from an explicitly supplied common subdivision.** -/
theorem finite_transfer_toward_square_of_commonSubdivision [Infinite γ]
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.src srcOuter srcDom H Hdraw)
    (hsub : CommonSubdivision P H Hdraw) :
    ∃ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
      IsTransferOf T P H Hdraw par :=
  finite_transfer_toward_square_of_commonSubdivision_of_earStep hH hsub
    (earStep P H Hdraw hH)

/-! ### The ear's endpoints, transferred

*Let `F*, v*, w*` be the corresponding face and endpoints in the other realization.* Under the
representation of `Schoenflies/CombinatorialInvariance.lean` there is nothing to transport: `F`
and the two endpoint 0-cells are cells of the **one** abstract structure both realizations
realize, and assertion (ix) turns "the source endpoint lies on the boundary of the source face"
into the abstract statement `a ≼ F`, which reads back in the target realization. -/

section EndpointTransfer

variable {S : CellStructure γ} {R₁ R₂ : S.Realization} {D₁ D₂ Q J A₁ A₂ : Set Plane} {a b F : γ}

/-- **The endpoints of the ear transfer to the other realization.** A 0-cell on the boundary of a
2-cell in one realization is on the boundary of the same 2-cell in the other. -/
theorem CellStructure.Realization.pos_mem_closure_cell_congr
    (h₁ : R₁.IsCellDecomposition D₁) (h₂ : R₂.IsCellDecomposition D₂)
    (ha : a ∈ V(S.skel)) (hF : F ∈ S.faces) (hmem : R₁.pos a ∈ closure (R₁.cell F)) :
    R₂.pos a ∈ closure (R₂.cell F) := by
  have := h₂.subset_closure (S.mem_cells_of_mem_vertexSet ha) (S.mem_cells_of_mem_faces hF)
    (h₁.sub_of_pos_mem_closure_cell ha hF hmem)
  rw [R₂.cell_vertex ha] at this
  exact this (Set.mem_singleton _)

/-- **The geometric half of one ear insertion, direction (a).**

The source ear lies in a current source 2-cell `F` and its two endpoints are 0-cells on the
boundary of `F` (`hacl`, `hbcl`). The target realization of `F` is a polygonal Jordan region in
the open square `Q` (`hFJ` — assertion (vii)) whose 2-cells are the components of
`Q ∖ |Γ'|` (`hcell` — assertion (i) on the target side). Then the corresponding target endpoints
are joined by a polygonal crosscut inside the closure of the target face, which splits that face
into exactly the two Jordan regions bounded by the crosscut and the two boundary paths.

This is the fourth paragraph of the blueprint's proof of `thm:finite-transfer`(a), assembled;
what is left of the induction step is the abstract-data bookkeeping around it. -/
theorem exists_target_ear (h₁ : R₁.IsCellDecomposition D₁) (h₂ : R₂.IsCellDecomposition D₂)
    (hpoly : ∀ ⦃e⦄, e ∈ E(S.skel) → IsPolygonal (edgeArc R₂.drawing e))
    (hQ : IsOpen Q) (hQK : frontier Q ⊆ R₂.skeletonSet)
    (hcell : ∀ T ∈ S.faces, R₂.cell T ⊆ Q ∧
      ∃ z, R₂.cell T = connectedComponentIn (Q \ R₂.skeletonSet) z)
    (hF : F ∈ S.faces) (hJ : J ⊆ R₂.skeletonSet) (hJc : IsJordanCurve J)
    (hFJ : R₂.cell F = inside J)
    (ha : a ∈ V(S.skel)) (hb : b ∈ V(S.skel)) (hab : R₂.pos a ≠ R₂.pos b)
    (haJ : R₂.pos a ∈ J) (hbJ : R₂.pos b ∈ J)
    (hacl : R₁.pos a ∈ closure (R₁.cell F)) (hbcl : R₁.pos b ∈ closure (R₁.cell F))
    (hcut : IsCutPair J (R₂.pos a) (R₂.pos b) A₁ A₂) :
    ∃ P : Set Plane, IsPolygonal P ∧ IsArcBetween P (R₂.pos a) (R₂.pos b) ∧
      P \ {R₂.pos a, R₂.pos b} ⊆ R₂.cell F ∧ P ∩ J = {R₂.pos a, R₂.pos b} ∧
      IsCrosscut J P (R₂.pos a) (R₂.pos b) ∧
      R₂.cell F = inside (A₁ ∪ P) ∪ inside (A₂ ∪ P) ∪ (P \ {R₂.pos a, R₂.pos b}) ∧
      Disjoint (inside (A₁ ∪ P)) (inside (A₂ ∪ P)) ∧
      Disjoint (inside (A₁ ∪ P)) (P \ {R₂.pos a, R₂.pos b}) ∧
      Disjoint (inside (A₂ ∪ P)) (P \ {R₂.pos a, R₂.pos b}) ∧
      IsOpen (inside (A₁ ∪ P)) ∧ IsOpen (inside (A₂ ∪ P)) ∧
      (inside (A₁ ∪ P)).Nonempty ∧ (inside (A₂ ∪ P)).Nonempty ∧
      closure (inside (A₁ ∪ P)) = inside (A₁ ∪ P) ∪ (A₁ ∪ P) ∧
      closure (inside (A₂ ∪ P)) = inside (A₂ ∪ P) ∪ (A₂ ∪ P) := by
  -- The family of target 2-cells, in the shape `lem:polygonal-side-accessibility` consumes.
  have hcell' : ∀ T ∈ {A : Set Plane | ∃ T ∈ S.faces, A = R₂.cell T},
      T ⊆ Q ∧ ∃ z, T = connectedComponentIn (Q \ pointSet R₂.graph R₂.drawing) z := by
    rintro T ⟨T', hT', rfl⟩
    exact hcell T' hT'
  have hpoly' : ∀ e ∈ E(R₂.graph), IsPolygonal (edgeArc R₂.drawing e) := by
    intro e he
    rw [CellStructure.Realization.edgeSet_graph] at he
    exact hpoly he
  have hdraw : IsDrawing R₂.graph R₂.drawing := R₂.isDrawing
  exact exists_target_crosscut_split hdraw hpoly' hQ hQK hcell'
    ⟨F, hF, rfl⟩ hJ hJc hFJ hab haJ hbJ
    (CellStructure.Realization.pos_mem_closure_cell_congr h₁ h₂ ha hF hacl)
    (CellStructure.Realization.pos_mem_closure_cell_congr h₁ h₂ hb hF hbcl) hcut

end EndpointTransfer

/-! ### Step 1: the overlay

*By `lem:polygonal-overlay`, using the convention of `rem:polygonal-overlay-convention`, first
overlay the proposed polygonal nonboundary edges with the old polygonal nonboundary skeleton and
subdivide at all intersections.*

`Schoenflies.polygonal_overlay` does that for a **list of segments**. What step 1 has instead is
a finite family of polygonal *arcs* — the old nonboundary edges and the proposed new ones — so
the two have to be bridged. `Schoenflies.exists_overlay_of_biUnion_finite` is that bridge, and it
is the half of step 1 that is proved here: the union of finitely many nondegenerate polygonal
sets is the point set of a finite plane graph drawn by straight segments, whose vertices are the
ends of the subdivided pieces and therefore include every intersection point.

The nondegeneracy hypothesis is necessary, not cosmetic: a one-point set is polygonal
(`poly [a] = {a}`) and is not the point set of any overlay graph, whose vertices are the ends of
nondegenerate segments.

The matching-subdivision half of step 1 is completed in `CommonSubdivision.lean`: every source
subdivision point is transported through the chosen edge parametrization to the other
realization. -/

/-- **`lem:polygonal-overlay` for a finite family of polygonal sets.** The union of finitely many
nondegenerate polygonal sets is the point set of a finite plane graph whose edges are straight
segments — the overlay, subdivided at every intersection.

This is the first half of step 1 of the proof of `thm:finite-transfer`. -/
theorem exists_overlay_of_biUnion_finite {ι : Type*} {s : Set ι} {A : ι → Set Plane}
    (hs : s.Finite) (hA : ∀ i ∈ s, IsPolygonal (A i))
    (hnd : ∀ i ∈ s, ∃ a ∈ A i, ∃ b ∈ A i, a ≠ b) :
    ∃ G : Graph Plane Piece, Graph.Finite G ∧ IsDrawing G segmentDrawing ∧
      pointSet G segmentDrawing = ⋃ i ∈ s, A i := by
  classical
  -- A vertex list for each member of the family, chosen once and for all.
  have hex : ∀ i : ι, ∃ ws : List Plane, i ∈ s → A i = poly ws := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨ws, hws⟩ := hA i hi
      exact ⟨ws, fun _ => hws⟩
    · exact ⟨[], fun h => absurd h hi⟩
  choose vsf hvsf using hex
  -- Enumerate the index set; the enumeration only feeds the list-indexed overlay.
  set l : List ι := hs.toFinset.toList with hl
  have hlmem : ∀ i, i ∈ l ↔ i ∈ s := by
    intro i; rw [hl, Finset.mem_toList, hs.mem_toFinset]
  -- A nondegenerate polygonal set is exactly what its own segments occupy.
  have hAcov : ∀ i ∈ s, cover (segsOf (vsf i)) = A i := by
    intro i hi
    obtain ⟨a, ha, b, hb, hab⟩ := hnd i hi
    rw [hvsf i hi] at ha hb ⊢
    exact cover_segsOf_eq ha hb hab
  have hcov : cover (l.flatMap fun i => segsOf (vsf i)) = ⋃ i ∈ s, A i := by
    rw [cover_flatMap_list]
    exact Set.iUnion_congr fun i => Set.iUnion_congr_Prop (hlmem i) fun hi => hAcov i hi
  have hnd' : ∀ P ∈ l.flatMap fun i => segsOf (vsf i), P.Nondeg := by
    intro P hP
    obtain ⟨i, -, hPi⟩ := List.mem_flatMap.1 hP
    exact segsOf_nondeg _ P hPi
  obtain ⟨G, hfin, hdraw, hpt⟩ := polygonal_overlay _ hnd'
  exact ⟨G, hfin, hdraw, by rw [hpt, hcov]⟩

/-! ### The interface, exercised

`thm:finite-transfer` exists to feed the recursion of the quantitative-refinement section, which
consumes a transfer only through `Realization.Refines`. This anonymous example is a
machine-checked statement that the conclusion of `finite_transfer_toward_square` delivers exactly
what that recursion reads: the source carrier refines (`lem:refinement-compatibility`(a)), the
same parent map serves both sides (part (c)), and the closed target star of a fixed source point
shrinks (`T_{n+1}(x) \subseteq T_n(x)`).

Nothing below mentions how the transfer was built. If a later change to `IsTransferOf` stopped
serving that recursion, this would break. -/
example [Nonempty γ] {S₀ : CellStructure γ} {srcOuter srcDom tgtOuter tgtDom : Set Plane}
    (h₀ : S₀.CombInvariants) (P T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane} {par : γ → γ}
    (hT : IsTransferOf T P H Hdraw par) {x : Plane} (hx : x ∈ srcDom) :
    par (T.src.carrier x) = P.src.carrier x ∧
      T.tgt.star (T.src.carrier x) ⊆ P.tgt.star (P.src.carrier x) :=
  ⟨hT.refines_src.parent_carrier P.src_isCellDecomposition T.src_isCellDecomposition hx,
    hT.refines_src.target_star_subset hT.refines_tgt (T.combInvariants h₀)
      P.src_isCellDecomposition T.src_isCellDecomposition hx⟩

end Schoenflies

end

-- Schoenflies.InitialGenerated
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/




/-!
# Stage 0: the initial pair as a `GeneratedPair`

`Schoenflies/FiniteTransfer.lean` defines `Schoenflies.GeneratedPair`, the object every stage of
the Schönflies recursion is and that `thm:finite-transfer` consumes and produces. Nothing built
one. This module builds the first: the initial matched pair of `prop:initial-pair`, which is
generated from itself by the empty sequence of elementary operations.

## What has to be shown

The two realizations, the skeleton homeomorphism and weak admissibility are all in
`Schoenflies/InitialPair.lean` and `Schoenflies/InitialPairFixed.lean` already, or one step from
what is there. The work is the two `IsCellDecomposition` fields — assertion (i) of
`lem:cellulation-invariants` — and they are the same work twice, because both realizations have
the same shape: a `HexData` whose six outer arcs form a Jordan curve and whose chord is a
crosscut of it. So assertion (i) is proved **once**, for an arbitrary `HexData` carrying that
crosscut configuration (`Schoenflies.HexData.isCellDecomposition`), and instantiated on each
side. The same is true of weak admissibility (`Schoenflies.HexData.isWeaklyAdmissible`).

The four clauses go as follows.

* `nonempty` — the seven 0-cells are points; the seven open 1-cells are arcs minus their two
  endpoints (`IsArcBetween.nonempty_diff`); the two 2-cells are the two sides of the crosscut,
  nonempty by `thm:general-crosscut`.
* `disjoint` — fifteen cells, but only five kinds of pair. Two vertices are distinct points;
  a vertex misses every open edge it is not an end of (`HexData.mem_outer_iff`,
  `.mem_chord_iff`), and is an end of the ones it does meet; two open edges are disjoint by the
  two meeting conditions of `HexData`; every 1- or 0-cell lies on the skeleton and every 2-cell
  is inside the curve and off the crosscut; and the two 2-cells are the two sides of one
  crosscut.
* `iUnion_eq` — the 0-cells and open 1-cells reassemble the skeleton `C ∪ P`
  (`HexData.iUnion_cellSet`), and the two 2-cells exhaust `D ∖ P`
  (`thm:general-crosscut`), so together they are `C ∪ D`.
* `closure_eq` — a finite case check against `Schoenflies.initSub`, the base value of `≼_abs`
  that the blueprint fixes. The four `initSub_iff_*` lemmas below read it off, and then the only
  topology needed is `closure (A ∖ {p, q}) = A` for an arc (`IsArcBetween.closure_diff`) and the
  closure of a crosscut side (`Schoenflies.crosscut_cell_partition`).

## The input is `InitialData`, not `AnchoredInitialData`

`AnchoredInitialData` adds exactly two fields, `a ∈ 𝒜` and `b ∈ 𝒜`. Nothing in `GeneratedPair`
mentions the anchor set: the anchoring is what lets a *later* stage run a fresh crosscut into `a`
or `b`, and it is read off `AnchoredInitialData.stronglyAccessible_a` at that point. So the pair
is built from `InitialData` — the weaker input — and
`Schoenflies.AnchoredInitialData.generatedPair` is the one-line specialisation for a consumer
holding the anchored form.

## Blueprint

* `Schoenflies.combInvariants_initialStructure` — `lem:cellulation-invariants` (iii), (v), (vi)
  and abstract (viii) for the base structure: the base case of
  `Schoenflies.GeneratedStructure.combInvariants`, which the whole recursion needs.
* `Schoenflies.initSub_iff_vert`, `.._edge`, `.._chord`, `.._face` — the base value of `≼_abs`
  (tex 1590–1602) read as "the subcells of each cell are exactly these".
* `Schoenflies.HexData.isCellDecomposition` — `lem:cellulation-invariants`(i) for either
  realization of `prop:initial-pair`, with `HexData.iUnion_cellSet`,
  `HexData.biUnion_of_three_edges` and `HexData.biUnion_faceCells` as its two reassembly steps.
* `Schoenflies.HexData.isWeaklyAdmissible` — `def:admissible-graph` minus the connectedness
  clause, for either realization.
* `Schoenflies.InitialData.generatedPair`, `Schoenflies.AnchoredInitialData.generatedPair` —
  `def:generated-structure` at stage 0: `prop:initial-pair` is a generated matched cellulation.
* `Schoenflies.HexData.isOpen_cellSet_face`,
  `Schoenflies.InitialData.isOpen_sourceRealization_cell_face`,
  `.isOpen_targetRealization_cell_face` — openness of the two 2-cells: the hypothesis
  `lem:cellulation-invariants`(viii) takes and `IsCellDecomposition` does not record.
* `Schoenflies.infinite_initialCell` — the base case meets the recursion: `thm:finite-transfer`
  needs `[Infinite γ]`, and `InitialCell` supplies it through its spare constructor `aux`.
* `Schoenflies.modelCurve_union_inside` — `S ∪ Int(S) = Q`, the closed target domain.
* `Schoenflies.InitialData.generatedPair_src_isAdmissible`, `.generatedPair_tgt_isAdmissible` —
  the *strong* form of
  `def:admissible-graph` on both sides, which the initial pair does satisfy
  (`rem:intermediate-disconnection` waives it only at intermediate stages).
* `Schoenflies.IsArcBetween.closure_diff` — general; belongs in `Schoenflies/Subarc.lean`.
-/

open Metric Set Topology unitInterval
open scoped Graph

namespace Schoenflies

open Graph

/-! ### An arc is the closure of its interior

General, and stated nowhere on `main`: `Schoenflies/Subarc.lean` has the two endpoint lemmas and
`IsArcBetween.isConnected_diff`, but not the closure identity itself. The integrator should hoist
this next to `IsArcBetween.right_mem_closure_diff`. -/

/-- **An arc is the closure of its interior.** The arc is compact, hence closed, so the closure
of the interior is inside it; conversely the interior is inside its own closure and each of the
two endpoints is a limit of it. -/
theorem IsArcBetween.closure_diff {A : Set Plane} {p q : Plane} (h : IsArcBetween A p q) :
    closure (A \ {p, q}) = A := by
  refine Subset.antisymm (h.isArc.isClosed.closure_subset_iff.2 sdiff_subset) fun z hz => ?_
  by_cases hzp : z = p
  · exact hzp ▸ h.left_mem_closure_diff
  by_cases hzq : z = q
  · exact hzq ▸ h.right_mem_closure_diff
  exact subset_closure ⟨hz, by rintro (rfl | rfl) <;> simp_all⟩

/-! ### The cells of the initial structure, and `≼_abs`

`initialStructure` declares every one of `InitialCell`'s four *named* constructors a cell. The
fifth, `InitialCell.aux`, is the spare supply of fresh names that `def:generated-structure`
needs and that `thm:finite-transfer` asks for as `[Infinite γ]`; no `aux` name is a cell.

`recOnCells` is the shape every clause of assertion (i) below uses: case analysis on a *cell*,
with the spare names ruled out by the membership hypothesis the clause already carries. -/

/-- The spare names are not cells: `cells` is `vertices ∪ edges ∪ faces`, and each of those is a
range of one of the four named constructors. -/
theorem aux_notMem_cells (n : ℕ) : (InitialCell.aux n) ∉ initialStructure.cells :=
  aux_notMem_cellNames n

theorem mem_cells_initialStructure_of_vert (i : Fin 6) :
    (InitialCell.vert i) ∈ initialStructure.cells := Or.inl (Or.inl ⟨i, rfl⟩)

theorem mem_cells_initialStructure_of_edge (i : Fin 6) :
    (InitialCell.edge i) ∈ initialStructure.cells := Or.inl (Or.inr (Or.inl ⟨i, rfl⟩))

theorem mem_cells_initialStructure_of_chord :
    InitialCell.chord ∈ initialStructure.cells := Or.inl (Or.inr (Or.inr rfl))

theorem mem_cells_initialStructure_of_face (k : Bool) :
    (InitialCell.face k) ∈ initialStructure.cells := Or.inr ⟨k, rfl⟩

/-- The four named constructors are cell names. -/
theorem mem_cellNames_of_vert (i : Fin 6) : (InitialCell.vert i) ∈ cellNames :=
  Or.inl (Or.inl ⟨i, rfl⟩)

theorem mem_cellNames_of_edge (i : Fin 6) : (InitialCell.edge i) ∈ cellNames :=
  Or.inl (Or.inr (Or.inl ⟨i, rfl⟩))

theorem mem_cellNames_chord : InitialCell.chord ∈ cellNames := Or.inl (Or.inr (Or.inr rfl))

theorem mem_cellNames_of_face (k : Bool) : (InitialCell.face k) ∈ cellNames := Or.inr ⟨k, rfl⟩

/-- Every cell of a 2-cell's boundary walk is a cell. -/
theorem mem_cells_of_mem_faceCells {k : Bool} {c : InitialCell} (h : c ∈ faceCells k) :
    c ∈ initialStructure.cells := by
  cases k <;>
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first
          | exact mem_cells_initialStructure_of_vert _
          | exact mem_cells_initialStructure_of_edge _
          | exact mem_cells_initialStructure_of_chord

/-- **Case analysis on a cell of the initial structure.** The four named constructors exhaust
the cells; the spare `aux` names are excluded by the membership hypothesis. -/
def recOnCells {motive : InitialCell → Sort*} {c : InitialCell}
    (hc : c ∈ initialStructure.cells) (hv : ∀ i, motive (.vert i)) (he : ∀ i, motive (.edge i))
    (hch : motive .chord) (hf : ∀ k, motive (.face k)) : motive c := by
  match c with
  | .vert i => exact hv i
  | .edge i => exact he i
  | .chord => exact hch
  | .face k => exact hf k
  | .aux n => exact absurd hc (aux_notMem_cells n)

/-- A `face` name is never a 0-cell or a 1-cell. -/
theorem face_notMem_faceCells {k l : Bool} : InitialCell.face k ∉ faceCells l := by
  cases l <;> simp [faceCells]

/-- The subcells of a 0-cell are itself alone. -/
theorem initSub_iff_vert {i : Fin 6} {c : InitialCell} :
    initSub c (.vert i) ↔ c = .vert i := by
  refine ⟨fun h => ?_, fun h => by subst h; exact initSub_refl (mem_cellNames_of_vert i)⟩
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨k, hk, -⟩
  · exact h
  · exact absurd h (by simp [InitialCell.edges])
  · exact absurd hk (by simp)

/-- The subcells of an outer 1-cell are itself and its two ends. -/
theorem initSub_iff_edge {i : Fin 6} {c : InitialCell} :
    initSub c (.edge i) ↔ c = .edge i ∨ c = .vert i ∨ c = .vert (i + 1) := by
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h | h⟩ | ⟨k, hk, -⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact absurd hk (by simp)
  · rintro (rfl | rfl | rfl)
    · exact initSub_refl (mem_cellNames_of_edge i)
    · exact (initSub_ends (InitialCell.edge_mem_edges i)).1
    · exact (initSub_ends (InitialCell.edge_mem_edges i)).2

/-- The subcells of the crosscut are itself and its two ends. -/
theorem initSub_iff_chord {c : InitialCell} :
    initSub c .chord ↔ c = .chord ∨ c = .vert 1 ∨ c = .vert 4 := by
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h | h⟩ | ⟨k, hk, -⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact absurd hk (by simp)
  · rintro (rfl | rfl | rfl)
    · exact initSub_refl mem_cellNames_chord
    · exact (initSub_ends InitialCell.chord_mem_edges).1
    · exact (initSub_ends InitialCell.chord_mem_edges).2

/-- The subcells of a 2-cell are itself together with the cells of its boundary walk. -/
theorem initSub_iff_face {k : Bool} {c : InitialCell} :
    initSub c (.face k) ↔ c = .face k ∨ c ∈ faceCells k := by
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨l, hl, hmem⟩)
    · exact Or.inl h
    · exact absurd h (by simp [InitialCell.edges])
    · cases hl; exact Or.inr hmem
  · rintro (rfl | h)
    · exact initSub_refl (mem_cellNames_of_face k)
    · exact initSub_face h

/-! ### The combinatorial invariants at the base

`Schoenflies.GeneratedStructure.combInvariants` propagates `lem:cellulation-invariants` (iii),
(v), (vi) and abstract (viii) along the two elementary operations *given the base case*. This is
the base case. Assertion (vi) is `Schoenflies.outerEdgeUniqueFace_initialStructure`, already on
`main`; the other seven clauses are read off `initSub`. -/

/-- **The combinatorial invariants hold for the initial structure.** The base case of
`Schoenflies.GeneratedStructure.combInvariants`, hence of `GeneratedPair.combInvariants`. -/
theorem combInvariants_initialStructure : initialStructure.CombInvariants where
  sub_mem_left := by
    rintro c d (⟨rfl, hc⟩ | ⟨hd, rfl | rfl⟩ | ⟨k, rfl, hmem⟩)
    · exact hc
    · exact Or.inl (Or.inl (InitialCell.ends_mem_vertices hd).1)
    · exact Or.inl (Or.inl (InitialCell.ends_mem_vertices hd).2)
    · exact mem_cells_of_mem_faceCells hmem
  sub_mem_right := by
    rintro c d (⟨-, hd⟩ | ⟨hd, -⟩ | ⟨k, rfl, -⟩)
    · exact hd
    · exact Or.inl (Or.inr hd)
    · exact mem_cells_initialStructure_of_face k
  sub_refl := fun {_} hc => initSub_refl hc
  sub_isLink := by
    rintro f a b ⟨hf, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
    exacts [(initSub_ends hf).1, (initSub_ends hf).2]
  face_maximal := by
    rintro F τ ⟨k, rfl⟩ h
    rcases h with ⟨h, -⟩ | ⟨he, hends⟩ | ⟨l, rfl, hmem⟩
    · exact h.symm
    · -- both ends of a 1-cell are 0-cells, and a 2-cell name is neither
      rcases he with ⟨j, rfl⟩ | rfl <;> simp [InitialCell.ends] at hends
    · exact absurd hmem face_notMem_faceCells
  nonboundary_edge := by
    rintro F ⟨k, rfl⟩
    refine ⟨.chord, InitialCell.chord_mem_edges, by simp [InitialCell.outerEdges], ?_⟩
    exact initSub_face (by cases k <;> simp [faceCells])
  mem_face := by
    rintro c hc
    -- every cell appears among the subcells of one of the two 2-cells
    cases c with
    | aux n => exact absurd hc (aux_notMem_cells n)
    | vert i =>
      refine ⟨.face (![true, false, false, false, true, true] i), ⟨_, rfl⟩, initSub_face ?_⟩
      fin_cases i <;> simp [faceCells]
    | edge i =>
      refine ⟨.face (![true, false, false, false, true, true] i), ⟨_, rfl⟩, initSub_face ?_⟩
      fin_cases i <;> simp [faceCells]
    | chord => exact ⟨.face false, ⟨_, rfl⟩, initSub_face (by simp [faceCells])⟩
    | face k => exact ⟨.face k, ⟨k, rfl⟩, initSub_refl (mem_cellNames_of_face k)⟩
  outerEdge_unique := outerEdgeUniqueFace_initialStructure

/-! ### The open cells of a `HexData`

Everything assertion (i) needs about the fifteen realized open cells, stated for an arbitrary
`HexData` so that the source and the target realization are served by one proof. Nothing in this
section mentions the crosscut configuration; that enters only for the two 2-cells. -/

namespace HexData

variable (H : HexData)

@[simp] theorem cellSet_vert (i : Fin 6) : H.cellSet (.vert i) = {H.pos i} := rfl

@[simp] theorem cellSet_edge (i : Fin 6) :
    H.cellSet (.edge i) = H.outer i '' I \ {H.pos i, H.pos (i + 1)} := rfl

@[simp] theorem cellSet_chord : H.cellSet .chord = H.chordSet \ {H.pos 1, H.pos 4} := rfl

@[simp] theorem cellSet_face (k : Bool) :
    H.cellSet (.face k) = inside (H.arcOf k ∪ H.chordSet) := rfl

theorem cellSet_edge_subset (i : Fin 6) : H.cellSet (.edge i) ⊆ H.outer i '' I := sdiff_subset

theorem cellSet_edge_subset_outerArcs (i : Fin 6) : H.cellSet (.edge i) ⊆ H.outerArcs :=
  (H.cellSet_edge_subset i).trans (Set.subset_iUnion (fun i : Fin 6 => H.outer i '' I) i)

theorem cellSet_chord_subset : H.cellSet .chord ⊆ H.chordSet := sdiff_subset

theorem pos_mem_outerArcs (i : Fin 6) : H.pos i ∈ H.outerArcs :=
  Set.mem_iUnion.2 ⟨i, H.pos_mem_outer i⟩

/-- **The 1-cells are nonempty**: an arc has more points than its two endpoints. -/
theorem nonempty_cellSet_edge (i : Fin 6) : (H.cellSet (.edge i)).Nonempty :=
  (H.isArcBetween_outer i).nonempty_diff

theorem nonempty_cellSet_chord : (H.cellSet .chord).Nonempty :=
  H.isArcBetween_chordSet.nonempty_diff

/-- **A closed 1-cell is the drawn edge**: an arc is the closure of its interior. -/
theorem closure_cellSet_edge (i : Fin 6) :
    closure (H.cellSet (.edge i)) = H.outer i '' I :=
  (H.isArcBetween_outer i).closure_diff

theorem closure_cellSet_chord : closure (H.cellSet .chord) = H.chordSet :=
  H.isArcBetween_chordSet.closure_diff

/-- **A 0-cell never lies on an open 1-cell.** A vertex on a drawn outer edge is one of its two
ends (`HexData.mem_outer_iff`), and the open edge is exactly the drawn edge without them. -/
theorem pos_notMem_cellSet_edge (k i : Fin 6) : H.pos k ∉ H.cellSet (.edge i) := by
  rintro ⟨hz, hne⟩
  rcases H.mem_outer_iff hz with rfl | rfl
  exacts [hne (Or.inl rfl), hne (Or.inr rfl)]

theorem pos_notMem_cellSet_chord (k : Fin 6) : H.pos k ∉ H.cellSet .chord := by
  rintro ⟨hz, hne⟩
  rcases H.mem_chord_iff hz with rfl | rfl
  exacts [hne (Or.inl rfl), hne (Or.inr rfl)]

/-- **Two distinct open outer 1-cells are disjoint.** The two edges meet only at points that are
ends of both, and those are removed. -/
theorem disjoint_cellSet_edge {i j : Fin 6} (hij : i ≠ j) :
    Disjoint (H.cellSet (.edge i)) (H.cellSet (.edge j)) := by
  rw [Set.disjoint_left]
  rintro z ⟨hzi, hne⟩ ⟨hzj, -⟩
  exact hne (H.outer_meet i j hij ⟨hzi, hzj⟩).1

/-- **The open crosscut misses every open outer 1-cell.** -/
theorem disjoint_cellSet_edge_chord (i : Fin 6) :
    Disjoint (H.cellSet (.edge i)) (H.cellSet .chord) := by
  rw [Set.disjoint_left]
  rintro z ⟨hzi, -⟩ ⟨hzc, hne⟩
  exact hne (H.chord_meet i ⟨hzc, hzi⟩)

/-- A point of a drawn outer edge is on the open edge or is one of its two ends. -/
theorem mem_cellSet_edge_or {i : Fin 6} {z : Plane} (hz : z ∈ H.outer i '' I) :
    z ∈ H.cellSet (.edge i) ∨ z = H.pos i ∨ z = H.pos (i + 1) := by
  by_cases h : z ∈ ({H.pos i, H.pos (i + 1)} : Set Plane)
  · rcases h with h | h
    exacts [Or.inr (Or.inl h), Or.inr (Or.inr h)]
  · exact Or.inl ⟨hz, h⟩

/-- A point of the crosscut is on the open crosscut or is one of its two ends. -/
theorem mem_cellSet_chord_or {z : Plane} (hz : z ∈ H.chordSet) :
    z ∈ H.cellSet .chord ∨ z = H.pos 1 ∨ z = H.pos 4 := by
  by_cases h : z ∈ ({H.pos 1, H.pos 4} : Set Plane)
  · rcases h with h | h
    exacts [Or.inr (Or.inl h), Or.inr (Or.inr h)]
  · exact Or.inl ⟨hz, h⟩

/-- **The 0-cells and the open 1-cells reassemble the skeleton `C ∪ P`.** -/
theorem iUnion_cellSet (H : HexData) :
    (⋃ c : InitialCell, H.cellSet c) =
      (H.outerArcs ∪ H.chordSet) ∪ (H.cellSet (.face false) ∪ H.cellSet (.face true)) := by
  refine Subset.antisymm (Set.iUnion_subset fun c => ?_) fun z hz => ?_
  · cases c with
    | vert i =>
      rintro z rfl
      exact Or.inl (Or.inl (H.pos_mem_outerArcs i))
    | edge i => exact fun z hz => Or.inl (Or.inl (H.cellSet_edge_subset_outerArcs i hz))
    | chord => exact fun z hz => Or.inl (Or.inr (H.cellSet_chord_subset hz))
    | aux n => exact Set.empty_subset _
    | face k =>
      cases k
      exacts [fun z hz => Or.inr (Or.inl hz), fun z hz => Or.inr (Or.inr hz)]
  · rcases hz with (hz | hz) | (hz | hz)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hz
      rcases H.mem_cellSet_edge_or hi with h | rfl | rfl
      exacts [Set.mem_iUnion.2 ⟨.edge i, h⟩, Set.mem_iUnion.2 ⟨.vert i, rfl⟩,
        Set.mem_iUnion.2 ⟨.vert (i + 1), rfl⟩]
    · rcases H.mem_cellSet_chord_or hz with h | rfl | rfl
      exacts [Set.mem_iUnion.2 ⟨.chord, h⟩, Set.mem_iUnion.2 ⟨.vert 1, rfl⟩,
        Set.mem_iUnion.2 ⟨.vert 4, rfl⟩]
    · exact Set.mem_iUnion.2 ⟨.face false, hz⟩
    · exact Set.mem_iUnion.2 ⟨.face true, hz⟩

/-- **Three consecutive outer edges and the crosscut reassemble their union.** The two 2-cells of
the initial structure differ only in *which* three outer edges bound them, so the union over the
cells of a boundary walk is computed once, for an arbitrary set `F` of cells presented as the
four vertices, the three edges and the crosscut. -/
theorem biUnion_of_three_edges (H : HexData) (F : Set InitialCell) {i j l : Fin 6}
    (hij : i + 1 = j) (hjl : j + 1 = l)
    (hmem : ∀ c ∈ F, c = .vert i ∨ c = .vert j ∨ c = .vert l ∨ c = .vert (l + 1) ∨
      c = .edge i ∨ c = .edge j ∨ c = .edge l ∨ c = .chord)
    (hvi : InitialCell.vert i ∈ F) (hvj : InitialCell.vert j ∈ F)
    (hvl : InitialCell.vert l ∈ F) (hvl1 : InitialCell.vert (l + 1) ∈ F)
    (hei : InitialCell.edge i ∈ F) (hej : InitialCell.edge j ∈ F)
    (hel : InitialCell.edge l ∈ F) (hch : InitialCell.chord ∈ F)
    (hv1 : InitialCell.vert 1 ∈ F) (hv4 : InitialCell.vert 4 ∈ F) :
    (⋃ c ∈ F, H.cellSet c)
      = (H.outer i '' I ∪ (H.outer j '' I ∪ H.outer l '' I)) ∪ H.chordSet := by
  refine Subset.antisymm (Set.iUnion₂_subset fun c hc => ?_) fun z hz => ?_
  · rcases hmem c hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rintro z rfl; exact Or.inl (Or.inl (H.pos_mem_outer i))
    · rintro z rfl; exact Or.inl (Or.inl (H.pos_mem_outer_of_succ hij))
    · rintro z rfl; exact Or.inl (Or.inr (Or.inl (H.pos_mem_outer_of_succ hjl)))
    · rintro z rfl; exact Or.inl (Or.inr (Or.inr (H.pos_succ_mem_outer l)))
    · exact fun z hz => Or.inl (Or.inl (H.cellSet_edge_subset i hz))
    · exact fun z hz => Or.inl (Or.inr (Or.inl (H.cellSet_edge_subset j hz)))
    · exact fun z hz => Or.inl (Or.inr (Or.inr (H.cellSet_edge_subset l hz)))
    · exact fun z hz => Or.inr (H.cellSet_chord_subset hz)
  · rcases hz with (hz | hz | hz) | hz
    · rcases H.mem_cellSet_edge_or hz with h | rfl | rfl
      exacts [Set.mem_iUnion₂.2 ⟨_, hei, h⟩, Set.mem_iUnion₂.2 ⟨_, hvi, rfl⟩,
        Set.mem_iUnion₂.2 ⟨InitialCell.vert (i + 1), by rw [hij]; exact hvj, rfl⟩]
    · rcases H.mem_cellSet_edge_or hz with h | rfl | rfl
      exacts [Set.mem_iUnion₂.2 ⟨_, hej, h⟩, Set.mem_iUnion₂.2 ⟨_, hvj, rfl⟩,
        Set.mem_iUnion₂.2 ⟨InitialCell.vert (j + 1), by rw [hjl]; exact hvl, rfl⟩]
    · rcases H.mem_cellSet_edge_or hz with h | rfl | rfl
      exacts [Set.mem_iUnion₂.2 ⟨_, hel, h⟩, Set.mem_iUnion₂.2 ⟨_, hvl, rfl⟩,
        Set.mem_iUnion₂.2 ⟨_, hvl1, rfl⟩]
    · rcases H.mem_cellSet_chord_or hz with h | rfl | rfl
      exacts [Set.mem_iUnion₂.2 ⟨_, hch, h⟩, Set.mem_iUnion₂.2 ⟨_, hv1, rfl⟩,
        Set.mem_iUnion₂.2 ⟨_, hv4, rfl⟩]

/-- **The cells of a 2-cell's boundary walk reassemble `Aₖ ∪ P`.** The blueprint declares
`faceCells k` to be the subcells of `Rₖ`; geometrically that union is exactly the boundary curve
of `Rₖ`, which is what `closure_eq` has to match at a 2-cell. -/
theorem biUnion_faceCells (H : HexData) (k : Bool) :
    (⋃ c ∈ faceCells k, H.cellSet c) = H.arcOf k ∪ H.chordSet := by
  cases k
  · rw [HexData.arcOf_false]
    refine H.biUnion_of_three_edges _ (i := 1) (j := 2) (l := 3) (by decide) (by decide)
      (fun c hc => ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [faceCells, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    all_goals (simp only [faceCells, Set.mem_insert_iff, Set.mem_singleton_iff]; decide)
  · rw [HexData.arcOf_true]
    refine H.biUnion_of_three_edges _ (i := 4) (j := 5) (l := 0) (by decide) (by decide)
      (fun c hc => ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [faceCells, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    all_goals (simp only [faceCells, Set.mem_insert_iff, Set.mem_singleton_iff]; decide)

/-! ### Assertion (i) and `def:admissible-graph`, for either realization

Both realizations of `prop:initial-pair` are a `HexData` whose six outer arcs form a Jordan curve
and whose chord is a crosscut of it. Everything that distinguishes assertion (i) from bookkeeping
is `thm:general-crosscut`, in the packaged form `Schoenflies.crosscut_cell_partition`: the two
2-cells are open, nonempty, disjoint from each other and from the open crosscut, they exhaust
`D ∖ P` together with it, and the closure of each is itself together with its own boundary
curve. -/

/-- **`lem:cellulation-invariants`(i) for a realization of the initial structure.** The open cells
are nonempty and pairwise disjoint, they cover `C ∪ D`, and every closed cell is the union of its
open subcells for the base value of `≼_abs` the blueprint fixes.

The three hypotheses are exactly `thm:general-crosscut`'s: the chord is a crosscut of the outer
cycle, the two boundary arcs are the two arcs it cuts the outer cycle into, and the crosscut has
collars. On the source side they are `InitialData.isCrosscut`, `.isCutPair` and
`.hasArcCollarsSource`; on the target side `.isCrosscutTarget`, `.isCutPairTarget` and
`.hasArcCollarsTarget`. -/
theorem isCellDecomposition (H : HexData)
    (hcross : IsCrosscut H.outerArcs H.chordSet (H.pos 1) (H.pos 4))
    (hcut : IsCutPair H.outerArcs (H.pos 1) (H.pos 4) (H.arcOf false) (H.arcOf true))
    (hcollars : HasArcCollars (inside H.outerArcs) H.chordSet) :
    H.realization.IsCellDecomposition (H.outerArcs ∪ inside H.outerArcs) := by
  obtain ⟨hsplit, hdisj12, hdisj1P, hdisj2P, -, -, hne1, hne2, hcl1, hcl2⟩ :=
    crosscut_cell_partition forall_isSeparating_of_isJordanCurve hcross hcut hcollars
  -- the four facts about the two 2-cells, indexed by the label
  have hface : ∀ k : Bool, H.cellSet (.face k) ⊆ inside H.outerArcs := by
    intro k z hz
    rw [hsplit]
    cases k
    exacts [Or.inl (Or.inl hz), Or.inl (Or.inr hz)]
  have hfaceOuter : ∀ k : Bool, Disjoint (H.cellSet (.face k)) H.outerArcs := by
    intro k
    rw [Set.disjoint_left]
    exact fun z hz hzo => (hface k hz).1 hzo
  have hfaceChord : ∀ k : Bool, Disjoint (H.cellSet (.face k)) (H.cellSet .chord) := by
    intro k; cases k; exacts [hdisj1P, hdisj2P]
  have hfaceNe : ∀ k : Bool, (H.cellSet (.face k)).Nonempty := by
    intro k; cases k; exacts [hne1, hne2]
  have hfaceCl : ∀ k : Bool,
      closure (H.cellSet (.face k)) = H.cellSet (.face k) ∪ (H.arcOf k ∪ H.chordSet) := by
    intro k; cases k; exacts [hcl1, hcl2]
  -- the mixed-dimension disjointness facts, stated once
  have hvertEdge : ∀ k i : Fin 6, Disjoint (H.cellSet (.vert k)) (H.cellSet (.edge i)) := by
    intro k i
    rw [Set.disjoint_left]
    rintro z rfl h
    exact H.pos_notMem_cellSet_edge k i h
  have hvertChord : ∀ k : Fin 6, Disjoint (H.cellSet (.vert k)) (H.cellSet .chord) := by
    intro k
    rw [Set.disjoint_left]
    rintro z rfl h
    exact H.pos_notMem_cellSet_chord k h
  have hvertFace : ∀ (k : Fin 6) (l : Bool),
      Disjoint (H.cellSet (.vert k)) (H.cellSet (.face l)) := by
    intro k l
    rw [Set.disjoint_left]
    rintro z rfl h
    exact (hface l h).1 (H.pos_mem_outerArcs k)
  have hedgeFace : ∀ (i : Fin 6) (l : Bool),
      Disjoint (H.cellSet (.edge i)) (H.cellSet (.face l)) :=
    fun i l => (hfaceOuter l).symm.mono_left (H.cellSet_edge_subset_outerArcs i)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- every open cell is nonempty
    rintro c hc
    cases c with
    | aux n => exact absurd hc (aux_notMem_cells n)
    | vert i => exact ⟨H.pos i, rfl⟩
    | edge i => exact H.nonempty_cellSet_edge i
    | chord => exact H.nonempty_cellSet_chord
    | face k => exact hfaceNe k
  · -- distinct open cells are disjoint
    rintro c d hc hd hcd
    cases c with
    | aux n => exact absurd hc (aux_notMem_cells n)
    | vert k =>
      cases d with
      | aux n => exact absurd hd (aux_notMem_cells n)
      | vert m =>
        rw [Set.disjoint_left]
        rintro z rfl h
        exact hcd (congrArg InitialCell.vert (H.injective_pos h))
      | edge i => exact hvertEdge k i
      | chord => exact hvertChord k
      | face l => exact hvertFace k l
    | edge i =>
      cases d with
      | aux n => exact absurd hd (aux_notMem_cells n)
      | vert m => exact (hvertEdge m i).symm
      | edge j => exact H.disjoint_cellSet_edge fun h => hcd (congrArg InitialCell.edge h)
      | chord => exact H.disjoint_cellSet_edge_chord i
      | face l => exact hedgeFace i l
    | chord =>
      cases d with
      | aux n => exact absurd hd (aux_notMem_cells n)
      | vert m => exact (hvertChord m).symm
      | edge j => exact (H.disjoint_cellSet_edge_chord j).symm
      | chord => exact absurd rfl hcd
      | face l => exact (hfaceChord l).symm
    | face k =>
      cases d with
      | aux n => exact absurd hd (aux_notMem_cells n)
      | vert m => exact (hvertFace m k).symm
      | edge j => exact (hedgeFace j k).symm
      | chord => exact hfaceChord k
      | face l =>
        cases k <;> cases l
        exacts [absurd rfl hcd, hdisj12, hdisj12.symm, absurd rfl hcd]
  · -- the open cells cover `C ∪ D`
    have hall : (⋃ c ∈ initialStructure.cells, H.realization.cell c)
        = ⋃ c : InitialCell, H.cellSet c := by
      refine Subset.antisymm (Set.iUnion₂_subset fun c _ => Set.subset_iUnion _ c)
        (Set.iUnion_subset fun c => ?_)
      match c with
      | .vert i => exact Set.subset_biUnion_of_mem (mem_cells_initialStructure_of_vert i)
      | .edge i => exact Set.subset_biUnion_of_mem (mem_cells_initialStructure_of_edge i)
      | .chord => exact Set.subset_biUnion_of_mem mem_cells_initialStructure_of_chord
      | .face k => exact Set.subset_biUnion_of_mem (mem_cells_initialStructure_of_face k)
      | .aux n => exact Set.empty_subset _
    rw [hall, H.iUnion_cellSet]
    refine Subset.antisymm (Set.union_subset (Set.union_subset Set.subset_union_left ?_) ?_) ?_
    · intro z hz
      rcases H.mem_cellSet_chord_or hz with h | rfl | rfl
      · exact Or.inr (by rw [hsplit]; exact Or.inr h)
      · exact Or.inl (H.pos_mem_outerArcs 1)
      · exact Or.inl (H.pos_mem_outerArcs 4)
    · rintro z (hz | hz)
      exacts [Or.inr (hface false hz), Or.inr (hface true hz)]
    · rintro z (hz | hz)
      · exact Or.inl (Or.inl hz)
      · rw [hsplit] at hz
        rcases hz with (hz | hz) | hz
        exacts [Or.inr (Or.inl hz), Or.inr (Or.inr hz),
          Or.inl (Or.inr (H.cellSet_chord_subset hz))]
  · -- every closed cell is the union of its open subcells
    rintro τ hτ
    have hidx : {c | c ∈ initialStructure.cells ∧ initialStructure.sub c τ}
        = {c | initSub c τ} := by
      ext c
      exact ⟨fun h => h.2, fun h => ⟨combInvariants_initialStructure.sub_mem_left h, h⟩⟩
    rw [hidx]
    cases τ with
    | aux n => exact absurd hτ (aux_notMem_cells n)
    | vert i =>
      have hset : {c | initSub c (.vert i)} = ({InitialCell.vert i} : Set InitialCell) := by
        ext c; exact initSub_iff_vert
      rw [hset, Set.biUnion_singleton]
      exact closure_singleton
    | edge i =>
      have hset : {c | initSub c (.edge i)}
          = ({InitialCell.edge i, .vert i, .vert (i + 1)} : Set InitialCell) := by
        ext c; exact initSub_iff_edge
      rw [hset]
      change closure (H.cellSet (.edge i)) = _
      rw [H.closure_cellSet_edge i]
      refine Subset.antisymm (fun z hz => ?_) ?_
      · rcases H.mem_cellSet_edge_or hz with h | rfl | rfl
        exacts [Set.mem_iUnion₂.2 ⟨_, Or.inl rfl, h⟩,
          Set.mem_iUnion₂.2 ⟨_, Or.inr (Or.inl rfl), rfl⟩,
          Set.mem_iUnion₂.2 ⟨_, Or.inr (Or.inr rfl), rfl⟩]
      · refine Set.iUnion₂_subset fun c hc => ?_
        rcases hc with rfl | rfl | rfl
        · exact H.cellSet_edge_subset i
        · rintro z rfl; exact H.pos_mem_outer i
        · rintro z rfl; exact H.pos_succ_mem_outer i
    | chord =>
      have hset : {c | initSub c .chord}
          = ({InitialCell.chord, .vert 1, .vert 4} : Set InitialCell) := by
        ext c; exact initSub_iff_chord
      rw [hset]
      change closure (H.cellSet .chord) = _
      rw [H.closure_cellSet_chord]
      refine Subset.antisymm (fun z hz => ?_) ?_
      · rcases H.mem_cellSet_chord_or hz with h | rfl | rfl
        exacts [Set.mem_iUnion₂.2 ⟨_, Or.inl rfl, h⟩,
          Set.mem_iUnion₂.2 ⟨_, Or.inr (Or.inl rfl), rfl⟩,
          Set.mem_iUnion₂.2 ⟨_, Or.inr (Or.inr rfl), rfl⟩]
      · refine Set.iUnion₂_subset fun c hc => ?_
        rcases hc with rfl | rfl | rfl
        · exact H.cellSet_chord_subset
        · rintro z rfl
          exact ⟨0, zero_mem_I, H.chord_zero⟩
        · rintro z rfl
          exact ⟨1, one_mem_I, H.chord_one⟩
    | face k =>
      have hset : {c | initSub c (.face k)} = insert (InitialCell.face k) (faceCells k) := by
        ext c; exact initSub_iff_face
      rw [hset, Set.biUnion_insert]
      change closure (H.cellSet (.face k))
        = H.cellSet (.face k) ∪ ⋃ x ∈ faceCells k, H.cellSet x
      rw [H.biUnion_faceCells k]
      exact hfaceCl k

/-- **The two 2-cells are open.** `IsCellDecomposition` does not record this, but
`IsCellDecomposition.face_eq` — assertion (viii) — takes it as a hypothesis, and
`thm:general-crosscut` hands it to the producer for free. Exported here so that no consumer has
to rederive it at stage 0. -/
theorem isOpen_cellSet_face (H : HexData)
    (hcross : IsCrosscut H.outerArcs H.chordSet (H.pos 1) (H.pos 4))
    (hcut : IsCutPair H.outerArcs (H.pos 1) (H.pos 4) (H.arcOf false) (H.arcOf true))
    (hcollars : HasArcCollars (inside H.outerArcs) H.chordSet) (k : Bool) :
    IsOpen (H.cellSet (.face k)) := by
  obtain ⟨-, -, -, -, hopen1, hopen2, -⟩ :=
    crosscut_cell_partition forall_isSeparating_of_isJordanCurve hcross hcut hcollars
  cases k
  exacts [hopen1, hopen2]

/-- **Assertion (vii) for the initial hexagonal cellulation.**  Each of its two faces was
defined as the inside of the curve obtained by joining one boundary arc to the crosscut; the
crosscut theorem says that curve is Jordan. -/
theorem isFaceJordan (H : HexData)
    (hcross : IsCrosscut H.outerArcs H.chordSet (H.pos 1) (H.pos 4))
    (hcut : IsCutPair H.outerArcs (H.pos 1) (H.pos 4) (H.arcOf false) (H.arcOf true)) :
    H.realization.IsFaceJordan where
  isJordanCurve := by
    intro F hF
    obtain ⟨k, rfl⟩ := hF
    cases k
    · change IsJordanCurve (frontier (H.cellSet (.face false)))
      rw [H.cellSet_face,
        (jordan_curve_theorem (hcross.isJordanCurve_union hcut)).frontier_inside]
      exact hcross.isJordanCurve_union hcut
    · change IsJordanCurve (frontier (H.cellSet (.face true)))
      rw [H.cellSet_face,
        (jordan_curve_theorem (hcross.isJordanCurve_union hcut.symm)).frontier_inside]
      exact hcross.isJordanCurve_union hcut.symm
  cell_eq_inside := by
    intro F hF
    obtain ⟨k, rfl⟩ := hF
    cases k
    · change inside (H.arcOf false ∪ H.chordSet) =
        inside (frontier (inside (H.arcOf false ∪ H.chordSet)))
      rw [(jordan_curve_theorem (hcross.isJordanCurve_union hcut)).frontier_inside]
    · change inside (H.arcOf true ∪ H.chordSet) =
        inside (frontier (inside (H.arcOf true ∪ H.chordSet)))
      rw [(jordan_curve_theorem (hcross.isJordanCurve_union hcut.symm)).frontier_inside]

/-- **`def:admissible-graph` minus the connectedness clause, for a realization of the initial
structure.** The 2-connectivity is `HexData.isTwoConnected_graph`; the outer cycle is the union
of the six outer arcs by construction; the one nonboundary edge is the crosscut, which is
polygonal and has its interior in the open domain because it is a crosscut.

`rem:intermediate-disconnection` waives connectedness of the open nonboundary part at
intermediate stages only. The initial pair does satisfy it — `HexData.isConnected_nonboundary` —
and `InitialData.generatedPair_isAdmissible` records the strong form. -/
theorem isWeaklyAdmissible (H : HexData)
    (hcross : IsCrosscut H.outerArcs H.chordSet (H.pos 1) (H.pos 4)) :
    H.realization.IsWeaklyAdmissible H.outerArcs (H.outerArcs ∪ inside H.outerArcs) where
  isTwoConnected := H.isTwoConnected_graph
  outerSet_eq := H.outerSet_realization
  isPolygonal := by
    rintro e he hne
    -- the only nonboundary 1-cell is the crosscut
    rcases (he : e ∈ InitialCell.edges) with ⟨i, rfl⟩ | rfl
    · exact absurd (Set.mem_range_self i) hne
    · exact hcross.polygonal
  cell_subset := by
    rintro e he hne
    rcases (he : e ∈ InitialCell.edges) with ⟨i, rfl⟩ | rfl
    · exact absurd (Set.mem_range_self i) hne
    · intro z hz
      exact ⟨Or.inr (hcross.sdiff_subset hz), (hcross.sdiff_subset hz).1⟩
  skeletonSet_subset := by
    rw [H.skeletonSet_realization]
    refine Set.union_subset Set.subset_union_left fun z hz => ?_
    rcases H.mem_cellSet_chord_or hz with h | rfl | rfl
    · exact Or.inr (hcross.sdiff_subset h)
    · exact Or.inl (H.pos_mem_outerArcs 1)
    · exact Or.inl (H.pos_mem_outerArcs 4)

end HexData

/-! ### The closed square, as a domain

`GeneratedPair` asks for the *closed* target domain. `Schoenflies.inside_modelCurve` identifies
the Jordan domain of `S` with the open square, so the closed domain `S ∪ Int(S)` is literally
`Q = [-1,1]²`. -/

/-- **`S ∪ Int(S) = Q`.** -/
theorem modelCurve_union_inside : modelCurve ∪ inside modelCurve = Plane.closedSquare 0 1 := by
  rw [inside_modelCurve]
  ext x
  rw [Set.mem_union, mem_openSquare_zero_one, mem_closedSquare_zero_one]
  constructor
  · rintro (h | h)
    · exact le_of_eq (h : Plane.supNorm x = 1)
    · exact h.le
  · intro h
    rcases lt_or_eq_of_le h with h' | h'
    · exact Or.inr h'
    · exact Or.inl h'

/-! ### The initial pair is a `GeneratedPair`

Both realizations are instances of the two `HexData` theorems above; all that is left is to
present the hypotheses in the shape they take, which on the source side means rewriting
`d.src.outerArcs` to `C` and on the target side `d.tgt.outerArcs` to `S`. -/

namespace InitialData

variable {C : Set Plane} (d : InitialData C)

/-- The crosscut configuration on the source side, with the outer cycle named as the `HexData`
sees it. -/
theorem isCrosscut_src : IsCrosscut d.src.outerArcs d.src.chordSet (d.src.pos 1) (d.src.pos 4) := by
  rw [d.src_outerArcs]; exact d.isCrosscut

/-- The crosscut configuration on the target side. -/
theorem isCrosscut_tgt : IsCrosscut d.tgt.outerArcs d.tgt.chordSet (d.tgt.pos 1) (d.tgt.pos 4) := by
  rw [d.tgt_outerArcs]; exact d.isCrosscutTarget

/-- **Assertion (i) on the source side**: the fifteen open cells of `Γ` decompose `C ∪ D`. -/
theorem src_isCellDecomposition : d.sourceRealization.IsCellDecomposition (C ∪ inside C) := by
  have h := d.src.isCellDecomposition d.isCrosscut_src
    (by rw [d.src_outerArcs]; exact d.isCutPair)
    (by rw [d.src_outerArcs]; exact d.hasArcCollarsSource)
  rwa [d.src_outerArcs] at h

/-- **Assertion (i) on the target side**: the fifteen open cells of `Γ'` decompose `Q`. -/
theorem tgt_isCellDecomposition :
    d.targetRealization.IsCellDecomposition (Plane.closedSquare 0 1) := by
  have h := d.tgt.isCellDecomposition d.isCrosscut_tgt
    (by rw [d.tgt_outerArcs]; exact d.isCutPairTarget)
    (by rw [d.tgt_outerArcs]; exact d.hasArcCollarsTarget)
  rwa [d.tgt_outerArcs, modelCurve_union_inside] at h

/-- **`def:admissible-graph` (weak form) on the source side.** -/
theorem src_isWeaklyAdmissible : d.sourceRealization.IsWeaklyAdmissible C (C ∪ inside C) := by
  have h := d.src.isWeaklyAdmissible d.isCrosscut_src
  rwa [d.src_outerArcs] at h

/-- **`def:admissible-graph` (weak form) on the target side.** -/
theorem tgt_isWeaklyAdmissible :
    d.targetRealization.IsWeaklyAdmissible modelCurve (Plane.closedSquare 0 1) := by
  have h := d.tgt.isWeaklyAdmissible d.isCrosscut_tgt
  rwa [d.tgt_outerArcs, modelCurve_union_inside] at h

/-- **The two source 2-cells are open** — the hypothesis
`IsCellDecomposition.face_eq` takes and `IsCellDecomposition` does not record. -/
theorem isOpen_sourceRealization_cell_face (k : Bool) :
    IsOpen (d.sourceRealization.cell (.face k)) :=
  d.src.isOpen_cellSet_face d.isCrosscut_src (by rw [d.src_outerArcs]; exact d.isCutPair)
    (by rw [d.src_outerArcs]; exact d.hasArcCollarsSource) k

/-- **The two target 2-cells are open.** -/
theorem isOpen_targetRealization_cell_face (k : Bool) :
    IsOpen (d.targetRealization.cell (.face k)) :=
  d.tgt.isOpen_cellSet_face d.isCrosscut_tgt (by rw [d.tgt_outerArcs]; exact d.isCutPairTarget)
    (by rw [d.tgt_outerArcs]; exact d.hasArcCollarsTarget) k

/-- **Stage 0 of the Schönflies recursion.** The initial matched pair of `prop:initial-pair` is a
generated matched cellulation: it is generated from `Schoenflies.initialStructure` by the empty
sequence of elementary operations (`GeneratedStructure.base`), its two realizations are the two
realizations of `prop:initial-pair`, and the two cell decompositions are
`lem:cellulation-invariants`(i) on each side.

This is the base case of the whole construction: `thm:finite-transfer` consumes a `GeneratedPair`
and produces one, and this is the first. -/
noncomputable def generatedPair :
    GeneratedPair initialStructure C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1) where
  str := initialStructure
  generated := GeneratedStructure.base
  str_combInvariants := combInvariants_initialStructure
  str_boundaryCycles := boundaryCycles_initialStructure
  src := d.sourceRealization
  tgt := d.targetRealization
  homeo := d.skeletonHomeo
  src_isCellDecomposition := d.src_isCellDecomposition
  tgt_isCellDecomposition := d.tgt_isCellDecomposition
  src_isFaceJordan := d.src.isFaceJordan d.isCrosscut_src
    (by rw [d.src_outerArcs]; exact d.isCutPair)
  tgt_isFaceJordan := d.tgt.isFaceJordan d.isCrosscut_tgt
    (by rw [d.tgt_outerArcs]; exact d.isCutPairTarget)
  tgtInterior_isOpen := by
    rw [closedSquare_sdiff_modelCurve]
    exact Plane.isOpen_openSquare 0 1
  tgtInterior_frontier_subset := by
    rw [closedSquare_sdiff_modelCurve]
    refine (Plane.frontier_openSquare_subset 0 1).trans ?_
    rw [← modelCurve_eq_frontier, ← d.tgt_isWeaklyAdmissible.outerSet_eq]
    exact d.targetRealization.outerSet_subset_skeletonSet
  tgt_isPolygonal := by
    intro e he
    change e ∈ E(initSkel) at he
    change IsPolygonal (Graph.edgeArc d.tgt.draw e)
    exact d.isPolygonal_tgt_edgeArc he
  src_isWeaklyAdmissible := d.src_isWeaklyAdmissible
  tgt_isWeaklyAdmissible := d.tgt_isWeaklyAdmissible

@[simp] theorem generatedPair_str : d.generatedPair.str = initialStructure := rfl

@[simp] theorem generatedPair_src : d.generatedPair.src = d.sourceRealization := rfl

@[simp] theorem generatedPair_tgt : d.generatedPair.tgt = d.targetRealization := rfl

@[simp] theorem generatedPair_homeo : d.generatedPair.homeo = d.skeletonHomeo := rfl

/-- The combinatorial invariants at stage 0, read off the bundle: this is what
`GeneratedPair.combInvariants` needs supplied at the base, and what every later stage inherits. -/
theorem generatedPair_combInvariants : d.generatedPair.str.CombInvariants :=
  d.generatedPair.combInvariants combInvariants_initialStructure

/-- **The initial pair is admissible in the strong sense**, on both sides.
`rem:intermediate-disconnection` waives connectedness of the open nonboundary part at
intermediate stages; at stage 0 it holds, the open nonboundary part being the open crosscut. -/
theorem generatedPair_src_isAdmissible :
    d.generatedPair.src.IsAdmissible C (C ∪ inside C) :=
  d.generatedPair.src_isAdmissible d.isConnected_sourceRealization_nonboundary

theorem generatedPair_tgt_isAdmissible :
    d.generatedPair.tgt.IsAdmissible modelCurve (Plane.closedSquare 0 1) :=
  d.generatedPair.tgt_isAdmissible d.isConnected_sourceRealization_nonboundary

end InitialData

/-- **Stage 0 from the anchored initial pair.** `AnchoredInitialData` adds only the clause
`a, b ∈ 𝒜`, which no field of `GeneratedPair` mentions; it is what lets a later stage run a fresh
crosscut into `a` or `b` (`AnchoredInitialData.stronglyAccessible_a`). So the pair is built from
the underlying `InitialData`, and this is the specialisation for a consumer holding the anchored
form. -/
noncomputable def AnchoredInitialData.generatedPair {C : Set Plane} {A : AnchorSet C}
    (D : AnchoredInitialData C A) :
    GeneratedPair initialStructure C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1) :=
  D.toInitialData.generatedPair

/-! ### The base case meets the recursion

`Schoenflies.finite_transfer_toward_square` and `Schoenflies.EarStep` carry `[Infinite γ]`, and
`FiniteTransfer.lean` argues that without it `EarStep` is *false*: an ear insertion consumes
fresh cell names for the ear's interior vertices, its edges and the two 2-cells the split
creates, so a naming type that the current stage has exhausted refutes it.

The initial structure names fifteen cells. `InitialCell` therefore carries a fifth constructor,
`InitialCell.aux : ℕ → InitialCell`, which is the spare supply and nothing else: no `aux` name is
a cell, every `aux` name has empty open cell, and `initSub` relates none of them — the reflexive
clause of `≼_abs` is restricted to `Schoenflies.cellNames` precisely so that
`CombInvariants.sub_mem_left` and `.sub_mem_right`, which say that `≼_abs` relates cells to
cells, stay true.

The alternative was a relabelling of a `CellStructure` and both of its realizations along an
injection `InitialCell ↪ γ` into an infinite naming type. That is several hundred lines and buys
nothing the spare constructor does not, since the base of `GeneratedStructure` is a parameter and
stage 0 uses only the `base` constructor — no inductive derivation has to be transported. -/

instance : Infinite InitialCell :=
  Infinite.of_injective InitialCell.aux fun _ _ h => by injection h

/-- **The naming type of the initial structure is infinite**, so the base case really can be fed
to `thm:finite-transfer`, whose `[Infinite γ]` is not decoration: an ear insertion consumes fresh
cell names, and on a finite naming type `Schoenflies.EarStep` is false. The supply is
`InitialCell.aux`, and no `aux` name is a cell of `initialStructure`. -/
theorem infinite_initialCell : Infinite InitialCell := inferInstance

/-! ### The interface, exercised

A machine-checked statement that stage 0 delivers exactly what `thm:finite-transfer` reads off a
`GeneratedPair`: the abstract structure carries the combinatorial invariants, the source and
target realizations are cell decompositions of the two closed domains, and both are admissible in
the strong sense. Nothing below mentions how the pair was built. -/
example {C : Set Plane} (hC : IsJordanCurve C) :
    ∃ P : GeneratedPair initialStructure C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1),
      P.str.CombInvariants ∧ P.src.IsAdmissible C (C ∪ inside C) ∧
        P.tgt.IsAdmissible modelCurve (Plane.closedSquare 0 1) :=
  ⟨(initialData hC).generatedPair, (initialData hC).generatedPair_combInvariants,
    (initialData hC).generatedPair_src_isAdmissible,
    (initialData hC).generatedPair_tgt_isAdmissible⟩

end Schoenflies

end

