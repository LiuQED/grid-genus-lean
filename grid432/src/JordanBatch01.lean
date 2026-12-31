import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Combinatorics.Graph.Delete
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Order.Bornology
import Schoenflies.Curve
import Schoenflies.Graph.Walk
import Schoenflies.Plane
import Schoenflies.PolyPath
import Schoenflies.Square
import Schoenflies.UniformBound

-- Schoenflies.Accessible
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/


/-!
# Strongly accessible boundary points

A point `p` of the boundary of a region `D` is *strongly accessible* when an open disk
contained in `D` is tangent to the boundary at `p`. Ordinary accessibility (some arc in `D`
ending at `p`) is too weak for the iterative construction: what is wanted at `p` is a definite
wedge of straight segments running into `D`, which can then be shrunk to avoid any compact set
already built.

This module supplies that wedge. The tangent disk `B(q, r)` at `p` is turned into the open
cone `accessCone p v s` of points seen from `p` in a direction within 60 degrees of
`v = (q - p)/r` and at distance less than `s`; the content of Lemma 8.4 is that this cone lies
in the disk as soon as `s ≤ r`, and hence in `D`.

## Blueprint

* `Schoenflies.StronglyAccessible` — Definition 8.1 (strong accessibility).
* `Schoenflies.stronglyAccessible_of_isMinOn` — Lemma 8.2 (nearest points are strongly
  accessible).
* `Schoenflies.tangent_cone` — Lemma 8.4 (tangent-disk cone), in the literal form of the
  blueprint; `Schoenflies.accessCone_subset_ball` is the same estimate packaged as the
  inclusion of a truncated cone, which is the form the consumers use.
* `Schoenflies.exists_countable_dense_stronglyAccessible` — Proposition 8.5 (countable dense
  strong-access set).

Lemma 8.3 (density of strongly accessible points) is not formalized here: its proof runs
through `C = ∂D`, i.e. through the Jordan curve theorem, which is not yet available. Its role
is played by Proposition 8.5, which is stated with `C ⊆ closure D` as a hypothesis.
-/

open Metric Set

namespace Schoenflies

variable {C D E : Set Plane} {p q v w : Plane} {r s s' t : ℝ}

/-! ### Strong accessibility -/

/-- Definition 8.1 (strong accessibility). A point `p` is *strongly accessible* from `D` when
some open disk of positive radius contained in `D` is tangent to `p`, that is, has `p` on its
boundary circle. -/
def StronglyAccessible (D : Set Plane) (p : Plane) : Prop :=
  ∃ (q : Plane) (r : ℝ), 0 < r ∧ dist q p = r ∧ ball q r ⊆ D

theorem StronglyAccessible.mono (h : StronglyAccessible D p) (hDE : D ⊆ E) :
    StronglyAccessible E p := by
  obtain ⟨q, r, hr, hd, hball⟩ := h
  exact ⟨q, r, hr, hd, hball.trans hDE⟩

/-- The centre of a tangent disk is not the point of tangency. -/
theorem StronglyAccessible.exists_ne (h : StronglyAccessible D p) :
    ∃ q ∈ D, p ≠ q := by
  obtain ⟨q, r, hr, hd, hball⟩ := h
  refine ⟨q, hball (mem_ball_self hr), fun hpq => ?_⟩
  rw [← hpq, dist_self] at hd
  exact absurd hd.symm hr.ne'

/-- Lemma 8.2 (nearest points are strongly accessible). If `a ∈ C` is nearest to a point `q`
off `C`, then the ball of radius `dist q a` around `q` misses `C`; being connected it stays
inside the connected component of `q` in the complement of `C`, so any set `D` containing that
component contains a disk tangent to `C` at `a`.

The hypothesis is phrased as `connectedComponentIn Cᶜ q ⊆ D` rather than as `D` being that
component, so that it can be discharged by an inclusion when `D` is known only up to
containment. No closedness of `C` is needed. -/
theorem stronglyAccessible_of_isMinOn {a : Plane} (hq : q ∉ C) (ha : a ∈ C)
    (hmin : ∀ b ∈ C, dist q a ≤ dist q b) (hD : connectedComponentIn Cᶜ q ⊆ D) :
    StronglyAccessible D a := by
  have hpos : 0 < dist q a := dist_pos.2 fun h => hq (h ▸ ha)
  refine ⟨q, dist q a, hpos, rfl, ?_⟩
  -- Every point strictly nearer to `q` than `a` is off `C`, by minimality.
  have hball : ball q (dist q a) ⊆ Cᶜ := by
    intro z hz hzC
    rw [mem_ball, dist_comm] at hz
    exact absurd (hmin z hzC) (not_le.2 hz)
  -- A ball is connected, so it lies in the component of its centre.
  exact ((convex_ball q (dist q a)).isPreconnected.subset_connectedComponentIn
    (mem_ball_self hpos) hball).trans hD

/-! ### The cone of access directions -/

/-- The open cone of straight access segments at `p` around the unit direction `v`, truncated
at radius `s`: the points seen from `p` in a direction `w` with `⟪v, w⟫ > 1/2` and at distance
less than `s`. Writing the condition as `‖x - p‖ / 2 < ⟪v, x - p⟫` avoids normalizing `x - p`,
and makes the openness of the cone immediate. -/
def accessCone (p v : Plane) (s : ℝ) : Set Plane :=
  {x | ‖x - p‖ < s ∧ ‖x - p‖ / 2 < inner ℝ v (x - p)}

theorem mem_accessCone_iff {x : Plane} :
    x ∈ accessCone p v s ↔ ‖x - p‖ < s ∧ ‖x - p‖ / 2 < inner ℝ v (x - p) := Iff.rfl

theorem accessCone_subset_ball_self : accessCone p v s ⊆ ball p s := fun x hx => by
  rw [mem_ball, dist_eq_norm]; exact hx.1

/-- The apex is not in the cone: the cone is a set of *access* points, all distinct from `p`. -/
theorem notMem_accessCone : p ∉ accessCone p v s := by
  intro h
  have := h.2
  simp at this

theorem accessCone_mono (hs : s ≤ s') : accessCone p v s ⊆ accessCone p v s' :=
  fun _ hx => ⟨hx.1.trans_le hs, hx.2⟩

/-- The cone is open. -/
theorem isOpen_accessCone : IsOpen (accessCone p v s) := by
  have h1 : Continuous fun x : Plane => ‖x - p‖ := (continuous_id.sub continuous_const).norm
  have h2 : Continuous fun x : Plane => inner ℝ v (x - p) :=
    continuous_const.inner (continuous_id.sub continuous_const)
  rw [accessCone, setOf_and]
  exact (isOpen_lt h1 continuous_const).inter (isOpen_lt (h1.div_const 2) h2)

/-- Membership in the cone in the form used by the blueprint: a unit direction `w` making an
angle of less than 60 degrees with `v`, and a distance `t` below the truncation radius. -/
theorem mem_accessCone (hw : ‖w‖ = 1) (hcone : 1 / 2 < inner ℝ v w) (ht : 0 < t) (hts : t < s) :
    p + t • w ∈ accessCone p v s := by
  have hsub : p + t • w - p = t • w := by module
  have hnorm : ‖p + t • w - p‖ = t := by
    rw [hsub, norm_smul, hw, Real.norm_eq_abs, abs_of_pos ht, mul_one]
  refine ⟨by rw [hnorm]; exact hts, ?_⟩
  rw [hnorm, hsub, real_inner_smul_right]
  nlinarith

/-- The cone at `p` around the direction `v` is nonempty for every positive truncation radius:
the direction `v` itself is admissible. -/
theorem accessCone_nonempty (hv : ‖v‖ = 1) (hs : 0 < s) : (accessCone p v s).Nonempty := by
  refine ⟨p + (s / 2) • v, mem_accessCone hv ?_ (by linarith) (by linarith)⟩
  rw [real_inner_self_eq_norm_sq, hv]
  norm_num

/-- An open segment leaving `p` in an admissible direction lies in the cone. -/
theorem openSegment_subset_accessCone (hw : ‖w‖ = 1) (hcone : 1 / 2 < inner ℝ v w) (hs : 0 < s) :
    openSegment ℝ p (p + s • w) ⊆ accessCone p v s := by
  rintro x ⟨α, β, hα, hβ, hαβ, rfl⟩
  have hα' : α = 1 - β := by linarith
  subst hα'
  have hx : (1 - β) • p + β • (p + s • w) = p + (β * s) • w := by module
  rw [hx]
  exact mem_accessCone hw hcone (by positivity) (by nlinarith)

/-! ### The tangent-disk cone -/

/-- Lemma 8.4 (tangent-disk cone), in the form the construction uses. If the disk `B(q, r)` is
tangent at `p`, then the whole truncated cone around `v = (q - p)/r` of any radius `s ≤ r` lies
inside that disk.

The estimate behind it is the blueprint's: for `x` in the cone, with `d = ‖x - p‖`,
`‖x - q‖² = d² - 2⟪x - p, q - p⟫ + r² < d² - rd + r² = r² + d(d - r) < r²`. -/
theorem accessCone_subset_ball (hr : 0 < r) (hpq : ‖q - p‖ = r) (hs : s ≤ r) :
    accessCone p (r⁻¹ • (q - p)) s ⊆ ball q r := by
  rintro x ⟨hlt, hcone⟩
  set d := ‖x - p‖ with hd
  set I := inner ℝ (q - p) (x - p) with hI
  -- Clear the normalization: the cone condition is `r * d / 2 < ⟪q - p, x - p⟫`.
  rw [real_inner_smul_left] at hcone
  have hmul : r * (d / 2) < r * (r⁻¹ * I) := by
    exact mul_lt_mul_of_pos_left hcone hr
  have hcancel : r * (r⁻¹ * I) = I := by
    rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  rw [hcancel] at hmul
  -- The cone condition forces `x ≠ p`, since `I ≤ r * d` by Cauchy–Schwarz.
  have hcs : I ≤ r * d := by
    have := real_inner_le_norm (q - p) (x - p)
    rwa [hpq] at this
  have hd0 : 0 < d := by nlinarith [norm_nonneg (x - p)]
  have hdr : d < r := hlt.trans_le hs
  -- The estimate.
  have hxq : x - q = (x - p) - (q - p) := by module
  have key : ‖x - q‖ ^ 2 < r ^ 2 := by
    rw [hxq, norm_sub_sq_real, hpq, real_inner_comm]
    nlinarith
  rw [mem_ball, dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hr.le key

/-- Lemma 8.4 (tangent-disk cone), in the literal form of the blueprint: if `B(q, r)` is
tangent at `p`, `v = (q - p)/r`, and `w` is a unit vector with `⟪v, w⟫ > 1/2`, then the
straight ray from `p` in the direction `w` stays in the disk up to distance `r`. -/
theorem tangent_cone (hr : 0 < r) (hpq : ‖q - p‖ = r) (hw : ‖w‖ = 1)
    (hcone : 1 / 2 < inner ℝ (r⁻¹ • (q - p)) w) (ht : 0 < t) (htr : t < r) :
    p + t • w ∈ ball q r :=
  accessCone_subset_ball hr hpq le_rfl (mem_accessCone hw hcone ht htr)

/-- A strongly accessible point has a nonempty open cone of straight access segments into `D`,
and the cone may be truncated at any radius below the radius of the tangent disk — which is how
the construction makes it avoid a compact set already built. -/
theorem StronglyAccessible.exists_cone (h : StronglyAccessible D p) :
    ∃ v : Plane, ‖v‖ = 1 ∧ ∃ r > 0, ∀ s ≤ r, accessCone p v s ⊆ D := by
  obtain ⟨q, r, hr, hd, hball⟩ := h
  have hpq : ‖q - p‖ = r := by rw [← dist_eq_norm]; exact hd
  refine ⟨r⁻¹ • (q - p), ?_, r, hr, fun s hs => (accessCone_subset_ball hr hpq hs).trans hball⟩
  rw [norm_smul, hpq, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), inv_mul_cancel₀ hr.ne']

/-- A strongly accessible point is the endpoint of a straight access segment: the open segment
from `p` to the centre of the tangent disk lies in `D`. -/
theorem StronglyAccessible.openSegment_subset (h : StronglyAccessible D p) :
    ∃ z ∈ D, p ≠ z ∧ openSegment ℝ p z ⊆ D := by
  obtain ⟨q, r, hr, hd, hball⟩ := h
  refine ⟨q, hball (mem_ball_self hr), ?_, ?_⟩
  · intro hpq
    rw [← hpq, dist_self] at hd
    exact absurd hd.symm hr.ne'
  · rintro x ⟨α, β, hα, hβ, hαβ, rfl⟩
    have hα' : α = 1 - β := by linarith
    subst hα'
    refine hball ?_
    have hx : (1 - β) • p + β • q - q = (1 - β) • (p - q) := by module
    rw [mem_ball, dist_eq_norm, hx, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith),
      ← dist_eq_norm, dist_comm, hd]
    nlinarith

/-! ### A countable dense set of strongly accessible points -/

/-- Proposition 8.5 (countable dense strong-access set). For every rational point of `D` pick a
nearest point of `C`; the chosen points are countably many, all strongly accessible, and dense
in `C`, since a point of `C` is approximated by points of `D` and the nearest point of `C` to
such a `q` is at most `dist q p` from `q`, hence at most `2 * dist q p` from `p`.

The hypothesis `C ⊆ closure D` replaces the blueprint's appeal to `C = ∂D` (Theorem 6.1);
`hDmax` says `D` swallows the connected component in `Cᶜ` of each of its points, which holds
when `D` is such a component. -/
theorem exists_countable_dense_stronglyAccessible (hC : IsCompact C) (hCne : C.Nonempty)
    (hDopen : IsOpen D) (hDC : D ⊆ Cᶜ) (hDmax : ∀ q ∈ D, connectedComponentIn Cᶜ q ⊆ D)
    (hCD : C ⊆ closure D) :
    ∃ A ⊆ C, A.Countable ∧ (∀ a ∈ A, StronglyAccessible D a) ∧ C ⊆ closure A := by
  -- A countable dense subset of the plane, cut down to `D`.
  obtain ⟨S, hScount, hSdense⟩ := TopologicalSpace.exists_countable_dense Plane
  -- A nearest point of `C` to each point of the plane.
  have hnear : ∀ x : Plane, ∃ a, a ∈ C ∧ ∀ b ∈ C, dist x a ≤ dist x b := by
    intro x
    obtain ⟨a, haC, hmin⟩ :=
      hC.exists_isMinOn hCne (Continuous.continuousOn (continuous_const.dist continuous_id))
    exact ⟨a, haC, fun b hb => isMinOn_iff.1 hmin b hb⟩
  choose f hfC hfmin using hnear
  refine ⟨f '' (S ∩ D), ?_, (hScount.mono inter_subset_left).image f, ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact hfC x
  · rintro _ ⟨x, hx, rfl⟩
    exact stronglyAccessible_of_isMinOn (hDC hx.2) (hfC x) (hfmin x) (hDmax x hx.2)
  · -- Density.
    intro p hp
    rw [Metric.mem_closure_iff]
    intro ε hε
    -- A point of `D` within `ε/2` of `p` …
    obtain ⟨y, hyD, hy⟩ := Metric.mem_closure_iff.1 (hCD hp) (ε / 2) (by linarith)
    -- … and, `D` being open, a point of `S ∩ D` still within `ε/2` of `p`.
    obtain ⟨δ, hδ, hδD⟩ := Metric.isOpen_iff.1 hDopen y hyD
    obtain ⟨z, hzS, hz⟩ := hSdense.exists_dist_lt y (lt_min hδ (by linarith : 0 < ε / 2 - dist p y))
    have hzD : z ∈ D := hδD (by rw [mem_ball, dist_comm]; exact hz.trans_le (min_le_left _ _))
    have hpz : dist p z < ε / 2 := by
      have := (dist_triangle p y z).trans_lt
        (by linarith [hz.trans_le (min_le_right δ (ε / 2 - dist p y))] :
          dist p y + dist y z < ε / 2)
      exact this
    -- The chosen nearest point to `z` is at most `dist z p` from `z`.
    refine ⟨f z, ⟨z, ⟨hzS, hzD⟩, rfl⟩, ?_⟩
    have h1 : dist z (f z) ≤ dist z p := hfmin z p hp
    have h2 : dist p (f z) ≤ dist p z + dist z (f z) := dist_triangle _ _ _
    rw [dist_comm z p] at h1
    linarith

end Schoenflies

end

-- Schoenflies.Line
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/






/-!
# Lines in the plane

A line is the range of the parametrization `t ↦ lineMap a b t = a + t • (b - a)` through two
points. Taking the *range of the parametrization* as the definition, rather than
`affineSpan ℝ {a, b}`, is deliberate: every proof below transports a subset of the line to a
subset of `ℝ` and back, so the parametrization has to be available at once. `line_eq_affineSpan`
records that the two descriptions agree, for a consumer that meets a line as a span.

The transport is a homeomorphism, but it is never bundled as one. Instead the inverse
`lineCoord a b x = ⟪x - a, b - a⟫ / ‖b - a‖²` is defined on the whole plane, is continuous
there, and is a two-sided inverse of the parametrization on the line (`lineCoord_lineMap`,
`lineMap_lineCoord`). Pushing a subset of the line forward along `lineCoord` and pulling it back
along `lineMap` is all that the arguments below need, and no subspace topology ever appears.

The two facts Appendix C item 1 asks for:

* a nondegenerate compact connected subset of a line is a closed segment;
* a component of the intersection of a line with a bounded open set is a bounded open segment,
  whose closure is a closed segment with endpoints in the *frontier* of the open set.

The second is what manufactures crosscuts — the blueprint uses it twice in the proof of the
`K₃,₃`-subdivision corollary ("the closure `E` of the component of `ℓ ∩ F` containing `y` is a
crosscut of `F`") — so its endpoint conclusion is stated as membership in `frontier U`, and not
merely in `closure U`.

## Blueprint

* `Plane.line`, `Plane.lineCoord` — Appendix C, item 1 (lines and their parametrization).
* `Plane.exists_segment_eq_of_isCompact_isConnected`,
  `Plane.exists_segment_eq_of_not_subsingleton` — Appendix C, item 1: a nondegenerate compact
  connected subset of a line is a closed segment.
* `Plane.exists_openSegment_eq_connectedComponentIn` — Appendix C, item 1: a component of the
  intersection of a line with a bounded open set is an open segment whose closure is a closed
  segment with endpoints in the frontier of the open set.
* `Plane.eqOn_line_of_fixed` — Appendix C, item 1: an affine map fixing two points of a line
  fixes that line pointwise.
* `Plane.affineMap_ext_of_affineIndependent` — Appendix C, item 1: an affine map of the plane is
  determined by its values at three affinely independent points.

`exists_Ioo_eq_connectedComponentIn` is the one-dimensional core: a component of a bounded open
subset of `ℝ` is an open interval whose endpoints are outside the set.
-/

open Bornology Metric Set

namespace Schoenflies

/-! ### The real line

A component of a bounded open subset of `ℝ` is a bounded open interval whose endpoints are
missing from the set. Everything the plane statement says about a component of `ℓ ∩ U` is this
fact transported along the parametrization. -/

/-- A connected component of a bounded open subset of `ℝ` is an open interval `Ioo t₀ t₁` with
`t₀ < t₁`, and neither endpoint belongs to the set. -/
theorem exists_Ioo_eq_connectedComponentIn {T : Set ℝ} (hopen : IsOpen T) (hbdd : IsBounded T)
    {s : ℝ} (hs : s ∈ T) :
    ∃ t₀ t₁ : ℝ, t₀ < t₁ ∧ connectedComponentIn T s = Ioo t₀ t₁ ∧ t₀ ∉ T ∧ t₁ ∉ T := by
  set J := connectedComponentIn T s with hJdef
  have hJsub : J ⊆ T := connectedComponentIn_subset T s
  have hJs : s ∈ J := mem_connectedComponentIn hs
  have hJopen : IsOpen J := hopen.connectedComponentIn
  have hJord : J.OrdConnected :=
    (isPreconnected_connectedComponentIn (F := T) (x := s)).ordConnected
  have hbb : BddBelow J := (hbdd.subset hJsub).bddBelow
  have hba : BddAbove J := (hbdd.subset hJsub).bddAbove
  have hne : J.Nonempty := ⟨s, hJs⟩
  -- Openness keeps `J` clear of its own infimum and supremum.
  have hout : ∀ x ∈ J, sInf J < x ∧ x < sSup J := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hJopen x hx
    have hlo : x - ε / 2 ∈ J := by
      refine hball ?_
      rw [mem_ball, Real.dist_eq, abs_of_nonpos (by linarith)]
      linarith
    have hhi : x + ε / 2 ∈ J := by
      refine hball ?_
      rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
    exact ⟨lt_of_le_of_lt (csInf_le hbb hlo) (by linarith),
      lt_of_lt_of_le (by linarith : x < x + ε / 2) (le_csSup hba hhi)⟩
  -- Order-connectedness fills the interval in.
  have hIoo : Ioo (sInf J) (sSup J) ⊆ J := by
    intro x hx
    obtain ⟨u, hu, hux⟩ := exists_lt_of_csInf_lt hne hx.1
    obtain ⟨v, hv, hxv⟩ := exists_lt_of_lt_csSup hne hx.2
    exact hJord.out hu hv ⟨hux.le, hxv.le⟩
  have hlt : sInf J < sSup J := (hout s hJs).1.trans (hout s hJs).2
  refine ⟨sInf J, sSup J, hlt, subset_antisymm (fun x hx => hout x hx) hIoo, ?_, ?_⟩
  · -- Were the left endpoint in `T`, the half-open interval would be a larger connected subset.
    intro hmem
    have hsub : Ico (sInf J) (sSup J) ⊆ T := by
      intro x hx
      rcases eq_or_lt_of_le hx.1 with h | h
      · rw [← h]; exact hmem
      · exact hJsub (hIoo ⟨h, hx.2⟩)
    have h2 := (isPreconnected_Ico (a := sInf J) (b := sSup J)).subset_connectedComponentIn
      (show s ∈ Ico (sInf J) (sSup J) from ⟨(hout s hJs).1.le, (hout s hJs).2⟩) hsub
    exact absurd (hout _ (h2 ⟨le_rfl, hlt⟩)).1 (lt_irrefl _)
  · intro hmem
    have hsub : Ioc (sInf J) (sSup J) ⊆ T := by
      intro x hx
      rcases eq_or_lt_of_le hx.2 with h | h
      · rw [h]; exact hmem
      · exact hJsub (hIoo ⟨hx.1, h⟩)
    have h2 := (isPreconnected_Ioc (a := sInf J) (b := sSup J)).subset_connectedComponentIn
      (show s ∈ Ioc (sInf J) (sSup J) from ⟨(hout s hJs).1, (hout s hJs).2.le⟩) hsub
    exact absurd (hout _ (h2 ⟨hlt, le_rfl⟩)).2 (lt_irrefl _)

namespace Plane

variable {a b x y : Plane} {S U : Set Plane}

/-! ### Lines and their parametrization -/

/-- The line through `a` and `b`: the range of the parametrization `t ↦ a + t • (b - a)`.
For `a = b` this degenerates to the single point `{a}`; the lemmas that need a genuine line take
`a ≠ b` as a hypothesis. -/
def line (a b : Plane) : Set Plane := Set.range (AffineMap.lineMap a b : ℝ → Plane)

/-- The coordinate of a point on the line through `a` and `b`: the inverse of the
parametrization. It is defined on the whole plane — off the line it returns the parameter of the
orthogonal projection, which is harmless and buys continuity everywhere. -/
noncomputable def lineCoord (a b x : Plane) : ℝ := inner ℝ (x - a) (b - a) / ‖b - a‖ ^ 2

theorem mem_line_iff : x ∈ line a b ↔ ∃ t : ℝ, AffineMap.lineMap a b t = x := Iff.rfl

theorem lineMap_mem_line (a b : Plane) (t : ℝ) : AffineMap.lineMap a b t ∈ line a b :=
  mem_range_self t

@[simp] theorem left_mem_line (a b : Plane) : a ∈ line a b :=
  ⟨0, AffineMap.lineMap_apply_zero a b⟩

@[simp] theorem right_mem_line (a b : Plane) : b ∈ line a b :=
  ⟨1, AffineMap.lineMap_apply_one a b⟩

/-- The range of the parametrization is the affine span of the two points. -/
theorem line_eq_affineSpan (a b : Plane) :
    line a b = (affineSpan ℝ ({a, b} : Set Plane) : Set Plane) := by
  ext x
  rw [mem_line_iff, SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]

theorem continuous_lineCoord (a b : Plane) : Continuous (lineCoord a b) := by
  unfold lineCoord
  fun_prop

/-- `lineCoord` inverts the parametrization on the left. -/
@[simp] theorem lineCoord_lineMap (hab : a ≠ b) (t : ℝ) :
    lineCoord a b (AffineMap.lineMap a b t) = t := by
  have hne : ‖b - a‖ ≠ 0 := by
    simp only [ne_eq, norm_eq_zero, sub_eq_zero]
    exact fun h => hab h.symm
  have hsub : (AffineMap.lineMap a b t : Plane) - a = t • (b - a) := by
    rw [AffineMap.lineMap_apply_module']
    abel
  rw [lineCoord, hsub, real_inner_smul_left, real_inner_self_eq_norm_sq]
  field_simp

/-- `lineCoord` inverts the parametrization on the right, on the line. This needs no
nondegeneracy hypothesis: for `a = b` both sides are `a`. -/
theorem lineMap_lineCoord (hx : x ∈ line a b) :
    AffineMap.lineMap a b (lineCoord a b x) = x := by
  obtain ⟨t, rfl⟩ := hx
  rcases eq_or_ne a b with rfl | hab
  · simp
  · rw [lineCoord_lineMap hab]

theorem lineMap_injective (hab : a ≠ b) :
    Function.Injective (AffineMap.lineMap a b : ℝ → Plane) :=
  Function.LeftInverse.injective (g := lineCoord a b) (lineCoord_lineMap hab)

/-- A line is closed: it is the set where the parametrization undoes the coordinate. -/
theorem isClosed_line (a b : Plane) : IsClosed (line a b) := by
  have hchar : line a b = {x : Plane | AffineMap.lineMap a b (lineCoord a b x) = x} :=
    Set.ext fun x => ⟨fun hx => lineMap_lineCoord hx, fun hx => hx ▸ lineMap_mem_line a b _⟩
  rw [hchar]
  exact isClosed_eq (AffineMap.lineMap_continuous.comp (continuous_lineCoord a b)) continuous_id

/-- The angle-free membership test: `x` lies on the line through `a ≠ b` exactly when the
orientation form kills the two directions. -/
theorem mem_line_iff_det_eq_zero (hab : a ≠ b) :
    x ∈ line a b ↔ det (b - a) (x - a) = 0 := by
  have hu : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  rw [det_eq_zero_iff_smul _ _ hu, mem_line_iff]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, by rw [AffineMap.lineMap_apply_module']; abel⟩
  · rintro ⟨r, hr⟩
    exact ⟨r, by rw [AffineMap.lineMap_apply_module', ← hr]; abel⟩

/-! ### A compact connected subset of a line is a segment -/

/-- Appendix C, item 1. A nonempty compact connected subset of a line is a closed segment, whose
endpoints belong to the set. -/
theorem exists_segment_eq_of_isCompact_isConnected (hS : S ⊆ line a b) (hcompact : IsCompact S)
    (hconn : IsConnected S) :
    ∃ p q : Plane, p ∈ S ∧ q ∈ S ∧ S = segment ℝ p q := by
  -- Push `S` down to `ℝ`; there it is a nonempty compact connected set, hence a closed interval.
  set T : Set ℝ := lineCoord a b '' S with hTdef
  have hTcompact : IsCompact T := hcompact.image (continuous_lineCoord a b)
  have hTconn : IsConnected T := hconn.image _ (continuous_lineCoord a b).continuousOn
  obtain ⟨t₀, t₁, hT⟩ : ∃ t₀ t₁, T = Icc t₀ t₁ :=
    ⟨_, _, eq_Icc_of_connected_compact hTconn hTcompact⟩
  have hle : t₀ ≤ t₁ := by
    rw [hT] at hTconn
    exact nonempty_Icc.1 hTconn.nonempty
  -- Carrying `T` back up recovers `S`, because the two maps are mutually inverse on the line.
  have himage : (AffineMap.lineMap a b : ℝ → Plane) '' T = S := by
    rw [hTdef, image_image]
    exact (image_congr fun z hz => lineMap_lineCoord (hS hz)).trans (image_id S)
  have hmem : ∀ t ∈ T, (AffineMap.lineMap a b t : Plane) ∈ S := fun t ht => himage ▸ ⟨t, ht, rfl⟩
  refine ⟨AffineMap.lineMap a b t₀, AffineMap.lineMap a b t₁,
    hmem _ (hT ▸ left_mem_Icc.2 hle), hmem _ (hT ▸ right_mem_Icc.2 hle), ?_⟩
  rw [← himage, hT, ← segment_eq_Icc hle, image_segment]

/-- Appendix C, item 1, in the form the blueprint states it: a *nondegenerate* compact connected
subset of a line is a closed segment with distinct endpoints. -/
theorem exists_segment_eq_of_not_subsingleton (hS : S ⊆ line a b) (hcompact : IsCompact S)
    (hconn : IsConnected S) (hnontriv : ¬ S.Subsingleton) :
    ∃ p q : Plane, p ≠ q ∧ p ∈ S ∧ q ∈ S ∧ S = segment ℝ p q := by
  obtain ⟨p, q, hp, hq, hSeq⟩ := exists_segment_eq_of_isCompact_isConnected hS hcompact hconn
  refine ⟨p, q, ?_, hp, hq, hSeq⟩
  rintro rfl
  rw [segment_same] at hSeq
  exact hnontriv (hSeq ▸ subsingleton_singleton)

/-! ### A component of a line inside a bounded open set -/

/-- Appendix C, item 1. A connected component of the intersection of a line with a bounded open
set `U` is an open segment of the line; its closure is the closed segment on the same two
distinct endpoints, and both endpoints lie in the frontier of `U`.

This is the crosscut factory: the closed segment meets `U` in exactly the component, and touches
`∂U` exactly at its two ends. -/
theorem exists_openSegment_eq_connectedComponentIn (hab : a ≠ b) (hU : IsOpen U)
    (hbdd : IsBounded U) (hy : y ∈ line a b ∩ U) :
    ∃ p q : Plane, p ≠ q ∧ p ∈ line a b ∧ q ∈ line a b ∧
      connectedComponentIn (line a b ∩ U) y = openSegment ℝ p q ∧
      closure (connectedComponentIn (line a b ∩ U) y) = segment ℝ p q ∧
      p ∈ frontier U ∧ q ∈ frontier U := by
  set f : ℝ → Plane := (AffineMap.lineMap a b : ℝ → Plane) with hfdef
  -- Pull `U` back to the parameter line. It stays open, and stays bounded because the
  -- parametrization scales all distances by the fixed positive factor `dist a b`.
  set T : Set ℝ := f ⁻¹' U with hTdef
  have hTopen : IsOpen T := hU.preimage AffineMap.lineMap_continuous
  have hTbdd : IsBounded T := by
    have hpos : 0 < dist a b := dist_pos.2 hab
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.1 hbdd
    refine Metric.isBounded_iff.2 ⟨C / dist a b, fun s hs t ht => ?_⟩
    have h1 : dist s t * dist a b ≤ C := by
      have h2 := hC hs ht
      rwa [hfdef, dist_lineMap_lineMap] at h2
    exact (le_div_iff₀ hpos).2 h1
  set s : ℝ := lineCoord a b y with hsdef
  have hfs : f s = y := lineMap_lineCoord hy.1
  have hsT : s ∈ T := by rw [hTdef, mem_preimage, hfs]; exact hy.2
  obtain ⟨t₀, t₁, hlt, hJ, hn0, hn1⟩ := exists_Ioo_eq_connectedComponentIn hTopen hTbdd hsT
  have hIooT : Ioo t₀ t₁ ⊆ T := hJ ▸ connectedComponentIn_subset T s
  have hsIoo : s ∈ Ioo t₀ t₁ := hJ ▸ mem_connectedComponentIn hsT
  -- The component upstairs is the image of the component downstairs.
  have hC : connectedComponentIn (line a b ∩ U) y = f '' Ioo t₀ t₁ := by
    refine subset_antisymm (fun z hz => ?_) ?_
    · -- The coordinates of the component form a connected subset of `T` through `s`.
      have hzmem : z ∈ line a b ∩ U := connectedComponentIn_subset _ _ hz
      have hsubT : lineCoord a b '' connectedComponentIn (line a b ∩ U) y ⊆ T := by
        rintro _ ⟨w, hw, rfl⟩
        have hwmem : w ∈ line a b ∩ U := connectedComponentIn_subset _ _ hw
        rw [hTdef, mem_preimage, hfdef, lineMap_lineCoord hwmem.1]
        exact hwmem.2
      have hpre : IsPreconnected (lineCoord a b '' connectedComponentIn (line a b ∩ U) y) :=
        isPreconnected_connectedComponentIn.image _ (continuous_lineCoord a b).continuousOn
      have hsub := hpre.subset_connectedComponentIn ⟨y, mem_connectedComponentIn hy, hsdef.symm⟩
        hsubT
      rw [hJ] at hsub
      exact ⟨lineCoord a b z, hsub ⟨z, hz, rfl⟩, lineMap_lineCoord hzmem.1⟩
    · -- Conversely the image of `Ioo t₀ t₁` is a connected subset of `line a b ∩ U` through `y`.
      refine (isPreconnected_Ioo.image f
        AffineMap.lineMap_continuous.continuousOn).subset_connectedComponentIn ⟨s, hsIoo, hfs⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨lineMap_mem_line a b t, hIooT ht⟩
  -- An open interval of parameters is an open segment of the line.
  have himg : f '' Ioo t₀ t₁ = openSegment ℝ (f t₀) (f t₁) := by
    rw [← openSegment_eq_Ioo hlt, hfdef, image_openSegment]
  have hclos : closure (connectedComponentIn (line a b ∩ U) y) = segment ℝ (f t₀) (f t₁) := by
    rw [hC, himg, closure_openSegment]
  -- Each endpoint is in the closure of the component, hence in `closure U`, but not in `U`.
  have hsubclos : closure (connectedComponentIn (line a b ∩ U) y) ⊆ closure U :=
    closure_mono fun z hz => (connectedComponentIn_subset _ _ hz).2
  have hfrontier : ∀ t : ℝ, t ∉ T → f t ∈ segment ℝ (f t₀) (f t₁) → f t ∈ frontier U := by
    intro t ht hseg
    rw [hU.frontier_eq]
    exact ⟨hsubclos (by rw [hclos]; exact hseg), fun h => ht h⟩
  exact ⟨f t₀, f t₁, fun h => hlt.ne (lineMap_injective hab h),
    lineMap_mem_line a b t₀, lineMap_mem_line a b t₁, by rw [hC, himg], hclos,
    hfrontier t₀ hn0 (left_mem_segment ℝ _ _), hfrontier t₁ hn1 (right_mem_segment ℝ _ _)⟩

/-! ### Affine maps -/

/-- Appendix C, item 1. An affine map fixing two points fixes their line pointwise. -/
theorem eqOn_line_of_fixed (F : Plane →ᵃ[ℝ] Plane) (ha : F a = a) (hb : F b = b) :
    EqOn F id (line a b) := by
  rintro _ ⟨t, rfl⟩
  rw [id, F.apply_lineMap, ha, hb]

/-- Appendix C, item 1. An affine map of the plane is determined by its values at three affinely
independent points. -/
theorem affineMap_ext_of_affineIndependent {p : Fin 3 → Plane} (hp : AffineIndependent ℝ p)
    (F G : Plane →ᵃ[ℝ] Plane) (h : ∀ i, F (p i) = G (p i)) : F = G := by
  refine AffineMap.ext_on (s := Set.range p) ?_ ?_
  · rw [hp.affineSpan_eq_top_iff_card_eq_finrank_add_one]
    simp
  · rintro _ ⟨i, rfl⟩
    exact h i

end Plane

end Schoenflies

end

-- Schoenflies.Graph.TwoConnected
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/




/-!
# Vertex deletion and 2-connectivity

Deleting a vertex from Mathlib's multigraph `Graph α β`, and the blueprint's notion of a
2-connected graph.

## Vertex deletion is Mathlib's

Mathlib already has it: `Graph.deleteVerts G X = G.induce (V(G) \ X)`, in
`Mathlib/Combinatorics/Graph/Delete.lean`, with `V(G.deleteVerts X) = V(G) \ X` and
`E(G.deleteVerts X) = {e | ∃ x y, G.IsLink e x y ∧ x ∉ X ∧ y ∉ X}` — an edge with an end in
`X` is gone, which is exactly what is wanted. Nothing here redefines it; `G.deleteVerts {x}`
is the deletion of one vertex, and what this file adds is the transfer of *walks* across it,
which Mathlib has no notion of.

Two of those transfers are the whole story, and both are corollaries of `Graph.IsWalk.anti`:

* `Graph.IsWalk.deleteVerts_singleton` — a walk that never visits `x` is a walk of `G - x`.
  The edges of such a walk automatically survive, because the ends of an edge of a walk are
  vertices the walk visits.
* `Graph.IsWalk.notMem_of_inc_of_deleteVerts` — a walk **in** `G - x` cannot have used an
  edge at `x`; there are none left to use. This is how an argument that routes around a
  vertex ends up avoiding a named edge, and it is what makes `Graph.IsTwoConnected.no_bridge`
  short.

Deleting a vertex the graph does not have changes nothing — `G.deleteVerts {x} = G` on the
nose (`Graph.deleteVerts_singleton_eq_self`), since `V(G) \ {x} = V(G)`. That equation is
what makes the union lemma's hard case disappear.

## At least three vertices

The counting clause of 2-connectivity is carried by `Graph.HasThreeVertices`, "three pairwise
distinct vertices", rather than by `3 ≤ V(G).ncard`. The two agree on a finite graph, but the
existential form is **monotone with no finiteness hypothesis** (`Graph.HasThreeVertices.mono`),
and monotonicity is precisely what `Graph.IsTwoConnected.union` needs: the union of two graphs
is not known to be finite at the point where its third vertex is produced. `Set.ncard` is `0`
on an infinite set, so `3 ≤ V(G).ncard` would additionally make every infinite graph fail to
be 2-connected, which is not the intent of the convention.

What consumers actually use is never the clause itself but `Graph.HasThreeVertices.exists_ne_ne`
— any two vertices leave a third over. `Graph.hasThreeVertices_iff_ncard` is the bridge back to
the count, for a consumer that has one.

## The convention, verbatim, and what it costs

`Graph.IsTwoConnected` is the blueprint's definition word for word (§"Plane graphs and the
utility graph"): at least three vertices, connected, and still connected after any one vertex
is deleted. Two consequences the blueprint calls out are recorded here as theorems rather
than as prose:

* the one-edge graph is **not** 2-connected, and
* a two-vertex cycle — two parallel edges — is a cycle without being 2-connected.

Both are instances of `Graph.not_isTwoConnected_banana`: `Graph.banana u v F` has only the two
vertices `u` and `v` whatever `F` is, so it fails the counting clause. Two-vertex cycles do
occur in the development, as face boundaries inside a larger 2-connected graph, and this is
the theorem that says they are not themselves 2-connected. (No cycle is *named* here: this
file must not depend on the cycle module.)

## Union

Mathlib's `Mathlib/Combinatorics/Graph/Lattice.lean` provides only the *infimum* of two
graphs — there is no union in this version of Mathlib — so `Graph.union` is defined here. On
an edge belonging to both graphs, `G`'s ends win:

```
(G.union H).IsLink e x y ↔ G.IsLink e x y ∨ (e ∉ E(G) ∧ H.IsLink e x y)
```

which makes the definition total. It has to be resolved somehow: two graphs may disagree
about the ends of a shared edge name, and then no graph has both as subgraphs. When the two
graphs are `Graph.Compatible` — in particular when both are subgraphs of one graph, via
`Graph.Compatible.of_le_le`, which is the only way the plane layer forms unions — the
disjunction collapses to the naive one (`Graph.Compatible.union_isLink`) and both graphs are
subgraphs of the union.

## Blueprint

* `Graph.IsTwoConnected` — the definition in §"Plane graphs and the utility graph": "a finite
  graph is *2-connected* if it has at least three vertices, is connected, and remains
  connected after deletion of any one vertex".
* `Graph.IsTwoConnected.no_cut_vertex` — "with this convention a 2-connected graph has no cut
  vertex".
* `Graph.not_isTwoConnected_banana` — "the one-edge graph is not 2-connected", and the same
  computation for the two-vertex cycle of the next paragraph.
* `Graph.IsTwoConnected.no_bridge` — "A 2-connected graph has no bridge", the step of
  `lem:subdivision-ear-preserve` (a) that the ear decomposition runs on. Stated as "deleting
  the edge leaves its ends connected", which is the form `lem:cycle-criterion` consumes; the
  cycle itself is built elsewhere.
* `Graph.IsTwoConnected.union` — `lem:union-two-connected`, "if two finite 2-connected graphs
  have at least two vertices in common, their union is 2-connected".
-/

open Set

variable {α β : Type*} {G H K G₁ G₂ : Graph α β} {a b s t u v w x y z : α} {e f : β}
  {W : List β} {X : Set α} {F : Set β}

namespace Graph

/-! ### Deleting one vertex -/

theorem mem_deleteVerts_singleton : y ∈ V(G.deleteVerts {x}) ↔ y ∈ V(G) ∧ y ≠ x := by
  simp

theorem mem_deleteVerts_singleton_of_ne (hy : y ∈ V(G)) (hyx : y ≠ x) :
    y ∈ V(G.deleteVerts {x}) :=
  mem_deleteVerts_singleton.2 ⟨hy, hyx⟩

/-- Deleting a vertex the graph does not have leaves the graph alone — on the nose, not merely
up to isomorphism, because `V(G) \ {x}` is literally `V(G)`. -/
theorem deleteVerts_singleton_eq_self (hx : x ∉ V(G)) : G.deleteVerts {x} = G := by
  rw [deleteVerts, sdiff_singleton_eq_self hx, induce_vertexSet]

/-- Deleting the same vertices from both sides of an inclusion keeps it. -/
theorem deleteVerts_mono (h : G ≤ H) (X : Set α) : G.deleteVerts X ≤ H.deleteVerts X where
  vertexSet_mono := by
    simp only [vertexSet_deleteVerts]
    exact sdiff_subset_sdiff_left h.vertexSet_mono
  isLink_mono e x y hl := by
    rw [deleteVerts_isLink] at hl ⊢
    exact ⟨h.isLink_mono hl.1, hl.2.1, hl.2.2⟩

/-! ### Walks across a vertex deletion -/

/-- **A walk that never visits `x` survives the deletion of `x`.** Its edges need no separate
argument: the two ends of an edge the walk takes are vertices the walk visits. -/
theorem IsWalk.deleteVerts_singleton (h : G.IsWalk u W v) (hx : x ∉ G.walkVertices u W) :
    (G.deleteVerts {x}).IsWalk u W v := by
  have hux : u ≠ x := fun hh ↦ hx (hh ▸ mem_walkVertices_self)
  refine h.anti deleteVerts_le (mem_deleteVerts_singleton_of_ne h.left_mem hux) fun g hg ↦ ?_
  obtain ⟨c, d, hcd⟩ := exists_isLink_of_mem_edgeSet (h.edge_mem hg)
  have hc : c ≠ x := fun hh ↦ hx (hh ▸ mem_walkVertices_of_mem_covered ⟨g, hg, hcd.inc_left⟩)
  have hd : d ≠ x := fun hh ↦ hx (hh ▸ mem_walkVertices_of_mem_covered ⟨g, hg, hcd.inc_right⟩)
  rw [edgeSet_deleteVerts]
  exact ⟨c, d, hcd, by simpa using hc, by simpa using hd⟩

/-- **A walk in `G - x` never takes an edge at `x`** — there are none left to take. -/
theorem IsWalk.notMem_of_inc_of_deleteVerts (h : (G.deleteVerts {x}).IsWalk u W v)
    (hx : G.Inc e x) : e ∉ W := by
  intro he
  have hmem := h.edge_mem he
  rw [edgeSet_deleteVerts] at hmem
  obtain ⟨c, d, hcd, hc, hd⟩ := hmem
  obtain ⟨y, hy⟩ := hx
  rcases hy.left_eq_or_eq hcd with rfl | rfl
  exacts [hc rfl, hd rfl]

/-- The bridge between the two deletions: a walk that routes around a vertex `x` cannot have
used an edge incident to `x`, so it is still there after that edge is deleted. -/
theorem Reaches.deleteEdges_of_deleteVerts (h : (G.deleteVerts {x}).Reaches u v)
    (hx : G.Inc e x) : (G.deleteEdges {e}).Reaches u v := by
  obtain ⟨P, hP⟩ := h
  have he : e ∉ P := hP.notMem_of_inc_of_deleteVerts hx
  exact ⟨P, (hP.mono deleteVerts_le).deleteEdges fun g hg hgF ↦ he (mem_singleton_iff.1 hgF ▸ hg)⟩

/-- Connectedness is unharmed by deleting a vertex the graph does not have. -/
theorem Connected.deleteVerts_singleton_of_notMem (h : G.Connected) (hx : x ∉ V(G)) :
    (G.deleteVerts {x}).Connected := by
  rwa [deleteVerts_singleton_eq_self hx]

/-! ### Cut vertices -/

/-- A vertex whose deletion disconnects the graph. -/
def IsCutVertex (G : Graph α β) (x : α) : Prop :=
  x ∈ V(G) ∧ ¬ (G.deleteVerts {x}).Connected

/-! ### At least three vertices -/

/-- The graph has three pairwise distinct vertices. Stated existentially rather than as
`3 ≤ V(G).ncard` so that it is monotone with no finiteness hypothesis. -/
def HasThreeVertices (G : Graph α β) : Prop :=
  ∃ a ∈ V(G), ∃ b ∈ V(G), ∃ c ∈ V(G), a ≠ b ∧ a ≠ c ∧ b ≠ c

/-- On a graph with finitely many vertices the clause is the count it is named for. Kept so
that a consumer holding a cardinality is not stranded; nothing in this file uses it. -/
theorem hasThreeVertices_iff_ncard (hV : V(G).Finite) : G.HasThreeVertices ↔ 3 ≤ V(G).ncard :=
  (Set.two_lt_ncard hV).symm

theorem HasThreeVertices.mono (h : G.HasThreeVertices) (hV : V(G) ⊆ V(H)) :
    H.HasThreeVertices := by
  obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := h
  exact ⟨p, hV hp, q, hV hq, r, hV hr, hpq, hpr, hqr⟩

/-- **Any two vertices leave a third over.** This, and not the counting clause itself, is what
every consumer of 2-connectivity uses; the two named vertices need not even be vertices of the
graph. -/
theorem HasThreeVertices.exists_ne_ne (h : G.HasThreeVertices) (u v : α) :
    ∃ w ∈ V(G), w ≠ u ∧ w ≠ v := by
  obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := h
  by_contra hcon
  push Not at hcon
  -- Every vertex is `u` or `v`, so the three distinct ones cannot all fit.
  have key : ∀ z ∈ V(G), z = u ∨ z = v := fun z hz ↦ (em (z = u)).imp id (hcon z hz)
  rcases key p hp with rfl | rfl <;> rcases key q hq with rfl | rfl <;>
    rcases key r hr with rfl | rfl <;> simp_all

/-! ### Two-connectivity -/

/-- **The blueprint's convention, verbatim**: at least three vertices, connected, and still
connected after any one vertex is deleted. -/
structure IsTwoConnected (G : Graph α β) : Prop where
  /-- The graph has at least three vertices. -/
  hasThreeVertices : G.HasThreeVertices
  /-- The graph is connected. -/
  connected : G.Connected
  /-- Deleting any one vertex leaves it connected. -/
  deleteVerts_connected : ∀ ⦃x⦄, x ∈ V(G) → (G.deleteVerts {x}).Connected

/-- The deletion clause with its hypothesis dropped: deleting a vertex the graph does not have
changes nothing, so no consumer has to check membership first. -/
theorem IsTwoConnected.deleteVerts_connected' (h : G.IsTwoConnected) (x : α) :
    (G.deleteVerts {x}).Connected := by
  by_cases hx : x ∈ V(G)
  · exact h.deleteVerts_connected hx
  · exact h.connected.deleteVerts_singleton_of_notMem hx

/-- With this convention a 2-connected graph has no cut vertex. -/
theorem IsTwoConnected.no_cut_vertex (h : G.IsTwoConnected) (x : α) : ¬ G.IsCutVertex x :=
  fun hcut ↦ hcut.2 (h.deleteVerts_connected hcut.1)

/-- **A graph on two vertices is never 2-connected**, whatever edges it carries. Two
consequences of the convention at once: the one-edge graph is not 2-connected, and a
two-vertex cycle — two parallel edges, `F` a pair — is a cycle without being 2-connected.
Such cycles do occur in the development, as face boundaries inside a larger 2-connected
graph. -/
theorem not_isTwoConnected_banana (u v : α) (F : Set β) : ¬ (banana u v F).IsTwoConnected := by
  intro h
  obtain ⟨w, hw, hwu, hwv⟩ := h.hasThreeVertices.exists_ne_ne u v
  -- `V(banana u v F)` is `{u, v}` by definition.
  rcases (hw : w ∈ ({u, v} : Set α)) with rfl | rfl
  exacts [hwu rfl, hwv rfl]

/-- **A 2-connected graph has no bridge**, in the form "deleting an edge leaves its two ends
connected" — the hypothesis of the cycle criterion.

The blueprint's proof names the two components of `G - e` and finds a vertex of one of them
other than its endpoint. This proof routes around instead, and never mentions a component: a
third vertex `w` exists; the graph without `v` still joins `u` to `w`, and the graph without
`u` still joins `w` to `v`; and a walk that survives a vertex deletion cannot have used an
edge there, so neither walk used `e`. A loop needs no argument at all. -/
theorem IsTwoConnected.no_bridge (h : G.IsTwoConnected) (hl : G.IsLink e u v) :
    (G.deleteEdges {e}).Reaches u v := by
  rcases eq_or_ne u v with rfl | huv
  · exact Reaches.refl (by simpa using hl.left_mem)
  obtain ⟨w, hw, hwu, hwv⟩ := h.hasThreeVertices.exists_ne_ne u v
  have h₁ : (G.deleteVerts {v}).Reaches u w :=
    (h.deleteVerts_connected' v).reaches (mem_deleteVerts_singleton_of_ne hl.left_mem huv)
      (mem_deleteVerts_singleton_of_ne hw hwv)
  have h₂ : (G.deleteVerts {u}).Reaches w v :=
    (h.deleteVerts_connected' u).reaches (mem_deleteVerts_singleton_of_ne hw hwu)
      (mem_deleteVerts_singleton_of_ne hl.right_mem (Ne.symm huv))
  exact (h₁.deleteEdges_of_deleteVerts hl.inc_right).trans
    (h₂.deleteEdges_of_deleteVerts hl.inc_left)

/-! ### The union of two graphs -/

/-- The union of two graphs. On an edge belonging to both, `G`'s ends win — a resolution is
needed, since two graphs may disagree about the ends of a shared edge name; for
`Graph.Compatible` graphs, which is the only case the development forms, the disjunction
collapses to the naive one. -/
protected def union (G H : Graph α β) : Graph α β where
  vertexSet := V(G) ∪ V(H)
  edgeSet := E(G) ∪ E(H)
  IsLink e x y := G.IsLink e x y ∨ (e ∉ E(G) ∧ H.IsLink e x y)
  isLink_symm e _ :=
    { symm := by
        rintro x y (hxy | ⟨he, hxy⟩)
        exacts [Or.inl hxy.symm, Or.inr ⟨he, hxy.symm⟩] }
  eq_or_eq_of_isLink_of_isLink := by
    rintro g x y c d (hxy | ⟨hg, hxy⟩) (hcd | ⟨hg', hcd⟩)
    · exact hxy.left_eq_or_eq hcd
    · exact absurd hxy.edge_mem hg'
    · exact absurd hcd.edge_mem hg
    · exact hxy.left_eq_or_eq hcd
  edge_mem_iff_exists_isLink g := by
    constructor
    · rintro (hg | hg)
      · obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet hg
        exact ⟨x, y, Or.inl hxy⟩
      · by_cases hgG : g ∈ E(G)
        · obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet hgG
          exact ⟨x, y, Or.inl hxy⟩
        · obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet hg
          exact ⟨x, y, Or.inr ⟨hgG, hxy⟩⟩
    · rintro ⟨x, y, (hxy | ⟨-, hxy⟩)⟩
      exacts [Or.inl hxy.edge_mem, Or.inr hxy.edge_mem]
  left_mem_of_isLink := by
    rintro g x y (hxy | ⟨-, hxy⟩)
    exacts [Or.inl hxy.left_mem, Or.inr hxy.left_mem]

@[simp]
theorem vertexSet_union (G H : Graph α β) : V(G.union H) = V(G) ∪ V(H) := rfl

@[simp]
theorem edgeSet_union (G H : Graph α β) : E(G.union H) = E(G) ∪ E(H) := rfl

theorem union_isLink :
    (G.union H).IsLink e x y ↔ G.IsLink e x y ∨ (e ∉ E(G) ∧ H.IsLink e x y) := Iff.rfl

theorem left_le_union (G H : Graph α β) : G ≤ G.union H where
  vertexSet_mono := subset_union_left
  isLink_mono _ _ _ h := Or.inl h

/-- Two subgraphs of one graph have their union inside it. -/
theorem union_le (hGK : G ≤ K) (hHK : H ≤ K) : G.union H ≤ K where
  vertexSet_mono := Set.union_subset hGK.vertexSet_mono hHK.vertexSet_mono
  isLink_mono := by
    rintro g p q (h | ⟨-, h⟩)
    exacts [hGK.isLink_mono h, hHK.isLink_mono h]

/-- The right-hand graph is a subgraph of the union only when the two agree about their shared
edges — without that, no graph has both as subgraphs. -/
theorem Compatible.right_le_union (h : G.Compatible H) : H ≤ G.union H where
  vertexSet_mono := subset_union_right
  isLink_mono e x y hxy := by
    by_cases hg : e ∈ E(G)
    · exact Or.inl ((h.isLink_congr hg hxy.edge_mem).2 hxy)
    · exact Or.inr ⟨hg, hxy⟩

/-- For compatible graphs the union is the naive one. -/
theorem Compatible.union_isLink (h : G.Compatible H) :
    (G.union H).IsLink e x y ↔ G.IsLink e x y ∨ H.IsLink e x y := by
  refine ⟨fun hxy ↦ hxy.imp id (·.2), fun hxy ↦ ?_⟩
  rcases hxy with hxy | hxy
  · exact Or.inl hxy
  · exact h.right_le_union.isLink_mono hxy

/-- **Two connected parts covering a graph and sharing a vertex make it connected.** Used
twice below — once for the union itself, once for the union with a vertex deleted — and both
times the two parts are `G` and `H` while the whole is not their union on the nose. -/
theorem Connected.of_two_subgraphs (h₁ : G₁ ≤ K) (h₂ : G₂ ≤ K) (hV : V(K) ⊆ V(G₁) ∪ V(G₂))
    (hc₁ : G₁.Connected) (hc₂ : G₂.Connected) (hs₁ : s ∈ V(G₁)) (hs₂ : s ∈ V(G₂)) :
    K.Connected := by
  refine Connected.of_hub (h₁.vertexSet_mono hs₁) fun z hz ↦ ?_
  rcases hV hz with hz' | hz'
  · exact (hc₁.reaches hs₁ hz').mono h₁
  · exact (hc₂.reaches hs₂ hz').mono h₂

theorem Compatible.union_connected (h : G.Compatible H) (hG : G.Connected) (hH : H.Connected)
    (hs : s ∈ V(G)) (hs' : s ∈ V(H)) : (G.union H).Connected :=
  Connected.of_two_subgraphs (left_le_union G H) h.right_le_union subset_rfl hG hH hs hs'

/-- **`lem:union-two-connected`**: two 2-connected graphs with at least two vertices in common
have 2-connected union.

The blueprint's proof is one sentence — after deleting one vertex, each graph remains
connected and at least one common vertex remains. The work is the case where the deleted
vertex belongs to only one of the two graphs: the other graph never had it, so nothing was
deleted from it, and `Graph.deleteVerts_singleton_eq_self` makes that a rewriting step rather
than an argument. -/
theorem IsTwoConnected.union (hcompat : G.Compatible H) (hG : G.IsTwoConnected)
    (hH : H.IsTwoConnected) (hab : a ≠ b) (haG : a ∈ V(G)) (haH : a ∈ V(H)) (hbG : b ∈ V(G))
    (hbH : b ∈ V(H)) : (G.union H).IsTwoConnected where
  hasThreeVertices := hG.hasThreeVertices.mono (left_le_union G H).vertexSet_mono
  connected := hcompat.union_connected hG.connected hH.connected haG haH
  deleteVerts_connected := by
    intro x _
    -- One of the two common vertices survives the deletion.
    obtain ⟨c, hcG, hcH, hcx⟩ : ∃ c, c ∈ V(G) ∧ c ∈ V(H) ∧ c ≠ x := by
      by_cases ha : a = x
      · exact ⟨b, hbG, hbH, by rintro rfl; exact hab ha⟩
      · exact ⟨a, haG, haH, ha⟩
    refine Connected.of_two_subgraphs (G₁ := G.deleteVerts {x}) (G₂ := H.deleteVerts {x})
      (deleteVerts_mono (left_le_union G H) _) (deleteVerts_mono hcompat.right_le_union _)
      ?_ (hG.deleteVerts_connected' x) (hH.deleteVerts_connected' x)
      (mem_deleteVerts_singleton_of_ne hcG hcx) (mem_deleteVerts_singleton_of_ne hcH hcx)
    simp [union_sdiff_distrib]

end Graph

end

-- Schoenflies.Graph.PathGraph
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/




/-!
# A path presented as a graph

`Schoenflies/Graph/Walk.lean` says what it means for an edge list to *run* through a graph.
This file says what it means for a graph to *be* a path, and — the point of the file —
constructs one.

## Why the object exists

An ear is a path that gets glued onto a graph, so it has to be a graph itself, not a walk
inside one. `Graph.IsPathGraph P u W v` says that `P`'s own edges, listed in the order `W`,
form a path from `u` to `v` and that `P`'s vertices are exactly the ones that path visits.
The list `W` is an index of the predicate rather than an existential: its **order** is part
of the claim, and it is what lets every later argument cut the path at a vertex without first
having to sort anything.

Mathlib's `Graph α β` carries a `Set β` of edges, not a list, so the correspondence between
the two is a clause of the definition (`Graph.IsPathGraph.edgeSet_eq`) rather than something
a list-based graph would give for free.

## Constructing one

`Graph.pathGraphOf G u W` is the subgraph of `G` spanned by the walk `W` from `u`: the
vertices the walk visits, and its own edges. Everything else in the file is a hypothesis of
the form `IsPathGraph`; this is where one is produced, and it is what an ear decomposition
runs on — a path found inside a big graph has to be turned into a graph before it can be
unioned back in.

## What the ear argument actually asks

Always the same thing: **whatever vertex is deleted, every remaining vertex of the path still
reaches one of the two ends** (`Graph.IsPathGraph.reaches_an_end`). The proof is uniform in
the deleted vertex `c`, with no case split on whether `c` is an end, an interior vertex or
off the path at all:

* if `c` is on the path, cut there (`Graph.IsPath.split`); each remaining vertex lies on one
  of the two halves, and a half runs to its far end without meeting the cut, because the
  split's last clause says the far half never returns to the source;
* if `c` is not on the path, cut at the vertex itself and reverse the near half.

Both branches go through the same two lemmas, `Graph.IsPath.reaches_target_of_ne_source` and
its mirror, so the interior case has no separate content.

## Blueprint

* `Graph.IsPathGraph` — the object called "a path `P`" in Lemma
  `lem:subdivision-ear-preserve` (b) ("if `P` is a path whose distinct endpoints lie in `G`
  … then `G ∪ P` is 2-connected") and "an ear" in Lemma `lem:relative-ear`.
* `Graph.IsPathGraph.reaches_an_end` — the blueprint's "every component of `P - x` is
  attached to `G - x` at one of the two endpoints of `P`; when `x` is an endpoint, the
  remainder of `P` is attached at the other endpoint", both sentences at once.
* `Graph.pathGraphOf` — the "shortest path through `L` between two such neighbors is an ear"
  of `lem:relative-ear`: a path of the ambient graph, presented as a graph.

Nothing here mentions 2-connectivity; the union of a 2-connected graph with an ear is a
later module.

## Namespace

Root `Graph`, as fixed by `Schoenflies/Graph/Walk.lean`, so that `h.reaches_an_end` and
`G.pathGraphOf u W` resolve by dot notation.
-/

open Set
open scoped Graph

namespace Graph

variable {α β : Type*} {G H P : Graph α β} {u v w x y c : α} {e : β} {W W₁ W₂ : List β}

/-! ### Walks and vertex deletion

Mathlib's `Graph.deleteVerts` takes a set; a single deleted vertex is `{c}`. -/

/-- Pushing the visited set down an inclusion: a subgraph's edges have ends the big graph's
edges have too. This is the direction the freshness clause of a path travels in, and the
whole content of `Graph.IsPath.anti`. -/
theorem coveredVertices_anti (hHG : H ≤ G) : H.coveredVertices W ⊆ G.coveredVertices W :=
  fun _ ⟨e, he, y, hy⟩ ↦ ⟨e, he, y, hy.mono hHG⟩

theorem walkVertices_anti (hHG : H ≤ G) : H.walkVertices u W ⊆ G.walkVertices u W :=
  Set.insert_subset_insert (coveredVertices_anti hHG)

/-- **A walk that never visits `c` survives the deletion of `c`.** Every deletion argument in
the ear layer reduces to this. -/
theorem IsWalk.avoiding (h : G.IsWalk u W v) (hc : c ∉ G.walkVertices u W) :
    (G.deleteVerts {c}).IsWalk u W v := by
  induction h with
  | @nil x hx =>
    refine .nil ?_
    rw [vertexSet_deleteVerts]
    exact ⟨hx, by rintro (rfl : x = c); exact hc mem_walkVertices_self⟩
  | @cons u w v e W hl _ ih =>
    have hw : w ∈ G.walkVertices u (e :: W) :=
      mem_walkVertices_cons_of_mem hl mem_walkVertices_self
    have hcw : c ∉ G.walkVertices w W := fun h ↦ hc (mem_walkVertices_cons_of_mem hl h)
    refine .cons ?_ (ih hcw)
    rw [deleteVerts_isLink]
    refine ⟨hl, ?_, ?_⟩
    · rintro (rfl : u ∈ ({c} : Set α))
      exact hc mem_walkVertices_self
    · rintro (rfl : w ∈ ({c} : Set α))
      exact hc hw

/-- Reversal does not change which vertices a walk visits — but it does change the source, so
this is not `Graph.walkVertices_reverse`, which keeps it. -/
theorem IsWalk.reverse_walkVertices (h : G.IsWalk u W v) :
    G.walkVertices v W.reverse = G.walkVertices u W := by
  have h₁ : v ∈ G.walkVertices u W := h.target_mem_walkVertices
  have h₂ : u ∈ G.walkVertices v W := by
    have := h.reverse.target_mem_walkVertices
    rwa [walkVertices_reverse] at this
  rw [walkVertices_reverse]
  refine Set.Subset.antisymm (fun y hy ↦ ?_) (fun y hy ↦ ?_) <;>
    rcases mem_walkVertices_iff.1 hy with rfl | hcov
  exacts [h₁, mem_walkVertices_of_mem_covered hcov, h₂, mem_walkVertices_of_mem_covered hcov]

/-- Splitting the visited set along a concatenation. Purely about lists: no walk is needed,
and the middle vertex `w` is arbitrary. -/
theorem walkVertices_append_subset :
    G.walkVertices u (W₁ ++ W₂) ⊆ G.walkVertices u W₁ ∪ G.walkVertices w W₂ := by
  rintro y hy
  rcases mem_walkVertices_iff.1 hy with rfl | hcov
  · exact Or.inl mem_walkVertices_self
  · rw [coveredVertices_append] at hcov
    exact hcov.imp mem_walkVertices_of_mem_covered mem_walkVertices_of_mem_covered

/-! ### Reaching an end of a path after a deletion -/

/-- A vertex of a path other than its source still reaches the target once the source is
deleted: cut the path at the vertex, and the far half never returns to the source. -/
theorem IsPath.reaches_target_of_ne_source (h : G.IsPath u W v)
    (hx : x ∈ G.walkVertices u W) (hxu : x ≠ u) : (G.deleteVerts {u}).Reaches x v := by
  obtain ⟨-, W₂, -, -, h₂, hback⟩ := h.split hx
  exact ⟨W₂, h₂.isWalk.avoiding (hback.resolve_left hxu)⟩

/-- The mirror image, run on the reversed path. -/
theorem IsPath.reaches_source_of_ne_target (h : G.IsPath u W v)
    (hx : x ∈ G.walkVertices u W) (hxv : x ≠ v) : (G.deleteVerts {v}).Reaches x u :=
  h.reverse.reaches_target_of_ne_source (by rwa [h.isWalk.reverse_walkVertices]) hxv

/-- **Deleting any vertex leaves every other vertex of a path able to reach an end.**
Uniform in the deleted vertex `c`: if `c` is on the path the path is cut there and each
remaining vertex sits on a half that runs to that half's far end; if `c` is off the path the
path is cut at the vertex itself and its near half, reversed, runs to the source. -/
theorem IsPath.reaches_an_end (h : G.IsPath u W v) (hx : x ∈ G.walkVertices u W)
    (hxc : x ≠ c) :
    (G.deleteVerts {c}).Reaches x u ∨ (G.deleteVerts {c}).Reaches x v := by
  by_cases hc : c ∈ G.walkVertices u W
  · obtain ⟨W₁, W₂, rfl, h₁, h₂, -⟩ := h.split hc
    rcases walkVertices_append_subset (w := c) hx with hx₁ | hx₂
    · exact Or.inl (h₁.reaches_source_of_ne_target hx₁ hxc)
    · exact Or.inr (h₂.reaches_target_of_ne_source hx₂ hxc)
  · -- The deletion misses the path entirely, so the near half survives whole.
    obtain ⟨W₁, W₂, rfl, h₁, -, -⟩ := h.split hx
    refine Or.inl ⟨W₁.reverse, h₁.reverse.isWalk.avoiding ?_⟩
    rw [h₁.isWalk.reverse_walkVertices]
    exact fun hmem ↦ hc (walkVertices_mono (List.subset_append_left _ _) hmem)

/-! ### A graph that is a path -/

/-- `P.IsPathGraph u W v` : the graph `P` *is* the path from `u` to `v` along `W`. Its own
edges are exactly the entries of `W`, and its vertices are exactly the ones that path visits.

The edge list is an index rather than an existential because its order is used: an argument
that deletes a vertex cuts `W` in two, and a graph whose edges were only a set would have to
recover the order first. -/
structure IsPathGraph (P : Graph α β) (u : α) (W : List β) (v : α) : Prop where
  /-- The graph's own edges, in the given order, form a path from one end to the other. -/
  isPath : P.IsPath u W v
  /-- The graph has no edges beyond that path's. -/
  edgeSet_eq : E(P) = {e | e ∈ W}
  /-- The graph has no vertices beyond the ones that path visits. -/
  vertexSet_eq : V(P) = P.walkVertices u W

namespace IsPathGraph

theorem isWalk (h : P.IsPathGraph u W v) : P.IsWalk u W v := h.isPath.isWalk

/-- A vertex of a path graph is visited by its path. -/
theorem mem_walkVertices (h : P.IsPathGraph u W v) (hx : x ∈ V(P)) :
    x ∈ P.walkVertices u W := h.vertexSet_eq ▸ hx

/-- Conversely, whatever the path visits is a vertex. -/
theorem mem_vertexSet (h : P.IsPathGraph u W v) (hx : x ∈ P.walkVertices u W) : x ∈ V(P) :=
  h.vertexSet_eq ▸ hx

theorem mem_edgeSet (h : P.IsPathGraph u W v) (he : e ∈ W) : e ∈ E(P) := by
  rw [h.edgeSet_eq]; exact he

theorem mem_list (h : P.IsPathGraph u W v) (he : e ∈ E(P)) : e ∈ W := by
  rw [h.edgeSet_eq] at he; exact he

theorem source_mem (h : P.IsPathGraph u W v) : u ∈ V(P) := h.isPath.left_mem

theorem target_mem (h : P.IsPathGraph u W v) : v ∈ V(P) := h.isPath.right_mem

/-- A path graph read from the other end. -/
theorem reverse (h : P.IsPathGraph u W v) : P.IsPathGraph v W.reverse u where
  isPath := h.isPath.reverse
  edgeSet_eq := by rw [h.edgeSet_eq]; ext e; simp
  vertexSet_eq := by rw [h.isWalk.reverse_walkVertices]; exact h.vertexSet_eq

/-- A path graph is connected: every vertex is visited, so the path's own prefix runs to it
from the source. -/
theorem connected (h : P.IsPathGraph u W v) : P.Connected := by
  refine Connected.of_hub h.source_mem fun x hx ↦ ?_
  obtain ⟨W₁, -, -, h₁, -, -⟩ := h.isPath.split (h.mem_walkVertices hx)
  exact ⟨W₁, h₁.isWalk⟩

/-- **Whatever vertex is deleted, every remaining vertex of a path graph still reaches one of
its two ends.** This is what the ear argument turns on: the ear's two ends are the only
vertices it shares with the graph it is glued to, so a surviving vertex of the ear has to
reach one of them inside the ear itself. -/
theorem reaches_an_end (h : P.IsPathGraph u W v) (hx : x ∈ V(P)) (hxc : x ≠ c) :
    (P.deleteVerts {c}).Reaches x u ∨ (P.deleteVerts {c}).Reaches x v :=
  h.isPath.reaches_an_end (h.mem_walkVertices hx) hxc

end IsPathGraph

/-! ### Constructing a path graph -/

/-- **The subgraph of `G` spanned by the walk `W` from `u`**: the vertices that walk visits,
carrying exactly the walk's own edges.

This is the construction an ear decomposition needs — a path found inside a big graph, turned
into a graph of its own so that it can be unioned back in. It is built from Mathlib's
`Graph.restrict` and `Graph.induce`, so that `Graph.pathGraphOf_le` is almost free. -/
def pathGraphOf (G : Graph α β) (u : α) (W : List β) : Graph α β :=
  (G.restrict {e | e ∈ W}).induce (G.walkVertices u W)

@[simp]
theorem pathGraphOf_vertexSet : V(G.pathGraphOf u W) = G.walkVertices u W := rfl

@[simp]
theorem pathGraphOf_isLink :
    (G.pathGraphOf u W).IsLink e x y ↔
      e ∈ W ∧ G.IsLink e x y ∧ x ∈ G.walkVertices u W ∧ y ∈ G.walkVertices u W := by
  simp only [pathGraphOf, induce_isLink, restrict_isLink, mem_setOf_eq]
  tauto

theorem mem_vertexSet_pathGraphOf_self : u ∈ V(G.pathGraphOf u W) := mem_walkVertices_self

/-- The spanned subgraph really is a subgraph. -/
theorem pathGraphOf_le (h : G.IsWalk u W v) : G.pathGraphOf u W ≤ G :=
  le_trans (induce_le h.walkVertices_subset) restrict_le

/-- Its edges are exactly the walk's. One inclusion is the definition; the other needs the
walk, to know that an entry of `W` is an edge of `G` at all and that its ends are visited. -/
theorem pathGraphOf_edgeSet (h : G.IsWalk u W v) : E(G.pathGraphOf u W) = {e | e ∈ W} := by
  ext f
  rw [edgeSet_eq_setOf_exists_isLink]
  simp only [pathGraphOf_isLink, mem_setOf_eq]
  refine ⟨fun ⟨_, _, hf, _⟩ ↦ hf, fun hf ↦ ?_⟩
  obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet (h.edge_mem hf)
  exact ⟨a, b, hf, hab, mem_walkVertices_of_mem_covered ⟨f, hf, hab.inc_left⟩,
    mem_walkVertices_of_mem_covered ⟨f, hf, hab.inc_right⟩⟩

/-- The spanned subgraph visits the same vertices as the ambient graph does along `W`: its
edges are the same edges, joining the same pairs. No walk is needed — an end of an edge of
`W` is visited by definition, so it survives the induced subgraph. -/
theorem coveredVertices_pathGraphOf :
    (G.pathGraphOf u W).coveredVertices W = G.coveredVertices W := by
  refine Set.Subset.antisymm (fun z ⟨f, hf, y, hy⟩ ↦ ⟨f, hf, y, (pathGraphOf_isLink.1 hy).2.1⟩)
    fun z ⟨f, hf, y, hy⟩ ↦ ?_
  · exact ⟨f, hf, y, pathGraphOf_isLink.2 ⟨hf, hy,
      mem_walkVertices_of_mem_covered ⟨f, hf, hy.inc_left⟩,
      mem_walkVertices_of_mem_covered ⟨f, hf, hy.inc_right⟩⟩⟩

theorem walkVertices_pathGraphOf :
    (G.pathGraphOf u W).walkVertices u W = G.walkVertices u W := by
  rw [walkVertices, walkVertices, coveredVertices_pathGraphOf]

/-- The walk runs inside the subgraph it spans. -/
theorem IsWalk.pathGraphOf (h : G.IsWalk u W v) : (G.pathGraphOf u W).IsWalk u W v :=
  h.anti (pathGraphOf_le h) mem_vertexSet_pathGraphOf_self
    fun _ he ↦ (pathGraphOf_edgeSet h) ▸ he

/-- The path runs inside the subgraph it spans. -/
theorem IsPath.pathGraphOf (h : G.IsPath u W v) : (G.pathGraphOf u W).IsPath u W v :=
  h.anti (pathGraphOf_le h.isWalk) mem_vertexSet_pathGraphOf_self
    fun _ he ↦ (pathGraphOf_edgeSet h.isWalk) ▸ he

/-- **A path of `G` spans a path graph.** This is the construction the whole file exists
for: the object every `Graph.IsPathGraph` hypothesis elsewhere is discharged by. -/
theorem IsPath.isPathGraph_pathGraphOf (h : G.IsPath u W v) :
    (G.pathGraphOf u W).IsPathGraph u W v where
  isPath := h.pathGraphOf
  edgeSet_eq := pathGraphOf_edgeSet h.isWalk
  vertexSet_eq := by rw [pathGraphOf_vertexSet, walkVertices_pathGraphOf]

/-! ### Finiteness

A walk visits finitely many vertices and takes finitely many edges, so the graph it spans is
finite with no hypothesis on the ambient graph. -/

/-- A step of a walk adds exactly one vertex to the visited set. -/
theorem walkVertices_cons (hl : G.IsLink e u w) :
    G.walkVertices u (e :: W) = insert u (G.walkVertices w W) := by
  ext x
  constructor
  · intro hx
    rcases mem_walkVertices_cons hl hx with rfl | hx'
    exacts [Set.mem_insert _ _, Set.mem_insert_of_mem _ hx']
  · intro hx
    rcases Set.mem_insert_iff.1 hx with rfl | hx'
    exacts [mem_walkVertices_self, mem_walkVertices_cons_of_mem hl hx']

theorem IsWalk.finite_walkVertices (h : G.IsWalk u W v) : (G.walkVertices u W).Finite := by
  induction h with
  | nil => rw [walkVertices_nil]; exact Set.finite_singleton _
  | @cons u w v e W hl _ ih => rw [walkVertices_cons hl]; exact Set.Finite.insert u ih

/-- The graph spanned by a walk has finitely many vertices, whatever the ambient graph.
Stated as a `Set.Finite` rather than as a `Graph.Finite` instance so that this file does not
have to depend on `Schoenflies/Graph/Degree.lean`; the two halves build one in a line. -/
theorem IsWalk.finite_vertexSet_pathGraphOf (h : G.IsWalk u W v) :
    V(G.pathGraphOf u W).Finite := by
  simpa using h.finite_walkVertices

theorem IsWalk.finite_edgeSet_pathGraphOf (h : G.IsWalk u W v) :
    E(G.pathGraphOf u W).Finite := by
  rw [pathGraphOf_edgeSet h]; exact List.finite_toSet W

end Graph

end

-- Schoenflies.Graph.Cycle
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/



/-!
# Cycles, acyclicity and bridges

This file sits directly on `Schoenflies/Graph/Walk.lean` and answers one question: which
edges of a multigraph lie on a cycle. Its main theorem is the blueprint's cycle criterion —
an edge lies on a cycle exactly when deleting it leaves its two ends joined — and a bridge is
read off it.

## A cycle is presented through one of its edges

`G.IsCycleThrough e u v D` is an edge `e` linking `u` to `v`, together with a **path** `D`
from `u` to `v` that does not use `e`. The closed walk is never assembled.

This is not a weakening. Every question the blueprint asks about a cycle is asked *at an
edge* — is this edge on a cycle, does deleting it disconnect its ends, is it a bridge, can it
be deleted from a spanning subgraph — so the edge is always available to present the cycle
through. And presenting it this way is what makes the definition short: the blueprint's
"connected subgraph in which every vertex has degree exactly two" would have to rule out, by
hand, every repetition that a closed walk can contain, whereas `Graph.IsPath` already forbids
them. The blueprint's own proof of the criterion runs in exactly this shape ("take a shortest
walk from `x` to `y` avoiding `e`; a shortest walk repeats no vertex, so it is a simple
path").

**Length two is included, and is why edges are names.** Two parallel edges — the same pair of
ends, two different names — are a cycle: one of them is `e`, the other is the one-edge path
`D`. The blueprint needs those ("two-vertex cycles do occur below, as boundaries of faces
created by overlays and by ears parallel to an existing edge"), and a walk that named
vertices could not tell the two apart.

## Loops

Mathlib's `Graph` allows an edge with both ends equal. **A loop is taken to be a cycle of
length one**, which is the usual convention and also what the blueprint's own definition
gives (a loop contributes two to the degree of its vertex, so the subgraph consisting of a
loop and its vertex is connected with every vertex of degree two). It comes out of the
definition here for free: `G.IsLink e x x` together with the empty path at `x`, which does
not use `e`, is a cycle through `e`. So `Graph.liesOnCycle_of_isLoopAt` needs no proof, no
graph is acyclic while carrying a loop, and no bridge is a loop. Nothing in this file
hypothesises looplessness.

## Deletion

Edge deletion is Mathlib's `Graph.deleteEdges`, not a new definition; `G.deleteEdges {e}` is
the graph with the single name `e` removed. What this file adds is the transfer interface —
a walk or a path survives a deletion exactly when it never took a deleted edge — which is the
whole content of a deletion argument, since which vertices an edge joins is not a question a
subgraph can answer differently. `Graph.IsWalk.anti` from `Walk.lean` is the engine;
`Graph.IsPath.anti` is proved here, since freshness has to be carried down too.

## Blueprint

* `Graph.liesOnCycle_iff_deleteEdges_reaches` — `lem:cycle-criterion`, "in a finite graph, an
  edge lies on a cycle if and only if deleting it does not disconnect its endpoints", both
  directions, with the finiteness the proof does not use dropped. The two halves are
  `Graph.LiesOnCycle.deleteEdges_reaches` and `Graph.LiesOnCycle.of_deleteEdges_reaches`.
* `Graph.IsBridge`, `Graph.isBridge_iff_not_reaches` — the bridges of
  `lem:subdivision-ear-preserve` ("a 2-connected graph has no bridge. Indeed, if `uv` were a
  bridge, the two components of `G - uv` …"), stated as the separation of the two ends.
* `Graph.IsAcyclic`, `Graph.Connected.deleteEdges_singleton` — the acyclicity underneath
  `lem:three-leaf-tree`, and the minimal spanning subgraph of the H5 construction ("take a
  minimal connected subgraph `T_i` spanning the three terminals. It is a tree: an edge of a
  cycle could be deleted"), which is exactly the statement that deleting an edge on a cycle
  keeps the graph connected.
* `Graph.IsPath.chord_liesOnCycle`, `Graph.IsAcyclic.mem_of_isLink_of_mem_walkVertices` — the
  step of `lem:three-leaf-tree`'s proof that says "a second neighbor on the path would close
  a cycle"; the form the tree module's longest-path argument consumes.
-/

open Set

variable {α β : Type*} {G H : Graph α β} {u v w x y : α} {e f : β} {F : Set β} {W P D : List β}

namespace Graph

/-! ### Visited vertices along an inclusion

`Walk.lean` proves `walkVertices` monotone in the edge list. It is also monotone in the
graph, which is what pulling a path *down* into a subgraph needs: the freshness clause of a
path speaks about the subgraph's visited set, and that is the smaller one. -/

/-! ### Edge deletion

`Graph.deleteEdges` is Mathlib's. These are the four transfer lemmas every deletion argument
below reduces to. -/

/-- Deleting edges never removes a vertex, so a walk in the deletion is a walk. -/
theorem IsWalk.of_deleteEdges (h : (G.deleteEdges F).IsWalk u W v) : G.IsWalk u W v :=
  h.mono deleteEdges_le

/-- Conversely, a walk in the deletion could not have used a deleted name. -/
theorem IsWalk.notMem_of_deleteEdges (h : (G.deleteEdges F).IsWalk u W v) (hf : f ∈ W) :
    f ∉ F :=
  (mem_edgeSet_deleteEdges_iff.1 (h.edge_mem hf)).2

theorem IsPath.of_deleteEdges (h : (G.deleteEdges F).IsPath u W v) : G.IsPath u W v :=
  h.mono deleteEdges_le

theorem IsPath.deleteEdges (h : G.IsPath u W v) (hW : ∀ f ∈ W, f ∉ F) :
    (G.deleteEdges F).IsPath u W v :=
  h.anti deleteEdges_le (by simpa using h.left_mem)
    fun f hf ↦ mem_edgeSet_deleteEdges_iff.2 ⟨h.edge_mem hf, hW f hf⟩

theorem IsPath.notMem_of_deleteEdges (h : (G.deleteEdges F).IsPath u W v) (hf : f ∈ W) :
    f ∉ F :=
  h.isWalk.notMem_of_deleteEdges hf

theorem Reaches.of_deleteEdges (h : (G.deleteEdges F).Reaches u v) : G.Reaches u v :=
  h.mono deleteEdges_le

theorem IsWalk.reaches_deleteEdges (h : G.IsWalk u W v) (hW : ∀ f ∈ W, f ∉ F) :
    (G.deleteEdges F).Reaches u v :=
  ⟨W, h.deleteEdges hW⟩

/-! ### Cycles -/

/-- `G.IsCycleThrough e u v D` : the edge `e` links `u` to `v`, and `D` is a path from `u`
back to `v` that does not use `e`. The cycle is `e` together with `D`; it is presented
through `e` because that is the edge every question is asked about. -/
def IsCycleThrough (G : Graph α β) (e : β) (u v : α) (D : List β) : Prop :=
  G.IsLink e u v ∧ G.IsPath u D v ∧ e ∉ D

/-- `G.LiesOnCycle e` : the edge `e` lies on a cycle of `G`. -/
def LiesOnCycle (G : Graph α β) (e : β) : Prop := ∃ u v D, G.IsCycleThrough e u v D

theorem IsCycleThrough.isLink (h : G.IsCycleThrough e u v D) : G.IsLink e u v := h.1

theorem IsCycleThrough.isPath (h : G.IsCycleThrough e u v D) : G.IsPath u D v := h.2.1

theorem IsCycleThrough.notMem (h : G.IsCycleThrough e u v D) : e ∉ D := h.2.2

theorem IsCycleThrough.liesOnCycle (h : G.IsCycleThrough e u v D) : G.LiesOnCycle e :=
  ⟨u, v, D, h⟩

theorem liesOnCycle_iff : G.LiesOnCycle e ↔ ∃ u v D, G.IsCycleThrough e u v D := Iff.rfl

/-- An edge on a cycle is an edge of the graph. There is no converse hypothesis to carry
around: `Graph.IsLink` already forces it. -/
theorem LiesOnCycle.edge_mem (h : G.LiesOnCycle e) : e ∈ E(G) :=
  let ⟨_, _, _, hc⟩ := h; hc.isLink.edge_mem

/-- **A loop is a cycle of length one.** The path back is the empty one, which trivially
avoids the loop. -/
theorem liesOnCycle_of_isLoopAt (h : G.IsLoopAt e x) : G.LiesOnCycle e :=
  ⟨x, x, [], h, .nil h.left_mem, List.not_mem_nil⟩

/-- **Two parallel edges are a cycle**, on both of them. This is the length-two case, and the
reason a walk names its edges. -/
theorem liesOnCycle_of_parallel (h : G.IsLink e u v) (h' : G.IsLink f u v) (hef : e ≠ f) :
    G.LiesOnCycle e := by
  by_cases huv : u = v
  · subst huv
    exact liesOnCycle_of_isLoopAt h
  exact ⟨u, v, [f], h, .single h' huv, by simpa using hef⟩

/-- A cycle of a subgraph is a cycle of the graph. -/
theorem LiesOnCycle.mono (hHG : H ≤ G) (h : H.LiesOnCycle e) : G.LiesOnCycle e :=
  let ⟨u, v, D, hl, hP, hD⟩ := h
  ⟨u, v, D, hl.mono hHG, hP.mono hHG, hD⟩

/-! ### The cycle criterion

The blueprint's `lem:cycle-criterion`. Both directions are one step each, once the deletion
interface above is in place: forwards, the detour of the cycle is a walk that avoided `e`;
backwards, a path in the deletion cannot have used `e` because `e` is not there. -/

/-- **An edge on a cycle is not needed to join its ends**: the rest of the cycle still does.

The ends are given as an arbitrary pair `u, v` that `e` links, not as the pair the cycle was
presented with — an edge has only two ends, so the two presentations agree up to a swap, and
reachability is symmetric. -/
theorem LiesOnCycle.deleteEdges_reaches (hl : G.IsLink e u v) (h : G.LiesOnCycle e) :
    (G.deleteEdges {e}).Reaches u v := by
  obtain ⟨u', v', D, hl', hP, hD⟩ := h
  -- The detour avoids `e` by definition, so it is still there after `e` goes.
  have hR : (G.deleteEdges {e}).Reaches u' v' :=
    hP.isWalk.reaches_deleteEdges fun f hf hmem ↦ hD (Set.mem_singleton_iff.1 hmem ▸ hf)
  rcases hl.eq_and_eq_or_eq_and_eq hl' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hR, hR.symm]

/-- **An edge whose deletion leaves its ends joined lies on a cycle.** The route that
survives is a walk of the deletion, hence contains a path of the deletion, and a path of the
deletion cannot have used the name that was deleted. -/
theorem LiesOnCycle.of_deleteEdges_reaches (hl : G.IsLink e u v)
    (h : (G.deleteEdges {e}).Reaches u v) : G.LiesOnCycle e := by
  obtain ⟨D, hD⟩ := h.exists_isPath
  exact ⟨u, v, D, hl, hD.of_deleteEdges, fun hmem ↦ hD.notMem_of_deleteEdges hmem rfl⟩

/-- **The cycle criterion**: an edge lies on a cycle if and only if deleting it does not
disconnect its endpoints. -/
theorem liesOnCycle_iff_deleteEdges_reaches (hl : G.IsLink e u v) :
    G.LiesOnCycle e ↔ (G.deleteEdges {e}).Reaches u v :=
  ⟨LiesOnCycle.deleteEdges_reaches hl, LiesOnCycle.of_deleteEdges_reaches hl⟩

/-- **A walk reroutes around an edge that lies on a cycle**: wherever it took `e`, it can go
the long way round instead. Proved by induction along the walk rather than by splicing the
detour into the edge list, so nothing has to be said about what the spliced list looks
like. -/
theorem IsWalk.reaches_deleteEdges_of_liesOnCycle (h : G.LiesOnCycle e) (hW : G.IsWalk u W v) :
    (G.deleteEdges {e}).Reaches u v := by
  induction hW with
  | nil hx => exact .refl (by simpa using hx)
  | @cons u w v f W hl _ ih =>
    refine Reaches.trans ?_ ih
    by_cases hfe : f = e
    · subst hfe
      exact h.deleteEdges_reaches hl
    · refine (IsWalk.single hl).reaches_deleteEdges fun g hg ↦ ?_
      obtain rfl : g = f := by simpa using hg
      simpa using hfe

/-- **Deleting an edge that lies on a cycle keeps the graph connected** — the blueprint's "it
is a tree: an edge of a cycle could be deleted", which is what makes a minimal connected
spanning subgraph acyclic. -/
theorem Connected.deleteEdges_singleton (hG : G.Connected) (h : G.LiesOnCycle e) :
    (G.deleteEdges {e}).Connected := by
  refine ⟨by simpa using hG.nonempty, fun u hu v hv ↦ ?_⟩
  rw [vertexSet_deleteEdges] at hu hv
  exact (hG.reaches hu hv).choose_spec.reaches_deleteEdges_of_liesOnCycle h

/-! ### Chords

An edge from the source of a path to a vertex the path already visits closes a cycle. This
is the shape in which acyclicity is used: it says a path cannot be extended backwards onto
itself. -/

/-- A chord of a path lies on a cycle: the piece of the path from its source to the far end
of the chord is a path avoiding the chord, so the chord closes it. -/
theorem IsPath.chord_liesOnCycle (hP : G.IsPath u P v) (hl : G.IsLink e u x) (hoff : e ∉ P)
    (hx : x ∈ G.walkVertices u P) : G.LiesOnCycle e := by
  obtain ⟨P₁, P₂, rfl, h₁, -, -⟩ := hP.split hx
  exact ⟨u, x, P₁, hl, h₁, fun hmem ↦ hoff (List.mem_append_left _ hmem)⟩

/-! ### Acyclicity -/

/-- `G.IsAcyclic` : no edge of `G` lies on a cycle. Stated over the edges of `G` because that
is how a tree consumes it — every edge is a bridge — while `Graph.IsAcyclic.not_liesOnCycle`
drops the membership hypothesis for the uses that do not have it to hand. -/
def IsAcyclic (G : Graph α β) : Prop := ∀ ⦃e⦄, e ∈ E(G) → ¬ G.LiesOnCycle e

/-- Acyclicity with no membership hypothesis: an edge on a cycle would be an edge. -/
theorem IsAcyclic.not_liesOnCycle (h : G.IsAcyclic) (e : β) : ¬ G.LiesOnCycle e :=
  fun hc ↦ h hc.edge_mem hc

theorem isAcyclic_iff : G.IsAcyclic ↔ ∀ e, ¬ G.LiesOnCycle e :=
  ⟨fun h e ↦ h.not_liesOnCycle e, fun h _ _ ↦ h _⟩

/-- **An acyclic graph has no loop.** No hypothesis is needed anywhere else in this layer
because of this: looplessness is a consequence of acyclicity, not a side condition on it. -/
theorem IsAcyclic.not_isLoopAt (h : G.IsAcyclic) (e : β) (x : α) : ¬ G.IsLoopAt e x :=
  fun hloop ↦ h.not_liesOnCycle e (liesOnCycle_of_isLoopAt hloop)

/-- **An acyclic graph has no parallel edges.** -/
theorem IsAcyclic.eq_of_isLink (h : G.IsAcyclic) (hl : G.IsLink e u v) (hl' : G.IsLink f u v) :
    e = f := by
  by_contra hef
  exact h.not_liesOnCycle e (liesOnCycle_of_parallel hl hl' hef)

/-- A subgraph of an acyclic graph is acyclic. -/
theorem IsAcyclic.anti (hHG : H ≤ G) (h : G.IsAcyclic) : H.IsAcyclic :=
  fun _ _ hc ↦ h.not_liesOnCycle _ (hc.mono hHG)

theorem IsAcyclic.deleteEdges (h : G.IsAcyclic) (F : Set β) : (G.deleteEdges F).IsAcyclic :=
  h.anti deleteEdges_le

/-- **In an acyclic graph, an edge at the source of a path whose far end the path visits is
one of the path's own edges.** This is the blueprint's "a second neighbor on the path would
close a cycle" — the step that makes the end of a longest path a leaf, which is what the tree
module runs on. -/
theorem IsAcyclic.mem_of_isLink_of_mem_walkVertices (hac : G.IsAcyclic) (hP : G.IsPath u P v)
    (hl : G.IsLink e u x) (hx : x ∈ G.walkVertices u P) : e ∈ P := by
  by_contra hoff
  exact hac.not_liesOnCycle e (hP.chord_liesOnCycle hl hoff hx)

/-! ### Bridges -/

/-- `G.IsBridge e` : an edge of `G` that lies on no cycle. Equivalently — and this is the
form every use wants — an edge whose deletion separates its two ends
(`Graph.isBridge_iff_not_reaches`). -/
def IsBridge (G : Graph α β) (e : β) : Prop := e ∈ E(G) ∧ ¬ G.LiesOnCycle e

theorem IsBridge.edge_mem (h : G.IsBridge e) : e ∈ E(G) := h.1

theorem IsBridge.not_liesOnCycle (h : G.IsBridge e) : ¬ G.LiesOnCycle e := h.2

/-- **Deleting a bridge separates its ends.** -/
theorem IsBridge.not_reaches (h : G.IsBridge e) (hl : G.IsLink e u v) :
    ¬ (G.deleteEdges {e}).Reaches u v :=
  fun hR ↦ h.not_liesOnCycle (LiesOnCycle.of_deleteEdges_reaches hl hR)

/-- **An edge whose deletion separates its ends is a bridge.** -/
theorem isBridge_of_not_reaches (hl : G.IsLink e u v)
    (h : ¬ (G.deleteEdges {e}).Reaches u v) : G.IsBridge e :=
  ⟨hl.edge_mem, fun hc ↦ h (hc.deleteEdges_reaches hl)⟩

/-- **A bridge is exactly an edge whose deletion separates its ends** — the cycle criterion,
negated. -/
theorem isBridge_iff_not_reaches (hl : G.IsLink e u v) :
    G.IsBridge e ↔ ¬ (G.deleteEdges {e}).Reaches u v :=
  ⟨fun h ↦ h.not_reaches hl, isBridge_of_not_reaches hl⟩

/-- A bridge is never a loop: a loop is a cycle. -/
theorem IsBridge.not_isLoopAt (h : G.IsBridge e) (x : α) : ¬ G.IsLoopAt e x :=
  fun hloop ↦ h.not_liesOnCycle (liesOnCycle_of_isLoopAt hloop)

/-- **A graph is acyclic exactly when every one of its edges is a bridge.** This is the form
the tree module wants acyclicity in: "it is a tree — an edge of a cycle could be deleted"
reads backwards as "no edge can be deleted without separating its ends". -/
theorem isAcyclic_iff_forall_isBridge : G.IsAcyclic ↔ ∀ e ∈ E(G), G.IsBridge e :=
  ⟨fun h _ he ↦ ⟨he, h he⟩, fun h _ he ↦ (h _ he).not_liesOnCycle⟩

theorem IsAcyclic.isBridge (h : G.IsAcyclic) (he : e ∈ E(G)) : G.IsBridge e := ⟨he, h he⟩

end Graph

end

-- Schoenflies.Subarc
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/


/-!
# Subarcs, open arcs, and the subarc basis

A subarc is the arc restricted to a subinterval of the parameter interval — but an arc is
carried by a map *on* `[0, 1]`, so the restriction has to be reparametrised back onto it.
That reparametrisation is `reparam a b : t ↦ a + t * (b - a)`: pure arithmetic, with no
inverse to construct and no choice to make. With it a subarc is a composition, and the two
things an arc must be — continuous and injective — are the two things a composition inherits.

Injectivity is required only on `uIcc a b`, the parameter interval actually traversed, not on
all of `[0, 1]`. That is what lets the two arcs of a Jordan curve be cut out of a loop, whose
parametrisation is injective on `[0, 1)` only.

The substance of the file is the last two sections. A parametrisation is an **open map onto
its arc**: the image of a relatively open piece of the parameter interval is relatively open
in the arc. This is where the continuity of the inverse earns its keep, and it is proved
without ever constructing that inverse — a continuous injection on a compact set is a closed
map onto its image, and a closed injective map is open onto its image, by complements.
Together with `basic_piece_inside_ball`, which puts such a piece inside any prescribed ball,
these images are a basis of the arc's subspace topology.

Relative openness is stated in the ambient form `∃ V, IsOpen V ∧ W = V ∩ A` rather than
through the subtype `↥A`, since every consumer here works with subsets of the plane.

## Blueprint

The blueprint uses subarcs throughout §1 without a numbered statement of their own; they are
the tool behind, among others, the model-curve parametrization (`lem:jordan-circle`), where
"the relatively open subarcs of `C`" are exactly the images produced by `image_isRelOpen`, and
the density arguments of `lem:accessible-dense`, which need `basic_piece_inside_ball`.

* `subarc`, `isArcBetween_subarc` — a piece of an arc is again an arc.
* `IsArc.exists_isArcBetween_subset` — the set-level reading: two points of an arc bound a
  subarc of it.
* `openArc` — the blueprint's `P°`, an arc without its two endpoints.
* `image_isRelOpen` — a parametrisation is an open map onto its arc; `openArc_isRelOpen` and
  `openArc_subarc_isRelOpen` are the "relatively open subarcs" of `lem:jordan-circle`.
* `basic_piece_inside_ball` — the subarc basis.
-/

open Set unitInterval

namespace Schoenflies

/-! ### Reparametrising `[0, 1]` onto a subinterval -/

/-- The affine map carrying `[0, 1]` onto the parameter interval between `a` and `b`,
running from `a` to `b`. -/
def reparam (a b : ℝ) : ℝ → ℝ := fun t => a + t * (b - a)

variable {a b : ℝ}

@[simp] theorem reparam_zero : reparam a b 0 = a := by simp [reparam]

@[simp] theorem reparam_one : reparam a b 1 = b := by simp [reparam]

theorem continuous_reparam : Continuous (reparam a b) := by unfold reparam; fun_prop

/-- The reparametrisation is injective as soon as it is not constant. -/
theorem reparam_injective (hab : a ≠ b) : Function.Injective (reparam a b) := by
  intro s t hst
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have : s * (b - a) = t * (b - a) := by
    have := hst
    simp only [reparam] at this
    linarith
  exact mul_right_cancel₀ hba this

/-- `reparam a b` carries the unit interval exactly onto `uIcc a b`. This is `segment_eq_image'`
read through the identification of a real segment with an unordered closed interval. -/
theorem image_reparam_I : reparam a b '' I = uIcc a b := by
  have h : (fun θ : ℝ => a + θ • (b - a)) '' Icc (0 : ℝ) 1 = uIcc a b := by
    rw [← segment_eq_image' ℝ a b, segment_eq_uIcc]
  simpa [reparam, smul_eq_mul] using h

theorem mapsTo_reparam : MapsTo (reparam a b) I (uIcc a b) :=
  mapsTo_iff_image_subset.mpr image_reparam_I.subset

/-- A subinterval of the unit interval stays inside it: `uIcc` is the convex hull of its two
endpoints, and the unit interval is convex. -/
theorem uIcc_subset_I (ha : a ∈ I) (hb : b ∈ I) : uIcc a b ⊆ I :=
  uIcc_subset_Icc ha hb

/-! ### Subarcs -/

/-- The subarc of `f` between the parameters `a` and `b`: the arc traversed from `f a` to
`f b`, reparametrised so that it is again a map on `[0, 1]`. -/
def subarc (f : ℝ → Plane) (a b : ℝ) : ℝ → Plane := fun t => f (reparam a b t)

variable {f : ℝ → Plane}

@[simp] theorem subarc_zero : subarc f a b 0 = f a := by simp [subarc]

@[simp] theorem subarc_one : subarc f a b 1 = f b := by simp [subarc]

/-- The image of a subarc is the arc restricted to the subinterval — which is what "sub"
means, and the form every consumer wants. -/
theorem subarc_image : subarc f a b '' I = f '' uIcc a b := by
  rw [show subarc f a b = f ∘ reparam a b from rfl, image_comp, image_reparam_I]

theorem subarc_image_subset (ha : a ∈ I) (hb : b ∈ I) : subarc f a b '' I ⊆ f '' I := by
  rw [subarc_image]
  exact image_mono (uIcc_subset_I ha hb)

theorem continuousOn_subarc (hc : ContinuousOn f I) (ha : a ∈ I) (hb : b ∈ I) :
    ContinuousOn (subarc f a b) I :=
  hc.comp continuous_reparam.continuousOn
    (mapsTo_reparam.mono_right (uIcc_subset_I ha hb))

/-- Injectivity of the subarc needs injectivity of `f` only where the subarc runs. -/
theorem injOn_subarc (hi : InjOn f (uIcc a b)) (hab : a ≠ b) : InjOn (subarc f a b) I := by
  intro s hs t ht hst
  exact reparam_injective hab (hi (mapsTo_reparam hs) (mapsTo_reparam ht) hst)

/-- A subarc between two distinct parameters is an arc between the two values there. The
injectivity hypothesis is confined to the traversed interval, so this applies to a piece of a
Jordan curve as well as to a piece of an arc. -/
theorem isArcBetween_subarc (hc : ContinuousOn f I) (hi : InjOn f (uIcc a b))
    (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b) :
    IsArcBetween (f '' uIcc a b) (f a) (f b) :=
  ⟨subarc f a b, continuousOn_subarc hc ha hb, injOn_subarc hi hab,
    subarc_image, subarc_zero, subarc_one⟩

theorem isArc_subarc (hc : ContinuousOn f I) (hi : InjOn f (uIcc a b))
    (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b) : IsArc (f '' uIcc a b) :=
  (isArcBetween_subarc hc hi ha hb hab).isArc

/-- The version for an arc, whose parametrisation is injective everywhere. -/
theorem isArcBetween_subarc_of_injOn_I (hc : ContinuousOn f I) (hi : InjOn f I)
    (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b) :
    IsArcBetween (f '' uIcc a b) (f a) (f b) :=
  isArcBetween_subarc hc (hi.mono (uIcc_subset_I ha hb)) ha hb hab

/-- Any two distinct points of an arc are the endpoints of a subarc of it. The set-level
form, for the consumers that never see a parametrisation. -/
theorem IsArc.exists_isArcBetween_subset {A : Set Plane} (h : IsArc A) {p q : Plane}
    (hp : p ∈ A) (hq : q ∈ A) (hpq : p ≠ q) : ∃ B ⊆ A, IsArcBetween B p q := by
  obtain ⟨f, hc, hi, rfl⟩ := h
  obtain ⟨s, hs, rfl⟩ := hp
  obtain ⟨t, ht, rfl⟩ := hq
  refine ⟨f '' uIcc s t, image_mono (uIcc_subset_I hs ht), ?_⟩
  exact isArcBetween_subarc_of_injOn_I hc hi hs ht (fun h => hpq (by rw [h]))

/-! ### The arc without its endpoints -/

/-- The open arc — the blueprint's `P°`: an arc with its two endpoints removed.

Taken on the parameter side, as the image of the open unit interval, because that is the form
the subarc basis argument needs: an open subarc is the image of an open subinterval.
Injectivity then says it is also the arc minus the two endpoint *values*, which is how the
blueprint reads it (`openArc_eq_diff`). -/
def openArc (f : ℝ → Plane) : Set Plane := f '' Ioo 0 1

theorem Ioo_subset_I : Ioo (0 : ℝ) 1 ⊆ I := Ioo_subset_Icc_self

theorem openArc_subset : openArc f ⊆ f '' I := image_mono Ioo_subset_I

/-- On an arc the two readings of "without its endpoints" agree: dropping the endpoints of the
parameter interval drops exactly the two endpoint values, since injectivity means no other
parameter shares them. -/
theorem openArc_eq_diff (hi : InjOn f I) : openArc f = f '' I \ {f 0, f 1} := by
  have hIoo : Ioo (0 : ℝ) 1 = I \ {0, 1} := by
    ext t
    simp only [mem_Ioo, mem_sdiff, mem_Icc, mem_insert_iff, mem_singleton_iff, not_or]
    constructor
    · rintro ⟨h0, h1⟩; exact ⟨⟨h0.le, h1.le⟩, h0.ne', h1.ne⟩
    · rintro ⟨⟨h0, h1⟩, hne0, hne1⟩; exact ⟨h0.lt_of_ne' hne0, h1.lt_of_ne hne1⟩
  have hpair : f '' ({0, 1} : Set ℝ) = {f 0, f 1} := image_pair f 0 1
  rw [openArc, hIoo, hi.image_sdiff_subset (by
        rintro t (rfl | rfl); exacts [zero_mem_I, one_mem_I]), hpair]

/-- The open arc of a subarc is the arc restricted to the *open* subinterval. -/
theorem openArc_subarc (hab : a ≠ b) : openArc (subarc f a b) = f '' uIoo a b := by
  have h : reparam a b '' Ioo 0 1 = uIoo a b := by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · -- Increasing: the witness for `x` is the fraction of the way from `a` to `b`.
      rw [uIoo_of_lt hlt]
      ext x
      simp only [mem_image, mem_Ioo, reparam]
      refine ⟨?_, fun hx => ⟨(x - a) / (b - a), ⟨?_, ?_⟩, by field_simp; ring⟩⟩
      · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
        constructor <;> nlinarith
      · exact div_pos (by linarith [hx.1]) (by linarith)
      · exact (div_lt_one (by linarith)).mpr (by linarith [hx.2])
    · exact absurd rfl hab
    · -- Decreasing: the same fraction, written with both signs flipped.
      rw [uIoo_of_gt hgt]
      ext x
      simp only [mem_image, mem_Ioo, reparam]
      refine ⟨?_, fun hx => ⟨(a - x) / (a - b), ⟨?_, ?_⟩, by field_simp; ring⟩⟩
      · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
        constructor <;> nlinarith
      · exact div_pos (by linarith [hx.2]) (by linarith)
      · exact (div_lt_one (by linarith)).mpr (by linarith [hx.1])
  rw [openArc, show subarc f a b = f ∘ reparam a b from rfl, image_comp, h]

/-! ### The interior of an arc, set-level

`openArc` is stated for a parametrisation. Three separate modules needed the same facts stated
for the *set* — `IsArcBetween A p q` gives `A ∖ {p, q}` connected, nonempty, and having both
endpoints in its closure — and each proved them again from scratch, one of them twice under two
names. Two of those copies were literally the same statement in modules that do not import each
other, so the build never noticed: alpha-equivalent `Prop`s are defeq under proof irrelevance,
and Lean's import checker accepts them. They live here now. -/

/-- **The interior of an arc is the image of the open parameter interval.** The bridge from
`IsArcBetween`, which is about the set, to `openArc`, which is about a parametrisation. -/
theorem IsArcBetween.diff_eq_openArc {A : Set Plane} {p q : Plane} (h : IsArcBetween A p q) :
    ∃ f : ℝ → Plane, ContinuousOn f I ∧ A \ {p, q} = f '' Ioo 0 1 := by
  obtain ⟨f, hc, hi, himg, h0, h1⟩ := h
  exact ⟨f, hc, by rw [← himg, ← h0, ← h1, ← openArc_eq_diff hi, openArc]⟩

/-- **The interior of an arc is connected.** It is the continuous image of `Ioo 0 1`. -/
theorem IsArcBetween.isPreconnected_diff {A : Set Plane} {p q : Plane} (h : IsArcBetween A p q) :
    IsPreconnected (A \ {p, q}) := by
  obtain ⟨f, hc, hEq⟩ := h.diff_eq_openArc
  rw [hEq]
  exact isPreconnected_Ioo.image _ (hc.mono Ioo_subset_I)

/-- The interior of an arc is nonempty: `Ioo 0 1` is. -/
theorem IsArcBetween.nonempty_diff {A : Set Plane} {p q : Plane} (h : IsArcBetween A p q) :
    (A \ {p, q}).Nonempty := by
  obtain ⟨f, -, hEq⟩ := h.diff_eq_openArc
  rw [hEq]
  exact ⟨f (1 / 2), 1 / 2, by norm_num, rfl⟩

/-- The interior of an arc is connected in the nonempty sense. -/
theorem IsArcBetween.isConnected_diff {A : Set Plane} {p q : Plane} (h : IsArcBetween A p q) :
    IsConnected (A \ {p, q}) :=
  ⟨h.nonempty_diff, h.isPreconnected_diff⟩

/-- **An endpoint of an arc is a limit of its interior.** This is what turns "the closure of a
cell meets the curve in one arc only" into a statement about the *endpoints* of a crosscut, and
it is what says an ear's two ends lie on the boundary of the face its interior lies in. -/
theorem IsArcBetween.left_mem_closure_diff {A : Set Plane} {p q : Plane}
    (h : IsArcBetween A p q) : p ∈ closure (A \ {p, q}) := by
  obtain ⟨f, hc, hi, himg, h0, h1⟩ := h
  have hEq : A \ {p, q} = f '' Ioo 0 1 := by
    rw [← himg, ← h0, ← h1, ← openArc_eq_diff hi, openArc]
  -- The endpoint is the limit of the interior as the parameter tends to `0`.
  rw [hEq, ← h0]
  refine ((hc 0 zero_mem_I).mono Ioo_subset_I).mem_closure_image ?_
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  exact zero_mem_I

theorem IsArcBetween.right_mem_closure_diff {A : Set Plane} {p q : Plane}
    (h : IsArcBetween A p q) : q ∈ closure (A \ {p, q}) := by
  rw [Set.pair_comm]
  exact h.reverse.left_mem_closure_diff

/-! ### A parametrisation is an open map onto its arc -/

/-- **The parametrisation is an open map onto its arc.** The image of a relatively open piece
of the parameter interval is relatively open in the arc.

No inverse is constructed. The complement piece `I \ U` is compact, so its image is compact,
so it is closed; and by injectivity the image of `U ∩ I` is exactly the arc minus that closed
set. Stated for a relatively open *piece* `U ∩ I` rather than for a subarc, because at an
endpoint the basic neighbourhood is half-open — `openArc` of a subarc is the interior case,
and this covers both. -/
theorem image_isRelOpen (hc : ContinuousOn f I) (hi : InjOn f I) {U : Set ℝ} (hU : IsOpen U) :
    ∃ V : Set Plane, IsOpen V ∧ f '' (U ∩ I) = V ∩ f '' I := by
  refine ⟨(f '' (I \ U))ᶜ, ?_, ?_⟩
  · -- The discarded piece is compact, hence closed, so its complement is open.
    exact (isCompact_image_of_subset_I hc sdiff_subset
      (isClosed_Icc.sdiff hU)).isClosed.isOpen_compl
  · -- Injectivity turns "remove the image" into "image of the removal".
    have hdiff : f '' (I \ (I \ U)) = f '' I \ f '' (I \ U) :=
      hi.image_sdiff_subset sdiff_subset
    rw [sdiff_sdiff_right_self, inter_comm I U] at hdiff
    rw [hdiff, sdiff_eq, inter_comm]

/-- The pointwise reading of the previous theorem, and the one consumers use: around every
point of the image of a relatively open piece there is a ball meeting the arc only inside that
image. This is precisely the continuity of the inverse parametrisation. -/
theorem exists_ball_inter_subset_image (hc : ContinuousOn f I) (hi : InjOn f I)
    {U : Set ℝ} (hU : IsOpen U) {x : Plane} (hx : x ∈ f '' (U ∩ I)) :
    ∃ ε > 0, Metric.ball x ε ∩ f '' I ⊆ f '' (U ∩ I) := by
  obtain ⟨V, hVopen, hV⟩ := image_isRelOpen hc hi hU
  have hxV : x ∈ V := (hV ▸ hx).1
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hVopen x hxV
  exact ⟨ε, hε, fun y hy => hV ▸ ⟨hball hy.1, hy.2⟩⟩

/-- The open arc is relatively open in the arc: the blueprint's `P°` is a relatively open
subarc. -/
theorem openArc_isRelOpen (hc : ContinuousOn f I) (hi : InjOn f I) :
    ∃ V : Set Plane, IsOpen V ∧ openArc f = V ∩ f '' I := by
  obtain ⟨V, hVopen, hV⟩ := image_isRelOpen hc hi (isOpen_Ioo (a := (0 : ℝ)) (b := 1))
  exact ⟨V, hVopen, by rwa [inter_eq_self_of_subset_left Ioo_subset_I] at hV⟩

/-- A subarc without its endpoints is relatively open in the arc. These are the "relatively
open subarcs" the blueprint speaks of. -/
theorem openArc_subarc_isRelOpen (hc : ContinuousOn f I) (hi : InjOn f I)
    (ha : a ∈ I) (hb : b ∈ I) :
    ∃ V : Set Plane, IsOpen V ∧ f '' uIoo a b = V ∩ f '' I := by
  obtain ⟨V, hVopen, hV⟩ := image_isRelOpen hc hi (U := uIoo a b) isOpen_Ioo
  refine ⟨V, hVopen, ?_⟩
  rwa [inter_eq_self_of_subset_left
    (uIoo_subset_uIcc_self.trans (uIcc_subset_I ha hb))] at hV

/-! ### The subarc basis -/

/-- **Every neighbourhood of a point of the arc contains the image of an open subinterval
around its parameter.** With `image_isRelOpen`, which says those images are relatively open,
this makes them a basis of the arc's subspace topology.

The piece is the parameter interval cut by an interval around the parameter, which is
half-open exactly when the point is an endpoint. -/
theorem basic_piece_inside_ball (hc : ContinuousOn f I) {x : Plane} (hx : x ∈ f '' I)
    {r : ℝ} (hr : 0 < r) :
    ∃ c d : ℝ, x ∈ f '' (Ioo c d ∩ I) ∧ f '' (Ioo c d ∩ I) ⊆ Metric.ball x r := by
  obtain ⟨s, hs, rfl⟩ := hx
  -- Continuity at the parameter turns the prescribed radius into a parameter radius.
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp (hc s hs) r hr
  refine ⟨s - δ, s + δ, ⟨s, ⟨⟨by linarith, by linarith⟩, hs⟩, rfl⟩, ?_⟩
  rintro y ⟨t, ⟨ht, htI⟩, rfl⟩
  have : dist t s < δ := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact Metric.mem_ball.mpr (hclose htI this)

end Schoenflies

end

-- Schoenflies.SquareMover
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/


/-!
# Moving an interior point of the square

The pointed form of the bounded theorem needs a self-homeomorphism of the closed square that
fixes the boundary pointwise and carries one prescribed interior point to another. The
blueprint builds it by coning: the four triangles `conv {x, vᵢ, vᵢ₊₁}` triangulate the square,
and the affine map of each onto `conv {y, vᵢ, vᵢ₊₁}` fixing the two corners pastes with its
neighbours along the radial edges.

The construction here is the same map in different coordinates, and it is written so that no
pasting of four affine pieces is needed. It is the composite of two *shears*. A shear bends
one coordinate by the piecewise-linear self-map of `[-r, r]` that fixes the two endpoints and
moves a chosen breakpoint (`bend`), with a displacement that is scaled by a tent function of
the *other* coordinate (`tent`), so that it dies away to zero on the two transverse sides of
the square. The first shear moves the first coordinate of `x` to that of `y`, the second moves
the second coordinate.

Two features make this cheap. Writing the tent as a minimum of two affine functions makes it
continuous with no case split at all. And the family of shears is closed under inversion: the
shear with displacement parameters `k, k'` is undone by the shear with parameters `k + k',
-k'`, so bijectivity and the continuity of the inverse come from one composition identity
(`bend_bend`) instead of from a compactness argument, and no map has to be inverted by hand.

## Blueprint

* `Plane.exists_squareMover` — Lemma (Moving an interior point of the square): for interior
  points `x`, `y` of the square there are mutually inverse boundary-fixing self-maps `M`, `N`
  of the closed square with `M x = y`. `Plane.IsSquareMover` bundles the properties that make
  `M` a homeomorphism of the square onto itself, `Plane.IsSquareMover.homeomorph` repackages
  it as a `Homeomorph`, and `Plane.IsSquareMover.eqOn_frontier` states the boundary condition
  against the topological frontier, which `Plane.frontier_closedSquare` identifies with the
  blueprint's boundary square `S`.
* `Plane.iInter_eq_singleton_of_mem_tail` — the point-set kernel of Proposition (Skeleton
  agreement). The proposition itself is not statable in the present development; see the
  section comment at that lemma for exactly what is and is not proved.

Supporting material, of independent use: `Plane.tent` and `Plane.bend` with their algebra,
`Plane.continuousOn_bend`, the coordinate lemmas `Plane.abs_sub_le_supDist`,
`Plane.supDist_le_of_forall`, `Plane.exists_abs_sub_eq_of_supDist_eq`,
and `Plane.interior_closedSquare`.
-/

open Metric Set

namespace Schoenflies

namespace Plane

/-! ### The tent function -/

/-- The tent of height `1` on `[-r, r]` with peak at `p`: it vanishes at the two endpoints,
takes the value `1` at `p`, and is linear on either side. Written as a minimum of two affine
functions rather than as a case split, which makes its continuity immediate. -/
noncomputable def tent (r p u : ℝ) : ℝ := min ((u + r) / (p + r)) ((r - u) / (r - p))

variable {r p q u : ℝ}

theorem continuous_tent (r p : ℝ) : Continuous (tent r p) := by
  unfold tent; fun_prop

theorem pos_of_lt_lt (h₁ : -r < p) (h₂ : p < r) : 0 < r := by linarith

theorem tent_le_one (h₁ : -r < p) (h₂ : p < r) (u : ℝ) : tent r p u ≤ 1 := by
  rcases le_total u p with h | h
  · exact le_trans (min_le_left _ _) (by rw [div_le_one (by linarith)]; linarith)
  · exact le_trans (min_le_right _ _) (by rw [div_le_one (by linarith)]; linarith)

theorem tent_nonneg (h₁ : -r < p) (h₂ : p < r) (hu : -r ≤ u) (hu' : u ≤ r) :
    0 ≤ tent r p u :=
  le_min (div_nonneg (by linarith) (by linarith)) (div_nonneg (by linarith) (by linarith))

@[simp] theorem tent_self (h₁ : -r < p) (h₂ : p < r) : tent r p p = 1 := by
  rw [tent, div_self (by linarith), div_self (by linarith), min_self]

theorem tent_left (h₁ : -r < p) (h₂ : p < r) : tent r p (-r) = 0 := by
  have hr : 0 < r := pos_of_lt_lt h₁ h₂
  rw [tent, show -r + r = 0 by ring, zero_div]
  exact min_eq_left (div_nonneg (by linarith) (by linarith))

theorem tent_right (h₁ : -r < p) (h₂ : p < r) : tent r p r = 0 := by
  have hr : 0 < r := pos_of_lt_lt h₁ h₂
  rw [tent, show r - r = 0 by ring, zero_div]
  exact min_eq_right (div_nonneg (by linarith) (by linarith))

/-! ### Bending an interval -/

/-- The piecewise-linear self-map of `[-r, r]` that fixes both endpoints and carries `p` to
`q`, linearly on `[-r, p]` and on `[p, r]`. -/
noncomputable def bend (r p q u : ℝ) : ℝ :=
  if u ≤ p then -r + (u + r) * (q + r) / (p + r) else r - (r - u) * (r - q) / (r - p)

theorem bend_of_le (h : u ≤ p) : bend r p q u = -r + (u + r) * (q + r) / (p + r) := if_pos h

theorem bend_of_gt (h : p < u) : bend r p q u = r - (r - u) * (r - q) / (r - p) :=
  if_neg (not_le.2 h)

theorem bend_left (h : -r ≤ p) : bend r p q (-r) = -r := by
  rw [bend_of_le h]; simp

theorem bend_right (h : p < r) : bend r p q r = r := by
  rw [bend_of_gt h]; simp

theorem bend_self (h : -r < p) : bend r p q p = q := by
  have hp : p + r ≠ 0 := by linarith
  rw [bend_of_le le_rfl, mul_comm, mul_div_assoc, div_self hp, mul_one]; ring

theorem bend_refl (h₁ : -r < p) (h₂ : p < r) (u : ℝ) : bend r p p u = u := by
  rcases le_or_gt u p with h | h
  · rw [bend_of_le h, mul_div_assoc, div_self (by linarith : p + r ≠ 0), mul_one]; ring
  · rw [bend_of_gt h, mul_div_assoc, div_self (by linarith : r - p ≠ 0), mul_one]; ring

/-- On the left half, the bend does not go past the image `q` of the peak. -/
theorem bend_le_of_le (h₁ : -r < p) (h₂ : -r < q) (h : u ≤ p) : bend r p q u ≤ q := by
  rw [bend_of_le h]
  have : (u + r) * (q + r) / (p + r) ≤ q + r := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- On the right half, the bend stays past the image `q` of the peak. -/
theorem lt_bend_of_lt (h₁ : p < r) (h₂ : q < r) (h : p < u) : q < bend r p q u := by
  rw [bend_of_gt h]
  have : (r - u) * (r - q) / (r - p) < r - q := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

/-- The bend maps `[-r, r]` into itself. -/
theorem bend_mem (h₁ : -r < p) (h₂ : p < r) (h₃ : -r < q) (h₄ : q < r) (hu : -r ≤ u)
    (hu' : u ≤ r) : -r ≤ bend r p q u ∧ bend r p q u ≤ r := by
  rcases le_or_gt u p with h | h
  · refine ⟨?_, le_of_lt (lt_of_le_of_lt (bend_le_of_le h₁ h₃ h) h₄)⟩
    rw [bend_of_le h]
    have : 0 ≤ (u + r) * (q + r) / (p + r) := div_nonneg (by nlinarith) (by linarith)
    linarith
  · refine ⟨le_of_lt (lt_trans h₃ (lt_bend_of_lt h₂ h₄ h)), ?_⟩
    rw [bend_of_gt h]
    have : 0 ≤ (r - u) * (r - q) / (r - p) := div_nonneg (by nlinarith) (by linarith)
    linarith

/-- Bending from `p` to `q` and back from `q` to `p` is the identity. -/
theorem bend_bend (h₁ : -r < p) (h₂ : p < r) (h₃ : -r < q) (h₄ : q < r) (u : ℝ) :
    bend r q p (bend r p q u) = u := by
  rcases le_or_gt u p with h | h
  · have hp : p + r ≠ 0 := by linarith
    have hq : q + r ≠ 0 := by linarith
    rw [bend_of_le (bend_le_of_le h₁ h₃ h), bend_of_le h]
    field_simp
    ring
  · have hp : r - p ≠ 0 := by linarith
    have hq : r - q ≠ 0 := by linarith
    rw [bend_of_gt (lt_bend_of_lt h₂ h₄ h), bend_of_gt h]
    field_simp
    ring

/-- Past the peak the right-hand branch of the bend is valid, including at the peak itself,
where the two branches agree. -/
theorem bend_eq_right (h₁ : p + r ≠ 0) (h₂ : r - p ≠ 0) (h : p ≤ u) :
    bend r p q u = r - (r - u) * (r - q) / (r - p) := by
  rcases eq_or_lt_of_le h with rfl | h'
  · rw [bend_of_le le_rfl]
    field_simp
    ring
  · exact bend_of_gt h'

/-- Continuity of a bend whose three arguments vary continuously, on a closed set where the
peak stays away from the two endpoints. The two branches are pasted along the closed sets
where the argument is on one or the other side of the peak. -/
theorem continuousOn_bend (r : ℝ) {s : Set Plane} {P Q U : Plane → ℝ} (hs : IsClosed s)
    (hP : Continuous P) (hQ : Continuous Q) (hU : Continuous U)
    (h1 : ∀ z ∈ s, P z + r ≠ 0) (h2 : ∀ z ∈ s, r - P z ≠ 0) :
    ContinuousOn (fun z => bend r (P z) (Q z) (U z)) s := by
  have hcover : s = (s ∩ {z | U z ≤ P z}) ∪ (s ∩ {z | P z ≤ U z}) := by
    ext z
    constructor
    · intro hz
      rcases le_total (U z) (P z) with h | h
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr ⟨hz, h⟩
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
  rw [hcover]
  refine (continuousOn_union_iff_of_isClosed (hs.inter (isClosed_le hU hP))
    (hs.inter (isClosed_le hP hU))).2 ⟨?_, ?_⟩
  · refine ContinuousOn.congr (f := fun z => -r + (U z + r) * (Q z + r) / (P z + r)) ?_ ?_
    · exact continuousOn_const.add
        (((hU.continuousOn.add continuousOn_const).mul
          (hQ.continuousOn.add continuousOn_const)).div
            (hP.continuousOn.add continuousOn_const) fun z hz => h1 z hz.1)
    · exact fun z hz => bend_of_le hz.2
  · refine ContinuousOn.congr (f := fun z => r - (r - U z) * (r - Q z) / (r - P z)) ?_ ?_
    · exact continuousOn_const.sub
        (((continuousOn_const.sub hU.continuousOn).mul
          (continuousOn_const.sub hQ.continuousOn)).div
            (continuousOn_const.sub hP.continuousOn) fun z hz => h2 z hz.1)
    · exact fun z hz => bend_eq_right (h1 z hz.1) (h2 z hz.1) hz.2

/-! ### Coordinates of the square -/

/-- Each coordinate difference is bounded by the sup distance. -/
theorem abs_sub_le_supDist (z c : Plane) (l : Fin 2) : |z l - c l| ≤ supDist z c := by
  fin_cases l
  · exact abs_sub_zero_le_supDist z c
  · exact abs_sub_one_le_supDist z c

/-- Conversely, a bound on both coordinate differences bounds the sup distance. -/
theorem supDist_le_of_forall {z c : Plane} {r : ℝ} (h : ∀ l : Fin 2, |z l - c l| ≤ r) :
    supDist z c ≤ r :=
  max_le (h 0) (h 1)

/-- The sup distance is attained at one of the two coordinates. -/
theorem exists_abs_sub_eq_of_supDist_eq {z c : Plane} {r : ℝ} (h : supDist z c = r) :
    ∃ l : Fin 2, |z l - c l| = r := by
  rcases max_choice |z 0 - c 0| |z 1 - c 1| with hm | hm
  · exact ⟨0, by rw [← h]; exact hm.symm⟩
  · exact ⟨1, by rw [← h]; exact hm.symm⟩

theorem abs_sub_lt_of_mem_openSquare {z c : Plane} {r : ℝ} (hz : z ∈ openSquare c r)
    (l : Fin 2) : |z l - c l| < r :=
  lt_of_le_of_lt (abs_sub_le_supDist z c l) hz

/-- The coordinate of a point of the open square, as a member of the open interval. -/
theorem mem_Ioo_of_mem_openSquare {z c : Plane} {r : ℝ} (hz : z ∈ openSquare c r) (l : Fin 2) :
    z l - c l ∈ Ioo (-r) r := by
  have := abs_sub_lt_of_mem_openSquare hz l
  rw [abs_lt] at this
  exact ⟨this.1, this.2⟩

/-- In `Fin 2`, two indices distinct from a third are equal. -/
theorem fin2_eq_of_ne_of_ne {i j l : Fin 2} (h₁ : j ≠ i) (h₂ : l ≠ i) : l = j := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all

/-! ### Shearing the square along one coordinate -/

/-- The weight of the level line of `z` transverse to the `i`-th coordinate: it is `1` on the
level `b` and dies away to `0` at the two sides `z j - c j = ±r` of the square. -/
noncomputable def shearWeight (c : Plane) (r b : ℝ) (j : Fin 2) (z : Plane) : ℝ :=
  tent r b (z j - c j)

/-- The shear of the square about `c` of radius `r` in the direction of the `i`-th coordinate.
On the level line indexed by `w = shearWeight`, the `i`-th coordinate is bent by the
piecewise-linear map carrying `a + k * w` to `a + (k + k') * w` and fixing the two sides
`z i - c i = ±r`. Both the map with parameters `k, k'` and its inverse, which has parameters
`k + k', -k'`, belong to this two-parameter family — that is what the second parameter is
for. -/
noncomputable def shear (c : Plane) (r a b k k' : ℝ) (i j : Fin 2) (z : Plane) : Plane :=
  z + (bend r (a + k * shearWeight c r b j z) (a + (k + k') * shearWeight c r b j z)
    (z i - c i) - (z i - c i)) • EuclideanSpace.single i (1 : ℝ)

/-- The parameters of a shear are admissible when the peak of the level weight and the peak of
every bend it performs stay strictly inside the square. -/
structure IsShear (r a b k k' : ℝ) : Prop where
  /-- the level of maximal displacement is interior -/
  peak : b ∈ Ioo (-r) r
  /-- the point that is moved is interior -/
  base : a ∈ Ioo (-r) r
  /-- the breakpoints of the bends are interior -/
  mid : a + k ∈ Ioo (-r) r
  /-- the images of the breakpoints are interior -/
  top : a + (k + k') ∈ Ioo (-r) r

variable {c : Plane} {a b k k' : ℝ} {i j l : Fin 2} {z : Plane}

/-- The inverse shear has admissible parameters as well. -/
theorem IsShear.inv (h : IsShear r a b k k') : IsShear r a b (k + k') (-k') where
  peak := h.peak
  base := h.base
  mid := h.top
  top := by rw [show k + k' + -k' = k by ring]; exact h.mid

theorem shear_apply_same :
    shear c r a b k k' i j z i =
      c i + bend r (a + k * shearWeight c r b j z) (a + (k + k') * shearWeight c r b j z)
        (z i - c i) := by
  simp only [shear, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul,
    if_true, mul_one]
  ring

theorem shear_apply_ne (h : l ≠ i) : shear c r a b k k' i j z l = z l := by
  simp [shear, h]

/-- A convex combination of two interior points of `(-r, r)` is interior. -/
theorem mem_Ioo_of_weight {w : ℝ} (ha : a ∈ Ioo (-r) r) (hak : a + k ∈ Ioo (-r) r)
    (hw : w ∈ Icc (0 : ℝ) 1) : a + k * w ∈ Ioo (-r) r := by
  obtain ⟨h1, h2⟩ := ha
  obtain ⟨h3, h4⟩ := hak
  obtain ⟨h5, h6⟩ := hw
  rcases eq_or_lt_of_le h5 with rfl | hw0
  · simpa using ⟨h1, h2⟩
  · constructor
    · nlinarith [mul_pos hw0 (show (0:ℝ) < a + k + r by linarith),
        mul_nonneg (show (0:ℝ) ≤ 1 - w by linarith) (show (0:ℝ) ≤ a + r by linarith)]
    · nlinarith [mul_pos hw0 (show (0:ℝ) < r - a - k by linarith),
        mul_nonneg (show (0:ℝ) ≤ 1 - w by linarith) (show (0:ℝ) ≤ r - a by linarith)]

/-- On the square, the level weight is a weight. -/
theorem shearWeight_mem (h : IsShear r a b k k') (hz : z ∈ closedSquare c r) :
    shearWeight c r b j z ∈ Icc (0 : ℝ) 1 := by
  have hb := abs_sub_le_supDist z c j
  have : |z j - c j| ≤ r := le_trans hb hz
  rw [abs_le] at this
  exact ⟨tent_nonneg h.peak.1 h.peak.2 this.1 this.2, tent_le_one h.peak.1 h.peak.2 _⟩

/-- On the square, the breakpoint of the bend performed by the shear is interior. -/
theorem shear_mid_mem (h : IsShear r a b k k') (hz : z ∈ closedSquare c r) :
    a + k * shearWeight c r b j z ∈ Ioo (-r) r :=
  mem_Ioo_of_weight h.base h.mid (shearWeight_mem h hz)

/-- On the square, the image of the breakpoint is interior. -/
theorem shear_top_mem (h : IsShear r a b k k') (hz : z ∈ closedSquare c r) :
    a + (k + k') * shearWeight c r b j z ∈ Ioo (-r) r :=
  mem_Ioo_of_weight h.base h.top (shearWeight_mem h hz)

/-- The shear maps the closed square to itself. -/
theorem shear_mapsTo (h : IsShear r a b k k') (i j : Fin 2) :
    MapsTo (shear c r a b k k' i j) (closedSquare c r) (closedSquare c r) := by
  intro z hz
  refine supDist_le_of_forall fun l => ?_
  by_cases hl : l = i
  · subst hl
    rw [shear_apply_same]
    have hu : |z l - c l| ≤ r := le_trans (abs_sub_le_supDist z c l) hz
    rw [abs_le] at hu
    have := bend_mem (shear_mid_mem (j := j) h hz).1 (shear_mid_mem (j := j) h hz).2
      (shear_top_mem (j := j) h hz).1 (shear_top_mem (j := j) h hz).2 hu.1 hu.2
    rw [show c l + bend r (a + k * shearWeight c r b j z)
      (a + (k + k') * shearWeight c r b j z) (z l - c l) - c l
      = bend r (a + k * shearWeight c r b j z)
        (a + (k + k') * shearWeight c r b j z) (z l - c l) by ring, abs_le]
    exact this
  · rw [shear_apply_ne hl]
    exact le_trans (abs_sub_le_supDist z c l) hz

/-- The shear with parameters `k + k', -k'` undoes the shear with parameters `k, k'`. -/
theorem shear_shear (h : IsShear r a b k k') (hij : j ≠ i) (hz : z ∈ closedSquare c r) :
    shear c r a b (k + k') (-k') i j (shear c r a b k k' i j z) = z := by
  have hweight : shearWeight c r b j (shear c r a b k k' i j z) = shearWeight c r b j z := by
    rw [shearWeight, shearWeight, shear_apply_ne hij]
  ext l
  by_cases hl : l = i
  · subst hl
    rw [shear_apply_same, hweight, shear_apply_same, show
      c l + bend r (a + k * shearWeight c r b j z) (a + (k + k') * shearWeight c r b j z)
        (z l - c l) - c l
      = bend r (a + k * shearWeight c r b j z) (a + (k + k') * shearWeight c r b j z)
        (z l - c l) by ring, show k + k' + -k' = k by ring]
    rw [bend_bend (shear_mid_mem (j := j) h hz).1 (shear_mid_mem (j := j) h hz).2
      (shear_top_mem (j := j) h hz).1 (shear_top_mem (j := j) h hz).2]
    ring
  · rw [shear_apply_ne hl, shear_apply_ne hl]

/-- The shear fixes the boundary of the square pointwise. -/
theorem shear_eq_self_of_boundary (h : IsShear r a b k k') (hij : j ≠ i)
    (hz : z ∈ closedSquare c r) (hbd : supDist z c = r) : shear c r a b k k' i j z = z := by
  have hr : 0 < r := pos_of_lt_lt h.peak.1 h.peak.2
  obtain ⟨m, hm⟩ := exists_abs_sub_eq_of_supDist_eq hbd
  ext l
  by_cases hl : l = i
  · subst hl
    rw [shear_apply_same]
    by_cases hml : m = l
    · -- the extreme coordinate is the bent one, and the bend fixes the two endpoints
      subst hml
      rcases (abs_eq hr.le).1 hm with he | he
      · rw [he, bend_right (shear_mid_mem (j := j) h hz).2]
        linarith
      · rw [he, bend_left (shear_mid_mem (j := j) h hz).1.le]
        linarith
    · -- the extreme coordinate is the transverse one: the level weight there is zero
      have hmj : m = j := fin2_eq_of_ne_of_ne hij hml
      subst hmj
      have hw : shearWeight c r b m z = 0 := by
        rcases (abs_eq hr.le).1 hm with he | he
        · rw [shearWeight, he]; exact tent_right h.peak.1 h.peak.2
        · rw [shearWeight, show z m - c m = -r by linarith [he]]
          exact tent_left h.peak.1 h.peak.2
      rw [hw]
      simp only [mul_zero, add_zero]
      rw [bend_refl h.base.1 h.base.2]
      ring
  · rw [shear_apply_ne hl]

/-- The shear is continuous on the square. -/
theorem shear_continuousOn (h : IsShear r a b k k') (i j : Fin 2) :
    ContinuousOn (shear c r a b k k' i j) (closedSquare c r) := by
  have hW : Continuous fun z : Plane => shearWeight c r b j z :=
    (continuous_tent r b).comp ((continuous_coord j).sub continuous_const)
  have hU : Continuous fun z : Plane => z i - c i := (continuous_coord i).sub continuous_const
  have hP : Continuous fun z : Plane => a + k * shearWeight c r b j z :=
    continuous_const.add (continuous_const.mul hW)
  have hQ : Continuous fun z : Plane => a + (k + k') * shearWeight c r b j z :=
    continuous_const.add (continuous_const.mul hW)
  have hbend := continuousOn_bend r (s := closedSquare c r) (isClosed_closedSquare c r) hP hQ hU
    (fun z hz => by linarith [(shear_mid_mem (j := j) h hz).1])
    (fun z hz => by linarith [(shear_mid_mem (j := j) h hz).2])
  exact continuous_id.continuousOn.add ((hbend.sub hU.continuousOn).smul continuousOn_const)

/-! ### Movers of the square -/

/-- `M` and `N` are mutually inverse self-homeomorphisms of the closed square about `c` of
radius `r`, each fixing its boundary pointwise. This is the "homeomorphism of `Q` fixing `S`"
of the blueprint, written without the `Homeomorph` bundle; `IsSquareMover.homeomorph`
repackages it as one. -/
structure IsSquareMover (c : Plane) (r : ℝ) (M N : Plane → Plane) : Prop where
  /-- `M` maps the square to itself -/
  mapsTo : MapsTo M (closedSquare c r) (closedSquare c r)
  /-- `N` maps the square to itself -/
  mapsTo_inv : MapsTo N (closedSquare c r) (closedSquare c r)
  /-- `M` is continuous on the square -/
  continuousOn : ContinuousOn M (closedSquare c r)
  /-- `N` is continuous on the square -/
  continuousOn_inv : ContinuousOn N (closedSquare c r)
  /-- the two are mutually inverse there -/
  invOn : InvOn N M (closedSquare c r) (closedSquare c r)
  /-- `M` fixes the boundary pointwise -/
  fixes : ∀ z ∈ closedSquare c r, supDist z c = r → M z = z
  /-- `N` fixes the boundary pointwise -/
  fixes_inv : ∀ z ∈ closedSquare c r, supDist z c = r → N z = z

namespace IsSquareMover

variable {M N M' N' : Plane → Plane}

theorem symm (h : IsSquareMover c r M N) : IsSquareMover c r N M where
  mapsTo := h.mapsTo_inv
  mapsTo_inv := h.mapsTo
  continuousOn := h.continuousOn_inv
  continuousOn_inv := h.continuousOn
  invOn := h.invOn.symm
  fixes := h.fixes_inv
  fixes_inv := h.fixes

theorem bijOn (h : IsSquareMover c r M N) :
    BijOn M (closedSquare c r) (closedSquare c r) :=
  h.invOn.bijOn h.mapsTo h.mapsTo_inv

theorem image_eq (h : IsSquareMover c r M N) :
    M '' closedSquare c r = closedSquare c r := h.bijOn.image_eq

/-- Movers compose: `M'` after `M`, undone by `N` after `N'`. -/
theorem comp (h : IsSquareMover c r M N) (h' : IsSquareMover c r M' N') :
    IsSquareMover c r (M' ∘ M) (N ∘ N') where
  mapsTo := h'.mapsTo.comp h.mapsTo
  mapsTo_inv := h.mapsTo_inv.comp h'.mapsTo_inv
  continuousOn := h'.continuousOn.comp h.continuousOn h.mapsTo
  continuousOn_inv := h.continuousOn_inv.comp h'.continuousOn_inv h'.mapsTo_inv
  invOn := by
    constructor
    · intro z hz
      simp only [Function.comp_apply]
      rw [h'.invOn.1 (h.mapsTo hz), h.invOn.1 hz]
    · intro z hz
      simp only [Function.comp_apply]
      rw [h.invOn.2 (h'.mapsTo_inv hz), h'.invOn.2 hz]
  fixes := fun z hz hbd => by
    simp only [Function.comp_apply, h.fixes z hz hbd, h'.fixes z hz hbd]
  fixes_inv := fun z hz hbd => by
    simp only [Function.comp_apply, h'.fixes_inv z hz hbd, h.fixes_inv z hz hbd]

end IsSquareMover

/-- A shear, together with the shear that undoes it, is a mover of the square. -/
theorem isSquareMover_shear (h : IsShear r a b k k') (hij : j ≠ i) :
    IsSquareMover c r (shear c r a b k k' i j) (shear c r a b (k + k') (-k') i j) where
  mapsTo := shear_mapsTo h i j
  mapsTo_inv := shear_mapsTo h.inv i j
  continuousOn := shear_continuousOn h i j
  continuousOn_inv := shear_continuousOn h.inv i j
  invOn := by
    refine ⟨fun z hz => shear_shear h hij hz, fun z hz => ?_⟩
    have hz' := shear_shear h.inv hij hz
    rwa [show k + k' + -k' = k by ring, neg_neg] at hz'
  fixes := fun z hz hbd => shear_eq_self_of_boundary h hij hz hbd
  fixes_inv := fun z hz hbd => shear_eq_self_of_boundary h.inv hij hz hbd

/-! ### Moving an interior point -/

/-- Blueprint Lemma (Moving an interior point of the square). For any two interior points `x`
and `y` of the closed square about `c` of radius `r` there is a self-homeomorphism of the
square carrying `x` to `y` and fixing the boundary pointwise.

The map is built as two shears: the first moves the first coordinate of `x` to that of `y`
along the level line of `x`, the second moves the second coordinate along the level line of
the result. Each shear bends one coordinate by a piecewise-linear map whose displacement dies
away to zero at the two transverse sides, which is exactly the piecewise-affine cone
construction of the blueprint, written in coordinates. -/
theorem exists_squareMover {c x y : Plane} {r : ℝ} (hx : x ∈ openSquare c r)
    (hy : y ∈ openSquare c r) :
    ∃ M N : Plane → Plane, IsSquareMover c r M N ∧ M x = y ∧ N y = x := by
  have hx0 := mem_Ioo_of_mem_openSquare hx 0
  have hx1 := mem_Ioo_of_mem_openSquare hx 1
  have hy0 := mem_Ioo_of_mem_openSquare hy 0
  have hy1 := mem_Ioo_of_mem_openSquare hy 1
  have hne : (1 : Fin 2) ≠ 0 := by decide
  have hne' : (0 : Fin 2) ≠ 1 := by decide
  -- the first shear moves the first coordinate, along the level line of `x`
  have h₁ : IsShear r (x 0 - c 0) (x 1 - c 1) 0 (y 0 - x 0) := by
    refine ⟨hx1, hx0, by simpa using hx0, ?_⟩
    rw [show x 0 - c 0 + (0 + (y 0 - x 0)) = y 0 - c 0 by ring]
    exact hy0
  -- the second shear moves the second coordinate, along the level line of the result
  have h₂ : IsShear r (x 1 - c 1) (y 0 - c 0) 0 (y 1 - x 1) := by
    refine ⟨hy0, hx1, by simpa using hx1, ?_⟩
    rw [show x 1 - c 1 + (0 + (y 1 - x 1)) = y 1 - c 1 by ring]
    exact hy1
  have hmover := (isSquareMover_shear (c := c) h₁ hne).comp (isSquareMover_shear (c := c) h₂ hne')
  have hMx : (shear c r (x 1 - c 1) (y 0 - c 0) 0 (y 1 - x 1) 1 0 ∘
      shear c r (x 0 - c 0) (x 1 - c 1) 0 (y 0 - x 0) 0 1) x = y := by
    -- the composite carries `x` to `y`
    have hW₁ : shearWeight c r (x 1 - c 1) 1 x = 1 := by
      rw [shearWeight, tent_self hx1.1 hx1.2]
    have hfirst0 : shear c r (x 0 - c 0) (x 1 - c 1) 0 (y 0 - x 0) 0 1 x 0 = y 0 := by
      rw [shear_apply_same, hW₁]
      simp only [add_zero, zero_add, mul_one]
      rw [bend_self hx0.1]
      ring
    have hfirst1 : shear c r (x 0 - c 0) (x 1 - c 1) 0 (y 0 - x 0) 0 1 x 1 = x 1 :=
      shear_apply_ne hne
    have hW₂ : shearWeight c r (y 0 - c 0) 0
        (shear c r (x 0 - c 0) (x 1 - c 1) 0 (y 0 - x 0) 0 1 x) = 1 := by
      rw [shearWeight, hfirst0, tent_self hy0.1 hy0.2]
    simp only [Function.comp_apply]
    ext l
    revert l
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · rw [shear_apply_ne hne', hfirst0]
    · rw [shear_apply_same, hW₂, hfirst1]
      simp only [add_zero, zero_add, mul_one]
      rw [bend_self hx1.1]
      ring
  refine ⟨_, _, hmover, hMx, ?_⟩
  have hinv := hmover.invOn.1 (show supDist x c ≤ r from hx.le)
  rwa [hMx] at hinv

/-! ### The boundary of the square -/

theorem add_smul_single_apply (z : Plane) (t : ℝ) (l : Fin 2) :
    (z + t • EuclideanSpace.single l (1 : ℝ)) l = z l + t := by
  simp [PiLp.add_apply, PiLp.smul_apply]

theorem dist_add_smul_single (z : Plane) (t : ℝ) (l : Fin 2) :
    dist (z + t • EuclideanSpace.single l (1 : ℝ)) z = |t| := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, PiLp.norm_single]
  simp

/-- The interior of the closed square is the open square: a point with a coordinate at
distance exactly `r` from the centre can be pushed further out along that coordinate. -/
theorem interior_closedSquare (c : Plane) (r : ℝ) :
    interior (closedSquare c r) = openSquare c r := by
  have hsub : openSquare c r ⊆ closedSquare c r := fun z hz => show supDist z c ≤ r from hz.le
  refine Subset.antisymm (fun z hz => ?_) (interior_maximal hsub (isOpen_openSquare c r))
  by_contra hzo
  have hzc : z ∈ closedSquare c r := interior_subset hz
  have heq : supDist z c = r := le_antisymm hzc (not_lt.1 hzo)
  obtain ⟨l, hl⟩ := exists_abs_sub_eq_of_supDist_eq heq
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
  have hr : 0 ≤ r := hl ▸ abs_nonneg _
  have key : ∀ t : ℝ, |t| < ε → |(z l - c l) + t| ≤ r := by
    intro t ht
    have hmem : z + t • EuclideanSpace.single l (1 : ℝ) ∈ closedSquare c r :=
      interior_subset (hball (by rw [Metric.mem_ball, dist_add_smul_single]; exact ht))
    have := le_trans (abs_sub_le_supDist (z + t • EuclideanSpace.single l (1 : ℝ)) c l) hmem
    rwa [add_smul_single_apply, show z l + t - c l = z l - c l + t by ring] at this
  rcases (abs_eq hr).1 hl with he | he
  · have := (abs_le.1 (key (ε / 2) (by rw [abs_of_pos (by linarith)]; linarith))).2
    rw [he] at this
    linarith
  · have := (abs_le.1 (key (-(ε / 2)) (by rw [abs_of_neg (by linarith)]; linarith))).1
    rw [he] at this
    linarith

/-- The boundary of the closed square is the sup-distance sphere: the blueprint's `S`. -/
theorem frontier_closedSquare (c : Plane) (r : ℝ) :
    frontier (closedSquare c r) = {z | supDist z c = r} := by
  rw [(isClosed_closedSquare c r).frontier_eq, interior_closedSquare]
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    exact le_antisymm h1 (not_lt.1 h2)
  · intro h
    exact ⟨le_of_eq h, by rw [openSquare, mem_setOf_eq, h]; exact lt_irrefl r⟩

/-- A mover is the identity on the boundary square `S`. -/
theorem IsSquareMover.eqOn_frontier {M N : Plane → Plane} (h : IsSquareMover c r M N) :
    EqOn M id (frontier (closedSquare c r)) := by
  intro z hz
  rw [frontier_closedSquare, mem_setOf_eq] at hz
  exact h.fixes z (le_of_eq hz) hz

/-! ### The mover as a homeomorphism -/

/-- A mover of the square, packaged as a self-homeomorphism of the closed square. -/
noncomputable def IsSquareMover.homeomorph {M N : Plane → Plane} (h : IsSquareMover c r M N) :
    closedSquare c r ≃ₜ closedSquare c r where
  toFun z := ⟨M z, h.mapsTo z.2⟩
  invFun z := ⟨N z, h.mapsTo_inv z.2⟩
  left_inv z := Subtype.ext (h.invOn.1 z.2)
  right_inv z := Subtype.ext (h.invOn.2 z.2)
  continuous_toFun := h.continuousOn.restrict.subtype_mk _
  continuous_invFun := h.continuousOn_inv.restrict.subtype_mk _

@[simp] theorem IsSquareMover.homeomorph_apply {M N : Plane → Plane}
    (h : IsSquareMover c r M N) (z : closedSquare c r) :
    (h.homeomorph z : Plane) = M z := rfl

@[simp] theorem IsSquareMover.homeomorph_symm_apply {M N : Plane → Plane}
    (h : IsSquareMover c r M N) (z : closedSquare c r) :
    (h.homeomorph.symm z : Plane) = N z := rfl

/-! ### The point-set kernel of skeleton agreement

The blueprint's Proposition (Skeleton agreement) says that the limit map `F`, defined at `x`
as the unique point of the nested intersection `⋂ n, T n x` of closed target stars, agrees
with every finite skeleton map: if `x ∈ G_N ∩ D` then `F x = g_N x`. Its proof is one line of
point-set topology once the combinatorics is in place — the value `g_N x` lies in `T n x` for
every `n ≥ N`, hence in the intersection, hence is *the* point of the intersection.

That one line is what follows. The proposition itself cannot be stated in this development
yet: matched cell structures, carriers, stars, the skeleton homeomorphisms `g_n` and the limit
map `F` do not exist here. What is proved is exactly the implication the proposition rests on,
with the nested stars as an abstract antitone sequence of shrinking compacta and `g_N x` as an
abstract point of all late terms. -/

/-- If the terms of an antitone sequence of nonempty compacta have diameters tending to zero,
and a point lies in every term from some index on, then that point is the unique point of the
intersection. Blueprint Proposition (Skeleton agreement), stripped of the cell apparatus:
read `K n` as the closed target star `T n x` and `v` as the skeleton value `g_N x`. -/
theorem iInter_eq_singleton_of_mem_tail {K : ℕ → Set Plane} {v : Plane} {N : ℕ}
    (hne : ∀ n, (K n).Nonempty) (hK : ∀ n, IsCompact (K n)) (hmono : Antitone K)
    (hdiam : Filter.Tendsto (fun n => diam (K n)) Filter.atTop (nhds 0))
    (hv : ∀ n, N ≤ n → v ∈ K n) : ⋂ n, K n = {v} := by
  obtain ⟨p, hp⟩ := eq_singleton_iInter_of_diam_tendsto_zero hne hK hmono hdiam
  have hvmem : v ∈ ⋂ n, K n := by
    refine mem_iInter.2 fun n => ?_
    rcases le_total N n with h | h
    · exact hv n h
    · exact hmono h (hv N le_rfl)
  rw [hp] at hvmem
  rw [hp, mem_singleton_iff.1 hvmem]

end Plane

end Schoenflies

end

-- Schoenflies.Polygonal
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/



/-!
# Polygonal sets, and segments as arcs

`IsPolygonal` is the blueprint's set-level predicate: a finite union of line segments, which
here is exactly the carrier of some vertex list.

The theorem the plane-graph layer needs from this module is `isArcBetween_segment`: a
*nondegenerate* segment is an arc between its endpoints. It is what makes the drawing
condition free for a polygonal plane graph — an edge's arc obligation is discharged by the
segment itself, and the distinctness of its ends is already part of well-formedness.

## Blueprint

* `IsPolygonal` — §1, "an arc or curve is polygonal if it is a finite union of line segments".
* `isArcBetween_segment` — a nondegenerate segment is an arc between its endpoints.
-/

open Metric Set

namespace Schoenflies

/-- A set is polygonal when it is the carrier of a finite vertex list, that is, a finite union
of line segments. -/
def IsPolygonal (A : Set Plane) : Prop := ∃ vs : List Plane, A = poly vs

theorem IsPolygonal.isCompact {A : Set Plane} (h : IsPolygonal A) : IsCompact A := by
  obtain ⟨vs, rfl⟩ := h
  exact isCompact_poly vs

@[simp] theorem poly_pair (a b : Plane) : poly [a, b] = segment ℝ a b := by
  rw [poly_cons_cons, poly_singleton]
  exact union_eq_self_of_subset_right (singleton_subset_iff.2 (right_mem_segment ℝ a b))

theorem isPolygonal_segment (a b : Plane) : IsPolygonal (segment ℝ a b) :=
  ⟨[a, b], (poly_pair a b).symm⟩

/-- `lineMap a b` is injective on the unit interval exactly when the segment is
nondegenerate: two parameters differ by a multiple of `b - a`. Exposed separately because the
plane-graph drawing condition asks for the parametrization, not just its image. -/
theorem injOn_lineMap {a b : Plane} (hab : a ≠ b) :
    Set.InjOn (AffineMap.lineMap a b : ℝ → Plane) I := by
  intro s _ t _ hst
  have hba : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  have key : (s - t) • (b - a) = 0 := by
    simp only [AffineMap.lineMap_apply_module] at hst
    linear_combination (norm := module) hst
  rcases smul_eq_zero.1 key with h | h
  · linarith
  · exact absurd h hba

/-- A nondegenerate segment is an arc between its endpoints, parametrized by
`AffineMap.lineMap a b`. -/
theorem isArcBetween_segment {a b : Plane} (hab : a ≠ b) :
    IsArcBetween (segment ℝ a b) a b := by
  refine ⟨AffineMap.lineMap a b, AffineMap.lineMap_continuous.continuousOn, ?_, ?_, ?_, ?_⟩
  · exact injOn_lineMap hab
  · rw [segment_eq_image_lineMap]
  · simp
  · simp

theorem isArc_segment {a b : Plane} (hab : a ≠ b) : IsArc (segment ℝ a b) :=
  (isArcBetween_segment hab).isArc

/-- **A polygonal set is carried by a vertex list running from any of its points to any other.**
The list is written with its two ends displayed, so no `List.head`/`List.getLast` obligations
appear. -/
theorem exists_poly_anchored : ∀ (vs : List Plane), vs ≠ [] → ∀ z w : Plane,
    z ∈ poly vs → w ∈ poly vs → ∃ mid : List Plane, poly (z :: (mid ++ [w])) = poly vs := by
  intro vs
  induction vs with
  | nil => exact fun h => absurd rfl h
  | cons u tl ih =>
    rcases tl with _ | ⟨v, rest⟩
    · -- A one-point carrier: both ends are that point.
      intro _ z w hz hw
      rw [poly_singleton, Set.mem_singleton_iff] at hz hw
      subst hz; subst hw
      exact ⟨[], by simp [segment_same]⟩
    · intro _ z w hz hw
      have hne : (v :: rest) ≠ [] := List.cons_ne_nil v rest
      have hv : v ∈ poly (v :: rest) := mem_poly_of_mem (List.mem_cons_self ..)
      rw [poly_cons_cons] at hz hw
      -- `segment z u ⊆ segment u v` for `z` on the first edge, and likewise for `w`.
      have hsub : ∀ p ∈ segment ℝ u v, segment ℝ p u ⊆ segment ℝ u v := fun p hp =>
        (convex_segment u v).segment_subset hp (left_mem_segment ℝ u v)
      have hsub' : ∀ p ∈ segment ℝ u v, segment ℝ u p ⊆ segment ℝ u v := fun p hp =>
        (convex_segment u v).segment_subset (left_mem_segment ℝ u v) hp
      rcases hz with hz | hz
      · rcases hw with hw | hw
        · -- Both ends on the first edge: run out along the rest of the list and back.
          obtain ⟨Z, hZ⟩ := ih hne v v hv hv
          refine ⟨u :: v :: (Z ++ [v, v, u]), ?_⟩
          have hlast : (z :: u :: (v :: (Z ++ [v]))).getLast (by simp) = v := by
            simp
          have hsplit : z :: ((u :: v :: (Z ++ [v, v, u])) ++ [w])
              = (z :: u :: (v :: (Z ++ [v]))) ++ (v :: u :: [w]) := by
            simp
          have h1 : poly (z :: u :: (v :: (Z ++ [v])))
              = segment ℝ z u ∪ (segment ℝ u v ∪ poly (v :: rest)) := by
            rw [poly_cons_cons, poly_cons_cons, hZ]
          have h2 : poly (v :: u :: [w]) = segment ℝ u v ∪ segment ℝ u w := by
            rw [poly_cons_cons, poly_pair, segment_symm ℝ v u]
          have hd1 : segment ℝ z u ⊆ segment ℝ u v ∪ poly (v :: rest) :=
            (hsub z hz).trans Set.subset_union_left
          have hd2 : segment ℝ u v ∪ segment ℝ u w ⊆ segment ℝ u v ∪ poly (v :: rest) :=
            Set.union_subset Set.subset_union_left ((hsub' w hw).trans Set.subset_union_left)
          rw [hsplit, poly_append (by simp) v (u :: [w]) hlast, h1, h2, poly_cons_cons,
            Set.union_eq_self_of_subset_left hd1, Set.union_eq_self_of_subset_right hd2]
        · -- The far end is on the rest: append its list to the first edge.
          obtain ⟨Y, hY⟩ := ih hne v w hv hw
          refine ⟨u :: v :: Y, ?_⟩
          have hsplit : z :: ((u :: v :: Y) ++ [w]) = z :: u :: (v :: (Y ++ [w])) := by simp
          have hd1 : segment ℝ z u ⊆ segment ℝ u v ∪ poly (v :: rest) :=
            (hsub z hz).trans Set.subset_union_left
          rw [hsplit, poly_cons_cons, poly_cons_cons, hY, poly_cons_cons,
            Set.union_eq_self_of_subset_left hd1]
      · rcases hw with hw | hw
        · -- The near end is on the rest: run to `v`, then out along the first edge.
          obtain ⟨X, hX⟩ := ih hne z v hz hv
          refine ⟨X ++ [v, v, u], ?_⟩
          have hlast : (z :: (X ++ [v])).getLast (by simp) = v := by simp
          have hsplit : z :: ((X ++ [v, v, u]) ++ [w]) = (z :: (X ++ [v])) ++ (v :: u :: [w]) := by
            simp
          have h2 : poly (v :: u :: [w]) = segment ℝ u v ∪ segment ℝ u w := by
            rw [poly_cons_cons, poly_pair, segment_symm ℝ v u]
          rw [hsplit, poly_append (by simp) v (u :: [w]) hlast, hX, h2, poly_cons_cons,
            Set.union_eq_self_of_subset_right (hsub' w hw), Set.union_comm]
        · -- Both ends on the rest: run from one to `v`, out and back along the first edge, on.
          obtain ⟨X, hX⟩ := ih hne z v hz hv
          obtain ⟨Y, hY⟩ := ih hne v w hv hw
          refine ⟨X ++ [v, v, u] ++ (v :: Y), ?_⟩
          have hlast : (z :: (X ++ [v])).getLast (by simp) = v := by simp
          have hsplit : z :: ((X ++ [v, v, u] ++ (v :: Y)) ++ [w])
              = (z :: (X ++ [v])) ++ (v :: u :: (v :: (Y ++ [w]))) := by simp
          have h2 : poly (v :: u :: (v :: (Y ++ [w])))
              = segment ℝ u v ∪ (segment ℝ u v ∪ poly (v :: rest)) := by
            rw [poly_cons_cons, poly_cons_cons, hY, segment_symm ℝ v u]
          have hd1 : segment ℝ u v ⊆ segment ℝ u v ∪ poly (v :: rest) := Set.subset_union_left
          have hd2 : poly (v :: rest) ⊆ segment ℝ u v ∪ poly (v :: rest) := Set.subset_union_right
          rw [hsplit, poly_append (by simp) v (u :: (v :: (Y ++ [w]))) hlast, hX, h2,
            poly_cons_cons, Set.union_eq_self_of_subset_left hd1,
            Set.union_eq_self_of_subset_left hd2]

/-- **Two polygonal sets that meet have a polygonal union.** Anchor both lists at a common
point and concatenate. -/
theorem IsPolygonal.union {A B : Set Plane} (hA : IsPolygonal A) (hB : IsPolygonal B)
    (hmeet : (A ∩ B).Nonempty) : IsPolygonal (A ∪ B) := by
  obtain ⟨vs, rfl⟩ := hA
  obtain ⟨ws, rfl⟩ := hB
  obtain ⟨z, hzA, hzB⟩ := hmeet
  have hvs : vs ≠ [] := by rintro rfl; exact hzA
  have hws : ws ≠ [] := by rintro rfl; exact hzB
  obtain ⟨X, hX⟩ := exists_poly_anchored vs hvs z z hzA hzA
  obtain ⟨Y, hY⟩ := exists_poly_anchored ws hws z z hzB hzB
  refine ⟨(z :: (X ++ [z])) ++ (z :: (Y ++ [z])), ?_⟩
  have hlast : (z :: (X ++ [z])).getLast (by simp) = z := by simp
  rw [poly_append (by simp) z (Y ++ [z]) hlast, hX, hY]

end Schoenflies

end

-- Schoenflies.SegmentMeet
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/


/-!
# How two segments meet

Two segments meet in nothing, or in a segment. The blueprint says "the empty set, one
point, or one closed interval" (Lemma 3.7, polygonal overlay); a point *is* a segment with
equal endpoints, so the statement folds to a dichotomy, and that is the form the overlay
wants — it subdivides at the endpoints of whatever the meet turns out to be, and a
degenerate meet contributes one subdivision point.

No case analysis on whether the segments are parallel, and no determinant. The meet is
compact and convex, so its preimage under the parametrization `lineMap a b` is a compact
convex subset of `ℝ`, hence a closed interval; pushing that interval forward is a segment.

## Blueprint

* `segment_inter_segment` — the meet dichotomy used by Lemma 3.7.
-/

open Metric Set

namespace Schoenflies

/-- Two segments meet in nothing, or in a segment. -/
theorem segment_inter_segment (a b c d : Plane)
    (hne : (segment ℝ a b ∩ segment ℝ c d).Nonempty) :
    ∃ p q : Plane, segment ℝ a b ∩ segment ℝ c d = segment ℝ p q := by
  set S : Set Plane := segment ℝ a b ∩ segment ℝ c d with hSdef
  have hScompact : IsCompact S := (isCompact_segment a b).inter (isCompact_segment c d)
  have hSconvex : Convex ℝ S := (convex_segment a b).inter (convex_segment c d)
  -- Pull the meet back along the parametrization of the first segment.
  set f : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap a b with hfdef
  set T : Set ℝ := Icc 0 1 ∩ f ⁻¹' S with hTdef
  -- `T` carries `S` forward. Note this needs no injectivity of `f`, so the degenerate case
  -- `a = b` is not a separate case.
  have himage : f '' T = S := by
    refine subset_antisymm (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨t, ht, rfl⟩ := hx
      exact ht.2
    · have : x ∈ segment ℝ a b := hx.1
      rw [segment_eq_image_lineMap] at this
      obtain ⟨t, ht, rfl⟩ := this
      exact ⟨t, ⟨ht, hx⟩, rfl⟩
  have hTne : T.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    have : x ∈ f '' T := by rw [himage]; exact hx
    obtain ⟨t, ht, -⟩ := this
    exact ⟨t, ht⟩
  have hTcompact : IsCompact T :=
    isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.inter (hScompact.isClosed.preimage AffineMap.lineMap_continuous))
      inter_subset_left
  have hTconvex : Convex ℝ T := (convex_Icc 0 1).inter (hSconvex.affine_preimage f)
  -- A nonempty compact convex subset of `ℝ` is a closed interval.
  obtain ⟨t₀, t₁, hTIcc⟩ : ∃ t₀ t₁, T = Icc t₀ t₁ :=
    ⟨_, _, eq_Icc_of_connected_compact ⟨hTne, hTconvex.isPreconnected⟩ hTcompact⟩
  have hle : t₀ ≤ t₁ := by
    rw [hTIcc] at hTne
    exact nonempty_Icc.1 hTne
  exact ⟨f t₀, f t₁, by rw [← himage, hTIcc, ← segment_eq_Icc hle, image_segment]⟩

end Schoenflies

end

-- Schoenflies.PolygonalCarrier
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/


/-!
# Polygonal connectedness over a carrier

`Schoenflies.exists_poly_of_isPreconnected` joins two points of an *open* connected subset
of the plane by a polygonal path. The redrawing argument needs the same conclusion for a
carrier that is **not** open in the plane: the ambient set there is the plane minus finitely
many open squares, and the basic neighbourhood of a point on a square's boundary is a
half-disk or a three-quarter disk rather than a ball.

This module restates the clopen argument over an arbitrary carrier `C`. The only hypothesis
on `C` is that it is *locally polygonally connected*: every point has a relatively open
neighbourhood all of whose points it reaches by a polygonal path inside `C`. Openness of `C`
is used nowhere; the ball of the classical proof appears only in
`isLocallyPolyConnected_of_isOpen`, which is what recovers the old statement.

## Blueprint

Brick B6 of `lem:polygonal-redrawing` (H6): polygonal connectivity one level up.

* `PolyReaches` — "joined by a polygonal path inside `C`", as an inductive relation.
  **Note for the integrator:** `Schoenflies/LocallyPolygonal.lean` is being written
  concurrently and defines a relation of the same meaning; the two want unifying.
* `IsLocallyPolyConnected` — the hypothesis replacing openness.
* `PolyReaches.of_isPreconnected` — Lemma 1.1 (polygonal connectedness) over a carrier.
* `exists_poly_of_isPreconnected'` — the old `exists_poly_of_isPreconnected` re-derived from
  it, verbatim; the `example` below it is a machine check that the statements agree.
-/

open Metric Set

namespace Schoenflies

variable {C D : Set Plane} {x y z : Plane}

/-! ### Joined by a polygonal path inside a carrier -/

/-- `PolyReaches C x y`: there is a polygonal path from `x` to `y` all of whose segments lie
in `C`. Built at the far end — a path is extended by one segment at a time — because that is
the shape both halves of the clopen argument use. `refl` carries `x ∈ C` so that a constant
path witnesses membership, matching `poly [x] = {x}`. -/
inductive PolyReaches (C : Set Plane) (x : Plane) : Plane → Prop
  | refl (hx : x ∈ C) : PolyReaches C x x
  | step {y z : Plane} (h : PolyReaches C x y) (hseg : segment ℝ y z ⊆ C) : PolyReaches C x z

namespace PolyReaches

/-- A single segment inside `C` is already a polygonal path. -/
theorem of_segment (hseg : segment ℝ x y ⊆ C) : PolyReaches C x y :=
  (PolyReaches.refl (hseg (left_mem_segment ℝ x y))).step hseg

theorem left_mem (h : PolyReaches C x y) : x ∈ C := by
  induction h with
  | refl hx => exact hx
  | step _ _ ih => exact ih

theorem right_mem (h : PolyReaches C x y) : y ∈ C := by
  induction h with
  | refl hx => exact hx
  | @step _ z _ hseg _ => exact hseg (right_mem_segment ℝ _ z)

theorem trans (h₁ : PolyReaches C x y) (h₂ : PolyReaches C y z) : PolyReaches C x z := by
  induction h₂ with
  | refl _ => exact h₁
  | step _ hseg ih => exact ih.step hseg

/-- Symmetry: a path is run backwards one segment at a time, each reversed segment being the
same set. -/
theorem symm (h : PolyReaches C x y) : PolyReaches C y x := by
  induction h with
  | refl hx => exact PolyReaches.refl hx
  | @step y z _ hseg ih =>
    -- The last segment, reversed, joins `z` back to `y`; then follow the shorter path back.
    exact (of_segment (by rwa [segment_symm])).trans ih

theorem mono (hCD : C ⊆ D) (h : PolyReaches C x y) : PolyReaches D x y := by
  induction h with
  | refl hx => exact PolyReaches.refl (hCD hx)
  | step _ hseg ih => exact ih.step (hseg.trans hCD)

end PolyReaches

/-! ### The relation and the vertex-list representation agree -/

/-- A polygonal path in the sense of `PolyReaches` yields a vertex list with the carrier of
its polygon inside `C`. This is `poly_concat` used once per `step`. -/
theorem PolyReaches.exists_poly (h : PolyReaches C x y) :
    ∃ vs : List Plane, ∃ hne : vs ≠ [], poly vs ⊆ C ∧ vs.head hne = x ∧ vs.getLast hne = y := by
  induction h with
  | refl hx => exact ⟨[x], by simp, by simpa using hx, rfl, rfl⟩
  | @step _ z _ hseg ih =>
    obtain ⟨vs, hne, hsub, hhead, hlast⟩ := ih
    refine ⟨vs ++ [z], by simp, ?_, ?_, ?_⟩
    · rw [poly_concat hne z, hlast]
      exact union_subset hsub hseg
    · rw [List.head_append_of_ne_nil hne]; exact hhead
    · simp

/-- Conversely a vertex list whose polygon lies in `C` joins its ends. -/
theorem polyReaches_of_poly_subset : ∀ {vs : List Plane} (hne : vs ≠ []), poly vs ⊆ C →
    PolyReaches C (vs.head hne) (vs.getLast hne)
  | [], hne, _ => absurd rfl hne
  | [v], _, hsub => PolyReaches.refl (hsub (by simp))
  | u :: v :: rest, _, hsub => by
    rw [poly_cons_cons] at hsub
    have hstep : PolyReaches C u v :=
      PolyReaches.of_segment (subset_union_left.trans hsub)
    have hrest := polyReaches_of_poly_subset (List.cons_ne_nil v rest)
      (subset_union_right.trans hsub)
    rw [List.getLast_cons (List.cons_ne_nil v rest)]
    exact hstep.trans hrest

/-! ### Local polygonal connectedness -/

/-- `C` is locally polygonally connected when every point of `C` has a relatively open
neighbourhood in `C` each of whose points it reaches by a polygonal path inside `C`.

The neighbourhood is presented as `V ∩ C` for an ambient open `V`, which is exactly what a
relatively open neighbourhood is; the paths are only required to stay inside `C`, not inside
the neighbourhood, since that is all the clopen argument uses and it is the weaker demand on
a producer. Ball, half-disk and three-quarter disk all qualify. -/
def IsLocallyPolyConnected (C : Set Plane) : Prop :=
  ∀ w ∈ C, ∃ V : Set Plane, IsOpen V ∧ w ∈ V ∧ ∀ z ∈ V ∩ C, PolyReaches C w z

/-- The relative-openness step, stated once because the clopen argument uses it twice — for
the reachable set and, run backwards, for its relative complement.

A subset of `C` closed under "reach one more point of `C` by a polygonal path" is relatively
open in `C`. The witness is the union of all ambient open sets that are polygonally attached
to a point of `S`; no choice is needed to assemble it. -/
theorem isRelOpen_of_polyReaches_stable (hloc : IsLocallyPolyConnected C) {S : Set Plane}
    (hS : S ⊆ C) (hstable : ∀ w ∈ S, ∀ z ∈ C, PolyReaches C w z → z ∈ S) :
    ∃ U : Set Plane, IsOpen U ∧ S ⊆ U ∧ U ∩ C ⊆ S := by
  refine ⟨⋃₀ {V : Set Plane | IsOpen V ∧ ∃ w ∈ S, ∀ z ∈ V ∩ C, PolyReaches C w z},
    isOpen_sUnion fun V hV => hV.1, fun w hw => ?_, ?_⟩
  · obtain ⟨V, hVopen, hwV, hVreach⟩ := hloc w (hS hw)
    exact ⟨V, ⟨hVopen, w, hw, hVreach⟩, hwV⟩
  · rintro z ⟨⟨V, ⟨_, w, hwS, hVreach⟩, hzV⟩, hzC⟩
    exact hstable w hwS z hzC (hVreach z ⟨hzV, hzC⟩)

/-! ### The theorem -/

/-- Lemma 1.1 (polygonal connectedness) over a carrier: in a relatively connected, locally
polygonally connected set, any two points are joined by a polygonal path inside the set.

The proof is the clopen argument. The points reachable from `x` are relatively open in `C`,
and so are the unreachable ones — the same lemma, since "unreachable" is stable under
reaching too, by symmetry. `IsPreconnected C` then forbids the split. -/
theorem PolyReaches.of_isPreconnected (hloc : IsLocallyPolyConnected C)
    (hconn : IsPreconnected C) (hx : x ∈ C) (hy : y ∈ C) : PolyReaches C x y := by
  by_contra hxy
  set R : Set Plane := {w | w ∈ C ∧ PolyReaches C x w} with hRdef
  obtain ⟨U, hUopen, hRU, hUR⟩ :=
    isRelOpen_of_polyReaches_stable hloc (S := R) (fun _ hw => hw.1)
      (fun _ hw _ hzC hreach => ⟨hzC, hw.2.trans hreach⟩)
  obtain ⟨U', hU'open, hRU', hU'R⟩ :=
    isRelOpen_of_polyReaches_stable hloc (S := C \ R) (fun _ hw => hw.1)
      (fun w hw z hzC hreach => ⟨hzC, fun hzR => hw.2 ⟨hw.1, hzR.2.trans hreach.symm⟩⟩)
  obtain ⟨w, hwC, hwU, hwU'⟩ := hconn U U' hUopen hU'open
    (fun v hv => (em (v ∈ R)).imp (fun h => hRU h) (fun h => hRU' ⟨hv, h⟩))
    ⟨x, hx, hRU ⟨hx, PolyReaches.refl hx⟩⟩
    ⟨y, hy, hRU' ⟨hy, fun h => hxy h.2⟩⟩
  exact (hU'R ⟨hwU', hwC⟩).2 (hUR ⟨hwU, hwC⟩)

/-- The vertex-list reading of the carrier theorem, matching the shape `PolyPath` delivers. -/
theorem exists_poly_of_isPreconnected_of_locally (hloc : IsLocallyPolyConnected C)
    (hconn : IsPreconnected C) (hx : x ∈ C) (hy : y ∈ C) :
    ∃ vs : List Plane, ∃ h : vs ≠ [], poly vs ⊆ C ∧ vs.head h = x ∧ vs.getLast h = y :=
  (PolyReaches.of_isPreconnected hloc hconn hx hy).exists_poly

/-! ### Producers of the hypothesis -/

/-- Two convex pieces of `C` that meet make one polygonally connected piece: the bent path
through a common point. This is the shape brick B5 needs for the corner neighbourhood, which
is a disk minus an open quadrant — the union of two half-disks. -/
theorem polyReaches_union_of_convex {S T : Set Plane} (hS : Convex ℝ S) (hT : Convex ℝ T)
    (hST : (S ∩ T).Nonempty) (hsub : S ∪ T ⊆ C) (hx : x ∈ S ∪ T) (hy : y ∈ S ∪ T) :
    PolyReaches C x y := by
  obtain ⟨p, hpS, hpT⟩ := hST
  have hSC : ∀ {a b}, a ∈ S → b ∈ S → PolyReaches C a b := fun ha hb =>
    PolyReaches.of_segment ((hS.segment_subset ha hb).trans (subset_union_left.trans hsub))
  have hTC : ∀ {a b}, a ∈ T → b ∈ T → PolyReaches C a b := fun ha hb =>
    PolyReaches.of_segment ((hT.segment_subset ha hb).trans (subset_union_right.trans hsub))
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hSC hx hy
  · exact (hSC hx hpS).trans (hTC hpT hy)
  · exact (hTC hx hpT).trans (hSC hpS hy)
  · exact hTC hx hy

/-- An open set is locally polygonally connected: the balls it contains are convex. This is
the only place a ball appears, and it is what recovers the old statement. -/
theorem isLocallyPolyConnected_of_isOpen (hC : IsOpen C) : IsLocallyPolyConnected C := by
  intro w hw
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hC w hw
  exact ⟨ball w r, isOpen_ball, mem_ball_self hr, fun z hz =>
    PolyReaches.of_segment
      (((convex_ball w r).segment_subset (mem_ball_self hr) hz.1).trans hball)⟩

/-- `PolyPath.exists_poly_of_isPreconnected`, re-derived from the carrier version. -/
theorem exists_poly_of_isPreconnected' {Ω : Set Plane} {x y : Plane} (hΩ : IsOpen Ω)
    (hconn : IsPreconnected Ω) (hx : x ∈ Ω) (hy : y ∈ Ω) :
    ∃ vs : List Plane, ∃ h : vs ≠ [], poly vs ⊆ Ω ∧ vs.head h = x ∧ vs.getLast h = y :=
  exists_poly_of_isPreconnected_of_locally (isLocallyPolyConnected_of_isOpen hΩ) hconn hx hy

-- The generalisation is genuine: this `rfl` typechecks only if the statement above is
-- literally the one `PolyPath` proves, proof irrelevance doing the rest.
example : @exists_poly_of_isPreconnected = @exists_poly_of_isPreconnected' := rfl

end Schoenflies

end

-- Schoenflies.LocallyPolygonal
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/




/-!
# The plane minus finitely many open squares is locally polygonally connected

This is brick B5 of the polygonal-redrawing argument. The redrawing cuts an open axis-parallel
square out of the plane around each vertex of the graph; what the rest of the argument needs of
the leftover set `M` is that it is *locally polygonally connected* — every point of `M` has a
relatively open neighbourhood all of whose points are joined to each other by polygonal paths
running inside `M`. That is what feeds the clopen argument one level up (brick B6), where the
basic open piece is no longer a ball.

The informal description of the three basic shapes — a disk away from every square, a half-disk
against one side, a three-quarter disk at a corner — suggests an angular case analysis. There is
none here. Both the squares and the basic neighbourhoods are axis-parallel, so each shape is an
intersection of a small square with the complement of an open square, and

* the complement of an open square is the union of the four closed coordinate half-planes that
  bound it (`Plane.compl_openSquare_subset_iUnion`);
* intersecting with a small square gives four *rectangles*, each convex;
* if the small square is small enough, each of those rectangles is either empty or contains the
  centre `p` (`Plane.exists_radius_sides`).

A union of convex sets with a common point is polygonally connected by two segments through that
point, which is `isLocallyPolyConnAt_of_star`. The three shapes are then just the three ways the
list of nonempty pieces can come out (one, two adjacent, or two adjacent again with `p` on the
corner) and none of them has to be named.

The passage from one square to finitely many is a shrinking step: since the closed squares are
pairwise disjoint, a point lies in at most one of them, and a small enough neighbourhood of any
point misses all the others outright, so `M` looks locally exactly like the one-square case.

## Blueprint

* `PolyConnIn` — "joined by a polygonal path inside `S`"; the relation Lemma 1.1 produces.
* `IsLocallyPolyConn` — the local form of polygonal connectedness, brick B5's conclusion.
* `polyConnIn_of_convex`, `polyConnIn_union_of_convex` — a rectangle, and two rectangles that
  meet, are polygonally connected.
* `Plane.sideHalfPlane`, `Plane.sideGap` — the four half-planes bounding a square and the room
  between a point and each of them.
* `isLocallyPolyConnAt_compl_openSquare` — the one-square case: the complement of any open
  square is locally polygonally connected, at every point of the plane.
* `isLocallyPolyConn_compl_biUnion` — brick B5: the plane minus finitely many open squares with
  pairwise disjoint closures is locally polygonally connected.
-/

open Metric Set

namespace Schoenflies

open Plane

variable {S T : Set Plane} {x y z : Plane}

/-! ### Two list lemmas about `poly`

`PolyPath.lean` has `poly_concat`, which extends a vertex list by a single vertex. Transitivity
and symmetry of polygonal connectedness need the two-list versions; both are general facts about
`poly` and belong beside `poly_concat` rather than here. -/

/-- Reversing a vertex list does not move its carrier. -/
theorem poly_reverse : ∀ vs : List Plane, poly vs.reverse = poly vs
  | [] => by simp
  | [v] => by simp
  | u :: v :: tl => by
    rw [List.reverse_cons, poly_concat (by simp) u, poly_reverse (v :: tl),
      List.getLast_reverse (by simp), List.head_cons, poly_cons_cons, segment_symm]
    exact union_comm _ _

/-! ### Polygonal connectedness inside a set -/

/-- `x` and `y` are joined by a polygonal path lying inside `S`.

This is the relation `exists_poly_of_isPreconnected` produces; naming it lets the local statement
below be phrased without repeating the vertex-list existential. -/
def PolyConnIn (S : Set Plane) (x y : Plane) : Prop :=
  ∃ vs : List Plane, ∃ h : vs ≠ [], poly vs ⊆ S ∧ vs.head h = x ∧ vs.getLast h = y

theorem PolyConnIn.refl (hx : x ∈ S) : PolyConnIn S x x :=
  ⟨[x], by simp, by simpa using hx, rfl, rfl⟩

/-- A point joined to anything lies in the set: the carrier contains the head. -/
theorem PolyConnIn.left_mem (h : PolyConnIn S x y) : x ∈ S := by
  obtain ⟨vs, hne, hsub, hhead, -⟩ := h
  exact hhead ▸ hsub (head_mem_poly hne)

theorem PolyConnIn.right_mem (h : PolyConnIn S x y) : y ∈ S := by
  obtain ⟨vs, hne, hsub, -, hlast⟩ := h
  exact hlast ▸ hsub (getLast_mem_poly hne)

theorem PolyConnIn.mono (h : PolyConnIn S x y) (hST : S ⊆ T) : PolyConnIn T x y := by
  obtain ⟨vs, hne, hsub, hhead, hlast⟩ := h
  exact ⟨vs, hne, hsub.trans hST, hhead, hlast⟩

theorem PolyConnIn.trans (hxy : PolyConnIn S x y) (hyz : PolyConnIn S y z) :
    PolyConnIn S x z := by
  obtain ⟨vs, hv, hvS, hvh, hvl⟩ := hxy
  obtain ⟨ws, hw, hwS, hwh, hwl⟩ := hyz
  obtain ⟨w, rest, rfl⟩ := List.exists_cons_of_ne_nil hw
  simp only [List.head_cons] at hwh
  subst hwh
  refine ⟨vs ++ w :: rest, by simp, ?_, ?_, ?_⟩
  · rw [poly_append hv w rest hvl]; exact union_subset hvS hwS
  · rw [List.head_append_of_ne_nil hv]; exact hvh
  · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil w rest)]; exact hwl

theorem PolyConnIn.symm (h : PolyConnIn S x y) : PolyConnIn S y x := by
  obtain ⟨vs, hv, hvS, hvh, hvl⟩ := h
  refine ⟨vs.reverse, by simpa using hv, ?_, ?_, ?_⟩
  · rw [poly_reverse]; exact hvS
  · rw [List.head_reverse]; exact hvl
  · rw [List.getLast_reverse]; exact hvh

/-- Convexity is the base case: the segment is already a polygonal path. -/
theorem polyConnIn_of_convex {C : Set Plane} (hC : Convex ℝ C) (hCS : C ⊆ S)
    (hx : x ∈ C) (hy : y ∈ C) : PolyConnIn S x y :=
  ⟨[x, y], by simp, by
    rw [poly_cons_cons, poly_singleton]
    exact union_subset ((hC.segment_subset hx hy).trans hCS)
      (singleton_subset_iff.2 (hCS hy)), rfl, rfl⟩

/-- Two convex pieces that meet are polygonally connected in their union — two segments through
a common point. This is the "two rectangles meeting in a rectangle" step, with the shape of the
overlap irrelevant: only that it is inhabited. -/
theorem polyConnIn_union_of_convex {C D : Set Plane} (hC : Convex ℝ C) (hD : Convex ℝ D)
    (hmeet : (C ∩ D).Nonempty) (hx : x ∈ C ∪ D) (hy : y ∈ C ∪ D) : PolyConnIn (C ∪ D) x y := by
  obtain ⟨w, hwC, hwD⟩ := hmeet
  have hxw : PolyConnIn (C ∪ D) x w := by
    rcases hx with hx | hx
    · exact polyConnIn_of_convex hC subset_union_left hx hwC
    · exact polyConnIn_of_convex hD subset_union_right hx hwD
  have hwy : PolyConnIn (C ∪ D) w y := by
    rcases hy with hy | hy
    · exact polyConnIn_of_convex hC subset_union_left hwC hy
    · exact polyConnIn_of_convex hD subset_union_right hwD hy
  exact hxw.trans hwy

/-! ### The local statement -/

/-- `S` is polygonally connected near `p`: some open `U` containing `p` has all the points of
`U ∩ S` joined to each other by polygonal paths *inside `S`*.

`U ∩ S` is the relative neighbourhood; stating it through an ambient open set avoids carrying a
subtype topology. Note the paths are required to lie in `S`, not in the neighbourhood — that is
the form brick B6's clopen argument consumes. -/
def IsLocallyPolyConnAt (S : Set Plane) (p : Plane) : Prop :=
  ∃ U : Set Plane, IsOpen U ∧ p ∈ U ∧ ∀ x ∈ U ∩ S, ∀ y ∈ U ∩ S, PolyConnIn S x y

/-- `S` is locally polygonally connected: polygonally connected near each of its points. -/
def IsLocallyPolyConn (S : Set Plane) : Prop := ∀ p ∈ S, IsLocallyPolyConnAt S p

/-- If the relative neighbourhood is itself convex there is nothing to do. -/
theorem isLocallyPolyConnAt_of_convex {U : Set Plane} {p : Plane} (hU : IsOpen U) (hpU : p ∈ U)
    (hUS : U ⊆ S) (hconv : Convex ℝ U) : IsLocallyPolyConnAt S p :=
  ⟨U, hU, hpU, fun _ hx _ hy => polyConnIn_of_convex hconv hUS hx.1 hy.1⟩

/-- The gluing step, and the whole geometric content of the three shapes: if the relative
neighbourhood is covered by convex pieces each of which is either empty or contains `p`, then
any two of its points are joined by two segments through `p`.

No piece is required to be nonempty and no piece is named, so the same statement covers the
disk, the half-disk and the three-quarter disk at once. -/
theorem isLocallyPolyConnAt_of_star {U : Set Plane} {p : Plane} {ι : Type*} {C : ι → Set Plane}
    (hU : IsOpen U) (hpU : p ∈ U) (hcover : U ∩ S ⊆ ⋃ i, C i) (hsub : ∀ i, C i ⊆ S)
    (hconv : ∀ i, Convex ℝ (C i)) (hstar : ∀ i, ∀ z ∈ C i, p ∈ C i) :
    IsLocallyPolyConnAt S p := by
  refine ⟨U, hU, hpU, fun x hx y hy => ?_⟩
  obtain ⟨i, hxi⟩ := mem_iUnion.1 (hcover hx)
  obtain ⟨j, hyj⟩ := mem_iUnion.1 (hcover hy)
  exact (polyConnIn_of_convex (hconv i) (hsub i) hxi (hstar i x hxi)).trans
    (polyConnIn_of_convex (hconv j) (hsub j) (hstar j y hyj) hyj)

/-! ### The four sides of a square -/

namespace Plane

/-- A coordinate description of the open square: it is the set of points within `r` of the
centre in each coordinate separately. -/
theorem mem_openSquare_iff (c : Plane) (r : ℝ) (x : Plane) :
    x ∈ openSquare c r ↔ ∀ i, |x i - c i| < r := by
  simp only [openSquare, mem_setOf_eq, supDist, supNorm, sub_apply, max_lt_iff,
    Fin.forall_fin_two]

/-- The centre of a square of positive radius is in it. -/
theorem mem_openSquare_self {p : Plane} {s : ℝ} (hs : 0 < s) : p ∈ openSquare p s := by
  simpa [openSquare] using hs

/-- Squares about a point grow with the radius. -/
theorem openSquare_mono {p : Plane} {s t : ℝ} (h : s ≤ t) : openSquare p s ⊆ openSquare p t :=
  fun _ hx => lt_of_lt_of_le hx h

/-- The closed half-plane on the far side of the `i`-th pair of sides of the square about `c` of
radius `r`; `b = true` picks the upper one. The four of them cover the complement of the square,
and each is convex, which is all the argument uses them for. -/
def sideHalfPlane (c : Plane) (r : ℝ) (i : Fin 2) (b : Bool) : Set Plane :=
  cond b {x | c i + r ≤ x i} {x | x i ≤ c i - r}

/-- How much room there is between `p` and the half-plane `sideHalfPlane c r i b`: positive
exactly when `p` is outside it, and an upper bound on a square radius that keeps a neighbourhood
of `p` clear of it. -/
noncomputable def sideGap (c : Plane) (r : ℝ) (p : Plane) (i : Fin 2) (b : Bool) : ℝ :=
  cond b ((c i + r) - p i) (p i - (c i - r))

theorem convex_sideHalfPlane (c : Plane) (r : ℝ) (i : Fin 2) (b : Bool) :
    Convex ℝ (sideHalfPlane c r i b) := by
  cases b
  · exact convex_coord_le i _
  · exact convex_coord_ge i _

/-- Each of the four half-planes misses the open square. -/
theorem sideHalfPlane_subset_compl (c : Plane) (r : ℝ) (i : Fin 2) (b : Bool) :
    sideHalfPlane c r i b ⊆ (openSquare c r)ᶜ := by
  intro x hx hmem
  have hlt := (mem_openSquare_iff c r x).1 hmem i
  rw [abs_lt] at hlt
  cases b
  · exact absurd (show x i ≤ c i - r from hx) (by linarith [hlt.1])
  · exact absurd (show c i + r ≤ x i from hx) (by linarith [hlt.2])

/-- The complement of an open square is covered by the four closed half-planes bounding it. -/
theorem compl_openSquare_subset_iUnion (c : Plane) (r : ℝ) :
    (openSquare c r)ᶜ ⊆ ⋃ ib : Fin 2 × Bool, sideHalfPlane c r ib.1 ib.2 := by
  intro x hx
  rw [mem_compl_iff, mem_openSquare_iff] at hx
  push Not at hx
  obtain ⟨i, hi⟩ := hx
  rcases le_abs.1 hi with h | h
  · exact mem_iUnion.2 ⟨(i, true), show c i + r ≤ x i by linarith⟩
  · exact mem_iUnion.2 ⟨(i, false), show x i ≤ c i - r by linarith⟩

/-- If the radius is at most the room between `p` and a half-plane, the square about `p` of that
radius misses the half-plane. No sign condition on the gap: when it is nonpositive the radius is
too, and the square is empty. -/
theorem openSquare_disjoint_sideHalfPlane {c : Plane} {r s : ℝ} {p : Plane} {i : Fin 2}
    {b : Bool} (hs : s ≤ sideGap c r p i b) :
    ∀ x ∈ openSquare p s, x ∉ sideHalfPlane c r i b := by
  intro x hx hmem
  have hlt := (mem_openSquare_iff p s x).1 hx i
  rw [abs_lt] at hlt
  cases b
  · exact absurd (show x i ≤ c i - r from hmem) (by
      simp only [sideGap, cond_false] at hs; linarith [hlt.1])
  · exact absurd (show c i + r ≤ x i from hmem) (by
      simp only [sideGap, cond_true] at hs; linarith [hlt.2])

/-- If there is no room between `p` and a half-plane, `p` is in it. -/
theorem mem_sideHalfPlane_of_sideGap_nonpos {c : Plane} {r : ℝ} {p : Plane} {i : Fin 2}
    {b : Bool} (h : sideGap c r p i b ≤ 0) : p ∈ sideHalfPlane c r i b := by
  cases b
  · simp only [sideGap, cond_false] at h
    exact show p i ≤ c i - r by linarith
  · simp only [sideGap, cond_true] at h
    exact show c i + r ≤ p i by linarith

/-- Each piece the sides of one square cut a small square into is an axis-parallel rectangle —
an intersection of four coordinate strips with one more coordinate half-plane — and is therefore
convex. This is the only property of the three basic shapes the argument uses. -/
theorem convex_openSquare_inter_sideHalfPlane (p : Plane) (s : ℝ) (c : Plane) (r : ℝ)
    (i : Fin 2) (b : Bool) : Convex ℝ (openSquare p s ∩ sideHalfPlane c r i b) :=
  (convex_openSquare p s).inter (convex_sideHalfPlane c r i b)

end Plane

/-! ### Choosing one radius for finitely many constraints -/

/-- A positive lower bound for whichever members of a finite family happen to be positive.
This is `exists_pos_le_of_finite` with the selection built in; the members that are nonpositive
impose nothing. -/
theorem exists_pos_le_of_pos {ι : Type*} [Finite ι] (d : ι → ℝ) :
    ∃ s > 0, ∀ i, 0 < d i → s ≤ d i := by
  obtain ⟨s, hs, hle⟩ :=
    exists_pos_le_of_finite (S := {i : ι | 0 < d i}) (Set.toFinite _) (f := d) fun _ hi => hi
  exact ⟨s, hs, fun i hi => hle i hi⟩

/-- A radius small enough that the square about `p` misses every side half-plane of the square
about `c` that `p` itself is outside of. -/
theorem Plane.exists_radius_sides (c : Plane) (r : ℝ) (p : Plane) :
    ∃ s > 0, ∀ ib : Fin 2 × Bool,
      ∀ z ∈ openSquare p s ∩ sideHalfPlane c r ib.1 ib.2,
        p ∈ openSquare p s ∩ sideHalfPlane c r ib.1 ib.2 := by
  obtain ⟨s, hs, hle⟩ := exists_pos_le_of_pos fun ib : Fin 2 × Bool => sideGap c r p ib.1 ib.2
  refine ⟨s, hs, fun ib z hz => ⟨?_, ?_⟩⟩
  · -- `p` is the centre of its own square, which is nonempty because `s > 0`.
    exact mem_openSquare_self hs
  · -- If there were room, the square about `p` would already miss this half-plane, and `z`
    -- could not be in it.
    by_contra hp
    exact openSquare_disjoint_sideHalfPlane
      (hle ib (lt_of_not_ge fun hcon => hp (mem_sideHalfPlane_of_sideGap_nonpos hcon))) z hz.1 hz.2

/-! ### The one-square case -/

/-- **The one-square case of brick B5.** The complement of an open axis-parallel square is
polygonally connected near every point of the plane.

The neighbourhood is a small square about `p`; intersected with the complement it becomes the
union of the four rectangles cut off by the sides of the big square, each convex and each either
empty or containing `p`. That is the disk / half-disk / three-quarter-disk trichotomy, with the
cases never distinguished. -/
theorem isLocallyPolyConnAt_compl_openSquare (c : Plane) (r : ℝ) (p : Plane) :
    IsLocallyPolyConnAt (openSquare c r)ᶜ p := by
  obtain ⟨s, hs, hstar⟩ := Plane.exists_radius_sides c r p
  refine isLocallyPolyConnAt_of_star (C := fun ib : Fin 2 × Bool =>
      openSquare p s ∩ sideHalfPlane c r ib.1 ib.2)
    (isOpen_openSquare p s) (mem_openSquare_self hs) ?_ ?_ ?_ hstar
  · rintro x ⟨hxU, hxM⟩
    obtain ⟨ib, hib⟩ := mem_iUnion.1 (compl_openSquare_subset_iUnion c r hxM)
    exact mem_iUnion.2 ⟨ib, hxU, hib⟩
  · exact fun ib => inter_subset_right.trans (sideHalfPlane_subset_compl c r ib.1 ib.2)
  · exact fun ib => convex_openSquare_inter_sideHalfPlane p s c r ib.1 ib.2

/-! ### Finitely many squares -/

/-- **Brick B5.** The plane minus finitely many open axis-parallel squares whose closed squares
are pairwise disjoint is locally polygonally connected.

Two steps. Away from all the closed squares a small square about `p` is convex and already
inside `M`. Otherwise `p` lies in exactly one closed square — exactly one, by disjointness — and
a small enough square about `p` misses all the others, so near `p` the set `M` *is* the
complement of that one open square and the previous theorem's decomposition applies verbatim. -/
theorem isLocallyPolyConn_compl_biUnion {A : Set Plane} (hA : A.Finite) (ρ : Plane → ℝ)
    (hdisj : ∀ c ∈ A, ∀ c' ∈ A, c ≠ c' →
      Disjoint (closedSquare c (ρ c)) (closedSquare c' (ρ c'))) :
    IsLocallyPolyConn ((⋃ c ∈ A, openSquare c (ρ c))ᶜ) := by
  intro p _
  -- The room between `p` and a square it is outside of, as a radius bound.
  have room : ∀ c : Plane, ρ c < supDist p c → ∀ s ≤ supDist p c - ρ c,
      ∀ x ∈ openSquare p s, x ∉ openSquare c (ρ c) := by
    intro c _ s hs x hx hmem
    have h₁ : supDist x p < s := hx
    have h₂ : supDist x c < ρ c := hmem
    have := supDist_triangle p x c
    rw [supDist_comm p x] at this
    linarith
  by_cases hnear : ∃ c₀ ∈ A, p ∈ closedSquare c₀ (ρ c₀)
  · -- `p` is in the closed square about `c₀`, hence outside every other closed square.
    obtain ⟨c₀, hc₀A, hpc₀⟩ := hnear
    have hfar : ∀ c ∈ A \ {c₀}, 0 < supDist p c - ρ c := by
      rintro c ⟨hcA, hcne⟩
      have : p ∉ closedSquare c (ρ c) :=
        Set.disjoint_left.1 (hdisj c₀ hc₀A c hcA fun h => hcne (h ▸ rfl)) hpc₀
      simp only [closedSquare, mem_setOf_eq, not_le] at this
      linarith
    obtain ⟨s₁, hs₁, hs₁le⟩ := exists_pos_le_of_finite (hA.sdiff (t := {c₀}))
      (f := fun c => supDist p c - ρ c) hfar
    obtain ⟨s₂, hs₂, hstar⟩ := Plane.exists_radius_sides c₀ (ρ c₀) p
    set s := min s₁ s₂ with hsdef
    have hs : 0 < s := lt_min hs₁ hs₂
    have hpU : p ∈ openSquare p s := mem_openSquare_self hs
    -- Near `p`, the set `M` is exactly the complement of the one open square about `c₀`.
    have hloc : openSquare p s ∩ (⋃ c ∈ A, openSquare c (ρ c))ᶜ
        ⊆ openSquare p s ∩ (openSquare c₀ (ρ c₀))ᶜ := by
      rintro x ⟨hxU, hxM⟩
      exact ⟨hxU, fun hcon => hxM (mem_biUnion hc₀A hcon)⟩
    have hback : ∀ x ∈ openSquare p s, x ∉ openSquare c₀ (ρ c₀) →
        x ∈ (⋃ c ∈ A, openSquare c (ρ c))ᶜ := by
      intro x hxU hx₀ hcon
      obtain ⟨c, hcA, hxc⟩ := mem_iUnion₂.1 hcon
      rcases eq_or_ne c c₀ with rfl | hcne
      · exact hx₀ hxc
      · exact room c (by linarith [hfar c ⟨hcA, hcne⟩]) s
          (le_trans (min_le_left _ _) (hs₁le c ⟨hcA, hcne⟩)) x hxU hxc
    refine isLocallyPolyConnAt_of_star (C := fun ib : Fin 2 × Bool =>
        openSquare p s ∩ sideHalfPlane c₀ (ρ c₀) ib.1 ib.2)
      (isOpen_openSquare p s) hpU ?_ ?_ ?_ ?_
    · rintro x hx
      obtain ⟨hxU, hx₀⟩ := hloc hx
      obtain ⟨ib, hib⟩ := mem_iUnion.1 (compl_openSquare_subset_iUnion c₀ (ρ c₀) hx₀)
      exact mem_iUnion.2 ⟨ib, hxU, hib⟩
    · rintro ib x ⟨hxU, hxH⟩
      exact hback x hxU (sideHalfPlane_subset_compl c₀ (ρ c₀) ib.1 ib.2 hxH)
    · exact fun ib => convex_openSquare_inter_sideHalfPlane p s c₀ (ρ c₀) ib.1 ib.2
    · -- Shrinking the radius from `s₂` to `s` keeps every nonempty piece through `p`.
      rintro ib z ⟨hzU, hzH⟩
      refine ⟨hpU, ?_⟩
      have : z ∈ openSquare p s₂ ∩ sideHalfPlane c₀ (ρ c₀) ib.1 ib.2 :=
        ⟨openSquare_mono (min_le_right s₁ s₂) hzU, hzH⟩
      exact (hstar ib z this).2
  · -- `p` is outside every closed square, so a small square about `p` lies wholly in `M`.
    push Not at hnear
    have hfar : ∀ c ∈ A, 0 < supDist p c - ρ c := by
      intro c hcA
      have := hnear c hcA
      simp only [closedSquare, mem_setOf_eq, not_le] at this
      linarith
    obtain ⟨s, hs, hsle⟩ := exists_pos_le_of_finite hA (f := fun c => supDist p c - ρ c) hfar
    refine isLocallyPolyConnAt_of_convex (isOpen_openSquare p s)
      (mem_openSquare_self hs) ?_ (convex_openSquare p s)
    intro x hx hcon
    obtain ⟨c, hcA, hxc⟩ := mem_iUnion₂.1 hcon
    exact room c (by linarith [hfar c hcA]) s (hsle c hcA) x hx hxc

end Schoenflies

end

-- Schoenflies.Graph.Component
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/



/-!
# Components and shortest paths

The two prerequisites of the relative ear decomposition (`lem:relative-ear`) that no earlier
module builds: the **component** of a vertex, and a **shortest** walk between two vertices.
Both are then spent on the geometric heart of that lemma — a component of `G - S` has two
distinct neighbours in `S`, and a path between two of them whose interior lies outside `S`.

## The component is a comprehension

`G.component u = {v | G.Reaches u v}`, exactly as `connectedComponentIn` collects the points
a space reaches. Nothing restricts the comprehension to `V(G)`: the empty walk already demands
a vertex of the graph (`Graph.IsWalk.nil`), so `G.Reaches u v` carries `v ∈ V(G)` with it, and
a clause `v ∈ V(G) ∧ …` would be redundant noise at every use site. When `u ∉ V(G)` the
component is empty, which is the convention that makes the covering statement
`Graph.iUnion_component` true with no side condition.

Reachability is an equivalence relation on `V(G)`, so the component is closed under `Reaches`,
two components are equal or disjoint, and the components cover `V(G)`. The one statement that
is not pure equivalence-relation bookkeeping is that the **induced** subgraph on a component
is connected: a walk between two vertices of a component never leaves it
(`Graph.IsWalk.walkVertices_subset_component`), so it is already a walk of the induced
subgraph, by `Graph.IsWalk.anti`.

## Shortest walks need no finiteness

The set of lengths of walks from `u` to `v` is a nonempty set of naturals, so it has a least
element — `Nat.find`, with no `Graph.Finite` hypothesis anywhere. That is worth noticing: the
blueprint says "in a finite graph", but finiteness is used there only to terminate the ear
*process*, never to find one shortest path.

A minimum-length walk is automatically a path (`Graph.IsWalk.isPath_of_minLength`). The proof
is the induction of `Graph.IsWalk.contains_path` run once more, with lengths attached: if the
step's source were revisited later, `Graph.IsPath.from_visited` would cut the tail down to a
strictly shorter walk with the same ends, and a path's edge list repeats nothing
(`Graph.IsPath.nodup`), so the cut piece really is no longer than what it came from
(`List.subperm_of_subset`).

## The two neighbours, without a contradiction

The blueprint argues by contradiction: "otherwise its unique neighbour would be a cut vertex".
Here the two neighbours are *constructed*, in the shape `Graph.IsTwoConnected.no_bridge`
already uses. A walk from the component out to a vertex of `S` crosses the boundary
(`Graph.IsWalk.crossing`), and the crossing edge's far end is in `S` — because a neighbour
outside `S` would still be in the component. That is the first neighbour `c`. For the second,
delete `c`: the big graph is still connected, so the same crossing argument runs inside
`G - c`, and its crossing edge's far end is a neighbour that is not `c`.

Two distinct vertices of `S` are needed, and used exactly once: the walk of the second step
must aim at a vertex of `S` other than `c`. In the application `S` is the vertex set of a
2-connected subgraph, which has three.

## Blueprint

* `Graph.component`, `Graph.induce_component_connected` — "a component `L` of `G - V(H₀)`" in
  the proof of `lem:relative-ear`.
* `Graph.exists_minLength_isPath` — "a shortest path through `L`", same proof.
* `Graph.IsTwoConnected.component_two_neighbors` — "if a component `L` of `G - V(H₀)` contains
  a vertex, it has at least two distinct neighbors in `H₀`; otherwise its unique neighbor
  would be a cut vertex of `G`".
* `Graph.IsTwoConnected.exists_path_through_component` — "a shortest path through `L` between
  two such neighbors is an ear": a path of `G` between two distinct vertices of `S`, whose
  every other vertex is outside `S`, which has at least one such vertex, and each of whose
  edges has an end outside `S`. The word *ear* is not used here and nothing about ears is
  assumed; this is the raw path that a consumer recognises as one.

## Namespace

Root `Graph`, as fixed by `Schoenflies/Graph/Walk.lean`.
-/

open Set
open scoped Graph

namespace Graph

variable {α β : Type*} {G H : Graph α β} {u v w x y z a b c d p q : α} {e f : β}
  {W W' P Q : List β} {S : Set α}

/-! ### Components -/

/-- The component of `u` in `G`: the vertices `u` reaches. A comprehension over the vertices,
not an indexed union of connected subgraphs; the membership test is `Graph.Reaches` itself,
which is why every closure property below is one line of the reachability API.

No `v ∈ V(G)` clause: `Graph.Reaches` already carries it, since the empty walk demands a
vertex of the graph. For `u ∉ V(G)` the component is empty. -/
def component (G : Graph α β) (u : α) : Set α := {v | G.Reaches u v}

theorem mem_component_iff : v ∈ G.component u ↔ G.Reaches u v := Iff.rfl

theorem component_subset_vertexSet : G.component u ⊆ V(G) := fun _ h ↦ Reaches.right_mem h

theorem mem_component_self (hu : u ∈ V(G)) : u ∈ G.component u := Reaches.refl hu

theorem component_nonempty (hu : u ∈ V(G)) : (G.component u).Nonempty :=
  ⟨u, mem_component_self hu⟩

/-- A vertex the graph does not have reaches nothing. -/
theorem component_eq_empty (hu : u ∉ V(G)) : G.component u = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h ↦ hu (Reaches.left_mem h)

/-- **A component is closed under reachability**, which is the property every consumer uses:
whatever a vertex of the component reaches is in the component. -/
theorem mem_component_of_reaches (hv : v ∈ G.component u) (h : G.Reaches v w) :
    w ∈ G.component u :=
  Reaches.trans hv h

/-- A component is closed under taking an edge. -/
theorem mem_component_of_isLink (hx : x ∈ G.component u) (hl : G.IsLink e x y) :
    y ∈ G.component u :=
  mem_component_of_reaches hx (Reaches.of_isLink hl)

theorem mem_component_comm : v ∈ G.component u ↔ u ∈ G.component v := reaches_comm

/-- A vertex of a component has the same component. -/
theorem component_eq_of_mem (hv : v ∈ G.component u) : G.component v = G.component u :=
  Set.ext fun _ ↦ ⟨fun h ↦ Reaches.trans hv h, fun h ↦ Reaches.trans (Reaches.symm hv) h⟩

/-- **Two components are equal or disjoint.** -/
theorem component_eq_or_disjoint (u v : α) :
    G.component u = G.component v ∨ Disjoint (G.component u) (G.component v) := by
  rcases em (∃ w, w ∈ G.component u ∧ w ∈ G.component v) with ⟨w, hu, hv⟩ | hne
  · exact Or.inl ((component_eq_of_mem hu).symm.trans (component_eq_of_mem hv))
  · exact Or.inr (Set.disjoint_left.2 fun w hw hw' ↦ hne ⟨w, hw, hw'⟩)

/-- **The components cover the vertex set.** -/
theorem iUnion_component (G : Graph α β) : ⋃ u ∈ V(G), G.component u = V(G) :=
  Set.Subset.antisymm (Set.iUnion₂_subset fun _ _ ↦ component_subset_vertexSet)
    fun _ hx ↦ Set.mem_biUnion hx (mem_component_self hx)

/-! ### The subgraph induced on a component -/

theorem induce_component_le : G.induce (G.component u) ≤ G :=
  induce_le component_subset_vertexSet

@[simp]
theorem mem_vertexSet_induce_component : v ∈ V(G.induce (G.component u)) ↔ G.Reaches u v :=
  Iff.rfl

/-- **A walk out of a component stays in it**: every vertex it visits is reachable from the
component's base point, one step at a time. -/
theorem IsWalk.walkVertices_subset_component (h : G.IsWalk x W y) (hx : x ∈ G.component u) :
    G.walkVertices x W ⊆ G.component u := by
  induction h with
  | nil => simpa using hx
  | @cons x' w y e W hl _ ih =>
    intro z hz
    rcases mem_walkVertices_cons hl hz with rfl | hz'
    · exact hx
    · exact ih (mem_component_of_isLink hx hl) hz'

/-- A walk that starts in a component is a walk of the subgraph induced on it. Both ends of
each of its edges are vertices it visits, so the edges survive the induction. -/
theorem IsWalk.induce_component (h : G.IsWalk x W y) (hx : x ∈ G.component u) :
    (G.induce (G.component u)).IsWalk x W y := by
  refine h.anti induce_component_le hx fun g hg ↦ ?_
  obtain ⟨s, t, hst⟩ := exists_isLink_of_mem_edgeSet (h.edge_mem hg)
  exact ⟨s, t, hst,
    h.walkVertices_subset_component hx (mem_walkVertices_of_mem_covered ⟨g, hg, hst.inc_left⟩),
    h.walkVertices_subset_component hx (mem_walkVertices_of_mem_covered ⟨g, hg, hst.inc_right⟩)⟩

/-- **The subgraph induced on a component is connected**, with the base point as hub. -/
theorem induce_component_connected (hu : u ∈ V(G)) : (G.induce (G.component u)).Connected := by
  refine Connected.of_hub (mem_component_self hu) fun z hz ↦ ?_
  obtain ⟨W, hW⟩ := mem_component_iff.1 hz
  exact ⟨W, hW.induce_component (mem_component_self hu)⟩

/-! ### Shortest walks and shortest paths -/

/-- **A shortest walk exists** between any two vertices one of which reaches the other: the
lengths of such walks form a nonempty set of naturals. No finiteness is needed. -/
theorem exists_minLength_isWalk (h : G.Reaches u v) :
    ∃ W, G.IsWalk u W v ∧ ∀ W', G.IsWalk u W' v → W.length ≤ W'.length := by
  classical
  obtain ⟨W₀, hW₀⟩ := h
  have hex : ∃ n, ∃ W, G.IsWalk u W v ∧ W.length = n := ⟨W₀.length, W₀, hW₀, rfl⟩
  obtain ⟨W, hW, hlen⟩ := Nat.find_spec hex
  exact ⟨W, hW, fun W' hW' ↦ hlen ▸ Nat.find_le ⟨W', hW', rfl⟩⟩

/-- **A shortest walk is a path.** If the vertex a step departs from were visited again, the
tail could be cut there (`Graph.IsPath.from_visited`) and the result would be a strictly
shorter walk with the same ends — strictly, because a path repeats no edge and the cut piece
is a sublist-up-to-permutation of what it came from. -/
theorem IsWalk.isPath_of_minLength (h : G.IsWalk u W v)
    (hmin : ∀ W', G.IsWalk u W' v → W.length ≤ W'.length) : G.IsPath u W v := by
  induction h with
  | nil hx => exact .nil hx
  | @cons u w v e W hl hW ih =>
    -- The tail is shortest among walks from the waypoint: prepending `e` to a shorter one
    -- would beat the whole walk.
    have hmin' : ∀ W', G.IsWalk w W' v → W.length ≤ W'.length := fun W' hW' ↦ by
      have := hmin (e :: W') (.cons hl hW')
      simp only [List.length_cons] at this
      omega
    have hP : G.IsPath w W v := ih hmin'
    refine .cons hl hP fun hmem ↦ ?_
    obtain ⟨T, hT, hTW⟩ := hP.from_visited hmem
    have h₁ : T.length ≤ W.length := (List.subperm_of_subset hT.nodup hTW).length_le
    have h₂ := hmin T hT.isWalk
    simp only [List.length_cons] at h₂
    omega

/-- **A shortest path exists**: among all walks between two vertices, one of least length,
and it is a path. This is the blueprint's "shortest path". -/
theorem exists_minLength_isPath (h : G.Reaches u v) :
    ∃ P, G.IsPath u P v ∧ ∀ W, G.IsWalk u W v → P.length ≤ W.length :=
  let ⟨W, hW, hmin⟩ := exists_minLength_isWalk h
  ⟨W, hW.isPath_of_minLength hmin, hmin⟩

theorem Connected.exists_minLength_isPath (h : G.Connected) (hu : u ∈ V(G)) (hv : v ∈ V(G)) :
    ∃ P, G.IsPath u P v ∧ ∀ W, G.IsWalk u W v → P.length ≤ W.length :=
  _root_.Graph.exists_minLength_isPath (h.reaches hu hv)

/-! ### Components of a vertex deletion

From here on `S : Set α` is a set of vertices to be deleted, and the component in question is
one of `G.deleteVerts S`. Only two facts about the deletion are used, and both are about where
its walks can go. -/

/-- A walk of `G - S` visits only vertices of `G` outside `S` — computed in `G`, which is the
form the freshness clause of a path of `G` reads. -/
theorem IsWalk.walkVertices_subset_of_deleteVerts (h : (G.deleteVerts S).IsWalk u W v) :
    G.walkVertices u W ⊆ V(G) \ S := by
  intro z hz
  rcases mem_walkVertices_iff.1 hz with rfl | ⟨g, hg, hinc⟩
  · simpa using h.left_mem
  -- An edge of the walk survives the deletion, so both of its ends do.
  have hgE := h.edge_mem hg
  rw [edgeSet_deleteVerts] at hgE
  obtain ⟨s, t, hst, hs, ht⟩ := hgE
  rcases hinc.eq_or_eq_of_isLink hst with rfl | rfl
  exacts [⟨hst.left_mem, hs⟩, ⟨hst.right_mem, ht⟩]

/-- The component of `G - S` at `x`, seen in `G`: outside `S`, and inside `V(G)`. -/
theorem component_deleteVerts_subset : (G.deleteVerts S).component x ⊆ V(G) \ S := by
  intro z hz
  have := component_subset_vertexSet hz
  rwa [vertexSet_deleteVerts] at this

/-- **A neighbour of a component of `G - S` that is outside `S` is in the component.** The
edge joining them survives the deletion, so it extends the walk. -/
theorem mem_component_deleteVerts_of_isLink (hp : p ∈ (G.deleteVerts S).component x)
    (hl : G.IsLink e p q) (hq : q ∉ S) : q ∈ (G.deleteVerts S).component x :=
  mem_component_of_isLink hp
    ((deleteVerts_isLink G S).2 ⟨hl, (component_deleteVerts_subset hp).2, hq⟩)

/-- **Walking out of a component of `G - S` meets `S` along an edge.** The walk may live in
any subgraph `K` of `G` — it is run inside `G - c` once — but the component is always the one
of `G - S`, which is what makes the conclusion usable twice.

This is `Graph.IsWalk.crossing` plus the previous lemma: the crossing edge's far end is
outside the component, so it cannot be outside `S`. -/
theorem exists_isLink_out_of_component {K : Graph α β} (hKG : K ≤ G)
    (h : K.IsWalk x W v) (hx : x ∈ (G.deleteVerts S).component x) (hv : v ∈ S) :
    ∃ p ∈ (G.deleteVerts S).component x, ∃ g ∈ W, ∃ t ∈ S, K.IsLink g p t := by
  have hvL : v ∉ (G.deleteVerts S).component x := fun hmem ↦
    (component_deleteVerts_subset hmem).2 hv
  obtain ⟨g, hg, s, t, hst, hs, ht⟩ := h.crossing hx hvL
  refine ⟨s, hs, g, hg, t, ?_, hst⟩
  by_contra htS
  exact ht (mem_component_deleteVerts_of_isLink hs (hst.mono hKG) htS)

/-! ### The two neighbours of a component, and the path through it -/

/-- **A component of `G - S` has two distinct neighbours in `S`** — the first half of
`lem:relative-ear`, with the blueprint's contradiction turned into a construction.

`S` must contain two distinct vertices; in the application it is the vertex set of a
2-connected subgraph, which has three. The first neighbour `c` comes from a walk of `G` out of
the component to a vertex of `S`; the second from the same walk run inside `G - c`, which is
still connected because `G` is 2-connected, and aimed at a vertex of `S` other than `c`. -/
theorem IsTwoConnected.component_two_neighbors (hG : G.IsTwoConnected) (hS : S ⊆ V(G))
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (hx : x ∈ V(G)) (hxS : x ∉ S) :
    ∃ c ∈ S, ∃ d ∈ S, c ≠ d ∧
      (∃ p ∈ (G.deleteVerts S).component x, ∃ g, G.IsLink g p c) ∧
      (∃ q ∈ (G.deleteVerts S).component x, ∃ g, G.IsLink g q d) := by
  have hxD : x ∈ V(G.deleteVerts S) := by rw [vertexSet_deleteVerts]; exact ⟨hx, hxS⟩
  have hxL : x ∈ (G.deleteVerts S).component x := mem_component_self hxD
  -- First neighbour: walk from `x` to `a` in `G` and take the edge where it leaves.
  obtain ⟨W, hW⟩ := hG.connected.reaches hx (hS ha)
  obtain ⟨p, hp, g, -, c, hc, hgpc⟩ := exists_isLink_out_of_component le_rfl hW hxL ha
  -- Second neighbour: aim at a vertex of `S` other than `c`, inside `G - c`.
  obtain ⟨t, ht, htc⟩ : ∃ t ∈ S, t ≠ c := by
    rcases eq_or_ne a c with rfl | hac
    · exact ⟨b, hb, fun h ↦ hab h.symm⟩
    · exact ⟨a, ha, hac⟩
  have hxc : x ∈ V(G.deleteVerts {c}) :=
    mem_deleteVerts_singleton_of_ne hx fun h ↦ hxS (h ▸ hc)
  have htc' : t ∈ V(G.deleteVerts {c}) := mem_deleteVerts_singleton_of_ne (hS ht) htc
  obtain ⟨W', hW'⟩ := (hG.deleteVerts_connected' c).reaches hxc htc'
  obtain ⟨q, hq, g', -, d, hd, hgqd⟩ :=
    exists_isLink_out_of_component deleteVerts_le hW' hxL ht
  -- The second crossing edge lives in `G - c`, so its far end is not `c`.
  have hdc : d ≠ c := by
    have := ((deleteVerts_isLink G {c}).1 hgqd).2.2
    simpa using this
  exact ⟨c, hc, d, hd, fun h ↦ hdc h.symm, ⟨p, hp, g, hgpc⟩, ⟨q, hq, g', hgqd.mono deleteVerts_le⟩⟩

/-- Reading off the vertices of a walk with one edge appended at the far end. Purely about
lists; used to check the freshness clause when a path inside a component is capped with an
edge back into `S`. -/
theorem mem_walkVertices_append_singleton (hy : y ∈ G.walkVertices u (W ++ [e])) :
    y ∈ G.walkVertices u W ∨ G.Inc e y := by
  rcases mem_walkVertices_iff.1 hy with rfl | hcov
  · exact Or.inl mem_walkVertices_self
  rw [coveredVertices_append] at hcov
  rcases hcov with h | ⟨g, hg, hinc⟩
  · exact Or.inl (mem_walkVertices_of_mem_covered h)
  · obtain rfl : g = e := by simpa using hg
    exact Or.inr hinc

/-- **The path through a component** — the second half of `lem:relative-ear`, without the word
*ear*: in a 2-connected `G`, from a vertex outside a set `S` that has two distinct vertices,
one gets a path of `G` whose two endpoints are distinct vertices of `S`, whose every other
vertex is outside `S`, which has at least one vertex outside `S`, and each of whose edges has
an end outside `S`.

The last two clauses are what make the ear process terminate and what make the path *new*: it
really does add a vertex, and none of its edges belongs to a subgraph whose vertices all lie
in `S`.

The path is built from the two neighbours of the component: the edge into the component, a
path across the component (in `G - S`, hence never touching `S`), and the edge back out. -/
theorem IsTwoConnected.exists_path_through_component (hG : G.IsTwoConnected) (hS : S ⊆ V(G))
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (hx : x ∈ V(G)) (hxS : x ∉ S) :
    ∃ c ∈ S, ∃ d ∈ S, ∃ P, c ≠ d ∧ G.IsPath c P d ∧
      (∀ y ∈ G.walkVertices c P, y ≠ c → y ≠ d → y ∉ S) ∧
      (∃ y ∈ G.walkVertices c P, y ∉ S) ∧
      ∀ f ∈ P, ∃ y, G.Inc f y ∧ y ∉ S := by
  obtain ⟨c, hc, d, hd, hcd, ⟨p, hp, g, hgpc⟩, ⟨q, hq, g', hgqd⟩⟩ :=
    hG.component_two_neighbors hS ha hb hab hx hxS
  have hpS : p ∉ S := (component_deleteVerts_subset hp).2
  have hqS : q ∉ S := (component_deleteVerts_subset hq).2
  -- A path across the component, taken in `G - S` so that it cannot touch `S`.
  obtain ⟨Q, hQ⟩ := Reaches.exists_isPath (Reaches.trans (Reaches.symm hq) hp)
  have hQvert : G.walkVertices q Q ⊆ V(G) \ S :=
    hQ.isWalk.walkVertices_subset_of_deleteVerts
  have hQG : G.IsPath q Q p := hQ.mono deleteVerts_le
  -- Cap it with the edge `p — c`, which is fresh because `c ∈ S`.
  have hcQ : c ∉ G.walkVertices q Q := fun hmem ↦ (hQvert hmem).2 hc
  have hQc : G.IsPath q (Q ++ [g]) c := hQG.extend_at_target hgpc hcQ
  -- Prepend the edge `d — q`, fresh because `d ∈ S` and `d ≠ c`.
  have hdQc : d ∉ G.walkVertices q (Q ++ [g]) := by
    intro hmem
    rcases mem_walkVertices_append_singleton hmem with hmem' | hinc
    · exact (hQvert hmem').2 hd
    · rcases hinc.eq_or_eq_of_isLink hgpc with rfl | rfl
      exacts [hpS hd, hcd rfl]
  have hpath : G.IsPath d (g' :: (Q ++ [g])) c := .cons hgqd.symm hQc hdQc
  refine ⟨d, hd, c, hc, _, fun h ↦ hcd h.symm, hpath, fun y hy hyd hyc ↦ ?_,
    ⟨q, mem_walkVertices_cons_of_mem hgqd.symm mem_walkVertices_self, hqS⟩, fun f hf ↦ ?_⟩
  · -- Every vertex is `d`, `c`, or one that `G - S` reached.
    rcases mem_walkVertices_cons hgqd.symm hy with rfl | hy'
    · exact absurd rfl hyd
    rcases mem_walkVertices_append_singleton hy' with hmem | hinc
    · exact (hQvert hmem).2
    · rcases hinc.eq_or_eq_of_isLink hgpc with rfl | rfl
      exacts [hpS, absurd rfl hyc]
  · -- Every edge touches the component: the two capping edges at `q` and at `p`, the rest at
    -- both of their ends.
    rcases List.mem_cons.1 hf with rfl | hf'
    · exact ⟨q, hgqd.inc_left, hqS⟩
    rcases List.mem_append.1 hf' with hf' | hf'
    · have hfE := hQ.isWalk.edge_mem hf'
      rw [edgeSet_deleteVerts] at hfE
      obtain ⟨s, t, hst, hs, -⟩ := hfE
      exact ⟨s, hst.inc_left, hs⟩
    · obtain rfl : f = g := by simpa using hf'
      exact ⟨p, hgpc.inc_left, hpS⟩

end Graph

end

-- Schoenflies.Graph.Ear
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/



/-!
# Ears

The ear decomposition: `lem:subdivision-ear-preserve` in both halves, and the step of
`lem:relative-ear` that grows a 2-connected subgraph towards the graph containing it.

## Rerouting is the engine of half (a)

`Graph.Reaches.reroute` says the obvious thing in the one form every consumer wants: if every
edge but `e` survives from `G` into `H`, and whatever `e` joins in `G` is joined in `H` by
other means, then `H` reaches whatever `G` reaches. A walk that took `e` takes the
replacement route instead, and the induction is over the walk.

Its `hends` premise is stated as "**whatever** `e` joins in `G` is joined in `H`", not as "the
two named ends are joined". That is what makes the premise dischargeable in the case where
`e` is not an edge of `G` at all: it is then vacuous. `Graph.Reaches.across_edge_replacement`
is the specialisation the subdivision runs on, and it is where the vacuous case is used — its
`routed` premise carries the three-way choice the blueprint's proof makes in prose:

* reroute along the new path — the deleted vertex is not on it, so the path survives whole;
* reroute around the old graph — the deleted vertex *is* on the path, so the old graph is
  untouched and the replaced edge was not a bridge (`Graph.IsTwoConnected.no_bridge`);
* do not reroute at all — the deleted vertex is an end of the replaced edge, so no surviving
  walk could have taken that edge.

## Half (a) is stated for a path

`Graph.IsTwoConnected.replace_edge_by_path` replaces an edge by a whole path, not by a single
new vertex. Nothing in the argument cares how long the replacement is, and the general form is
what a subdivision needs: subdividing one edge by one vertex is the case where the path has
two edges.

## Half (b) does not need the blueprint's freshness hypothesis

`Graph.IsTwoConnected.ear` attaches an ear, and the blueprint's "whose internal vertices are
new" is **not** assumed — the proof does not use it. What carries the argument is
`Graph.IsPathGraph.reaches_an_end`: whatever vertex is deleted, every remaining vertex of the
path still reaches one of the two ends. The two ends live in a 2-connected graph, at least one
of them survives the deletion, and that survivor is the hub everything routes through.

Half (a) *does* use freshness, and for a real reason: without it the deleted vertex could sit
both on the replacement path and inside the old graph, and then neither of the two routes
between the replaced edge's ends need exist.

## Finding the ear

`Graph.IsTwoConnected.ear_exists` needs neither the components of `G - V(H)` nor a shortest
path, which is what the blueprint's proof reaches for. The ear is *found*: walk out of the
subgraph to a vertex outside it, take the edge where the walk **first** leaves the subgraph
(`Graph.IsWalk.crossing`), and walk back from that edge's outer end to a *different* vertex of
the subgraph inside `G` minus the edge's inner end — a graph that is connected because `G` is
2-connected, and whose walks therefore never touch the inner end. That walk with the crossing
edge in front is a path of `G` between two vertices of the subgraph, and the crossing edge is
one the subgraph did not have.

`Graph.pathGraphOf` turns it into a graph and `Graph.IsTwoConnected.grows_by_ear` glues it on.
Termination — the blueprint's "finiteness terminates the process" — is not here; this is the
single step, and a consumer that counts edges iterates it.

## Looplessness

`Graph.IsTwoConnected.ear_exists` is the one statement here that has to assume the graph has
no loop, and the hypothesis is not bureaucracy: adding a loop to a 2-connected graph leaves it
2-connected, so a 2-connected subgraph missing only a loop grows by no ear at all, and the
conclusion — a path between *distinct* vertices — is false. It is used only in the degenerate
branch where every vertex is already present and the missing object is an edge. A plane
consumer discharges it from its drawing.

## Blueprint

* `Graph.IsTwoConnected.replace_edge_by_path` — `lem:subdivision-ear-preserve` (a), "every
  subdivision of `G` is 2-connected", stated for a replacement path of any length.
* `Graph.IsTwoConnected.ear` — `lem:subdivision-ear-preserve` (b), "if `P` is a path whose
  distinct endpoints lie in `G` … then `G ∪ P` is 2-connected".
* `Graph.IsTwoConnected.ear_exists`, `Graph.IsTwoConnected.grows_by_ear` — the step of
  `lem:relative-ear`, "`G` is obtained from `H` by repeatedly adding paths whose distinct
  endpoints are already present".
* `Graph.Reaches.reroute`, `Graph.Reaches.across_edge_replacement` — the blueprint's "the
  remaining part of the subdivided edge attaches `w` to `u` or `v`" together with "a
  2-connected graph has no bridge", turned into one transfer lemma.
-/

open Set
open scoped Graph

namespace Graph

variable {α β : Type*} {G H K P : Graph α β} {a b c s t u v x y z : α} {e f : β}
  {W D : List β}

/-! ### The union of two subgraphs

`Graph.union` and the two inclusions *into* it live in `Schoenflies/Graph/TwoConnected.lean`;
this is the inclusion *out of* it, which the ear construction needs in order to know that the
enlarged subgraph is still a subgraph. It is general and belongs beside the other two — the
integrator should hoist it. -/

/-! ### Rerouting one edge -/

/-- **One edge swapped for any route between its ends.** If every edge of `G` other than `e`
links the same pair in `H`, and whatever `e` links in `G` is joined in `H` by some other
means, then `H` reaches whatever `G` reaches: a walk that took `e` takes the replacement route
instead.

The premise about `e` is universally quantified over its ends rather than stated for a named
pair, so that it is *vacuous* when `e` is not an edge of `G` — which is the case a vertex
deletion produces, and the reason this is the shape that gets used. -/
theorem Reaches.reroute (hV : V(G) ⊆ V(H))
    (hE : ∀ ⦃g p q⦄, G.IsLink g p q → g ≠ e → H.IsLink g p q)
    (hends : ∀ ⦃p q⦄, G.IsLink e p q → H.Reaches p q)
    (h : G.Reaches s t) : H.Reaches s t := by
  obtain ⟨R, hR⟩ := h
  induction hR with
  | nil hx => exact Reaches.refl (hV hx)
  | @cons p w q g R hl _ ih =>
    -- Either this step took the replaced edge, or it survives verbatim.
    refine Reaches.trans ?_ ih
    by_cases hg : g = e
    · exact hends (hg ▸ hl)
    · exact Reaches.of_isLink (hE hl hg)

/-- **The form a subdivision needs.** A walk of `G - c` transfers to any graph holding the
surviving edges, provided the replaced edge's ends are joined there *or* that edge was
incident to the deleted vertex — in which case no walk of `G - c` could have taken it, and the
`hends` premise of `Graph.Reaches.reroute` is vacuous.

That disjunction is the blueprint's three-way case analysis: route along the replacement,
route around the old graph, or do not route at all. -/
theorem Reaches.across_edge_replacement (hV : V(G.deleteVerts {c}) ⊆ V(H))
    (hl : G.IsLink e u v)
    (hE : ∀ ⦃g p q⦄, (G.deleteVerts {c}).IsLink g p q → g ≠ e → H.IsLink g p q)
    (routed : H.Reaches u v ∨ G.Inc e c)
    (h : (G.deleteVerts {c}).Reaches s t) : H.Reaches s t := by
  refine Reaches.reroute (e := e) hV hE (fun p q hpq ↦ ?_) h
  rw [deleteVerts_isLink] at hpq
  obtain ⟨hpq, hp, hq⟩ := hpq
  have hpc : p ≠ c := fun hh ↦ hp (by simp [hh])
  have hqc : q ≠ c := fun hh ↦ hq (by simp [hh])
  rcases routed with hr | ⟨w, hw⟩
  · -- The ends are joined in `H`; the step ran between them, one way or the other.
    rcases hl.eq_and_eq_or_eq_and_eq hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hr, hr.symm]
  · -- The edge met the deleted vertex, so `G - c` does not have it: nothing to prove.
    rcases hw.left_eq_or_eq hpq with hh | hh
    exacts [(hpc hh.symm).elim, (hqc hh.symm).elim]

/-! ### Attaching an ear -/

/-- **`lem:subdivision-ear-preserve` (b): attaching an ear preserves 2-connectivity.** `P` is
a path whose two distinct ends lie in the 2-connected graph `G`; then `G ∪ P` is 2-connected.

The blueprint's hypothesis that the ear's internal vertices are new is **not** needed. Delete
a vertex `c`. One of the ear's two ends survives, and it is the hub: `G - c` is connected and
contains it, and every surviving vertex of the ear reaches one of the two ends inside the ear
(`Graph.IsPathGraph.reaches_an_end`) — an end which, having been reached after the deletion, is
itself not `c`, so it lies in `G - c` too. -/
theorem IsTwoConnected.ear (hG : G.IsTwoConnected) (hcompat : G.Compatible P)
    (hP : P.IsPathGraph u W v) (huv : u ≠ v) (hu : u ∈ V(G)) (hv : v ∈ V(G)) :
    (G.union P).IsTwoConnected where
  hasThreeVertices := hG.hasThreeVertices.mono (left_le_union G P).vertexSet_mono
  connected := hcompat.union_connected hG.connected hP.connected hu hP.source_mem
  deleteVerts_connected := by
    intro c _
    -- One of the ear's two ends survives the deletion; it is the hub.
    obtain ⟨z, hzG, hzc⟩ : ∃ z, z ∈ V(G) ∧ z ≠ c := by
      by_cases hcu : u = c
      · exact ⟨v, hv, fun hh ↦ huv (hcu.trans hh.symm)⟩
      · exact ⟨u, hu, hcu⟩
    have hGle : G.deleteVerts {c} ≤ (G.union P).deleteVerts {c} :=
      deleteVerts_mono (left_le_union G P) _
    have hPle : P.deleteVerts {c} ≤ (G.union P).deleteVerts {c} :=
      deleteVerts_mono hcompat.right_le_union _
    have hGc : (G.deleteVerts {c}).Connected := hG.deleteVerts_connected' c
    -- Every surviving vertex of the graph side reaches the hub inside the graph side.
    have key : ∀ x ∈ V(G), x ≠ c → ((G.union P).deleteVerts {c}).Reaches z x := fun x hx hxc ↦
      (hGc.reaches (mem_deleteVerts_singleton_of_ne hzG hzc)
        (mem_deleteVerts_singleton_of_ne hx hxc)).mono hGle
    refine Connected.of_hub (mem_deleteVerts_singleton_of_ne
      ((left_le_union G P).vertexSet_mono hzG) hzc) fun x hx ↦ ?_
    rw [vertexSet_deleteVerts] at hx
    obtain ⟨hxS, hxc⟩ := hx
    have hxc' : x ≠ c := by simpa using hxc
    rcases (hxS : x ∈ V(G) ∪ V(P)) with hxG | hxP
    · exact key x hxG hxc'
    · -- On the ear, one of the two ends is still reachable, and it survived the deletion.
      rcases hP.reaches_an_end hxP hxc' with hr | hr
      · have hune : u ≠ c := by
          have h₂ := hr.right_mem
          rw [vertexSet_deleteVerts] at h₂
          simpa using h₂.2
        exact (key u hu hune).trans (hr.mono hPle).symm
      · have hvne : v ≠ c := by
          have h₂ := hr.right_mem
          rw [vertexSet_deleteVerts] at h₂
          simpa using h₂.2
        exact (key v hv hvne).trans (hr.mono hPle).symm

/-! ### Replacing an edge by a path -/

/-- **`lem:subdivision-ear-preserve` (a): a subdivision of a 2-connected graph is
2-connected.** Stated for a replacement *path* rather than for a single new vertex, because
nothing in the argument cares how long the replacement is; subdividing one edge by one vertex
is the case where `P` has two edges.

Delete a vertex `c`. One end of the replaced edge survives and is the hub. Everything on the
old side reaches it by `Graph.Reaches.across_edge_replacement`, whose `routed` premise is
discharged by the three-way case analysis: if `c` is an end of the replaced edge there is
nothing to route; if `c` is an old vertex then it is not on the path — this is where the
freshness hypothesis `hnew` is used — and the path itself joins the ends; and if `c` is new
then the old graph is untouched and has no bridge. Everything on the path side reaches an end
of the path, and an end reached after the deletion survived it. -/
theorem IsTwoConnected.replace_edge_by_path (hG : G.IsTwoConnected) (hl : G.IsLink e u v)
    (huv : u ≠ v) (hcompat : (G.deleteEdges {e}).Compatible P) (hP : P.IsPathGraph u W v)
    (hnew : ∀ x ∈ V(P), x ≠ u → x ≠ v → x ∉ V(G)) :
    ((G.deleteEdges {e}).union P).IsTwoConnected := by
  set T := G.deleteEdges {e} with hT
  set S := T.union P with hS
  have hTS : T ≤ S := left_le_union T P
  have hPS : P ≤ S := hcompat.right_le_union
  have hVT : V(T) = V(G) := by rw [hT]; simp
  have hu : u ∈ V(G) := hl.left_mem
  have hv : v ∈ V(G) := hl.right_mem
  -- Every old edge but the replaced one links the same pair in the new graph.
  have hGS : ∀ ⦃g p q⦄, G.IsLink g p q → g ≠ e → S.IsLink g p q := by
    intro g p q hg hge
    refine hTS.isLink_mono (show T.IsLink g p q from ?_)
    rw [hT]
    exact ⟨hg, by simpa using hge⟩
  have hVGS : V(G) ⊆ V(S) := by
    rw [hS, vertexSet_union, hVT]
    exact Set.subset_union_left
  -- The replacement route.
  have hPuv : P.Reaches u v := hP.connected.reaches hP.source_mem hP.target_mem
  refine ⟨hG.hasThreeVertices.mono hVGS, ?_, ?_⟩
  · refine Connected.of_hub (hVGS hu) fun x hx ↦ ?_
    rcases (hx : x ∈ V(T) ∪ V(P)) with hxT | hxP
    · refine Reaches.reroute (e := e) hVGS hGS ?_
        (hG.connected.reaches hu (by rwa [hVT] at hxT))
      intro p q hpq
      rcases hl.eq_and_eq_or_eq_and_eq hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hPuv.mono hPS, (hPuv.mono hPS).symm]
    · exact (hP.connected.reaches hP.source_mem hxP).mono hPS
  intro c _
  -- One end of the replaced edge survives; it is the hub.
  obtain ⟨z, hzG, hzc⟩ : ∃ z, z ∈ V(G) ∧ z ≠ c := by
    by_cases hcu : u = c
    · exact ⟨v, hv, fun hh ↦ huv (hcu.trans hh.symm)⟩
    · exact ⟨u, hu, hcu⟩
  have hTle : T.deleteVerts {c} ≤ S.deleteVerts {c} := deleteVerts_mono hTS _
  have hPle : P.deleteVerts {c} ≤ S.deleteVerts {c} := deleteVerts_mono hPS _
  have hGc : (G.deleteVerts {c}).Connected := hG.deleteVerts_connected' c
  -- The replaced edge's ends are still joined, unless the deleted vertex is one of them.
  have routed : (S.deleteVerts {c}).Reaches u v ∨ G.Inc e c := by
    by_cases hcu : c = u
    · exact Or.inr (hcu ▸ hl.inc_left)
    by_cases hcv : c = v
    · exact Or.inr (hcv ▸ hl.inc_right)
    by_cases hcG : c ∈ V(G)
    · -- An old vertex and not an end: the path is untouched, and it joins the ends.
      have hcP : c ∉ V(P) := fun hh ↦ hnew c hh hcu hcv hcG
      have hreach : (P.deleteVerts {c}).Reaches u v := by
        rw [deleteVerts_singleton_eq_self hcP]; exact hPuv
      exact Or.inl (hreach.mono hPle)
    · -- A new vertex: the old graph is untouched, and it has no bridge.
      have hcT : c ∉ V(T) := by rw [hVT]; exact hcG
      have hreach : (T.deleteVerts {c}).Reaches u v := by
        rw [deleteVerts_singleton_eq_self hcT, hT]
        exact hG.no_bridge hl
      exact Or.inl (hreach.mono hTle)
  -- Every surviving old vertex reaches the hub.
  have key : ∀ x ∈ V(G), x ≠ c → (S.deleteVerts {c}).Reaches x z := by
    intro x hx hxc
    refine Reaches.across_edge_replacement (e := e) ?_ hl ?_ routed
      (hGc.reaches (mem_deleteVerts_singleton_of_ne hx hxc)
        (mem_deleteVerts_singleton_of_ne hzG hzc))
    · rw [vertexSet_deleteVerts, vertexSet_deleteVerts]
      exact Set.sdiff_subset_sdiff_left hVGS
    · intro g p q hg hge
      rw [deleteVerts_isLink] at hg ⊢
      exact ⟨hGS hg.1 hge, hg.2.1, hg.2.2⟩
  refine Connected.of_hub (mem_deleteVerts_singleton_of_ne (hVGS hzG) hzc) fun x hx ↦ ?_
  rw [vertexSet_deleteVerts] at hx
  obtain ⟨hxS, hxc⟩ := hx
  have hxc' : x ≠ c := by simpa using hxc
  rcases (hxS : x ∈ V(T) ∪ V(P)) with hxT | hxP
  · exact (key x (by rwa [hVT] at hxT) hxc').symm
  · rcases hP.reaches_an_end hxP hxc' with hr | hr
    · have hune : u ≠ c := by
        have h₂ := hr.right_mem
        rw [vertexSet_deleteVerts] at h₂
        simpa using h₂.2
      exact (key u hu hune).symm.trans (hr.mono hPle).symm
    · have hvne : v ≠ c := by
        have h₂ := hr.right_mem
        rw [vertexSet_deleteVerts] at h₂
        simpa using h₂.2
      exact (key v hv hvne).symm.trans (hr.mono hPle).symm

/-! ### Finding an ear -/

/-- **A 2-connected subgraph that is not all of a 2-connected graph has an ear.** The ear is
found, not chosen: if the subgraph already has every vertex then a missing edge joins two of
them and is an ear by itself; otherwise a walk out of the subgraph crosses its boundary, and
deleting the crossing edge's inner end leaves `G` connected, so the outer end walks back to a
*different* vertex of the subgraph without passing through the first.

The looplessness hypothesis is used only in the first, degenerate branch, and it cannot be
dropped: a 2-connected graph plus a loop is 2-connected, and no ear is missing from it. -/
theorem IsTwoConnected.ear_exists (hG : G.IsTwoConnected) (hK : K.IsTwoConnected) (hKG : K ≤ G)
    (hnl : ∀ ⦃g x⦄, ¬ G.IsLoopAt g x)
    (hproper : (∃ x ∈ V(G), x ∉ V(K)) ∨ (∃ g ∈ E(G), g ∉ E(K))) :
    ∃ a b D g, G.IsPath a D b ∧ a ≠ b ∧ a ∈ V(K) ∧ b ∈ V(K) ∧ g ∈ D ∧ g ∉ E(K) := by
  by_cases hout : ∃ x ∈ V(G), x ∉ V(K)
  · obtain ⟨o, hoG, hoK⟩ := hout
    -- Walk from the subgraph out to `o`; it crosses the boundary along one of its own edges.
    obtain ⟨anchor, hanchor⟩ := hK.connected.nonempty
    obtain ⟨R, hR⟩ := hG.connected.reaches (hKG.vertexSet_mono hanchor) hoG
    obtain ⟨g, hgR, p, q, hlpq, hpK, hqK⟩ := hR.crossing hanchor hoK
    have hpq : p ≠ q := fun hh ↦ hqK (hh ▸ hpK)
    -- The subgraph has a second vertex to come back to.
    obtain ⟨b, hbK, hbp, -⟩ := hK.hasThreeVertices.exists_ne_ne p p
    have hqG : q ∈ V(G) := hlpq.right_mem
    have hbG : b ∈ V(G) := hKG.vertexSet_mono hbK
    -- Deleting the inner end leaves `G` connected, so the outer end walks back to `b`.
    obtain ⟨D, hD⟩ := ((hG.deleteVerts_connected' p).reaches
      (mem_deleteVerts_singleton_of_ne hqG (Ne.symm hpq))
      (mem_deleteVerts_singleton_of_ne hbG hbp)).exists_isPath
    have hfresh : p ∉ G.walkVertices q D := by
      rintro hmem
      rcases mem_walkVertices_iff.1 hmem with rfl | ⟨g', hg', hinc⟩
      · exact hpq rfl
      · exact hD.isWalk.notMem_of_inc_of_deleteVerts hinc hg'
    refine ⟨p, b, g :: D, g, .cons hlpq (hD.mono deleteVerts_le) hfresh, Ne.symm hbp, hpK,
      hbK, List.mem_cons_self, fun hgK ↦ ?_⟩
    -- The crossing edge is not the subgraph's: its outer end would then be a vertex of it.
    exact hqK ((hKG.isLink_iff hgK).2 hlpq).right_mem
  · -- Every vertex is already there, so a missing edge is an ear of length one.
    push Not at hout
    obtain ⟨g, hgG, hgK⟩ := hproper.resolve_left (by rintro ⟨x, hx, hx'⟩; exact hx' (hout x hx))
    obtain ⟨p, q, hpq⟩ := exists_isLink_of_mem_edgeSet hgG
    have hne : p ≠ q := by rintro rfl; exact hnl hpq
    exact ⟨p, q, [g], g, .single hpq hne, hne, hout p hpq.left_mem, hout q hpq.right_mem,
      List.mem_cons_self, hgK⟩

/-- **H5: a 2-connected subgraph of a 2-connected graph grows to it by adding ears.** One
step: the subgraph gains an ear and at least one edge, and is still a 2-connected subgraph of
the big graph. Iterating on the number of missing edges is the caller's business — the
blueprint's "finiteness terminates the process". -/
theorem IsTwoConnected.grows_by_ear (hG : G.IsTwoConnected) (hK : K.IsTwoConnected)
    (hKG : K ≤ G) (hnl : ∀ ⦃g x⦄, ¬ G.IsLoopAt g x)
    (hproper : (∃ x ∈ V(G), x ∉ V(K)) ∨ (∃ g ∈ E(G), g ∉ E(K))) :
    ∃ B : Graph α β, B.IsTwoConnected ∧ K ≤ B ∧ B ≤ G ∧ ∃ g ∈ E(B), g ∉ E(K) := by
  obtain ⟨a, b, D, g, hpath, hab, haK, hbK, hgD, hgK⟩ := hG.ear_exists hK hKG hnl hproper
  -- The path, presented as a graph, is the ear.
  have hearle : G.pathGraphOf a D ≤ G := pathGraphOf_le hpath.isWalk
  have hearP : (G.pathGraphOf a D).IsPathGraph a D b := hpath.isPathGraph_pathGraphOf
  exact ⟨K.union (G.pathGraphOf a D),
    hK.ear (Compatible.of_le_le hKG hearle) hearP hab haK hbK,
    left_le_union _ _, union_le hKG hearle, g,
    Set.mem_union_right _ (hearP.mem_edgeSet hgD), hgK⟩

end Graph

end

-- Schoenflies.Graph.TwoPaths
section
/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/



/-!
# A cycle, as two paths sharing their ends, is 2-connected

`lem:union-two-connected` says a union of two 2-connected graphs sharing two vertices is
2-connected. Its companion is the base case: a *cycle* — two internally disjoint paths with the
same two ends — is 2-connected, and neither path is 2-connected on its own, so the union lemma
cannot deliver it.

Stated for an ambient graph `K` that the two paths cover, rather than for `Graph.union`, so
that a geometric consumer never has to prove a graph equality — which is the form in which the
consumers actually arrive.

This is the general lemma extracted from a second, independent attempt at
`Schoenflies.squaresTwoConnected` (the one that landed is `Schoenflies/SquareCycle.lean`, by a
different route). It is kept because it is reusable and because at least two consumers want it:
the anchored square mesh of `prop:anchored-square-mesh`, whose collar rectangles are attached
one cycle at a time, and any later argument that has to see a subdivided closed curve as a
2-connected graph.

## Blueprint

* `Graph.isTwoConnected_of_two_paths` — the cycle base case of `lem:union-two-connected`.
-/

open Set
open scoped Graph

namespace Graph

variable {α β : Type*} {K P Q : Graph α β} {u v c : α} {W₁ W₂ : List β}

/-- **A graph covered by two paths with the same two ends, meeting only there, is
2-connected.**

Stated for an ambient graph `K` that the two paths cover, rather than for `Graph.union`, so
that a geometric consumer never has to prove a graph equality.

Deleting a vertex `c`: every surviving vertex reaches an end of its own path
(`Graph.IsPathGraph.reaches_an_end`).  If `c` is neither end, then `c` misses one of the two
paths — they share only `u` and `v` — and that whole path still joins `u` to `v`, so `u` is a
hub.  If `c` is an end, the branch reaching it is impossible (a deleted vertex is reached by
nothing) and the other end is the hub. -/
theorem isTwoConnected_of_two_paths (hPK : P ≤ K) (hQK : Q ≤ K) (hV : V(K) ⊆ V(P) ∪ V(Q))
    (hP : P.IsPathGraph u W₁ v) (hQ : Q.IsPathGraph u W₂ v) (huv : u ≠ v)
    (hmeet : ∀ x ∈ V(P), x ∈ V(Q) → x = u ∨ x = v) (h3 : K.HasThreeVertices) :
    K.IsTwoConnected where
  hasThreeVertices := h3
  connected :=
    Connected.of_two_subgraphs hPK hQK hV hP.connected hQ.connected hP.source_mem hQ.source_mem
  deleteVerts_connected := by
    intro c _
    -- Whatever is deleted, every surviving vertex reaches one of the two ends.
    have hreach : ∀ x ∈ V(K), x ≠ c →
        (K.deleteVerts {c}).Reaches x u ∨ (K.deleteVerts {c}).Reaches x v := by
      intro x hx hxc
      rcases hV hx with h | h
      · exact (hP.reaches_an_end h hxc).imp (fun hr ↦ hr.mono (deleteVerts_mono hPK _))
          fun hr ↦ hr.mono (deleteVerts_mono hPK _)
      · exact (hQ.reaches_an_end h hxc).imp (fun hr ↦ hr.mono (deleteVerts_mono hQK _))
          fun hr ↦ hr.mono (deleteVerts_mono hQK _)
    have huK : u ∈ V(K) := hPK.vertexSet_mono hP.source_mem
    have hvK : v ∈ V(K) := hPK.vertexSet_mono hP.target_mem
    by_cases hcu : c = u
    · -- The source is gone; the target is the hub, and the branch reaching the source cannot
      -- have happened.
      refine Connected.of_hub
        (mem_deleteVerts_singleton_of_ne hvK (by rw [hcu]; exact Ne.symm huv)) ?_
      intro x hx
      rw [vertexSet_deleteVerts] at hx
      have hxc : x ≠ c := fun h ↦ hx.2 (by simp [h])
      rcases hreach x hx.1 hxc with hr | hr
      · exact absurd hcu.symm (mem_deleteVerts_singleton.1 hr.right_mem).2
      · exact hr.symm
    by_cases hcv : c = v
    · refine Connected.of_hub
        (mem_deleteVerts_singleton_of_ne huK (fun h ↦ hcu h.symm)) ?_
      intro x hx
      rw [vertexSet_deleteVerts] at hx
      have hxc : x ≠ c := fun h ↦ hx.2 (by simp [h])
      rcases hreach x hx.1 hxc with hr | hr
      · exact hr.symm
      · exact absurd hcv.symm (mem_deleteVerts_singleton.1 hr.right_mem).2
    -- Otherwise one of the two paths never had `c`, and it joins the two ends.
    have hvu : (K.deleteVerts {c}).Reaches v u := by
      by_cases hcP : c ∈ V(P)
      · have hcQ : c ∉ V(Q) := fun h ↦ by
          rcases hmeet c hcP h with h' | h'
          exacts [hcu h', hcv h']
        have hr := hQ.connected.reaches hQ.target_mem hQ.source_mem
        rw [← deleteVerts_singleton_eq_self hcQ] at hr
        exact hr.mono (deleteVerts_mono hQK _)
      · have hr := hP.connected.reaches hP.target_mem hP.source_mem
        rw [← deleteVerts_singleton_eq_self hcP] at hr
        exact hr.mono (deleteVerts_mono hPK _)
    refine Connected.of_hub (mem_deleteVerts_singleton_of_ne huK (fun h ↦ hcu h.symm)) ?_
    intro x hx
    rw [vertexSet_deleteVerts] at hx
    have hxc : x ≠ c := fun h ↦ hx.2 (by simp [h])
    rcases hreach x hx.1 hxc with hr | hr
    · exact hr.symm
    · exact (hr.trans hvu).symm

end Graph

end

