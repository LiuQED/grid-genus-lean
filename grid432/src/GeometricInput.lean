import TopologicalGenus

noncomputable section
open Set Topology Function
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 800000

section

open GridGenus.Thin GridGenus.Surface

namespace GeometryBridge
variable {L : List Dart}

/-- Extending a permutation outside the finite flag set has no geometric effect. -/
theorem encode (r : Ribbon (Token L)) (hn : L.Nodup)
    (hr : ∀ d, (r.rev d).val = d.val.swap) :
    ∃ f, ∃ c : Code L f, c.ribbon = r := by
  classical
  let f : Dart → Dart := fun d => if h : d ∈ L then (r.turn ⟨d,h⟩).val else d
  have ev (d : Token L) : f d.val = (r.turn d).val := dif_pos d.property
  have valid : Valid L f := by
    have nd : (L.map f).Nodup := by
      apply List.Nodup.map_on _ hn
      intro d hd e he h
      have equ : r.turn ⟨d,hd⟩ = r.turn ⟨e,he⟩ :=
        Subtype.ext ((ev ⟨d,hd⟩).symm.trans (h.trans (ev ⟨e,he⟩)))
      exact congrArg Subtype.val (r.turn.injective equ)
    refine ⟨(List.perm_ext_iff_of_nodup nd hn).mpr ?_,hn⟩
    intro a
    rw [List.mem_map]
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact (ev ⟨b,hb⟩).symm ▸ (r.turn ⟨b,hb⟩).property
    · intro ha
      obtain ⟨b,hb⟩ := r.turn.surjective ⟨a,ha⟩
      exact ⟨b.val,b.property,(ev b).trans (congrArg Subtype.val hb)⟩
  let c : Code L f := {
    valid := valid
    rev := fun d hd => (hr ⟨d,hd⟩) ▸ (r.rev ⟨d,hd⟩).property
    free := fun d hd h => r.free ⟨d,hd⟩ (Subtype.ext ((hr _).trans h)) }
  refine ⟨f,c,?_⟩
  have ht : c.ribbon.turn = r.turn := Equiv.ext (fun d => Subtype.ext (ev d))
  have he : c.ribbon.rev = r.rev := Equiv.ext (fun d => Subtype.ext (hr d).symm)
  generalize c.ribbon = q at ht he ⊢
  cases q; cases r; cases ht; cases he; rfl

theorem transitive {f : Dart → Dart} (c : Code L f)
    (hc : ChamberConnected c.ribbon.pattern) : Surface.connected L f := by
  rintro P ⟨a,ha,pa⟩ rot rev d hd
  have result : ∀ x : Token L × Bool, P x.1.val := by
    refine hc (fun x => P x.1.val) ⟨(⟨a,ha⟩,true),pa⟩ ?_
    rintro l ⟨e,s⟩ h
    change P e.val at h
    fin_cases l
    · exact (rev _ e.property).mp h
    · cases s
      · exact (rot _ e.property).mpr h
      · apply (rot _ (c.ribbon.turn.symm e).property).mp
        rw [← c.turn_val,Equiv.apply_symm_apply]
        exact h
    · exact h
  exact result (⟨d,hd⟩,true)

end GeometryBridge

end


section

open GridGenus.Thin GridGenus.Surface

namespace GeometryBridge
variable {L : List Dart}

variable {A B C g : ℕ} {es : List Dart} {f : Dart → Dart}
  {S : Type} [TopologicalSpace S]
  {p : Pattern (Flag A B C es × Bool)}
  (t : Tiling p S) (m : ↥(gridLines A B C) → S)

def half (d : Flag A B C []) (u : Skeleton.Segment) : ↥(gridLines A B C) :=
  gridLinesHomeo A B C (Skeleton.proj (endRel A B C) (gridRev A B C) (d,u))

theorem half_formula (d : Flag A B C []) (u : Skeleton.Segment) :
    (half d u).val = linePoint d.val.1 d.val.2 (u.val/2) := gridLinesHomeo_proj d u

theorem half_cover (z : ↥(gridLines A B C)) :
    ∃ d u, half d u = z := by
  obtain ⟨x,rfl⟩ := (gridLinesHomeo A B C).surjective z
  obtain ⟨⟨d,u⟩,rfl⟩ := Skeleton.onto _ _ x
  exact ⟨d,u,rfl⟩

def start : Skeleton.Segment := ⟨0,le_rfl,zero_le_one⟩

theorem start_eq (d e : Flag A B C []) : half d start = half e start ↔
    d.val.2 = e.val.2 := by
  have atZero (b : Flag A B C []) : (half b start).val = xyz b.val.2 := by
    rw [half_formula]
    funext i
    simp [linePoint,start]
  rw [Subtype.ext_iff,atZero,atZero]
  refine ⟨fun he => ?_,fun he => congrArg xyz he⟩
  have eq (i : Fin 3) : lattice d.val.2 i = lattice e.val.2 i :=
    Nat.cast_inj (R:=ℝ) |>.mp (congrFun he i)
  exact (Point.mk.injEq ..).mpr ⟨eq 0,eq 1,eq 2⟩

theorem seg_start : Skeleton.seg start = tip 0 := by
  apply Subtype.ext
  funext i
  fin_cases i
  · change (1:ℝ)-0 = (tip 0).val 0
    rw [tip_val,sub_zero]
  · exact (tip_other (by decide : (1:Fin 3) ≠ 0)).symm
  · exact (tip_other (by decide : (2:Fin 3) ≠ 0)).symm

/-- Agreement of the given embedding with the selected sides of
parametrized triangles. No permutation or vertex orbit is specified. -/
def Matches : Prop := ∀ d u,
  m (half d u) = t.tile ((gridIn es d,true),Skeleton.seg u)

theorem endpoints (hm : IsEmbedding m) (matchG : Matches t m) (d e : Flag A B C []) :
    p.link 0 (gridIn es d,true) (gridIn es e,true) ↔ d.val.2 = e.val.2 := by
  rw [← t.tip_eq,← seg_start,← matchG,← matchG,hm.injective.eq_iff,start_eq]

end GeometryBridge

end


section

open GridGenus.Thin GridGenus.Surface

namespace GeometryBridge
variable {L : List Dart}

variable {A B C g : ℕ} {es : List Dart} {f : Dart → Dart}
  {S : Type} [TopologicalSpace S]
  {p : Pattern (Flag A B C es × Bool)}
  (t : Tiling p S) (m : ↥(gridLines A B C) → S)

/-- A finite geometric witness described without a vertex permutation.
The wall opposite the old vertex goes to the reverse dart. Neither the
next edge at a vertex nor the orbits of faces are part of this input. -/
structure Marked : Prop where
  labels : (flags A B C es).Nodup
  standard : Standard p
  reverse : ∀ d, (p.wall 0 (d,true)).1.val = d.val.swap
  graph : Matches t m

variable [T2Space S] [ConnectedSpace S]

theorem extract (hm : IsEmbedding m) (h : Marked t m) :
    ∃ f, ∃ c : Carries A B C es f, p = (flagRibbon c).pattern := by
  obtain ⟨f,c,hr⟩ := encode h.standard.recover h.labels h.reverse
  have eq : p = c.ribbon.pattern := by rw [hr,h.standard.recover_pattern]
  subst p
  have incidence : ∀ x ∈ darts A B C, ∀ y ∈ darts A B C, orbit f x y ↔ x.2 = y.2 := by
    intro x hx y hy
    let d : Flag A B C [] := ⟨x,grid_sub _ _ _ [] hx⟩
    let e : Flag A B C [] := ⟨y,grid_sub _ _ _ [] hy⟩
    exact (c.link_zero (gridIn es d) (gridIn es e)).symm.trans
      (endpoints t m hm h.graph d e)
  exact ⟨f,⟨c.valid,incidence,transitive c t.chambers_of_preconnected⟩,rfl⟩

omit [ConnectedSpace S] in
theorem map_unique (h : Carries A B C es f) (u : Tiling (flagRibbon h).pattern S)
    (matchG : Matches u m) : m = Grid.map h u := by
  funext z
  obtain ⟨d,v,rfl⟩ := half_cover z
  rw [matchG,Grid.map,comp_apply,gridLinesEmbed,comp_apply,half,
    Homeomorph.symm_apply_apply,gridEmbed_proj,u.homeo_proj]

theorem presentation (hm : IsEmbedding m) (h : Marked t m) (eu : t.eulerEquation g) :
    Presented A B C g (range m) := by
  obtain ⟨f,c,rfl⟩ := extract t m hm h
  exact ⟨es,f,c,t,congrArg range (map_unique m c t h.graph),eu⟩

theorem cuts (hm : IsEmbedding m) (h : Marked t m) (eu : t.eulerEquation g)
    (ends : t.tips 0 ⊆ range m) (connectedCuts : Nonseparating (range m) (t.frame 2)) :
    CutPresentation A B C g (range m) := by
  obtain ⟨f,c,rfl⟩ := extract t m hm h
  exact ⟨es,f,c,t,congrArg range (map_unique m c t h.graph),eu,ends,connectedCuts⟩

end GeometryBridge

end


section

open GridGenus.Thin GridGenus.Surface

namespace GeometryBridge
variable {L : List Dart}

variable {A B C g : ℕ} {es : List Dart} {f : Dart → Dart}
  {S : Type} [TopologicalSpace S]
  {p : Pattern (Flag A B C es × Bool)}
  (t : Tiling p S) (m : ↥(gridLines A B C) → S)

/-- A geometric witness on a fixed target and for a fixed embedding. -/
def Witness (A B C g : ℕ) (u : ↥(gridLines A B C) → S) : Prop :=
  ∃ extra : List Dart, ∃ q : Pattern (Flag A B C extra × Bool),
    ∃ w : Tiling q S, Marked w u ∧ w.eulerEquation g

def Attainable (A B C g : ℕ) : Prop :=
  ∃ Y : Type, ∃ _ : TopologicalSpace Y, ∃ _ : T2Space Y,
    ∃ _ : ConnectedSpace Y, ∃ u : ↥(gridLines A B C) → Y,
      IsEmbedding u ∧ Witness A B C g u

theorem canonical (c : Carries A B C es f) :
    Marked (flagRibbon c).pattern.canonical (gridLinesEmbed c) := by
  refine ⟨c.valid.2,(flagRibbon c).standard,fun _ => rfl,?_⟩
  intro d v
  rw [gridLinesEmbed,comp_apply,half,Homeomorph.symm_apply_apply,gridEmbed_proj]
  rfl

/-- Every Euler level in the old finite minimization is attained by an
actual embedding, and a geometric witness implies the old predicate. -/
theorem correspondence (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C) :
    Attainable A B C g ↔ Surface.embeds A B C g := by
  constructor
  · rintro ⟨Y,tY,hY,cY,u,hu,extra,q,w,h,eu⟩
    obtain ⟨es',f',b,v,-,e⟩ := presentation w u hu h eu
    exact ⟨es',f',b,(tiling_euler_iff b v ha hb hc _).mp e⟩
  · rintro ⟨es,f,c,eu⟩
    let w := (flagRibbon c).pattern.canonical
    letI : Nonempty (Flag A B C es) := flag_nonempty es ha hb hc
    letI := w.paths (flag_connected c)
    exact ⟨_,inferInstance,inferInstance,inferInstance,_,lines_embedding c,
      es,_,w,canonical c,(tiling_euler_iff c w ha hb hc _).mpr eu⟩

theorem exact_minimum (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C) :
    IsLeast {k | Attainable A B C k} (genus A B C) := by
  obtain ⟨-,e,lo⟩ := minimum_orientable_genus A B C ha hb hc
  exact ⟨(correspondence ha hb hc).mpr e,
    fun k hk => lo k ((correspondence ha hb hc).mp hk)⟩

variable [T2Space S] [ConnectedSpace S]

/-- This minimum is over *all* marked presentations, including ones with
additional vertices and separating edges. Only the given minimizer needs
the stated cut condition. No choice of a different minimizer occurs. -/
theorem youngs (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C) (hm : IsEmbedding m)
    (h : Marked t m) (eu : t.eulerEquation g) (ends : t.tips 0 ⊆ range m)
    (connectedCuts : Nonseparating (range m) (t.frame 2))
    (minimal : ∀ k, Attainable A B C k → g ≤ k) :
    g = genus A B C ∧ Cellular (range m) ∧ (regionsOf (range m)).Finite ∧
      2*g + A*B*C + (regionsOf (range m)).ncard = 2 + edges A B C := by
  have att : Attainable A B C g :=
    ⟨S,inferInstance,inferInstance,inferInstance,m,hm,es,p,t,h,eu⟩
  have lo := exact_minimum ha hb hc
  have eq := le_antisymm (minimal _ lo.1) (lo.2 att)
  subst g
  have cut := cuts t m hm h eu ends connectedCuts
  exact ⟨rfl,youngs_continuous ha hb hc cut,regions_euler ha hb hc cut⟩

end GeometryBridge

end

end GridGenus.Top

