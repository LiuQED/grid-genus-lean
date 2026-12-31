import CutArcs
import Orientation
import ListMap
import GridLines
import CellCount
import YoungsForest
import Unlabelled

noncomputable section
open Set Topology Function
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 800000

section

/-- A compact connected Hausdorff second-countable topological 2-manifold,
with no boundary. The orientation below is a separate assertion. -/
def ClosedSurface (S : Type) [TopologicalSpace S] : Prop :=
  T2Space S ∧ CompactSpace S ∧ PathConnectedSpace S ∧
    SecondCountableTopology S ∧ Nonempty (ChartedSpace Plane S)

namespace Tiling
variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
  {p : Pattern X} (t : Tiling p S)
  [Fintype X] [DiscreteTopology X] [T2Space S] [Nonempty X]

/-- The signed sum of the parametrized triangular tiles is a primitive
integral closed chain and generates every closed chain on these tiles. -/
def Oriented : Prop :=
  t.boundary p.orientation = 0 ∧
  (∀ x, p.orientation x = 1 ∨ p.orientation x = -1) ∧
  (∀ c, t.boundary c = 0 ↔ ∃! a : ℤ, ∀ x, c x = a * p.orientation x)

theorem surface (hc : ChamberConnected p) : ClosedSurface S ∧ t.Oriented :=
  ⟨⟨inferInstance,t.compact,t.paths hc,t.secondCountable,⟨t.atlas⟩⟩,
    t.boundary_orientation,fun x => by unfold Pattern.orientation;split <;> simp,
    t.generator hc⟩
end Tiling

namespace Ribbon
variable {D : Type} [Fintype D] [TopologicalSpace D] [DiscreteTopology D] [Nonempty D]

theorem rotation_system (r : Ribbon D) (hc : ChamberConnected r.pattern) :
    ClosedSurface r.pattern.Space ∧ r.pattern.canonical.Oriented ∧
    IsEmbedding (r.realize r.pattern.canonical) ∧
    Cellular (range (r.realize r.pattern.canonical)) := by
  obtain ⟨h,c⟩ := r.pattern.canonical.surface hc
  obtain ⟨e,a,_⟩ := r.rotation_realization r.pattern.canonical
  exact ⟨h,c,e,a⟩
end Ribbon

open scoped Classical in
theorem recover_rotation {X S : Type} [TopologicalSpace X] [Fintype X]
    [DiscreteTopology X] [TopologicalSpace S] [T2Space S]
    {p : Pattern X} (t : Tiling p S) (h : p.FourAround) :
    ∃ r : Ribbon p.Positive, ∃ u : Tiling r.pattern S,
      (∀ z, u.tile z = t.tile (p.unpair z.1,z.2)) ∧
      IsEmbedding (r.realize u) ∧ range (r.realize u) = t.frame 2 ∧
      Cellular (range (r.realize u)) := by
  exact ⟨h.ribbon,t.normalize h,fun _ => rfl,h.ribbon.embedded _,
    (h.ribbon.image_graph _).trans (t.normalize_frame h 2),
    (h.ribbon.rotation_realization _).2.1⟩

end


section

open GridGenus.Thin GridGenus.Surface

namespace Code
variable {L K es : List Dart} {f : Dart → Dart} {S : Type} [TopologicalSpace S]
  [T2Space S] (c : Code L f) (t : Tiling c.ribbon.pattern S)

def retained (K : List Dart) : Set (Token L) := {d | d.val ∈ K}

omit [T2Space S] in
theorem vertices (h : Ribbon.Arcs t (retained K)) : ∀ x ∈ L, ∃ y ∈ K, orbit f x y := by
  intro x hx
  obtain ⟨e,he,hl⟩ := Ribbon.arc_ends t _ h ⟨x,hx⟩
  exact ⟨e.val,he,(c.link_zero _ _).mp hl⟩

theorem two_sides (he : L = K ++ slots es) (h : Ribbon.Arcs t (retained K)) :
    ∀ d ∈ es, orbit (facePerm f) d d.swap := by
  intro d hd
  have hs : d ∈ slots es := List.mem_flatMap.mpr ⟨d,hd,by simp⟩
  have hn : d ∉ K := by
    have nd := c.valid.2
    rw [he] at nd
    exact fun hd' => (List.pairwise_append.mp nd).2.2 d hd' d hs rfl
  let u : Token L := ⟨d,by rw [he]; exact List.mem_append.mpr (.inr hs)⟩
  have hm : u ∉ retained K := hn
  exact (c.link_two u (c.ribbon.rev u)).mp (Ribbon.arc_sides t _ h hm)

theorem youngs_of_bound (he : L = K ++ slots es) (rev : ∀ d ∈ K, d.swap ∈ K)
    (arcs : Ribbon.Arcs t (retained K))
    (minimal : eulerDeficit L f ≤ eulerDeficit K (rtr K f)) :
    es = [] ∧ Cellular (Ribbon.draw t (retained K)) := by
  have sub : K ⊆ L := by rw [he]; exact List.subset_append_left ..
  have no := min_cuts_empty c.valid sub (c.valid.2.sublist (show K.Sublist L by
    rw [he]; exact List.sublist_append_left ..)) rev he (c.vertices t arcs) minimal
    (c.two_sides t he arcs)
  refine ⟨no,?_⟩
  have h : L = K := by simpa [no,slots] using he
  rw [Ribbon.full t (retained K) (fun d => show d.val ∈ K by rw [←h];exact d.property)]
  exact t.cellular 2

/-- Compare to all connected rotations on the same graph. The predicate
'connected' for the restricted map states connectedness of the graph. -/
theorem youngs (he : L = K ++ slots es) (rev : ∀ d ∈ K, d.swap ∈ K)
    (connectedGraph : Surface.connected K (rtr K f))
    (arcs : Ribbon.Arcs t (retained K))
    (minimal : ∀ g : Dart → Dart, Code K g → Surface.connected K g →
      (∀ x ∈ K, ∀ y ∈ K, orbit g x y ↔ orbit f x y) →
      eulerDeficit L f ≤ eulerDeficit K g) :
    es = [] ∧ Cellular (Ribbon.draw t (retained K)) := by
  have sub : K ⊆ L := by rw [he]; exact List.subset_append_left ..
  have hn := c.valid.2.sublist (show K.Sublist L by rw [he]; exact List.sublist_append_left ..)
  exact c.youngs_of_bound t he rev arcs
    (minimal _ (c.restrict sub hn rev) connectedGraph
      (fun _ hx _ hy => c.restrict_orbit sub hx hy))

end Code

end


section

open GridGenus.Thin GridGenus.Surface

variable {A B C g : ℕ} {es : List Dart} {f : Dart → Dart}
  {S : Type} [TopologicalSpace S] [T2Space S]

namespace Grid
variable (h : Carries A B C es f) (t : Tiling (flagRibbon h).pattern S)

/-- A continuous embedding of the literal unit segments in real 3-space. -/
def map : ↥(gridLines A B C) → S := t.homeo ∘ gridLinesEmbed h

theorem embedding : IsEmbedding (map h t) :=
  t.homeo.isEmbedding.comp (lines_embedding h)

theorem image : range (map h t) =
    Ribbon.draw t (Code.retained (L:=flags A B C es) (darts A B C)) := by
  rw [map,range_comp,lines_range,grid_range]
  apply Subset.antisymm
  · rintro s ⟨u,⟨d,v,hv,rfl⟩,rfl⟩
    exact ⟨gridIn es d,grid_flag_mem d,v,hv,rfl⟩
  · rintro s ⟨d,hd,v,hv,rfl⟩
    let e : Flag A B C [] := ⟨d.val,grid_sub A B C [] hd⟩
    exact ⟨_,⟨e,v,hv,rfl⟩,rfl⟩

/-- The endpoints are old vertices. Cutting does not split any
connected component. Both requirements refer to subsets of S. -/
def CutSystem (G : Set S) : Prop :=
  t.tips 0 ⊆ G ∧ Nonseparating G (t.frame 2)

theorem arcs (cut : CutSystem h t (range (map h t))) :
    Ribbon.Arcs t (Code.retained (L:=flags A B C es) (darts A B C)) := by
  rw [image] at cut
  exact ⟨fun d => cut.1 ⟨(d,true),rfl⟩,cut.2⟩

theorem youngs (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C)
    (cut : CutSystem h t (range (map h t))) (minimal : t.eulerEquation (genus A B C)) :
    es = [] ∧ Cellular (range (map h t)) := by
  have ar := arcs h t cut
  have ends := (gridCode h).vertices t ar
  have sides := (gridCode h).two_sides t (es := es) rfl ar
  have none := youngs_cuts_empty h ha hb hc ends
    ((tiling_euler_iff h t ha hb hc _).mp minimal) sides
  refine ⟨none,?_⟩
  subst es
  rw [map,t.range_frame 2 (lines_range_all h)]
  exact t.cellular 2

end Grid

end


section

open GridGenus.Thin GridGenus.Surface

variable {A B C g : ℕ} {es : List Dart} {f : Dart → Dart}
  {S : Type} [TopologicalSpace S] [T2Space S]

/-- A finite oriented presentation of an actual subset of a Hausdorff
space. G is allowed to be a noncellular subgraph of the full frame.
The Euler equation is evaluated on points and regions in S. -/
def Presented (A B C g : ℕ) (G : Set S) : Prop :=
  ∃ es f, ∃ h : Carries A B C es f, ∃ t : Tiling (flagRibbon h).pattern S,
    G = range (Grid.map h t) ∧ t.eulerEquation g

/-- Additionally the supplementary edges are arcs on old vertices
whose simultaneous removal from the regions does not separate them. -/
def CutPresentation (A B C g : ℕ) (G : Set S) : Prop :=
  ∃ es f, ∃ h : Carries A B C es f, ∃ t : Tiling (flagRibbon h).pattern S,
    G = range (Grid.map h t) ∧ t.eulerEquation g ∧ Grid.CutSystem h t G

theorem lower_continuous (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C)
    {G : Set S} (p : Presented A B C g G) : genus A B C ≤ g := by
  obtain ⟨es,f,h,t,-,eu⟩ := p
  exact (minimum_orientable_genus A B C ha hb hc).2.2 g
    ⟨es,f,h,(tiling_euler_iff h t ha hb hc g).mp eu⟩

/-- Youngs conclusion for the *given* embedded subset, without replacing
it by another realization of the same graph. -/
theorem youngs_continuous (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C)
    {G : Set S} (p : CutPresentation A B C (genus A B C) G) : Cellular G := by
  obtain ⟨es,f,h,t,rfl,eu,cut⟩ := p
  exact (Grid.youngs h t ha hb hc cut eu).2

theorem upper_continuous (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C) :
    ∃ f, ∃ h : Carries A B C [] f,
      ClosedSurface (flagRibbon h).pattern.Space ∧
      (flagRibbon h).pattern.canonical.Oriented ∧
      IsEmbedding (gridLinesEmbed h) ∧ Cellular (range (gridLinesEmbed h)) ∧
      (flagRibbon h).pattern.canonical.eulerEquation (genus A B C) ∧
      CutPresentation A B C (genus A B C) (range (gridLinesEmbed h)) ∧
      Presented A B C (genus A B C) (range (gridLinesEmbed h)) := by
  obtain ⟨f,h,eu⟩ := grid_witness_map ha hb hc
  let t := (flagRibbon h).pattern.canonical
  letI : Nonempty (Flag A B C []) := flag_nonempty [] ha hb hc
  have st := t.surface (flag_connected h)
  have e := (tiling_euler_iff h t ha hb hc _).mpr eu
  have re : range (gridLinesEmbed h) = range (Grid.map h t) := by
    apply congrArg range
    funext x
    change gridLinesEmbed h x = t.homeo (gridLinesEmbed h x)
    obtain ⟨u,e⟩ := (flagRibbon h).pattern.onto (gridLinesEmbed h x)
    rw [← e]
    rfl
  have eq : range (gridLinesEmbed h) = t.frame 2 :=
    re.trans (t.range_frame 2 (lines_range_all h))
  have cut : Grid.CutSystem h t (range (gridLinesEmbed h)) := by
    rw [eq]
    constructor
    · rintro s ⟨x,rfl⟩
      exact ⟨(x,tip 0),rfl,tip_other (by decide : (2:Fin 3) ≠ 0)⟩
    · exact fun _ _ _ _ hy => hy
  exact ⟨f,h,st.1,st.2,lines_embedding h,by rw [eq];exact t.cellular 2,e,
    ⟨[],f,h,t,re,e,cut⟩,⟨[],f,h,t,re,e⟩⟩

/-- Realize a minimizer and prove optimality for all finite oriented
presentations. Cellularity of every minimizer uses a cut presentation. -/
theorem grid_continuous (A B C : ℕ) (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C) :
    4 * (genus A B C : ℤ) = fourGenus A B C ∧
    (∃ f, ∃ h : Carries A B C [] f,
      ClosedSurface (flagRibbon h).pattern.Space ∧
      (flagRibbon h).pattern.canonical.Oriented ∧
      IsEmbedding (gridLinesEmbed h) ∧ Cellular (range (gridLinesEmbed h)) ∧
      Presented A B C (genus A B C) (range (gridLinesEmbed h))) ∧
    (∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] {G : Set Y} {k : ℕ},
      Presented A B C k G → genus A B C ≤ k) ∧
    (∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] {G : Set Y},
      CutPresentation A B C (genus A B C) G → Cellular G) := by
  obtain ⟨f,h,s,o,e,c,-,-,p⟩ := upper_continuous ha hb hc
  exact ⟨(minimum_orientable_genus A B C ha hb hc).1,⟨f,h,s,o,e,c,p⟩,
    fun {_} _ _ {_} {_} => lower_continuous ha hb hc,
    fun {_} _ _ {_} => youngs_continuous ha hb hc⟩

end


section

open GridGenus.Thin GridGenus.Surface

variable {A B C g : ℕ} {es : List Dart} {f : Dart → Dart}
  {S : Type} [TopologicalSpace S] [T2Space S]

/-- An invariant of the actual pair (S,G), with no choice of map. -/
def regionsOf (G : Set S) : Set (Set S) :=
  (fun s => connectedComponentIn Gᶜ s) '' Gᶜ

/-- In the minimum cut case all counts in Euler's formula are determined
by the grid orders and the actual complement of G in S. -/
theorem regions_euler (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C)
    {G : Set S} (p : CutPresentation A B C (genus A B C) G) :
    (regionsOf G).Finite ∧
      2 * genus A B C + A*B*C + (regionsOf G).ncard = 2 + edges A B C := by
  obtain ⟨es,f,h,t,rfl,eu,cut⟩ := p
  obtain ⟨none,-⟩ := Grid.youngs h t ha hb hc cut eu
  subst es
  have hf : regionsOf (range (Grid.map h t)) = t.regions 2 := by
    rw [Grid.map,t.range_frame 2 (lines_range_all h)]
    rfl
  rw [hf]
  obtain ⟨R,fs,-,cnt,-⟩ := restriction h ha hb hc
  have no := no_extra h.valid (grid_sub A B C []) (nd_darts ..) (by
    intro x hx
    rw [grid_flags] at hx
    exact ⟨x,hx,orbit_refl _ _⟩)
  rw [no,Nat.add_zero] at cnt
  refine ⟨CellCount.regions_finite _ _,?_⟩
  rw [face_count h t,← cnt]
  exact (tiling_euler_iff h t ha hb hc _).mp eu

/-- The exact same G is cellular whenever it attains the minimum within
the class admitting cut presentations. -/
theorem youngs_minimum (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C)
    {G : Set S} (p : CutPresentation A B C g G)
    (minimal : ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] {H : Set Y} {k : ℕ},
      CutPresentation A B C k H → g ≤ k) :
    g = genus A B C ∧ Cellular G ∧ (regionsOf G).Finite ∧
      2*g + A*B*C + (regionsOf G).ncard = 2 + edges A B C := by
  have q : Presented A B C g G := by
    obtain ⟨es,f,h,t,e,hg,-⟩ := p
    exact ⟨es,f,h,t,e,hg⟩
  obtain ⟨_,_,_,_,_,_,_,cut,-⟩ := upper_continuous ha hb hc
  have eq := le_antisymm (minimal cut) (lower_continuous ha hb hc q)
  subst g
  exact ⟨rfl,youngs_continuous ha hb hc p,regions_euler ha hb hc p⟩

end

end GridGenus.Top

