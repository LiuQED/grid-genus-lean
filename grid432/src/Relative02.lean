import Relative01

-- Position
section


noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000

section
namespace Band
open Polygon
open scoped Classical
variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S] {p : Pattern X}
variable {δ : ℝ} {i : Fin 3}
variable (t : Tiling p S) (a : X) (i : Fin 3) (h : Width δ)

open DiskStar
theorem bar_chord : Chord Bar.bar := by
  have c : Continuous Bar.bar :=
    (continuous_const.prodMk (continuous_const.sub
      (continuous_const.mul continuous_subtype_val))).subtype_mk _
  have inj : Injective Bar.bar := by
    intro u v eq
    rw [← Bar.param_bar u,← Bar.param_bar v]
    simp only [eq]
  refine ⟨(c.isClosedEmbedding inj).isEmbedding,by norm_num [Bar.bar,Prod.norm_def],
    by norm_num [Bar.bar,Prod.norm_def],?_⟩
  intro u hu hv
  apply lt_of_le_of_ne (Bar.bar u).property
  intro he
  have e : |(Bar.bar u).val.2| = 1 := by
    rw [Prod.norm_def] at he
    simpa [Bar.bar,Real.norm_eq_abs] using he
  have f := (Bar.ends (Bar.bar u).property).mp e
  rw [Bar.param_bar] at f
  exact (f.elim hu hv)

def Wall (t : Tiling p S) (a : X) (i : Fin 3) := {s : S | ∃ v : Tri, v.val i = 0 ∧ t.tile (a,v) = s}

theorem wall_flip : Wall t a i = Wall t (p.wall i a) i := by
  ext s
  have eq (v : Tri) (hv : v.val i = 0) :
      t.tile (a,v) = t.tile (p.wall i a,v) := (t.seams _ _).mpr ⟨rfl,p.seam hv a⟩
  exact ⟨fun ⟨v,hv,e⟩ => ⟨v,hv,(eq _ hv).symm.trans e⟩,fun ⟨v,hv,e⟩ => ⟨v,hv,(eq _ hv).trans e⟩⟩

theorem intersects [Fintype X] (b : X) (l : Fin 3) {s : S}
    (w : s ∈ Wall t b l) (m : s ∈ OpenCore (chart t a i h)) :
    Wall t b l = Wall t a i := by
  obtain ⟨v,vl,rfl⟩ := w
  obtain ⟨e,u,y,z⟩ := (inside_iff t a i h b v).mp m
  have li : l = i := by
    rcases cases3 i l with eq|eq|eq
    · exact eq
    · subst l; linarith [Tri.sum v i,h.pos]
    · subst l; linarith [h.pos]
  subst l
  rcases e with he|he
  · rw [he]
  · rw [he,← wall_flip]

theorem bar_cover (v : Tri) (vi : v.val i = 0) (l : δ ≤ v.val (k i)) (r : v.val (k i) ≤ 1-δ) :
    t.tile (a,v) ∈ range (chart t a i h ∘ Bar.bar) := by
  let q := (v.val (k i)-δ)/(1-2*δ)
  have pz : 0 < 1-2*δ := by linarith [h.small]
  have hq : q ∈ unitInterval := ⟨div_nonneg (sub_nonneg.mpr l) pz.le,
    (div_le_one pz).mpr (by linarith)⟩
  let u : unitInterval := ⟨q,hq⟩
  refine ⟨u,?_⟩
  rw [comp_apply,front t a i h _ (show 0 ≤ (Bar.bar u).val.1 from le_rfl)]
  apply congrArg (fun z => t.tile (a,z))
  apply tri_eq i
  · rw [(coords i h _).1,vi]
    simp [Bar.bar,vert]
  · rw [(coords i h _).2.2]
    change 1/2 - (1/2-δ)*(1-2*q) = v.val (k i)
    have qeq : q*(1-2*δ) = v.val (k i)-δ := div_mul_cancel₀ _ pz.ne'
    linarith

end Band

end


section
namespace Band
open Polygon
open scoped Classical
variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S] {p : Pattern X}
variable {δ : ℝ} {i : Fin 3}
variable (t : Tiling p S) (a : X) (i : Fin 3) (h : Width δ)

def nodes (t : Tiling p S) : Set S :=
  range (fun s : X × Fin 3 => t.tile (s.1,tip s.2))

theorem narrow {G : Set S} (cl : IsClosed G) (safe : ∀ s ∈ nodes t, s ∉ G) :
    ∃ δ, Width δ ∧ ∀ v : Tri, v.val i = 0 → t.tile (a,v) ∈ G →
      δ < v.val (k i) ∧ v.val (k i) < 1-δ := by
  let P := {v : Tri | v.val i = 0 ∧ t.tile (a,v) ∈ G}
  have cp : IsClosed P :=
    (isClosed_eq (Tri.coord i) continuous_const).inter
      (cl.preimage (t.cont.comp (continuous_const.prodMk continuous_id)))
  let f : Tri → ℝ := fun v => min (v.val (k i)) (1-v.val (k i))
  have fp (v : Tri) (hv : v ∈ P) : 0 < f v := by
    have ne (j : Fin 3) (hj : v.val j = 1) : False := by
      have e : tip j = v := by
        apply Subtype.ext
        funext l
        by_cases he : l = j
        · subst l;rw [tip_val,hj]
        · rw [tip_other he, Tri.other_zero v j hj he]
      exact safe _ ⟨(a,j),by simp only [e]⟩ hv.2
    apply lt_min
    · exact lt_of_le_of_ne (Tri.nn v (k i)) (fun e => ne (j i) (by linarith [hv.1,Tri.sum v i]))
    · exact sub_pos.mpr (lt_of_le_of_ne (Tri.bound v _) (ne _))
  rcases P.eq_empty_or_nonempty with e|ex
  · refine ⟨1/4,⟨by norm_num,by norm_num⟩,?_⟩
    intro v h g
    have m : v ∈ P := ⟨h,g⟩
    rw [e] at m
    exact False.elim m
  have cf : Continuous f := (Tri.coord _).min (continuous_const.sub (Tri.coord _))
  obtain ⟨z,hz,least⟩ := cp.isCompact.exists_isMinOn ex cf.continuousOn
  obtain ⟨q,pos,hq⟩ := exists_between (lt_min (fp z hz) (by norm_num : (0:ℝ) < 1/2))
  refine ⟨q,⟨pos,(lt_min_iff.mp hq).2⟩,?_⟩
  intro v h g
  have m : q < f v := (lt_min_iff.mp hq).1.trans_le (least (show v ∈ P from ⟨h,g⟩))
  exact ⟨(lt_min_iff.mp m).1,by linarith [(lt_min_iff.mp m).2]⟩

open DiskStar
theorem move_wall [T2Space S] [ChartedSpace Plane S] [Fintype X] [DiscreteTopology X]
    {G : Set S} (rad : LocallyRadial G) (cl : IsClosed G) (J : DiskCrosscut)
    (safe : ∀ s ∈ nodes t, s ∉ G) :
    ∃ e : S ≃ₜ S, (e '' Wall t a i ∩ G).Finite ∧ (∀ x ∈ nodes t, e x = x) ∧
      ∀ b l, Wall t b l ≠ Wall t a i → ∀ x ∈ Wall t b l, e x = x := by
  obtain ⟨q,H,gap⟩ := narrow t a i cl safe
  let d := chart t a i H
  have axis (u : unitInterval) : d (Bar.bar u) = t.tile (a,cell i H (Bar.bar u)) :=
    front _ _ _ _ _ le_rfl
  have zeros (u : unitInterval) : (cell i H (Bar.bar u)).val i = 0 := by
    rw [(coords i H _).1]
    simp [Bar.bar,vert]
  have left : d (Bar.bar 0) ∉ G := by
    rw [axis]
    intro hit
    have l := (gap _ (zeros 0) hit).1
    rw [(coords i H _).2.2] at l
    change q < 1/2 - (1/2-q)*(1-2*0) at l
    linarith
  have right : d (Bar.bar 1) ∉ G := by
    rw [axis]
    intro hit
    have l := (gap _ (zeros 1) hit).2
    rw [(coords i H _).2.2] at l
    change 1/2 - (1/2-q)*(1-2*1) < 1-q at l
    linarith
  obtain ⟨e,fix,small⟩ := rad.move_chord cl J (chart_emb t a i H)
    (core_open t a i H) bar_chord left right
  refine ⟨e,small.subset ?_,?_,?_⟩
  · rintro _ ⟨⟨_,⟨v,hv,rfl⟩,rfl⟩,hg⟩
    refine ⟨mem_image_of_mem _ (bar_cover t a i H v hv ?_ ?_),hg⟩
    all_goals
      by_cases w : t.tile (a,v) ∈ OpenCore d
      · obtain ⟨_,_,lo,hi⟩ := (inside_iff t a i H a v).mp w
        first | exact lo.le | exact hi.le
      rw [fix _ w] at hg
      first | exact (gap _ hv hg).1.le | exact (gap _ hv hg).2.le
  · rintro _ ⟨⟨b,l⟩,rfl⟩
    apply fix
    intro m
    obtain ⟨_,_,lo,hi⟩ := (inside_iff t a i H b (tip l)).mp m
    by_cases eq : k i = l
    · rw [eq,tip_val] at hi
      linarith [H.pos]
    · rw [tip_other eq] at lo
      linarith [H.pos]
  · exact fun b l ne _ x => fix _ (fun m => ne (intersects t a i H b l x m))

end Band

end


section
namespace Band
open Polygon
open scoped Classical
variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S] {p : Pattern X}
variable {δ : ℝ} {i : Fin 3}
variable (t : Tiling p S) (a : X) (i : Fin 3) (h : Width δ)

def shift (e : S ≃ₜ S) : Tiling p S where
  tile := e ∘ t.tile
  cont := e.continuous.comp t.cont
  onto := e.surjective.comp t.onto
  seams := fun u v => e.injective.eq_iff.trans (t.seams u v)

theorem wall_shift (e : S ≃ₜ S) : Wall (shift t e) a i = e '' Wall t a i := by
  ext y
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨_,⟨v,hv,rfl⟩,rfl⟩
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨v,hv,rfl⟩

theorem node_shift (e : S ≃ₜ S) : nodes (shift t e) = e '' nodes t := by
  exact range_comp e (fun s : X × Fin 3 => t.tile (s.1,tip s.2))

open DiskStar
variable [T2Space S] [ChartedSpace Plane S] [Fintype X] [DiscreteTopology X]
  {G : Set S}
/-- The same ambient homeomorphism works on all the walls at once.
Paired copies of an edge require no special choice of representatives. -/
theorem position (t : Tiling p S) (rad : LocallyRadial G)
    (cl : IsClosed G) (J : DiskCrosscut) (E : Set (X × Fin 3)) :
    ∃ e : S ≃ₜ S, (∀ v ∈ nodes t, e v ∉ G) ∧
      ∀ s ∈ E, (e '' Wall t s.1 s.2 ∩ G).Finite := by
  have fin : E.Finite := Set.toFinite E
  induction E, fin using Set.Finite.induction_on with
  | empty =>
    obtain ⟨e,h⟩ := rad.avoid (show (nodes t).Finite from finite_range _)
    exact ⟨e,h,by simp⟩
  | @insert s E _ _ ih =>
    obtain ⟨e,h,ok⟩ := ih
    let T := shift t e
    have good : ∀ v ∈ nodes T, v ∉ G := by
      rw [node_shift]
      rintro _ ⟨v,hv,rfl⟩;exact h v hv
    obtain ⟨f,m,fix,other⟩ := move_wall T s.1 s.2 rad cl J good
    refine ⟨e.trans f,?_,?_⟩
    · intro v hv
      change f (e v) ∉ G
      rw [fix _ (by rw [show nodes T = _ from node_shift t e];exact mem_image_of_mem _ hv)]
      exact h v hv
    · intro b hb
      change ((f ∘ e) '' Wall t b.1 b.2 ∩ G).Finite
      rw [image_comp,← wall_shift]
      by_cases eq : Wall T b.1 b.2 = Wall T s.1 s.2
      · rw [eq]; exact m
      have be : b ∈ E := (mem_insert_iff.mp hb).resolve_left (fun e' => eq (e' ▸ rfl))
      have same : f '' Wall T b.1 b.2 = Wall T b.1 b.2 :=
        (Set.image_congr (show EqOn f id (Wall T b.1 b.2) from other _ _ eq)).trans (image_id _)
      rw [same,show Wall T b.1 b.2 = _ from wall_shift t b.1 b.2 e]
      exact ok b be

def boundary (t : Tiling p S) := ⋃ i, t.frame i

omit [T2Space S] [ChartedSpace Plane S] [Fintype X] [DiscreteTopology X] in
theorem boundary_eq (t : Tiling p S) :
    boundary t = ⋃ s : X × Fin 3, Wall t s.1 s.2 := by
  ext y
  constructor
  · intro m
    obtain ⟨i,⟨x,v⟩,e,hv⟩ := mem_iUnion.mp m
    exact mem_iUnion.mpr ⟨(x,i),v,hv,e⟩
  · intro m
    obtain ⟨⟨x,i⟩,v,hv,e⟩ := mem_iUnion.mp m
    exact mem_iUnion.mpr ⟨i,(x,v),e,hv⟩

theorem general_position (t : Tiling p S) (rad : LocallyRadial G)
    (cl : IsClosed G) (J : DiskCrosscut) :
    ∃ e : S ≃ₜ S, (∀ v ∈ nodes t, e v ∉ G) ∧ (e '' boundary t ∩ G).Finite := by
  obtain ⟨e,h,k⟩ := position t rad cl J univ
  refine ⟨e,h,?_⟩
  rw [boundary_eq,image_iUnion,iUnion_inter]
  exact finite_iUnion fun s => k s (mem_univ _)

end Band

end

end GridGenus.Top


end
end

-- Triangulate
section




noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000

section
open DiskStar

/-- Start with any finite signed triangular tiling. Move its walls,
leaving the given embedding G unchanged. The wall opposite color 2
is the old graph for the subsequent finite sequence of cuts. -/
theorem ArcNetwork.on_surface {S X : Type} [TopologicalSpace S] [T2Space S]
    [TopologicalSpace X] [Fintype X] [DiscreteTopology X] {p : Pattern X}
    {G : Set S} (n : ArcNetwork G) (conn : IsConnected G)
    (t : Tiling p S) (J : DiskCrosscut) (r : LocallyRadial G) : Filled G := by
  letI := t.atlas
  obtain ⟨e,_,fin⟩ := Band.general_position t r n.isCompact.isClosed J
  let u := Band.shift t e
  apply (Mosaic.Initial.complete u).triangulate J n conn
  rw [Mosaic.Initial.skeleton]
  apply fin.subset
  rintro y ⟨⟨x,rfl,hx⟩,g⟩
  refine ⟨⟨t.tile x,mem_iUnion.mpr ⟨2,x,rfl,hx⟩,rfl⟩,g⟩

theorem insertRadial_of_crosscut (J : DiskCrosscut) : InsertRadial := by
  intro D td fd dd r _ A _ a ins rad
  letI := r.pattern.hausdorff
  exact ins.network.on_surface ins.connected r.pattern.canonical J rad

/-- No use of the additional finite linear cover is needed. The
    embedded network itself admits radial charts by the disk theorem. -/
theorem insertLinear_of_crosscut (J : DiskCrosscut) : InsertLinear := by
  intro D td fd dd r cc A sym a ins _
  letI := r.pattern.hausdorff
  exact insertRadial_of_crosscut J r cc A sym a ins
    (fun x h => ins.network.straight_chart J.stars h)

theorem relative_of_plane (J : PlaneSchoenflies) : RelativeTriangulation :=
  (relative_iff_linear J).mpr (insertLinear_of_crosscut J.crosscut)

theorem youngs_of_plane (J : PlaneSchoenflies) : FullYoungsStatement :=
  youngs_of_relative (relative_of_plane J)

end

end GridGenus.Top


end
end

