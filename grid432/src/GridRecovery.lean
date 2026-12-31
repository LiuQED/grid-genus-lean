import CollapseChains

/-! Part III. Recover a rotation on the original grid from an arbitrary
embedding. The proof of Induced keeps the given map, the retained graph
in an ambient tiling, and the actual subdivision intervals. -/

noncomputable section
namespace GridGenus.Top.Suppression
open Set Function Topology Filter GridGenus.Thin GridGenus.Surface
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.all false
variable {A B C : ℕ}

theorem equivalence (A B C : ℕ) : Equivalence (endRel A B C) :=
  ⟨fun _ => rfl,fun {_ _} h => Eq.symm h,fun {_ _ _} h k => Eq.trans h k⟩

def grid (A B C : ℕ) : Book (Flag A B C []) ↥(gridLines A B C) :=
  Join.book (gridLinesHomeo A B C) (equivalence ..) gridRev_twice gridRev_free

theorem terminal (d j : Flag A B C []) :
    (grid A B C).pt d = (grid A B C).pt j ↔ d.val.2 = j.val.2 :=
  Join.pt_eq _ (equivalence ..) gridRev_twice gridRev_free d j

theorem simple (A B C : ℕ) : Simple (grid A B C) := by
  intro d h
  have e : d.val.2 = d.val.1 := (terminal _ _).mp h
  exact gridRev_free d (Subtype.ext (Prod.ext e e.symm))

private theorem adjacent {a n : ℕ} (hn : 2 ≤ n) (ha : a < n) :
    ∃ x, x < n ∧ close x a ∧ x ≠ a := by
  by_cases h : a = 0
  · exact ⟨1,hn,Or.inr (by omega),by omega⟩
  · exact ⟨a-1,by omega,Or.inl (by omega),by omega⟩

variable (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C)

include ha hb hc in
theorem branched : Branched (grid A B C) := by
  intro d
  let v := d.val.2
  obtain ⟨hx,hy,hz⟩ := (mem_darts.mp (grid_flag_mem d)).2.1
  obtain ⟨x,ix,sx,nx⟩ := adjacent ha hx
  obtain ⟨y,iy,sy,ny⟩ := adjacent hb hy
  obtain ⟨z,iz,sz,nz⟩ := adjacent hc hz
  have mk (p : Point) (h : inside A B C p) (s : Step p v) :
      (p,v) ∈ flags A B C [] :=
    grid_sub _ _ _ [] (mem_darts.mpr ⟨h,⟨hx,hy,hz⟩,s⟩)
  let i : Flag A B C [] := ⟨_,mk ⟨x,v.y,v.z⟩ ⟨ix,hy,hz⟩ (.inl ⟨sx,rfl,rfl⟩)⟩
  let j : Flag A B C [] := ⟨_,mk ⟨v.x,y,v.z⟩ ⟨hx,iy,hz⟩ (.inr (.inl ⟨sy,rfl,rfl⟩))⟩
  let k : Flag A B C [] := ⟨_,mk ⟨v.x,v.y,z⟩ ⟨hx,hy,iz⟩ (.inr (.inr ⟨sz,rfl,rfl⟩))⟩
  exact ⟨i,j,k,(terminal ..).mpr rfl,(terminal ..).mpr rfl,(terminal ..).mpr rfl,
    fun e => nx (congrArg (fun a : Flag A B C [] => a.val.1.x) e),
    fun e => nx (congrArg (fun a : Flag A B C [] => a.val.1.x) e),
    fun e => ny (congrArg (fun a : Flag A B C [] => a.val.1.y) e)⟩

variable {L : List Dart} {f : Dart → Dart} (p : Code L f)

theorem verticesEq : Equivalence p.ribbon.vertex := by
  have eq (d j : Token L) : p.ribbon.vertex d j ↔ orbit f d.val j.val :=
    (p.ribbon.link_zero d j).symm.trans (p.link_zero d j)
  exact ⟨fun _ => ⟨0,rfl⟩,
    fun {d j} h => (eq _ _).mpr (orbit_symm p.valid d.property ((eq _ _).mp h)),
    fun {_ _ _} h k => (eq _ _).mpr (orbit_trans ((eq _ _).mp h) ((eq _ _).mp k))⟩

variable (w : p.ribbon.Graph ≃ₜ ↥(gridLines A B C))

def subdivision := Join.book w (verticesEq p) p.ribbon.flip p.ribbon.free

def inherited : OrderAt (subdivision p w) :=
  ⟨p.ribbon.turn,Join.pt_eq w (verticesEq p) p.ribbon.flip p.ribbon.free⟩

/-- `w` remembers which actual points of the original grid are being
traversed by every retained dart. -/
def Reads (R : Rotation A B C) : Prop :=
  ∃ c : Chain (subdivision p w) (grid A B C),
    ∀ d, (c.spin (inherited p w) d).val = vert R d.val

end GridGenus.Top.Suppression
end

noncomputable section
namespace GridGenus.Top.Suppression
open Set Function Topology Filter GridGenus.Thin GridGenus.Surface
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.all false
variable {A B C : ℕ}
variable (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C)
variable {L : List Dart} {f : Dart → Dart} (p : Code L f)
    (w : p.ribbon.Graph ≃ₜ ↥(gridLines A B C))

include ha hb hc in
/-- Suppression on a connected grid. The recovered rotation can be
read back on the initial segments and it preserves the full Euler
deficit of the subdivided grid, even before any minimality assumption. -/
theorem recover :
    ∃ (R : Rotation A B C) (fs : List (List Corner)),
      Reads p w R ∧ Faces R fs ∧ cycles L (facePerm f) = fs.length ∧
      eulerDeficit L f = 2 + (edges A B C : ℤ) - (A*B*C : ℕ) - fs.length := by
  let b := subdivision p w
  let g := grid A B C
  let o := inherited p w
  obtain ⟨c⟩ := chain b (simple A B C) (branched ha hb hc)
  let r : Ribbon (Token (flags A B C [])) :=
    ⟨c.spin o,⟨g.rev,g.rev,g.flip,g.flip⟩,g.flip,g.free⟩
  have hn : (flags A B C []).Nodup := by rw [grid_flags];exact nd_darts ..
  obtain ⟨q,z,eq⟩ := GeometryBridge.encode r hn (fun _ => rfl)
  have turn : z.ribbon.turn = c.spin o := by rw [eq]
  have rev : ⇑z.ribbon.rev = g.rev := by rw [eq];rfl
  have valid := z.valid
  rw [grid_flags] at valid
  have inc (d j : Token (flags A B C [])) :
      orbit q d.val j.val ↔ d.val.2 = j.val.2 := by
    rw [← z.link_zero,z.ribbon.link_zero,turn,← terminal, c.vertices o]
    rfl
  obtain ⟨R,hr⟩ := restrict_rotation ha hb hc q valid
    (fun d hd j hj => inc ⟨d,grid_sub _ _ _ [] hd⟩ ⟨j,grid_sub _ _ _ [] hj⟩)
  obtain ⟨fs,hf⟩ := has_faces R
  have vv : cycles (flags A B C []) q = A*B*C := by
    rw [grid_flags,cycles_agree valid hr,vertex_cycles R ha hb hc,points_len]
  have ff : cycles (flags A B C []) (facePerm q) = fs.length := by
    have validF := code_face_valid z
    rw [grid_flags] at validF ⊢
    have agree : ∀ d ∈ darts A B C, facePerm q d = full R d :=
      fun d hd => hr _ (grid_rev hd)
    rw [cycles_agree validF agree,faces_cycles hf (faces_valid hf)]
  have num := suppress_counts p o rfl rfl c z turn rev
  have de := suppress_deficit p o rfl rfl c z turn rev
  refine ⟨R,fs,⟨c,fun d => ?_⟩,hf,num.1.trans ff,?_⟩
  · exact (congrArg Subtype.val (congrFun (congrArg DFunLike.coe turn.symm) d)).trans
      ((z.turn_val d).trans (hr _ (grid_flag_mem d)))
  · rw [de,eulerDeficit,vv,ff,grid_flags,dart_count ha hb hc]
    omega

end GridGenus.Top.Suppression
end

noncomputable section
namespace GridGenus.Top.Suppression
open Set Function Topology Filter GridGenus.Thin GridGenus.Surface
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.all false

variable {K L es : List Dart} {f : Dart → Dart}

/-- Erasing the complement of the selected graph may reduce the genus.
Unselected vertices are counted before comparing face counts. -/
theorem restriction_le (c : Code L f) (he : L = K ++ slots es)
    (rev : ∀ d ∈ K, d.swap ∈ K) (con : Surface.conn L K f es) :
    eulerDeficit K (rtr K f) ≤ eulerDeficit L f := by
  have sub : K ⊆ L := by rw [he];exact List.subset_append_left ..
  have sb : slots es ⊆ L := by rw [he];exact List.subset_append_right ..
  have nd := c.valid.2
  rw [he] at nd
  obtain ⟨hn,nz,out⟩ := List.nodup_append.mp nd
  have off : ∀ x ∈ slots es, x ∉ K := fun x hx k => out _ k _ hx rfl
  have act := active_valid c.valid rev he
  obtain ⟨Z,hZ,hnd,hi,ho,_,v,e⟩ := extra_rec c.valid sub hn
  have bound := attach_bound c.valid act sub (fun _ h => if_neg h)
    ⟨nz,sb,off⟩ hZ hnd hi ho con
  have eq : ∀ d ∈ L, facePerm f d = attach (activateK K f) es d := by
    intro d hd
    rw [he,List.mem_append] at hd
    unfold attach
    rcases hd with k|s
    · rw [turn_off (fun m => off d m k),activateK,if_pos k]
      rfl
    · rw [turn_on nz s,activateK,if_neg (off d.swap (slots_swap s))]
      rfl
  have a : ∀ d ∈ K, rtr K (activateK K f) d = facePerm (rtr K f) d :=
    fun d hd => return_swap c.valid sub hd (rev _ hd)
  rw [← cycles_agree (code_face_valid c) eq,cycles_return act sub hn,
    extra_swap c.valid sub hn act,e,cycles_agree (return_valid act sub hn) a] at bound
  have len := congrArg List.length he
  rw [List.length_append,slots_length] at len
  unfold eulerDeficit
  omega

end GridGenus.Top.Suppression
end

noncomputable section
namespace GridGenus.Top.Suppression
open Set Function Topology Filter GridGenus.Thin GridGenus.Surface
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.all false
variable {A B C : ℕ}
variable (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C)

include ha hb hc in
theorem lines_connected : ConnectedSpace ↥(gridLines A B C) := by
  let g := grid A B C
  obtain ⟨f,p,_⟩ := grid_witness_map ha hb hc
  obtain ⟨d⟩ := flag_nonempty [] ha hb hc
  haveI : Nonempty ↥(gridLines A B C) := ⟨g.pt d⟩
  suffices PreconnectedSpace ↥(gridLines A B C) by exact ⟨inferInstance⟩
  constructor
  apply isPreconnected_iff_subset_of_disjoint.mpr
  intro U V ou ov cov dis
  have avoid (x) (a : x ∈ U) (b : x ∈ V) : False :=
    (show x ∈ (∅ : Set ↥(gridLines A B C)) by rw [← dis];exact ⟨mem_univ _,a,b⟩)
  have side (i) : range (g.run i) ⊆ U ∨ range (g.run i) ⊆ V := by
    refine isPreconnected_iff_subset_of_disjoint.mp (isPreconnected_range (g.cont i)) U V ou ov
      ((subset_univ _).trans cov) ?_
    exact eq_empty_of_forall_notMem fun x h => avoid x h.2.1 h.2.2
  have all (W : Set ↥(gridLines A B C)) (hd : g.pt d ∈ W)
      (same : ∀ i, g.pt i ∈ W → range (g.run i) ⊆ W) : univ ⊆ W := by
    let P := fun a : Dart => ∃ i : Flag A B C [], i.val = a ∧ g.pt i ∈ W
    have claim : ∀ x ∈ flags A B C [], P x := by
      apply p.transitive P ⟨d.val,d.property,d,rfl,hd⟩
      · intro x hx
        let i : Flag A B C [] := ⟨x,hx⟩
        let j : Flag A B C [] := ⟨f x,valid_mem p.valid hx⟩
        have eq : g.pt i = g.pt j := (terminal i j).mpr
          ((p.incidence _ (grid_flag_mem i) _ (grid_flag_mem j)).mp (orbit_step ..))
        constructor
        · rintro ⟨z,hz,k⟩
          have m : z = j := Subtype.ext hz
          exact ⟨i,rfl,eq.symm ▸ (m ▸ k : g.pt j ∈ W)⟩
        · rintro ⟨z,hz,k⟩
          have m : z = i := Subtype.ext hz
          exact ⟨j,rfl,eq ▸ (m ▸ k : g.pt i ∈ W)⟩
      · have flip (x) : P x → P x.swap := by
          rintro ⟨i,rfl,hi⟩
          exact ⟨g.rev i,rfl,same i hi ⟨1,g.last i⟩⟩
        exact fun x _ => ⟨flip _,fun h => by simpa using flip _ h⟩
    intro x _
    obtain ⟨i,t,rfl⟩ := g.cover x
    obtain ⟨j,h,k⟩ := claim i.val i.property
    exact same i ((Subtype.ext h : j = i) ▸ k) (mem_range_self _)
  rcases cov (mem_univ (g.pt d)) with h|h
  · exact .inl (all U h fun i a => (side i).resolve_right fun k =>
      avoid _ a (k (mem_range_self 0)))
  · exact .inr (all V h fun i a => (side i).resolve_left fun k =>
      avoid _ (k (mem_range_self 0)) a)

end GridGenus.Top.Suppression
end

noncomputable section
namespace GridGenus.Top.Suppression
open Set Function Topology Filter GridGenus.Thin GridGenus.Surface
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.all false
variable {A B C : ℕ}
variable (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C)
variable {Y : Type} [TopologicalSpace Y] {k : ℕ}
    {m : ↥(gridLines A B C) → Y} (hm : IsEmbedding m)

include hm in
theorem finite_grid : FiniteGraphImage (range m) := by
  exact ⟨Flag A B C [],inferInstance,inferInstance,inferInstance,endRel A B C,gridRev A B C,
    equivalence ..,gridRev_twice,gridRev_free,m ∘ gridLinesHomeo A B C,
    hm.comp (gridLinesHomeo A B C).isEmbedding,(gridLinesHomeo A B C).surjective.range_comp m⟩

/-- Package the pointwise identification with the given embedding.
No choices of auxiliary vertices or of edges are inputs to recovery. -/
def Induced [T2Space Y] (R : Rotation A B C) : Prop :=
  ∃ (L K es : List Dart) (f : Dart → Dart) (c : Code L f) (t : Tiling c.ribbon.pattern Y),
    L = K ++ slots es ∧ ∃ (hs : K ⊆ L) (hn : K.Nodup) (rev : ∀ d ∈ K, d.swap ∈ K)
    (h : range m = Ribbon.draw t (Code.retained K)),
      Reads (c.restrict hs hn rev)
        (((c.onGraph t hs hn rev).trans (Homeomorph.setCongr h.symm)).trans hm.toHomeomorph.symm) R

variable [T2Space Y]
include ha hb hc hm in
theorem recover_tiled [ConnectedSpace Y] {L K es : List Dart} {f : Dart → Dart}
    (hg : Polygon.HasGenus Y k) (c : Code L f) (t : Tiling c.ribbon.pattern Y)
    (he : L = K ++ slots es) (rev : ∀ d ∈ K, d.swap ∈ K)
    (img : range m = Ribbon.draw t (Code.retained K)) :
    ∃ (R : Rotation A B C) (fs : List (List Corner)) (j : ℕ),
      Induced hm R ∧ Faces R fs ∧ 2*j + A*B*C + fs.length = 2 + edges A B C ∧
        genus A B C ≤ j ∧ j ≤ k := by
  have hs : K ⊆ L := by rw [he];exact List.subset_append_left ..
  have hn := c.valid.2.sublist (show K.Sublist L by rw [he];exact List.sublist_append_left ..)
  let p := c.restrict hs hn rev
  let w := ((c.onGraph t hs hn rev).trans (Homeomorph.setCongr img.symm)).trans
    hm.toHomeomorph.symm
  obtain ⟨R,fs,read,hf,_,de⟩ := recover ha hb hc p w
  obtain ⟨j,ej⟩ := euler_genus hf ha hb hc
  haveI := lines_connected ha hb hc
  have conn : IsConnected (Ribbon.draw t (Code.retained K)) := img ▸ isConnected_range hm.continuous
  have le := restriction_le c he rev (connected_relative c t he rev conn)
  have e := (t.euler_iff _).mp (hg.euler t c.ribbon.fourAround)
  rw [c.count_deficit t] at e
  refine ⟨R,fs,j,⟨L,K,es,f,c,t,he,hs,hn,rev,img,read⟩,hf,ej,
    (grid_genus A B C ha hb hc).2.2 j ⟨R,fs,hf,ej⟩,?_⟩
  rw [de,e] at le
  omega

include ha hb hc hm in
/-- Start with an arbitrary topological embedding. The triangulation,
retained darts, suppression and first-return rotation are all outputs. -/
theorem recover_embedding (hg : Polygon.HasGenus Y k) :
    ∃ (R : Rotation A B C) (fs : List (List Corner)) (j : ℕ),
      Induced hm R ∧ Faces R fs ∧ 2*j + A*B*C + fs.length = 2 + edges A B C ∧
        genus A B C ≤ j ∧ j ≤ k := by
  haveI := lines_connected ha hb hc
  haveI := hg.orientable.1.2.2.1
  obtain ⟨D,fd,td,dd,p,four,t,h⟩ := finiteGraphTriangulation hg (isConnected_range hm.continuous)
    (finite_grid hm)
  obtain ⟨S,rev,img⟩ := Ribbon.of_subcomplex (h.normalize four)
  obtain ⟨f,c,eq⟩ := NumberDarts.encode _ _ rev
  have same := NumberDarts.identified _ _ (t.normalize four) rev c eq
  exact recover_tiled ha hb hc hm hg c (Ribbon.pull (t.normalize four) eq)
    (K:=NumberDarts.selected _ S) (es:=NumberDarts.extras _ S) rfl
    (NumberDarts.srev _ _ rev) (img.trans same.symm)

end GridGenus.Top.Suppression
end

