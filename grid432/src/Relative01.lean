import Local05

-- MosaicBase
section


noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000

section
namespace Mosaic
open Polygon Schema
open scoped Classical

abbrev PathEdge (S : Type) := unitInterval → S
variable {S : Type}
def rev (a : PathEdge S) : PathEdge S := a ∘ unitInterval.symm
@[simp] theorem rev_rev (a : PathEdge S) : rev (rev a) = a := by
  funext t; simp [rev]
@[simp] theorem rev_zero (a : PathEdge S) : rev a 0 = a 1 := by simp [rev]
@[simp] theorem rev_one (a : PathEdge S) : rev a 1 = a 0 := by simp [rev]
@[simp] theorem range_rev (a : PathEdge S) : range (rev a) = range a :=
  unitInterval.symm_involutive.surjective.range_comp a

def net (W : List (PathEdge S)) := {x | ∃ a ∈ W, x ∈ range a}
def base (W : List (PathEdge S)) := {x | ∃ a ∈ W, a 0 = x}
def Carries (W : List (PathEdge S)) (A : Set S) : Prop :=
  ∀ x ∈ A, ∃ a ∈ W, x ∈ range a ∧ range a ⊆ A

variable [TopologicalSpace S]
structure Regular (W : List (PathEdge S)) : Prop where
  nd : W.Nodup
  emb : ∀ a ∈ W, IsEmbedding a
  pair : ∀ a ∈ W, rev a ∈ W
  meet : ∀ a ∈ W, ∀ b ∈ W, ∀ u v, Patch.Interior u → a u = b v →
    (a = b ∧ u = v) ∨ (rev a = b ∧ unitInterval.symm u = v)

structure Plaque (S : Type) [TopologicalSpace S] where
  word : List (PathEdge S)
  f : Disk → S
  pos : 0 < word.length
  cont : Continuous f
  tr : Schema.Trace id word f

def words (L : List (Plaque S)) := L.flatMap Plaque.word

structure Sheets (L : List (Plaque S)) : Prop where
  onto : ∀ y : S, ∃ c ∈ L, ∃ z, c.f z = y
  unique : ∀ c ∈ L, ∀ z : Disk, ‖z.val‖ < 1 → ∀ d ∈ L, ∀ w,
    c.f z = d.f w → c = d ∧ z = w

def Paved (W : List (PathEdge S)) := ∃ L : List (Plaque S), Sheets L ∧ (words L).Perm W

def Complete (W : List (PathEdge S)) := Paved W ∧ Regular W

theorem Plaque.rim (c : Plaque S) (z : Disk) (hz : ‖z.val‖ = 1) :
    ∃ i : Fin c.word.length, ∃ u, port _ i.val i.isLt u = z := by
  obtain ⟨i,hi,t,l,r,e⟩ := ray_cover c.pos z.val
  rw [hz] at r e
  exact ⟨⟨i,hi⟩,⟨t,l,r⟩,Subtype.ext e⟩

theorem port_norm (n i : ℕ) (hi : i < n) (u : unitInterval) :
    ‖(port n i hi u).val‖ = 1 := ray_norm (by omega : 0 < n) i zero_le_one u.2.1 u.2.2

theorem Plaque.on_edge (c : Plaque S) (i) (hi : i < c.word.length) (u) :
    c.f (port _ i hi u) = c.word[i] u := c.tr i hi u

end Mosaic

end


section
namespace Mosaic
open Polygon Schema
open scoped Classical
variable {S : Type} [TopologicalSpace S] {a b : PathEdge S} {W : List (PathEdge S)} {x : S}
variable {L : List (Plaque S)}
abbrev Faces (L : List (Plaque S)) := {c : Plaque S // c ∈ L}
abbrev Slots (L : List (Plaque S)) := Σ i : Faces L, Fin i.val.word.length
def read (s : Slots L) : PathEdge S := s.1.val.word.get s.2

theorem read_mem (s : Slots L) : read s ∈ words L :=
  List.mem_flatMap.mpr ⟨s.1.val,s.1.property,List.get_mem ..⟩

theorem locate (m : a ∈ words L) : ∃ s : Slots L, read s = a := by
  obtain ⟨c,hc,h⟩ := List.mem_flatMap.mp m
  obtain ⟨i,e⟩ := List.mem_iff_get.mp h
  exact ⟨⟨⟨c,hc⟩,i⟩,e⟩

theorem one_face (nd : (words L).Nodup)
    {c d : Plaque S} (hc : c ∈ L) (hd : d ∈ L)
    (m : a ∈ c.word) (n : a ∈ d.word) : c = d := by
  induction L with
  | nil => cases hc
  | cons f L ih =>
    have hn : (f.word ++ words L).Nodup := nd
    obtain ⟨_,t,dis⟩ := List.nodup_append.mp hn
    rcases List.mem_cons.mp hc with e|hc <;> rcases List.mem_cons.mp hd with k|hd
    · exact e.trans k.symm
    · subst c; exact (dis _ m _ (List.mem_flatMap.mpr ⟨d,hd,n⟩) rfl).elim
    · subst d; exact (dis _ n _ (List.mem_flatMap.mpr ⟨c,hc,m⟩) rfl).elim
    · exact ih t hc hd

theorem read_inj (nd : (words L).Nodup) : Injective (read (L:=L)) := by
  rintro ⟨c,i⟩ ⟨d,j⟩ e
  change c.val.word.get i = d.val.word.get j at e
  have k : c = d := Subtype.ext (one_face nd c.property d.property
    (List.get_mem _ i) (e.symm ▸ List.get_mem _ j))
  subst d
  have ok := (List.nodup_flatMap.mp nd).1 c.val c.property
  have ij : i = j := Fin.ext (ok.getElem_inj_iff.mp e)
  rw [ij]

theorem frame_for (r : Regular (words L)) :
    ∃ b : Frame (Faces L), ∃ e : b.Side ≃ Slots L,
      (∀ s u, s.1.val.f (b.edge s u) = read (e s) u) ∧
      (∀ s, read (e (b.rev s)) = rev (read (e s))) ∧
      ∀ (i : Faces L) (z : Disk), ‖z.val‖ = 1 → ∃ s : b.Side, ∃ u, (i,z) = (s.1,b.edge s u) := by
  choose pair hp using fun s : Slots L => locate (r.pair _ (read_mem s))
  have inv : Involutive pair := fun s => read_inj r.nd (by rw [hp,hp,rev_rev])
  have free (s) (e : pair s = s) : False := by
    have eq := hp s
    rw [e] at eq
    have q := congrFun eq 0
    rw [rev_zero] at q
    exact zero_ne_one ((r.emb _ (read_mem s)).injective q)
  let b : Frame (Faces L) := ⟨fun i => i.val.word.length,fun i => i.val.pos,pair,inv,free⟩
  refine ⟨b,Equiv.refl _,fun s u => s.1.val.on_edge s.2.val s.2.isLt u,hp,?_⟩
  intro i z hz
  obtain ⟨k,u,rfl⟩ := i.val.rim z hz
  exact ⟨⟨i,k⟩,u,rfl⟩

end Mosaic

end

end GridGenus.Top


end
end

-- Replacement
section


noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000

section
namespace Mosaic
open Polygon Schema
open scoped Classical
variable {S : Type} [TopologicalSpace S] {a b : PathEdge S} {W : List (PathEdge S)} {x : S}

def Single (c : Plaque S) : Prop :=
  ∀ z w : Disk, ‖z.val‖ < 1 → c.f z = c.f w → z = w

structure Replacement (c : Plaque S) (R : List (Plaque S)) : Prop where
  cover : ∀ z : Disk, ∃ r ∈ R, ∃ w, r.f w = c.f z
  sub : ∀ r ∈ R, ∀ w : Disk, ∃ z, c.f z = r.f w
  inner : ∀ r ∈ R, ∀ w : Disk, ‖w.val‖ < 1 → ∃ z : Disk, ‖z.val‖ < 1 ∧ c.f z = r.f w
  unique : ∀ r ∈ R, ∀ w : Disk, ‖w.val‖ < 1 → ∀ s ∈ R, ∀ y, r.f w = s.f y → r = s ∧ w = y

def Corner (c : Plaque S) (z : Disk) : Prop :=
  ∃ i : Fin c.word.length, port _ i.val i.isLt 0 = z

end Mosaic

end

end GridGenus.Top


end
end

-- Substitute
section


noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000

section
namespace Mosaic
open Polygon Schema
open scoped Classical
variable {S : Type} [TopologicalSpace S] {a b : PathEdge S} {W : List (PathEdge S)} {x : S}
variable {c : Plaque S} {L R : List (Plaque S)}

theorem Sheets.perm (s : Sheets L) (p : L.Perm R) : Sheets R := by
  constructor
  · intro y
    obtain ⟨c,hc,h⟩ := s.onto y
    exact ⟨c,p.subset hc,h⟩
  · exact fun c hc z hz d hd w => s.unique c (p.symm.subset hc) z hz d (p.symm.subset hd) w

theorem Sheets.single (s : Sheets L) (hc : c ∈ L) : Single c :=
  fun z w hz eq => (s.unique c hc z hz c hc w eq).2

theorem Sheets.replace (s : Sheets (c::L)) (nc : c ∉ L) (r : Replacement c R) :
    Sheets (R ++ L) := by
  constructor
  · intro y
    obtain ⟨d,hd,z,rfl⟩ := s.onto y
    rcases List.mem_cons.mp hd with rfl|hd
    · obtain ⟨b,hb,w,e⟩ := r.cover z
      exact ⟨b,List.mem_append.mpr (.inl hb),w,e⟩
    · exact ⟨d,List.mem_append.mpr (.inr hd),z,rfl⟩
  · intro d hd z hz f hf w eq
    rcases List.mem_append.mp hd with k|k <;> rcases List.mem_append.mp hf with l|l
    · exact r.unique _ k z hz _ l w eq
    · obtain ⟨x,hx,e⟩ := r.inner _ k z hz
      have same := (s.unique c (.head _) x hx f (.tail _ l) w (e.trans eq)).1
      exact (nc (same.symm ▸ l)).elim
    · obtain ⟨x,e⟩ := r.sub _ l w
      have same := (s.unique d (.tail _ k) z hz c (.head _) x (eq.trans e.symm)).1
      exact (nc (same ▸ k)).elim
    · exact s.unique d (.tail _ k) z hz f (.tail _ l) w eq

theorem Paved.substitute {Z : List (PathEdge S)} (p : Paved (a :: W)) (fresh : a ∉ W)
    (f : ∀ c : Plaque S, Single c → ∀ P Q, c.word = P ++ a :: Q →
      ∃ R : List (Plaque S), Replacement c R ∧ (words R).Perm (Z ++ (P ++ Q))) :
    Paved (Z ++ W) := by
  obtain ⟨L,s,hp⟩ := p
  obtain ⟨c,hc,ha⟩ := List.mem_flatMap.mp (hp.symm.subset (.head _))
  obtain ⟨P,Q,hw⟩ := List.mem_iff_append.mp ha
  obtain ⟨R,r,rp⟩ := f c (s.single hc) P Q hw
  obtain ⟨M,N,e⟩ := List.mem_iff_append.mp hc
  let T := M ++ N
  have h : L.Perm (c::T) := e ▸ List.perm_middle
  have old : (c.word ++ words T).Perm (a::W) := (h.symm.flatMap_right _).trans hp
  rw [hw] at old
  have rest : ((P++Q) ++ words T).Perm W :=
    ((List.perm_middle.append_right (words T)).symm.trans old).cons_inv
  have nc : c ∉ T := fun ct => fresh (rest.subset (List.mem_append.mpr
    (.inr (List.mem_flatMap.mpr ⟨c,ct,ha⟩))))
  refine ⟨R ++ T,(s.perm h).replace nc r,?_⟩
  rw [words,List.flatMap_append]
  have e' := rp.append_right (words T)
  rw [List.append_assoc] at e'
  exact e'.trans (rest.append_left Z)

end Mosaic

end

end GridGenus.Top


end
end

-- MosaicFilling
section


noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000

section
namespace Mosaic
open Polygon Schema
open scoped Classical
variable {S : Type} [TopologicalSpace S] {a b : PathEdge S} {W : List (PathEdge S)} {x : S}
variable {c : Plaque S} {L R : List (Plaque S)}

theorem in_between {u : unitInterval} (h : ¬ Patch.Interior u) : u = 0 ∨ u = 1 := by
  by_cases z : u = 0
  · exact .inl z
  by_cases o : u = 1
  · exact .inr o
  exact (h ⟨lt_of_le_of_ne u.2.1 (fun e => z (Subtype.ext e.symm)),
    lt_of_le_of_ne u.2.2 (fun e => o (Subtype.ext e))⟩).elim

theorem inner_flip {u : unitInterval} (h : Patch.Interior u) : Patch.Interior (unitInterval.symm u) := by
  change 0 < 1-u.val ∧ 1-u.val < 1
  exact ⟨sub_pos.mpr h.2,sub_lt_self _ h.1⟩

theorem Sheets.filled (s : Sheets L) (r : Regular (words L))
    {A : Set S} (m : Carries (words L) A) : Filled A := by
  letI : Fintype (Faces L) := (List.finite_toSet L).fintype
  obtain ⟨b,e,hb,hr,cover⟩ := frame_for r
  let ex := range (fun a : b.Side => (a.1,b.edge a 0)) ∪
      range (fun a : b.Side => (a.1,b.edge a 1))
  have vertex (a : b.Side) (u) (hu : ¬ Patch.Interior u) :
      (a.1,b.edge a u) ∈ ex := by
    rcases in_between hu with rfl|rfl
    · exact .inl (mem_range_self a)
    · exact .inr (mem_range_self a)
  have inj := (read_inj r.nd).comp e.injective
  have agree (i : Faces L) (z : Disk) (j : Faces L) (w : Disk)
      (eq : i.val.f z = j.val.f w) :
      (i,z) = (j,w) ∨
      (∃ (a : b.Side) (u : unitInterval), (i,z) = (a.1,b.edge a u) ∧
        (j,w) = ((b.rev a).1,b.edge (b.rev a) (unitInterval.symm u))) ∨
      (i,z) ∈ ex ∧ (j,w) ∈ ex := by
    rcases z.property.eq_or_lt with h|h
    case inr =>
      obtain ⟨ij,zw⟩ := s.unique _ i.property z h _ j.property w eq
      exact .inl (Prod.ext (Subtype.ext ij) zw)
    rcases w.property.eq_or_lt with k|k
    case inr =>
      obtain ⟨ji,wz⟩ := s.unique _ j.property w k _ i.property z eq.symm
      exact .inl (Prod.ext (Subtype.ext ji.symm) wz.symm)
    obtain ⟨a,u,ea⟩ := cover i z h
    obtain ⟨d,v,ed⟩ := cover j w k
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ea
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ed
    rw [hb,hb] at eq
    by_cases hu : Patch.Interior u
    · rcases r.meet _ (read_mem _) _ (read_mem _) _ _ hu eq with ⟨p,q⟩|⟨p,q⟩
      · have ad : a = d := inj p
        subst d;subst v;exact .inl rfl
      · have ad : b.rev a = d := inj ((hr a).trans p)
        subst d;subst v;exact .inr (.inl ⟨a,u,rfl,rfl⟩)
    refine .inr (.inr ⟨vertex a u hu,vertex d v ?_⟩)
    intro hv
    rcases r.meet _ (read_mem _) _ (read_mem _) _ _ hv eq.symm with ⟨_,p⟩|⟨_,p⟩
    · exact hu (p ▸ hv)
    · exact hu (p ▸ inner_flip hv)
  have sur : ∀ y : S, ∃ i : Faces L, ∃ z, i.val.f z = y := by
    intro y
    obtain ⟨c,hc,h⟩ := s.onto y
    exact ⟨⟨c,hc⟩,h⟩
  let F : b.Filling S := ⟨(fun i => i.val.f),fun i => i.val.cont,sur,
    (by intro a u;exact (hb a u).trans (by refine Eq.trans ?_ (hb _ _).symm;rw [hr];simp [rev])),ex,(finite_range _).union (finite_range _),agree⟩
  refine ⟨_,inferInstance,b,F,{a | range (read (e a)) ⊆ A},?_⟩
  ext x
  constructor
  · rintro ⟨a,ha,u,rfl⟩
    exact ha ⟨u,(hb a u).symm⟩
  · intro hx
    obtain ⟨a,ha,⟨u,rfl⟩,ra⟩ := m _ hx
    obtain ⟨sa,rfl⟩ := locate ha
    obtain ⟨d,rfl⟩ := e.surjective sa
    exact ⟨d,ra,u,hb d u⟩

end Mosaic

end


section
namespace Mosaic
open Polygon Schema
open scoped Classical
variable {S : Type} [TopologicalSpace S] {a b : PathEdge S} {W : List (PathEdge S)} {x : S}
variable {c : Plaque S} {L R : List (Plaque S)}

theorem Regular.perm {Z : List (PathEdge S)} (r : Regular W) (p : W.Perm Z) : Regular Z :=
  ⟨p.nodup_iff.mp r.nd,fun a h => r.emb a (p.symm.subset h),
    fun a h => p.subset (r.pair a (p.symm.subset h)),
    fun a h b k => r.meet a (p.symm.subset h) b (p.symm.subset k)⟩

theorem Complete.filled {A : Set S} (q : Complete W) (m : Carries W A) : Filled A := by
  obtain ⟨⟨L,s,p⟩,r⟩ := q
  apply s.filled (r.perm p.symm)
  intro z hz
  obtain ⟨a,h,k⟩ := m z hz
  exact ⟨a,p.symm.subset h,k⟩

theorem Regular.avoid (r : Regular W) (ha : a ∈ W) {u : unitInterval}
    (hu : Patch.Interior u) : a u ∉ base W := by
  rintro ⟨b,hb,e⟩
  rcases r.meet _ ha _ hb _ _ hu e.symm with ⟨-,e⟩|⟨-,e⟩
  · exact hu.1.ne' (congrArg Subtype.val e)
  · exact (inner_flip hu).1.ne' (congrArg Subtype.val e)

omit [TopologicalSpace S] in
theorem base_net (W : List (PathEdge S)) : base W ⊆ net W := by
  rintro _ ⟨a,h,rfl⟩
  exact ⟨a,h,mem_range_self 0⟩

omit [TopologicalSpace S] in
theorem net_perm {Z : List (PathEdge S)} (p : W.Perm Z) : net W = net Z := by
  ext; simp only [net,mem_setOf_eq,p.mem_iff]

omit [TopologicalSpace S] in
theorem base_perm {Z : List (PathEdge S)} (p : W.Perm Z) : base W = base Z := by
  ext; simp only [base,mem_setOf_eq,p.mem_iff]

omit [TopologicalSpace S] in
theorem base_finite (W : List (PathEdge S)) : (base W).Finite :=
  ((List.finite_toSet W).image (fun a : PathEdge S => a 0)).subset (by
    rintro _ ⟨a,ha,rfl⟩;exact ⟨a,ha,rfl⟩)

end Mosaic

end

end GridGenus.Top


end
end

-- FaceLift
section


/-!
Lifting an arc into a closed face, including endpoints with multiple
preimages. The closure of the graph over the open interval has a compact
projection containing the open interval. An endpoint fiber cannot split
into two clusters: a small parameter interval would have to split as well.
-/
noncomputable section
open Set Topology Function
namespace GridGenus.Top
open Polygon
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {X S : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [TopologicalSpace S] [T2Space S]

/-- A lift on the open interval with singleton fibers extends over both
ends whenever the endpoint fibers are finite. No openness of f is needed. -/
theorem compact_lift (f : X → S) (cf : Continuous f)
    (a : unitInterval → S) (ca : Continuous a)
    (fin : ∀ t, (f ⁻¹' {a t}).Finite)
    (one : ∀ t, Patch.Interior t → ∃! z, f z = a t) :
    ∃ b : unitInterval → X, Continuous b ∧ ∀ t, f (b t) = a t := by
  let A : Set (unitInterval × X) := {p | Patch.Interior p.1 ∧ f p.2 = a p.1}
  let C := closure A
  have cc : IsClosed C := isClosed_closure
  have lies : C ⊆ {p : unitInterval × X | f p.2 = a p.1} :=
    closure_minimal (fun _ h => h.2) (isClosed_eq (cf.comp continuous_snd)
      (ca.comp continuous_fst))
  have full (t : unitInterval) : ∃ z, (t,z) ∈ C := by
    have middle : Ioo (0 : unitInterval) 1 ⊆ Prod.fst '' C := by
      intro s hs
      obtain ⟨z,e,_⟩ := one s hs
      exact ⟨(s,z),subset_closure (show (s,z) ∈ A from ⟨hs,e⟩),rfl⟩
    have all := closure_minimal middle (cc.isCompact.image continuous_fst).isClosed
    rw [closure_Ioo zero_ne_one] at all
    obtain ⟨⟨s,z⟩,hz,e⟩ := all (show t ∈ Icc (0 : unitInterval) 1 from t.property)
    change s = t at e
    subst s
    exact ⟨z,hz⟩
  have unique (t : unitInterval) (x y : X) (hx : (t,x) ∈ C) (hy : (t,y) ∈ C) :
      x = y := by
    by_contra ne
    -- Choose U around x whose frontier avoids the whole fiber of a t.
    have small : ({x} : Set X) ⊆ ((f ⁻¹' {a t}) \ {x})ᶜ := fun _ h k => k.2 h
    obtain ⟨U,ou,su,cl⟩ := normal_exists_closure_subset isClosed_singleton
      (fin t).diff.isClosed.isOpen_compl small
    have xu : x ∈ U := su rfl
    have yn : y ∈ (closure U)ᶜ := fun h => cl h ⟨lies hy,Ne.symm ne⟩
    have avoid : a t ∈ (f '' (closure U ∩ Uᶜ))ᶜ := by
      rintro ⟨w,⟨cw,nw⟩,e⟩
      exact cl cw ⟨e,fun h => nw ((show w = x from h).symm ▸ xu)⟩
    have op : IsOpen (a ⁻¹' (f '' (closure U ∩ Uᶜ))ᶜ) :=
      (cf.isClosedMap _ (isClosed_closure.inter ou.isClosed_compl)).isOpen_compl.preimage ca
    obtain ⟨l,r,_,near,away⟩ := exists_Icc_mem_subset_of_mem_nhds (op.mem_nhds
      (show t ∈ a ⁻¹' (f '' (closure U ∩ Uᶜ))ᶜ from avoid))
    let D := Icc l r ∩ Ioo (0 : unitInterval) 1
    have con : IsPreconnected D := by
      let J := Icc l.val r.val ∩ Ioo (0 : ℝ) 1
      have pre : IsPreconnected J :=
        ((ordConnected_Icc (a:=l.val) (b:=r.val)).inter
          (ordConnected_Ioo (a:=(0:ℝ)) (b:=1))).isPreconnected
      letI : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp pre
      let inc (u : J) : unitInterval := ⟨u.val,u.property.2.1.le,u.property.2.2.le⟩
      have ci : Continuous inc := continuous_subtype_val.subtype_mk _
      have ran : range inc = D := by
        ext u
        exact ⟨fun ⟨v,e⟩ => e ▸ (show inc v ∈ D from v.property),
          fun hu => ⟨⟨u.val,hu⟩,rfl⟩⟩
      rw [← ran]
      exact isPreconnected_range ci
    -- Every neighborhood of either proposed lift is met in the same D.
    have hit {v : X} (hv : (t,v) ∈ C) {O : Set X} (ho : v ∈ interior O) :
        (D ∩ a ⁻¹' (f '' O)).Nonempty := by
      have base : (t,v) ∈ interior (Icc l r) ×ˢ interior O :=
        ⟨mem_interior_iff_mem_nhds.mpr near,ho⟩
      obtain ⟨⟨s,w⟩,⟨hr,hw⟩,hs,e⟩ := mem_closure_iff.mp hv _
        (isOpen_interior.prod isOpen_interior) base
      exact ⟨s,⟨interior_subset hr,hs⟩,w,interior_subset hw,e⟩
    have cover : D ⊆ a ⁻¹' (f '' closure U) ∪ a ⁻¹' (f '' Uᶜ) := by
      intro s hs
      obtain ⟨z,e,_⟩ := one s hs.2
      by_cases h : z ∈ U
      · exact .inl ⟨z,subset_closure h,e⟩
      · exact .inr ⟨z,h,e⟩
    have left : x ∈ interior (closure U) :=
      mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (ou.mem_nhds xu) subset_closure)
    have right : y ∈ interior Uᶜ :=
      mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
        (isClosed_closure.isOpen_compl.mem_nhds yn) (compl_subset_compl.mpr subset_closure))
    obtain ⟨s,hs,⟨z,hz,ez⟩,⟨w,hw,ew⟩⟩ := isPreconnected_closed_iff.mp con _ _
      ((cf.isClosedMap _ isClosed_closure).preimage ca)
      ((cf.isClosedMap _ ou.isClosed_compl).preimage ca) cover (hit hx left) (hit hy right)
    have eq : z = w := (one s hs.2).unique ez ew
    exact away hs.1 ⟨z,⟨hz,eq.symm ▸ hw⟩,ez⟩
  choose b hb using full
  refine ⟨b,?_,fun t => lies (hb t)⟩
  rw [continuous_iff_isClosed]
  intro E hE
  have proj : b ⁻¹' E = Prod.fst '' (C ∩ Prod.snd ⁻¹' E) := by
    ext t
    constructor
    · exact fun h => ⟨(t,b t),⟨hb t,h⟩,rfl⟩
    · rintro ⟨⟨s,z⟩,⟨hs,hz⟩,e⟩
      change s = t at e
      subst s
      change b t ∈ E
      rw [← unique t z (b t) hs (hb t)]
      exact hz
  rw [proj]
  exact ((cc.inter (hE.preimage continuous_snd)).isCompact.image continuous_fst).isClosed

/-- An embedded arc running in the open face lifts to an embedded closed
arc in its parameter disk. Distinct boundary points may project together. -/
theorem face_lift (f : Disk → S) (cf : Continuous f)
    (fin : ∀ s : S, (f ⁻¹' {s}).Finite)
    (single : ∀ z w : Disk, ‖z.val‖ < 1 → f z = f w → z = w)
    (a : unitInterval → S) (ha : IsEmbedding a)
    (inside : ∀ t, Patch.Interior t → ∃ z : Disk, ‖z.val‖ < 1 ∧ f z = a t) :
    ∃ b : unitInterval → Disk, IsEmbedding b ∧ (∀ t, f (b t) = a t) ∧
      ∀ t, Patch.Interior t → ‖(b t).val‖ < 1 := by
  have one (t : unitInterval) (ht : Patch.Interior t) : ∃! z, f z = a t := by
    obtain ⟨z,hz,e⟩ := inside t ht
    exact ⟨z,e,fun w ew => (single z w hz (e.trans ew.symm)).symm⟩
  obtain ⟨b,cb,eq⟩ := compact_lift f cf a ha.continuous (fun t => fin (a t)) one
  have inj : Injective b := by
    intro t u e
    exact ha.injective ((eq t).symm.trans ((congrArg f e).trans (eq u)))
  refine ⟨b,(cb.isClosedEmbedding inj).isEmbedding,eq,fun t ht => ?_⟩
  obtain ⟨z,hz,e⟩ := inside t ht
  rw [← single z (b t) hz (e.trans (eq t).symm)]
  exact hz

end GridGenus.Top

#print axioms GridGenus.Top.compact_lift
#print axioms GridGenus.Top.face_lift

end
end

-- ProperCut
section


/-!
A disk cut with a prescribed crosscut.  First recover both embeddings and
their exact intersection from the universal gluing property alone.  This
also proves that the seam of *every* such cut is a proper crosscut, with
the orientation determined by the ordered outer sides.
-/

noncomputable section
open Set Topology Function
namespace GridGenus.Top.Schema
open Polygon
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem port_norm (n i : ℕ) (hi : i < n) (u : unitInterval) :
    ‖(port n i hi u).val‖ = 1 :=
  ray_norm (by omega : 0 < n) i zero_le_one u.2.1 u.2.2

theorem port_cover (n : ℕ) (hn : 0 < n) (z : Disk) (hz : ‖z.val‖ = 1) :
    ∃ i, ∃ hi : i < n, ∃ u, port n i hi u = z := by
  obtain ⟨i,hi,t,a,b,e⟩ := ray_cover hn z.val
  rw [hz] at b e
  exact ⟨i,hi,⟨t,a,b⟩,Subtype.ext e⟩

theorem port_cont (n i : ℕ) (hi : i < n) : Continuous (port n i hi) :=
  ((ray_cont n i).comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _

private theorem first_inj {k : ℕ} (hk : 0 < k) : Injective (port (k+1) 0 (by omega)) := by
  intro u v e
  have ne : (0+1)%(k+1) ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  rcases (ray_eq (by omega : 0 < k+1) (by omega : 0 < k+1) (by omega : 0 < k+1)
    zero_lt_one u.2.1 u.2.2 v.2.1 v.2.2).mp (congrArg Subtype.val e) with
    ⟨_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩
  · exact Subtype.ext h
  · exact False.elim (ne h)
  · exact False.elim (ne h)

private theorem first_next {k : ℕ} (hk : 0 < k) :
    port (k+1) 0 (by omega) 1 = port (k+1) (0+1) (by omega) 0 := by
  apply Subtype.ext
  exact (ray_eq (by omega : 0 < k+1) (by omega : 0 < k+1) (by omega : 0+1 < k+1)
    zero_lt_one zero_le_one le_rfl le_rfl zero_le_one).mpr
    (.inr (.inl ⟨rfl,rfl,Nat.mod_eq_of_lt (by omega)⟩))

private theorem first_separate {k i : ℕ} (hi : i < k) (u v : unitInterval)
    (h0 : u ≠ 0) (h1 : u ≠ 1) :
    port (k+1) 0 (by omega) u ≠ port (k+1) (i+1) (by omega) v := by
  intro e
  rcases (ray_eq (by omega : 0 < k+1) (by omega : 0 < k+1) (by omega : i+1 < k+1)
    zero_lt_one u.2.1 u.2.2 v.2.1 v.2.2).mp (congrArg Subtype.val e) with
    ⟨h,_⟩ | ⟨h,_,_⟩ | ⟨_,h,_⟩
  · omega
  · exact h1 (Subtype.ext h)
  · exact h0 (Subtype.ext h)

namespace Cut
variable {m n : ℕ} (c : Cut m n)

/-- Assign the identity on the left disk and project the right disk onto
the seam. No continuity of this auxiliary projection is needed. -/
private theorem project_l (hn : 0 < n) :
    ∃ f : Disk → Disk, LeftInverse f c.l ∧
      ∀ y, ∃ u, f (c.r y) = port (m+1) 0 (by omega) u := by
  let p := port (m+1) 0 (by omega)
  let q := port (n+1) 0 (by omega) ∘ unitInterval.symm
  have iq : Injective q := (first_inj hn).comp unitInterval.symm_involutive.injective
  obtain ⟨f,l,r⟩ := c.glue Disk id (p ∘ invFun q) (fun u =>
    congrArg p (leftInverse_invFun iq u).symm)
  exact ⟨f,fun x => congrFun l x,fun y => ⟨invFun q y,congrFun r y⟩⟩

theorem l_inj (hn : 0 < n) : Injective c.l := by
  obtain ⟨_,hl,_⟩ := c.project_l hn
  exact hl.injective

theorem r_inj (hm : 0 < m) : Injective c.r := by
  let p := port (m+1) 0 (by omega)
  let q := port (n+1) 0 (by omega) ∘ unitInterval.symm
  obtain ⟨f,_,r⟩ := c.glue Disk (q ∘ invFun p) id (fun u =>
    congrArg q (leftInverse_invFun (first_inj hm) u))
  exact (show LeftInverse f c.r from fun x => congrFun r x).injective

theorem l_embedding (hn : 0 < n) : IsEmbedding c.l :=
  (c.cl.isClosedEmbedding (c.l_inj hn)).isEmbedding

theorem r_embedding (hm : 0 < m) : IsEmbedding c.r :=
  (c.cr.isClosedEmbedding (c.r_inj hm)).isEmbedding

theorem meet_iff (hm : 0 < m) (hn : 0 < n) (x y : Disk) :
    c.l x = c.r y ↔ ∃ u, x = port (m+1) 0 (by omega) u ∧
      y = port (n+1) 0 (by omega) (unitInterval.symm u) := by
  constructor
  · intro e
    obtain ⟨f,hl,h⟩ := c.project_l hn
    obtain ⟨u,hu⟩ := h y
    have ex := (hl x).symm.trans ((congrArg f e).trans hu)
    exact ⟨u,ex,c.r_inj hm (e.symm.trans ((congrArg c.l ex).trans (c.seam u)))⟩
  · rintro ⟨u,rfl,rfl⟩
    exact c.seam u

theorem inter_eq_seam (hm : 0 < m) (hn : 0 < n) :
    range c.l ∩ range c.r = range (c.l ∘ port (m+1) 0 (by omega)) := by
  ext z
  constructor
  · rintro ⟨⟨x,rfl⟩,y,h⟩
    obtain ⟨u,rfl,_⟩ := (c.meet_iff hm hn x y).mp h.symm
    exact ⟨u,rfl⟩
  · rintro ⟨u,rfl⟩
    exact ⟨⟨_,rfl⟩,⟨_,(c.seam u).symm⟩⟩

theorem seam_zero (hn : 0 < n) :
    c.l (port (m+1) 0 (by omega) 0) = port (m+n) m (by omega) 0 := by
  rw [c.seam,unitInterval.symm_zero,first_next hn,c.right 0 hn]
  rfl

theorem seam_one (hm : 0 < m) :
    c.l (port (m+1) 0 (by omega) 1) = port (m+n) 0 (by omega) 0 := by
  rw [first_next hm,c.left 0 hm]

theorem seam_chord (hm : 0 < m) (hn : 0 < n) :
    DiskStar.Chord (c.l ∘ port (m+1) 0 (by omega)) := by
  refine ⟨(c.l_embedding hn).comp ((port_cont _ _ _).isClosedEmbedding
    (first_inj hm)).isEmbedding,?_,?_,?_⟩
  · rw [comp_apply,c.seam_zero hn,port_norm]
  · rw [comp_apply,c.seam_one hm,port_norm]
  intro u h0 h1
  apply lt_of_le_of_ne (c.l (port (m+1) 0 (by omega) u)).property
  intro rim
  obtain ⟨i,hi,v,hv⟩ := port_cover (m+n) (by omega) _ rim
  by_cases h : i < m
  · exact first_separate h u v h0 h1 (c.l_inj hn (hv.symm.trans (c.left i h v).symm))
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    have hj : j < n := by omega
    refine first_separate hj (unitInterval.symm u) v ?_ ?_ (c.r_inj hm
      ((c.seam u).symm.trans (hv.symm.trans (c.right j hj v).symm)))
    · exact fun e => h1 (by simpa using congrArg unitInterval.symm e)
    · exact fun e => h0 (by simpa using congrArg unitInterval.symm e)

/-- Transport the cut using a disk homeomorphism fixing the boundary. -/
def move (e : Disk ≃ₜ Disk) (fixed : ∀ z : Disk, ‖z.val‖ = 1 → e z = z) : Cut m n where
  l := e ∘ c.l
  r := e ∘ c.r
  cl := e.continuous.comp c.cl
  cr := e.continuous.comp c.cr
  cover z := by
    rcases c.cover (e.symm z) with ⟨x,h⟩|⟨y,h⟩
    · exact .inl ⟨x,by rw [comp_apply,h,e.apply_symm_apply]⟩
    · exact .inr ⟨y,by rw [comp_apply,h,e.apply_symm_apply]⟩
  seam u := congrArg e (c.seam u)
  left i hi u := (congrArg e (c.left i hi u)).trans (fixed _ (port_norm _ _ _ _))
  right i hi u := (congrArg e (c.right i hi u)).trans (fixed _ (port_norm _ _ _ _))
  glue T f g agree := by
    obtain ⟨h,hl,hr⟩ := c.glue T f g agree
    refine ⟨h ∘ e.symm,?_,?_⟩
    · funext x
      simpa only [comp_apply,Homeomorph.symm_apply_apply] using congrFun hl x
    · funext x
      simpa only [comp_apply,Homeomorph.symm_apply_apply] using congrFun hr x

end Cut

theorem proper_cut (J : DiskStar.DiskCrosscut) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (a : unitInterval → Disk) (ha : DiskStar.Chord a)
    (h0 : a 0 = port (m+n) m (by omega) 0) (h1 : a 1 = port (m+n) 0 (by omega) 0) :
    ∃ c : Cut m n, ∀ u, c.l (port (m+1) 0 (by omega) u) = a u := by
  obtain ⟨c⟩ := disk_cut m n hm hn
  obtain ⟨e,fixed,on_seam⟩ := J _ a (c.seam_chord hm hn) ha
    ((c.seam_zero hn).trans h0.symm) ((c.seam_one hm).trans h1.symm)
  exact ⟨c.move e fixed,on_seam⟩

end GridGenus.Top.Schema

#print axioms GridGenus.Top.Schema.proper_cut

end
end

-- ChordPatch
section



/-!
Cut one plaque along an embedded chord between marked corners.  The only
injectivity required of the old plaque concerns points in its open disk.
In particular different points of the old rim may already be identified.
-/

noncomputable section
open Set Topology Function
namespace GridGenus.Top.Mosaic
open Polygon Schema
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {S : Type}

private theorem split_index {L : Type} (W : List L) (i : ℕ) (hi : i < W.length) :
    ∃ X Y, W = X ++ Y ∧ i = X.length := by
  exact ⟨W.take i,W.drop i,(List.take_append_drop i W).symm,
    by rw [List.length_take,min_eq_left hi.le]⟩

/-- Put the terminal corner first. The initial corner then has a strictly
positive index, even when the two corners occur in reverse list order. -/
private theorem put_first (f : Disk → S) (W : List (PathEdge S)) (tr : Schema.Trace id W f)
    (a : unitInterval → Disk) (ha : DiskStar.Chord a)
    (j k : ℕ) (hj : j < W.length) (hk : k < W.length)
    (h0 : port _ j hj 0 = a 0) (h1 : port _ k hk 0 = a 1) :
    ∃ (e : Disk ≃ₜ Disk) (V : List (PathEdge S)), V.Perm W ∧ Schema.Trace id V (f ∘ e) ∧
      (∀ z : Disk, ‖(e z).val‖ < 1 ↔ ‖z.val‖ < 1) ∧
      ∃ i, ∃ hi : 0 < i, ∃ lt : i < V.length,
        e (port _ i lt 0) = a 0 ∧ e (port V.length 0 (by omega) 0) = a 1 := by
  obtain ⟨X,Y,rfl,rfl⟩ := split_index W k hk
  simp only [List.length_append] at hj hk h0 h1
  have pos : 0 < Y.length := by omega
  obtain ⟨e,l,r⟩ := Schema.moving X.length Y.length (by omega)
  have back (i : ℕ) (hi : i < X.length + Y.length) (u : unitInterval) :
      ∃ b, ∃ hb : b < Y.length + X.length,
        e (port _ b hb u) = port _ i hi u := by
    by_cases h : i < X.length
    · exact ⟨Y.length+i,by omega,r i h u⟩
    · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
      exact ⟨b,by omega,l b (by omega) u⟩
  refine ⟨e,Y++X,List.perm_append_comm,?_,?_,?_⟩
  · obtain ⟨fX,fY⟩ := trace_append.mp tr
    refine trace_append.mpr ⟨?_,?_⟩
    · intro i hi u
      rw [comp_apply,l i hi,fY i hi]
    · intro i hi u
      rw [comp_apply,r i hi,fX i hi]
  · intro z
    constructor
    · intro hz
      apply lt_of_le_of_ne z.property
      intro rim
      obtain ⟨i,hi,u,rfl⟩ := Schema.port_cover (Y.length+X.length) (by omega) z rim
      apply hz.ne
      by_cases h : i < Y.length
      · rw [l i h,Schema.port_norm]
      · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
        rw [r b (by omega),Schema.port_norm]
    · intro hz
      apply lt_of_le_of_ne (e z).property
      intro rim
      obtain ⟨i,hi,u,hu⟩ := Schema.port_cover (X.length+Y.length) (by omega) (e z) rim
      obtain ⟨b,hb,h⟩ := back i hi u
      have eq := e.injective (h.trans hu)
      exact hz.ne (by rw [← eq,Schema.port_norm])
  · simp only [List.length_append]
    obtain ⟨i,hi,he⟩ := back j hj 0
    have start := he.trans h0
    have last := (l 0 pos 0).trans h1
    have ne : i ≠ 0 := by
      rintro rfl
      exact zero_ne_one (ha.1.injective (start.symm.trans last))
    exact ⟨i,Nat.pos_of_ne_zero ne,hi,start,last⟩

/-- The old rim lies on the outer sides.  An interior point of either
new disk cannot meet any of them, even on the opposite half. -/
private theorem cut_inner {m n : ℕ} (t : Cut m n) (hm : 0 < m) (hn : 0 < n) :
    (∀ z : Disk, ‖z.val‖ < 1 → ‖(t.l z).val‖ < 1) ∧
    (∀ z : Disk, ‖z.val‖ < 1 → ‖(t.r z).val‖ < 1) := by
  constructor
  · intro z hz
    apply lt_of_le_of_ne (t.l z).property
    intro rim
    obtain ⟨i,hi,u,h⟩ := Schema.port_cover (m+n) (by omega) _ rim
    apply hz.ne
    by_cases left : i < m
    · rw [← t.l_inj hn ((t.left i left u).trans h),Schema.port_norm]
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt left)
      obtain ⟨v,eq,_⟩ := (t.meet_iff hm hn _ _).mp
        (h.symm.trans (t.right j (by omega) u).symm)
      rw [eq,Schema.port_norm]
  · intro z hz
    apply lt_of_le_of_ne (t.r z).property
    intro rim
    obtain ⟨i,hi,u,h⟩ := Schema.port_cover (m+n) (by omega) _ rim
    apply hz.ne
    by_cases left : i < m
    · obtain ⟨v,_,eq⟩ := (t.meet_iff hm hn _ _).mp ((t.left i left u).trans h)
      rw [eq,Schema.port_norm]
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt left)
      rw [← t.r_inj hm ((t.right j (by omega) u).trans h),Schema.port_norm]

variable [TopologicalSpace S]

private theorem two_halves (c : Plaque S) (s : Single c) (e : Disk ≃ₜ Disk)
    (inside : ∀ z : Disk, ‖(e z).val‖ < 1 ↔ ‖z.val‖ < 1)
    {m n : ℕ} (t : Cut m n) (hm : 0 < m) (hn : 0 < n)
    (L R : Plaque S) (hl : L.f = (c.f ∘ e) ∘ t.l) (hr : R.f = (c.f ∘ e) ∘ t.r) :
    Replacement c [L,R] := by
  obtain ⟨il,ir⟩ := cut_inner t hm hn
  have sing (z w : Disk) (hz : ‖z.val‖ < 1) (eq : (c.f ∘ e) z = (c.f ∘ e) w) : z = w :=
    e.injective (s _ _ ((inside z).mpr hz) eq)
  constructor
  · intro z
    rcases t.cover (e.symm z) with ⟨x,h⟩|⟨y,h⟩
    · exact ⟨L,by simp,x,by rw [hl,comp_apply,h,comp_apply,e.apply_symm_apply]⟩
    · exact ⟨R,by simp,y,by rw [hr,comp_apply,h,comp_apply,e.apply_symm_apply]⟩
  · intro r h w
    obtain rfl|rfl : r = L ∨ r = R := by simpa using h
    · exact ⟨e (t.l w),by rw [hl]; rfl⟩
    · exact ⟨e (t.r w),by rw [hr]; rfl⟩
  · intro r h w hw
    obtain rfl|rfl : r = L ∨ r = R := by simpa using h
    · exact ⟨e (t.l w),(inside _).mpr (il w hw),by rw [hl]; rfl⟩
    · exact ⟨e (t.r w),(inside _).mpr (ir w hw),by rw [hr]; rfl⟩
  · intro r h w hw d k y eq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h k
    rcases h with rfl|rfl
    · rcases k with rfl|rfl
      · rw [hl] at eq
        exact ⟨rfl,t.l_inj hn (sing _ _ (il w hw) eq)⟩
      · rw [hl,hr] at eq
        obtain ⟨u,hu,_⟩ := (t.meet_iff hm hn _ _).mp (sing _ _ (il w hw) eq)
        exact False.elim (hw.ne (by rw [hu,Schema.port_norm]))
    · rcases k with rfl|rfl
      · rw [hr,hl] at eq
        obtain ⟨u,_,hu⟩ := (t.meet_iff hm hn _ _).mp (sing _ _ (ir w hw) eq).symm
        exact False.elim (hw.ne (by rw [hu,Schema.port_norm]))
      · rw [hr] at eq
        exact ⟨rfl,t.r_inj hm (sing _ _ (ir w hw) eq)⟩

private theorem patch_at (J : DiskStar.DiskCrosscut) (c : Plaque S) (s : Single c)
    (a : unitInterval → Disk) (ha : DiskStar.Chord a)
    (e : Disk ≃ₜ Disk) (W : List (PathEdge S)) (perm : W.Perm c.word)
    (tr : Schema.Trace id W (c.f ∘ e)) (inside : ∀ z : Disk, ‖(e z).val‖ < 1 ↔ ‖z.val‖ < 1)
    (i : ℕ) (hi : 0 < i) (lt : i < W.length)
    (h0 : e (port _ i lt 0) = a 0) (h1 : e (port W.length 0 (by omega) 0) = a 1) :
    ∃ R : List (Plaque S), Replacement c R ∧
      (words R).Perm ((c.f ∘ a) :: rev (c.f ∘ a) :: c.word) := by
  obtain ⟨P,Q,rfl,rfl⟩ := split_index W i lt
  simp only [List.length_append] at lt h0 h1
  have hn : 0 < Q.length := by omega
  have b0 : (e.symm ∘ a) 0 = port (P.length+Q.length) P.length (by omega) 0 :=
    e.symm_apply_eq.mpr h0.symm
  have b1 : (e.symm ∘ a) 1 = port (P.length+Q.length) 0 (by omega) 0 :=
    e.symm_apply_eq.mpr h1.symm
  have hb : DiskStar.Chord (e.symm ∘ a) := by
    refine ⟨e.symm.isEmbedding.comp ha.1,?_,?_,?_⟩
    · rw [b0,Schema.port_norm]
    · rw [b1,Schema.port_norm]
    · intro u u0 u1
      apply (inside _).mp
      rw [comp_apply,e.apply_symm_apply]
      exact ha.2.2.2 u u0 u1
  obtain ⟨t,seam⟩ := Schema.proper_cut J _ _ hi hn _ hb b0 b1
  let F := c.f ∘ e
  let b := c.f ∘ a
  have cb : Continuous F := c.cont.comp e.continuous
  have first (u) : F (t.l (port (P.length+1) 0 (by omega) u)) = b u := by
    rw [seam]
    simp only [F,b,comp_apply,e.apply_symm_apply]
  have second (u) : F (t.r (port (Q.length+1) 0 (by omega) u)) = rev b u := by
    have h := (congrArg F (t.seam (unitInterval.symm u))).symm.trans (first (unitInterval.symm u))
    simpa only [rev,comp_apply,unitInterval.symm_symm] using h
  obtain ⟨tp,tq⟩ := trace_append.mp tr
  have left : Schema.Trace id (b::P) (F ∘ t.l) := by
    refine trace_cons.mpr ⟨first,?_⟩
    intro j hj u
    rw [comp_apply,t.left j hj]
    exact tp j hj u
  have right : Schema.Trace id (rev b::Q) (F ∘ t.r) := by
    refine trace_cons.mpr ⟨second,?_⟩
    intro j hj u
    rw [comp_apply,t.right j hj]
    exact tq j hj u
  let L : Plaque S := ⟨b::P,F ∘ t.l,by simp,cb.comp t.cl,left⟩
  let R : Plaque S := ⟨rev b::Q,F ∘ t.r,by simp,cb.comp t.cr,right⟩
  refine ⟨[L,R],two_halves c s e inside t hi hn L R rfl rfl,?_⟩
  simp only [words,List.flatMap_cons,List.flatMap_nil,List.append_nil,L,R,List.cons_append]
  exact (List.perm_middle.trans (perm.cons (rev b))).cons b

/-- A proper chord replaces one plaque by two. Every old edge is retained
with its original parametrization. The two new edges have opposite directions. -/
theorem chord_patch (J : DiskStar.DiskCrosscut) (c : Plaque S) (s : Single c)
    (a : unitInterval → Disk) (ha : DiskStar.Chord a) (p : Corner c (a 0)) (q : Corner c (a 1)) :
    ∃ R : List (Plaque S), Replacement c R ∧
      (words R).Perm ((c.f ∘ a) :: rev (c.f ∘ a) :: c.word) := by
  obtain ⟨j,hj⟩ := p
  obtain ⟨k,hk⟩ := q
  obtain ⟨e,W,perm,tr,inside,i,hi,lt,h0,h1⟩ :=
    put_first c.f c.word c.tr a ha j.val k.val j.isLt k.isLt hj hk
  exact patch_at J c s a ha e W perm tr inside i hi lt h0 h1

end GridGenus.Top.Mosaic

#print axioms GridGenus.Top.Mosaic.chord_patch

end
end

-- PointMotion
section


noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000

section
namespace DiskStar
open Polygon
open scoped Classical

/-- Moving the center of the closed disk by a homeomorphism relative to its rim. -/
theorem move_center (v : Plane) (hv : ‖v‖ < 1) :
    ∃ h : Disk ≃ₜ Disk, h ⟨0,by simp⟩ = ⟨v,hv.le⟩ ∧ ∀ z, ‖z.val‖ = 1 → h z = z := by
  let f : Disk → Plane := fun z => z.val + (1 - ‖z.val‖) • v
  have cf : Continuous f := continuous_subtype_val.add
    ((continuous_const.sub continuous_subtype_val.norm).smul continuous_const)
  have bd (z : Disk) (hz : ‖z.val‖ = 1) : f z = z.val := by simp [f,hz]
  have bf (z : Disk) : ‖f z‖ ≤ 1 := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr z.property)]
    nlinarith [z.property]
  let g : Disk → Disk := fun z => ⟨f z,bf z⟩
  have inj : Injective g := by
    intro x y eq
    have e : x.val + (1-‖x.val‖) • v = y.val + (1-‖y.val‖) • v := congrArg Subtype.val eq
    have d : x.val - y.val = (‖x.val‖ - ‖y.val‖) • v := by
      rw [show ‖x.val‖ - ‖y.val‖ = (1-‖y.val‖) - (1-‖x.val‖) by ring,sub_smul]
      exact sub_eq_sub_iff_add_eq_add.mpr (e.trans (add_comm _ _))
    apply Subtype.ext
    apply Classical.byContradiction
    intro h
    have hn : 0 < ‖x.val - y.val‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    have he := congrArg norm d
    rw [norm_smul, Real.norm_eq_abs] at he
    nlinarith [abs_norm_sub_norm_le x.val y.val,norm_nonneg v]
  have onto : Surjective g := by
    intro y
    obtain ⟨x,hx⟩ := fixed_disk_onto f cf bd y.val y.property
    exact ⟨x,Subtype.ext hx⟩
  let e := Equiv.ofBijective g ⟨inj,onto⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f:=e) (cf.subtype_mk _),Subtype.ext ?_,fun z hz => Subtype.ext (bd z hz)⟩
  change f ⟨0,by simp⟩ = v
  simp [f]

end DiskStar

end


section
namespace DiskStar
open Polygon
open scoped Classical
variable {S : Type} [TopologicalSpace S] [T2Space S]

/-- Extend a rim-fixing change of coordinates in an embedded closed disk.
Only the open interior is moved. -/
theorem support_disk {d : Disk → S} (hd : IsEmbedding d)
    (op : IsOpen (d '' {z : Disk | ‖z.val‖ < 1}))
    (h : Disk ≃ₜ Disk) (fix : ∀ z, ‖z.val‖ = 1 → h z = z) :
    ∃ H : S ≃ₜ S, (∀ z, H (d z) = d (h z)) ∧
      ∀ x, x ∉ d '' {z : Disk | ‖z.val‖ < 1} → H x = x := by
  let U := d '' {z : Disk | ‖z.val‖ < 1}
  let F := fun e : Disk ≃ₜ Disk => Function.extend d (d ∘ e) id
  have inside (e : Disk ≃ₜ Disk) (z : Disk) : F e (d z) = d (e z) :=
    hd.injective.extend_apply _ _ _
  have inv (e : Disk ≃ₜ Disk) : LeftInverse (F e.symm) (F e) := by
    intro x
    by_cases m : x ∈ range d
    · obtain ⟨z,rfl⟩ := m
      rw [inside,inside,e.symm_apply_apply]
    · exact (congrArg (F e.symm) (show F e x = x from Function.extend_apply' _ _ x m)).trans
        (Function.extend_apply' _ _ x m)
  have outside (e : Disk ≃ₜ Disk) (he : ∀ z, ‖z.val‖ = 1 → e z = z)
      (x : S) (hx : x ∉ U) : F e x = x := by
    by_cases m : x ∈ range d
    · obtain ⟨z,rfl⟩ := m
      have b := z.property.eq_or_lt.resolve_right (fun h => hx ⟨z,h,rfl⟩)
      rw [inside,he z b]
    · exact Function.extend_apply' _ _ x m
  have ct (e : Disk ≃ₜ Disk) (he : ∀ z, ‖z.val‖ = 1 → e z = z) : Continuous (F e) := by
    have inn : ContinuousOn (F e) (range d) := by
      rw [continuousOn_iff_continuous_restrict]
      apply ((hd.continuous.comp e.continuous).comp hd.toHomeomorph.symm.continuous).congr
      rintro ⟨x,z,rfl⟩
      exact (congrArg (d ∘ e) (hd.toHomeomorph.symm_apply_apply z)).trans (inside e z).symm
    have ext : ContinuousOn (F e) Uᶜ :=
      continuousOn_id.congr (fun x hx => outside e he x hx)
    have both := inn.union_of_isClosed ext hd.continuous.isClosedMap.isClosed_range op.isClosed_compl
    rw [show range d ∪ Uᶜ = univ from eq_univ_of_forall fun x =>
      (em (x ∈ U)).imp (fun hx => image_subset_range _ _ hx) id] at both
    exact continuous_iff_continuousAt.mpr fun _ => both.continuousAt univ_mem
  exact ⟨⟨⟨F h,F h.symm,inv h,inv h.symm⟩,ct h fix,ct h.symm
    (fun z hz => h.symm_apply_eq.mpr (fix z hz).symm)⟩,inside h,outside h fix⟩

end DiskStar

end


section
variable {S : Type} [TopologicalSpace S] [T2Space S]
open Polygon
variable {G W : Set S} {x : S} {I : Type}

omit [T2Space S] in
theorem RadialChart.core_eq (R : RadialChart G x W I) :
    R.core = R.diskMap '' {z : Disk | ‖z.val‖ < 1} := by
  apply Subset.antisymm
  · intro y hy
    have b : ‖R.chart y‖ < 1 := by simpa [Metric.mem_ball] using hy.2
    exact ⟨⟨R.chart y,b.le⟩,b,R.chart.left_inv hy.1⟩
  · rintro _ ⟨z,hz,rfl⟩
    have t : z.val ∈ R.chart.target :=
      R.room (by simpa only [Metric.mem_closedBall,dist_zero_right] using z.property)
    refine ⟨R.chart.map_target t,?_⟩
    change R.chart (R.chart.symm z.val) ∈ Metric.ball 0 1
    rw [R.chart.right_inv t,Metric.mem_ball,dist_zero_right]
    exact hz

/-- Local movement of a vertex off a finite radial graph. -/
theorem RadialChart.escape [Fintype I] (R : RadialChart G x W I) :
    ∃ e : S ≃ₜ S, e x ∉ G ∧ ∀ y ∉ W, e y = y := by
  have ex : ∃ t ∈ Ioo (-1:ℝ) 1, t ∉ range (fun i => (R.dir i).2) := by
    by_contra! h
    exact Set.Ioo_infinite (show (-1:ℝ) < 1 by norm_num)
      ((Set.finite_range fun i => (R.dir i).2).subset (fun t ht => h t ht))
  obtain ⟨t,ht,out⟩ := ex
  let v : Plane := ((1:ℝ)/2,(1:ℝ)/2*t)
  have unit : ‖((1:ℝ),t)‖ = 1 := by
    simp only [Prod.norm_def,Real.norm_eq_abs,abs_one]
    exact max_eq_left (abs_le.mpr ⟨ht.1.le,ht.2.le⟩)
  have hv : ‖v‖ = 1/2 := by
    rw [show v = ((1:ℝ)/2) • ((1:ℝ),t) by simp [v,Prod.smul_mk],norm_smul,unit]
    norm_num
  have small : ‖v‖ < 1 := by rw [hv];norm_num
  obtain ⟨h,cen,bd⟩ := DiskStar.move_center v small
  obtain ⟨e,he,fe⟩ := DiskStar.support_disk R.embedding (R.core_eq ▸ R.core_open) h bd
  refine ⟨e,?_,fun y hy => fe y (fun m => hy (R.disk_within (image_subset_range _ _ m)))⟩
  rw [← R.disk_center,he,cen,R.disk_trace]
  rintro ⟨i,u,eq⟩
  change u.val • R.dir i = v at eq
  have h : ‖u.val • R.dir i‖ = ‖v‖ := congrArg (fun z : Plane => ‖z‖) eq
  rw [norm_smul,R.norm,Real.norm_of_nonneg u.property.1,mul_one,hv] at h
  have e2 : u.val * (R.dir i).2 = (1:ℝ)/2*t := congrArg Prod.snd eq
  rw [h] at e2
  exact out ⟨i,mul_left_cancel₀ (by norm_num : (1:ℝ)/2 ≠ 0) e2⟩

theorem LocallyRadial.avoid (h : LocallyRadial G) {V : Set S} (hv : V.Finite) :
    ∃ e : S ≃ₜ S, ∀ v ∈ V, e v ∉ G := by
  induction V, hv using Set.Finite.induction_on with
  | empty => exact ⟨Homeomorph.refl S,by simp⟩
  | @insert x V hx fin ih =>
    obtain ⟨e,he⟩ := ih
    by_cases hxG : e x ∈ G
    · obtain ⟨J,fj,_,⟨R⟩⟩ := h _ hxG _ (fin.image e).isClosed.isOpen_compl
        (by simpa only [mem_compl_iff,e.injective.mem_set_image] using hx)
      obtain ⟨p,hp,fix⟩ := R.escape
      refine ⟨e.trans p,?_⟩
      rintro v (rfl | hv)
      · exact hp
      · change p (e v) ∉ G
        rw [fix _ (not_not.mpr (mem_image_of_mem e hv))]
        exact he v hv
    · exact ⟨e,by rintro v (rfl|hv);exact hxG;exact he v hv⟩

end

end GridGenus.Top


end
end

-- SlitPatch
section



/-!
Opening a slit from a marked corner to a free interior endpoint.
Both banks are tracked with their full parameters. The universal
property of the standard fold detects every possible extra collision.
-/
noncomputable section
open Set Topology Function
namespace GridGenus.Top.Mosaic
open Polygon Schema
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace SlitPatch

private theorem rim_cover {n : ℕ} (hn : 0 < n) (z : Disk) (hz : ‖z.val‖ = 1) :
    ∃ i, ∃ hi : i < n, ∃ u, port n i hi u = z := by
  obtain ⟨i,hi,t,l,r,e⟩ := ray_cover hn z.val
  rw [hz] at r e
  exact ⟨i,hi,⟨t,l,r⟩,Subtype.ext e⟩

private theorem port_cases {n i j : ℕ} {hi : i < n} {hj : j < n}
    {u v : unitInterval} (e : port n i hi u = port n j hj v) :
    (i = j ∧ u = v) ∨ (u = 1 ∧ v = 0 ∧ (i+1)%n = j) ∨
      (v = 1 ∧ u = 0 ∧ (j+1)%n = i) := by
  rcases (ray_eq (by omega : 0 < n) hi hj zero_lt_one u.2.1 u.2.2 v.2.1 v.2.2).mp
    (congrArg Subtype.val e) with ⟨a,b⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · exact .inl ⟨a,Subtype.ext b⟩
  · exact .inr (.inl ⟨Subtype.ext a,Subtype.ext b,c⟩)
  · exact .inr (.inr ⟨Subtype.ext a,Subtype.ext b,c⟩)

private def west (n : ℕ) : unitInterval → Disk := port (n+2) 0 (by omega)
private def east (n : ℕ) : unitInterval → Disk :=
  port (n+2) 1 (by omega) ∘ unitInterval.symm

private theorem west_cont (n : ℕ) : Continuous (west n) :=
  ((ray_cont (n+2) 0).comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _

private theorem west_inj (n : ℕ) : Injective (west n) := by
  intro u v h
  have ne : (0+1)%(n+2) ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  rcases port_cases h with ⟨_,e⟩|⟨_,_,e⟩|⟨_,_,e⟩
  · exact e
  · exact (ne e).elim
  · exact (ne e).elim

private theorem east_inj (n : ℕ) (hn : 0 < n) : Injective (east n) := by
  intro u v h
  have ne : (1+1)%(n+2) ≠ 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  unfold east at h
  simp only [comp_apply] at h
  rcases port_cases h with ⟨_,e⟩|⟨_,_,e⟩|⟨_,_,e⟩
  · exact unitInterval.symm_involutive.injective e
  · exact (ne e).elim
  · exact (ne e).elim

private theorem cross {n : ℕ} (hn : 0 < n) {u v : unitInterval}
    (e : west n u = east n v) : u = v := by
  unfold east west at e
  rw [comp_apply] at e
  rcases port_cases e with ⟨h,_⟩|⟨h,k,_⟩|⟨_,_,h⟩
  · omega
  · exact h.trans (unitInterval.symm_involutive.injective (unitInterval.symm_one.trans k.symm))
  · rw [Nat.mod_eq_of_lt (by omega)] at h
    omega

private theorem east_start (n : ℕ) (hn : 0 < n) :
    east n 0 = port (n+2) 2 (by omega) 0 := by
  unfold east
  rw [comp_apply,unitInterval.symm_zero]
  apply Subtype.ext
  exact (ray_eq (by omega : 0 < n+2) (by omega : 1 < n+2) (by omega : 2 < n+2)
    zero_lt_one zero_le_one le_rfl le_rfl zero_le_one).mpr
    (.inr (.inl ⟨rfl,rfl,Nat.mod_eq_of_lt (by omega)⟩))

private theorem apart {n i : ℕ} (hi : i < n) {u : unitInterval} (hu : u ≠ 0)
    (v : unitInterval) : port (n+2) (i+2) (by omega) v ≠ west n u ∧
      port (n+2) (i+2) (by omega) v ≠ east n u := by
  constructor
  · intro e
    unfold west at e
    rcases port_cases e with ⟨h,_⟩|⟨_,h,_⟩|⟨_,_,h⟩
    · omega
    · exact hu h
    · rw [Nat.mod_eq_of_lt (by omega)] at h
      omega
  · intro e
    unfold east at e
    rw [comp_apply] at e
    rcases port_cases e with ⟨h,_⟩|⟨_,_,h⟩|⟨h,_,_⟩
    · omega
    · rcases (show i+2+1 ≤ n+2 from by omega).eq_or_lt with eq|lt
      · rw [eq,Nat.mod_self] at h
        omega
      · rw [Nat.mod_eq_of_lt lt] at h
        omega
    · exact hu (unitInterval.symm_involutive.injective (h.trans unitInterval.symm_zero.symm))

/-- The first side of any fold is a proper slit, including its last
point. Every interior parameter of the new disk has a singleton fiber. -/
private theorem standard (n : ℕ) (hn : 0 < n) :
    ∃ q : Disk → Disk, Continuous q ∧ Surjective q ∧
      (∀ z, ‖z.val‖ < 1 → ‖(q z).val‖ < 1) ∧
      (∀ z w : Disk, ‖z.val‖ < 1 → q z = q w → z = w) ∧
      (∀ i (hi : i < n) u, q (port (n+2) (i+2) (by omega) u) = port n i hi u) ∧
      (∀ u, q (west n u) = q (east n u)) ∧ IsEmbedding (q ∘ west n) ∧
      q (west n 0) = port n 0 hn 0 ∧ ∀ u, u ≠ 0 → ‖(q (west n u)).val‖ < 1 := by
  obtain ⟨q,cq,sq,pair,shift,desc⟩ := canFold n hn
  have test {z w : Disk} (eq : q z = q w) (P : Disk → Prop)
      (ok : ∀ t, P (west n t) ↔ P (east n t)) : P z ↔ P w := by
    obtain ⟨f,hf⟩ := desc Prop P (fun t => propext (ok t))
    rw [← hf,comp_apply,comp_apply,eq]
  have unique (z w : Disk) (hz : ‖z.val‖ < 1) (eq : q z = q w) : z = w := by
    refine (test eq (fun v => z = v) ?_).mp rfl
    intro t
    apply iff_of_false
    · intro h
      exact hz.ne (h.symm ▸ port_norm (n+2) 0 (by omega) t)
    · intro h
      exact hz.ne (h.symm ▸ port_norm (n+2) 1 (by omega) (unitInterval.symm t))
  have inner (z : Disk) (hz : ‖z.val‖ < 1) : ‖(q z).val‖ < 1 := by
    refine lt_of_le_of_ne (q z).property fun rim => ?_
    obtain ⟨i,hi,u,h⟩ := rim_cover hn _ rim
    have eq := unique z _ hz ((shift i hi u).trans h).symm
    exact hz.ne (by rw [eq,port_norm])
  have bank (t : unitInterval) (z : Disk) (e : q (west n t) = q z) :
      z = west n t ∨ z = east n t := by
    refine (test e (fun v => v = west n t ∨ v = east n t) ?_).mp (.inl rfl)
    intro u
    constructor
    · intro hu
      have eq : u = t := hu.elim (fun h => west_inj n h) (cross hn)
      exact .inr (congrArg _ eq)
    · intro hu
      have eq : u = t := hu.elim (fun h => (cross hn h.symm).symm) (fun h => east_inj n hn h)
      exact .inl (congrArg _ eq)
  have inj : Injective (q ∘ west n) := by
    intro u v eq
    exact ((bank u _ eq).elim (fun h => west_inj n h) (cross hn)).symm
  have start : q (west n 0) = port n 0 hn 0 := by
    have e : q (west n 0) = q (east n 0) := pair 0
    rw [e,east_start n hn]
    exact shift 0 hn 0
  refine ⟨q,cq,sq,inner,unique,shift,pair,((cq.comp (west_cont n)).isClosedEmbedding inj).isEmbedding,
    start,fun u hu => ?_⟩
  refine lt_of_le_of_ne (q (west n u)).property fun rim => ?_
  obtain ⟨i,hi,v,h⟩ := rim_cover hn _ rim
  exact (bank u _ ((shift i hi v).trans h).symm).elim (apart hi hu v).1 (apart hi hu v).2

private theorem fix_inner (h : Disk ≃ₜ Disk)
    (fix : ∀ z, ‖z.val‖ = 1 → h z = z) (z : Disk) (hz : ‖z.val‖ < 1) :
    ‖(h z).val‖ < 1 := by
  refine lt_of_le_of_ne (h z).property fun eq => ?_
  have same : h z = z := h.injective (fix _ eq)
  exact hz.ne (same ▸ eq)

private theorem fix_symm (h : Disk ≃ₜ Disk) (fix : ∀ z, ‖z.val‖ = 1 → h z = z)
    (z : Disk) (hz : ‖z.val‖ = 1) : h.symm z = z :=
  h.symm_apply_eq.mpr (fix z hz).symm

/-- A slit traversed from rim to free endpoint can be straightened
with its original parameter after moving the free endpoint to zero. -/
private theorem straighten (J : DiskStar.DiskCrosscut) (a : unitInterval → Disk)
    (ha : IsEmbedding a) (p : ‖(a 0).val‖ = 1)
    (q : ∀ t, t ≠ 0 → ‖(a t).val‖ < 1) :
    ∃ h : Disk ≃ₜ Disk, (∀ z, ‖z.val‖ = 1 → h z = z) ∧
      ∀ t, (h (a t)).val = DiskStar.spoke (a 0).val (unitInterval.symm t) := by
  obtain ⟨g,mid,fix⟩ := DiskStar.move_center (a 1).val (q 1 one_ne_zero)
  let b := g.symm ∘ a ∘ unitInterval.symm
  have end_b : b 1 = a 0 := by
    simp only [b,comp_apply,unitInterval.symm_one,fix_symm g fix _ p]
  have arm : DiskStar.SingleArm b := by
    refine ⟨g.symm.isEmbedding.comp (ha.comp unitInterval.symmHomeomorph.isEmbedding),?_,?_,?_⟩
    · have e : g ⟨0,by simp⟩ = a 1 := mid
      simp only [b,comp_apply,unitInterval.symm_zero,← e,g.symm_apply_apply]
    · intro u hu
      exact fix_inner g.symm (fix_symm g fix) _ (q _ (fun h =>
        hu (unitInterval.symm_involutive.injective (h.trans unitInterval.symm_one.symm))))
    · rw [end_b,p]
  obtain ⟨d,fd,_,_,line⟩ := J.slit b arm
  refine ⟨g.symm.trans d,fun z hz => ?_,fun t => ?_⟩
  · exact (congrArg d (fix_symm g fix _ hz)).trans (fd _ hz)
  · have e := line (unitInterval.symm t)
    rw [end_b] at e
    change (d (g.symm (a t))).val = _
    simpa only [b,comp_apply,unitInterval.symm_symm] using e

/-- Put the two slit sides first in the word, parameter by parameter. -/
private theorem based (J : DiskStar.DiskCrosscut) (n : ℕ) (hn : 0 < n)
    (a : unitInterval → Disk) (ha : IsEmbedding a) (p : a 0 = port n 0 hn 0)
    (q : ∀ t, t ≠ 0 → ‖(a t).val‖ < 1) :
    ∃ m : Disk → Disk, Continuous m ∧ Surjective m ∧
      (∀ z : Disk, ‖z.val‖ < 1 → ‖(m z).val‖ < 1) ∧
      (∀ z w : Disk, ‖z.val‖ < 1 → m z = m w → z = w) ∧
      (∀ i (hi : i < n) u, m (port (n+2) (i+2) (by omega) u) = port n i hi u) ∧
      (∀ t, m (port (n+2) 0 (by omega) t) = a t) ∧
      ∀ t, m (port (n+2) 1 (by omega) t) = a (unitInterval.symm t) := by
  obtain ⟨k,ck,sk,inside,uniq,shift,pair,emb,start,inner⟩ := standard n hn
  have eq : (k ∘ west n) 0 = a 0 := start.trans p.symm
  have rim : ‖(a 0).val‖ = 1 := by rw [p,port_norm]
  obtain ⟨l,fl,hl⟩ := straighten J (k ∘ west n) emb (by rw [eq,rim]) inner
  obtain ⟨r,fr,hr⟩ := straighten J a ha rim q
  let h := l.trans r.symm
  have fh (z : Disk) (hz : ‖z.val‖ = 1) : h z = z :=
    (congrArg r.symm (fl z hz)).trans (fix_symm r fr _ hz)
  have left (t : unitInterval) : (h ∘ k) (west n t) = a t := by
    apply r.symm_apply_eq.mpr
    exact Subtype.ext ((hl t).trans (by rw [eq]; exact (hr t).symm))
  refine ⟨h ∘ k,h.continuous.comp ck,h.surjective.comp sk,fun z hz =>
    fix_inner h fh _ (inside _ hz),fun z w hz e => uniq z w hz (h.injective e),
    fun i hi u => ?_,left,fun t => ?_⟩
  · rw [comp_apply,shift i hi,fh _ (port_norm ..)]
  · have e := left (unitInterval.symm t)
    rw [comp_apply,pair,east,comp_apply,unitInterval.symm_symm] at e
    exact e

private theorem wheel {m n : ℕ} (pos : 0 < n+m) (e : Disk ≃ₜ Disk)
    (l : ∀ i (hi : i < n) u, e (port (n+m) i (by omega) u) = port (m+n) (m+i) (by omega) u)
    (r : ∀ i (hi : i < m) u, e (port (n+m) (n+i) (by omega) u) = port (m+n) i (by omega) u)
    (z : Disk) (hz : ‖z.val‖ = 1) : ‖(e z).val‖ = 1 := by
  obtain ⟨i,hi,u,rfl⟩ := rim_cover pos _ hz
  by_cases h : i < n
  · rw [l i h,port_norm]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  rw [r j (by omega),port_norm]

private theorem same_port {m n i j : ℕ} {hi : i < m} {hj : j < n}
    {u : unitInterval} (e : m = n) (d : i = j) : port m i hi u = port n j hj u := by
  subst n
  subst j
  rfl

private theorem rebase {S : Type} [TopologicalSpace S] (c : Plaque S)
    (z : Disk) (p : Corner c z) :
    ∃ (W : List (PathEdge S)) (hw : 0 < W.length) (e : Disk ≃ₜ Disk),
      W.Perm c.word ∧ Schema.Trace id W (c.f ∘ e) ∧ e (port W.length 0 hw 0) = z ∧
      (∀ y : Disk, ‖y.val‖ < 1 → ‖(e y).val‖ < 1) ∧
      ∀ y : Disk, ‖y.val‖ < 1 → ‖(e.symm y).val‖ < 1 := by
  obtain ⟨i,at_i⟩ := p
  let P := c.word.take i.val
  let Q := c.word.drop i.val
  have w : P ++ Q = c.word := List.take_append_drop _ _
  have hp : P.length = i.val := by simp [P,Nat.min_eq_left i.isLt.le]
  have hq : 0 < Q.length := by simp [Q,i.isLt]
  have tr : Schema.Trace id (P ++ Q) c.f := by rw [w]; exact c.tr
  have len : P.length + Q.length = c.word.length := by rw [← List.length_append,w]
  obtain ⟨l,r⟩ := trace_append.mp tr
  obtain ⟨e,L,R⟩ := moving P.length Q.length (by omega)
  have hw : 0 < (Q ++ P).length := by rw [List.length_append]; omega
  refine ⟨Q ++ P,hw,e,List.perm_append_comm.trans (List.Perm.of_eq w),
    trace_append.mpr ⟨?_,?_⟩,?_,?_,?_⟩
  · intro j hj u
    rw [comp_apply,L j hj,r j hj]
  · intro j hj u
    rw [comp_apply,R j hj,l j hj]
  · have s : port (Q ++ P).length 0 hw 0 = port (Q.length+P.length) 0 (by omega) 0 :=
      same_port (List.length_append ..) rfl
    rw [s,L 0 hq]
    exact (same_port len (by simpa using hp)).trans at_i
  · intro y hy
    refine lt_of_le_of_ne (e y).property fun h => ?_
    have rim := wheel (m:=Q.length) (n:=P.length) (by omega) e.symm
      (fun j hj u => e.symm_apply_eq.mpr (R j hj u).symm)
      (fun j hj u => e.symm_apply_eq.mpr (L j hj u).symm) _ h
    rw [e.symm_apply_apply] at rim
    exact hy.ne rim
  · intro y hy
    refine lt_of_le_of_ne (e.symm y).property fun h => ?_
    have rim := wheel (m:=P.length) (n:=Q.length) (by omega) e L R _ h
    rw [e.apply_symm_apply] at rim
    exact hy.ne rim

end SlitPatch

/-- Opening a new embedded branch at a corner leaves a single face.
Its boundary word gains the given parametrized branch and its reverse.
No injectivity of the old parametrization on the rim is needed. -/
theorem slit_patch {S : Type} [TopologicalSpace S] (J : DiskStar.DiskCrosscut)
    (c : Plaque S) (s : Single c) (a : unitInterval → Disk) (ha : IsEmbedding a)
    (p : Corner c (a 0)) (q : ∀ t, t ≠ 0 → ‖(a t).val‖ < 1) :
    ∃ R : List (Plaque S), Replacement c R ∧
      (words R).Perm ((c.f ∘ a) :: rev (c.f ∘ a) :: c.word) := by
  obtain ⟨W,hw,e,perm,tr,at_zero,inside,back⟩ := SlitPatch.rebase c _ p
  let b := e.symm ∘ a
  have start : b 0 = port W.length 0 hw 0 := e.symm_apply_eq.mpr at_zero.symm
  obtain ⟨m,cm,sm,inter,uniq,shift,first,second⟩ := SlitPatch.based J W.length hw b
    (e.symm.isEmbedding.comp ha) start (fun t ht => back _ (q t ht))
  let edge := c.f ∘ a
  let F := (c.f ∘ e) ∘ m
  have eb (u : unitInterval) : e (b u) = a u := e.apply_symm_apply _
  have trace : Schema.Trace id (edge :: rev edge :: W) F := by
    apply trace_cons.mpr
    constructor
    · intro u
      change c.f (e (m (port (W.length+2) 0 (by omega) u))) = c.f (a u)
      rw [first,eb]
    · intro i hi u
      cases i with
      | zero =>
        change c.f (e (m (port (W.length+2) 1 (by omega) u))) = c.f (a (unitInterval.symm u))
        rw [second,eb]
      | succ i =>
        have h : i < W.length := Nat.lt_of_succ_lt_succ hi
        change c.f (e (m (port (W.length+2) (i+2) (by omega) u))) = id W[i] u
        rw [shift i h]
        exact tr i h u
  let d : Plaque S := ⟨edge :: rev edge :: W,F,by simp,
    (c.cont.comp e.continuous).comp cm,trace⟩
  refine ⟨[d],⟨?_,?_,?_,?_⟩,?_⟩
  · intro z
    obtain ⟨w,hw⟩ := sm (e.symm z)
    refine ⟨d,by simp,w,?_⟩
    change c.f (e (m w)) = c.f z
    rw [hw,e.apply_symm_apply]
  · intro r hr w
    rw [List.mem_singleton.mp hr]
    exact ⟨e (m w),rfl⟩
  · intro r hr w h
    rw [List.mem_singleton.mp hr]
    exact ⟨e (m w),inside _ (inter _ h),rfl⟩
  · intro r hr w h k hk y eq
    rw [List.mem_singleton.mp hr,List.mem_singleton.mp hk] at eq ⊢
    exact ⟨rfl,uniq w y h (e.injective (s _ _ (inside _ (inter _ h)) eq))⟩
  · have h : words [d] = edge :: rev edge :: W := by simp [words,d]
    rw [h]
    exact List.Perm.cons _ (List.Perm.cons _ perm)

end GridGenus.Top.Mosaic

#print axioms GridGenus.Top.Mosaic.slit_patch


end
end

-- ArcAttachment
section





noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000

section
namespace Mosaic
open Polygon Schema
open scoped Classical
variable {S : Type} [TopologicalSpace S] {a b : PathEdge S} {W : List (PathEdge S)} {x : S}
variable {c : Plaque S} {L R : List (Plaque S)}

theorem Sheets.rim_net (s : Sheets L) (hc : c ∈ L) (z : Disk) :
    c.f z ∈ net (words L) ↔ ‖z.val‖ = 1 := by
  constructor
  · rintro ⟨a,ha,u,e⟩
    obtain ⟨⟨d,k⟩,rfl⟩ := locate ha
    rcases z.property.eq_or_lt with eq|lt
    · exact eq
    let y := port _ k.val k.isLt u
    have he : c.f z = d.val.f y := e.symm.trans (d.val.on_edge k.val k.isLt u).symm
    rw [(s.unique c hc z lt _ d.property _ he).2]
    exact port_norm .. 
  · intro h
    obtain ⟨i,u,rfl⟩ := c.rim _ h
    exact ⟨_,read_mem (L:=L) ⟨⟨c,hc⟩,i⟩,u,(c.on_edge _ _ u).symm⟩

theorem Sheets.corner (s : Sheets L) (r : Regular (words L)) (hc : c ∈ L)
    {z : Disk} (hz : c.f z ∈ base (words L)) : Corner c z := by
  have rim := (s.rim_net hc z).mp (base_net _ hz)
  obtain ⟨i,u,rfl⟩ := c.rim _ rim
  rw [c.on_edge] at hz
  have ha : c.word[i.val] ∈ words L :=
    List.mem_flatMap.mpr ⟨c,hc,List.getElem_mem ..⟩
  rcases in_between (fun h => r.avoid ha h hz) with rfl|rfl
  · exact ⟨i,rfl⟩
  · let j : Fin c.word.length := ⟨(i.val+1)%c.word.length,Nat.mod_lt _ c.pos⟩
    exact ⟨j,Subtype.ext ((ray_eq c.pos j.isLt i.isLt zero_lt_one
      le_rfl zero_le_one zero_le_one le_rfl).mpr (.inr (.inr ⟨rfl,rfl,rfl⟩)))⟩

def project (L : List (Plaque S)) (z : Faces L × Disk) := z.1.val.f z.2

theorem Sheets.one (s : Sheets L) (hx : x ∉ net (words L)) : ∃! z, project L z = x := by
  obtain ⟨c,hc,z,rfl⟩ := s.onto x
  have lt := z.property.lt_of_ne (fun e => hx ((s.rim_net hc z).mpr e))
  refine ⟨(⟨c,hc⟩,z),rfl,?_⟩
  rintro ⟨d,w⟩ eq
  have e := s.unique c hc z lt _ d.property w eq.symm
  exact Prod.ext (Subtype.ext e.1.symm) e.2.symm

theorem Sheets.fibers (s : Sheets L) (r : Regular (words L)) (x : S) :
    (project L ⁻¹' {x}).Finite := by
  by_cases onet : x ∈ net (words L)
  · letI : Fintype (Faces L) := (List.finite_toSet L).fintype
    let M (a : Slots L) := (read a) ⁻¹' {x}
    have fin (a : Slots L) : (M a).Finite :=
      (finite_singleton x).preimage (r.emb _ (read_mem a)).injective.injOn
    apply (finite_iUnion (fun a : Slots L =>
      (fin a).image (fun u => (a.1,port _ a.2.val a.2.isLt u)))).subset
    rintro ⟨c,z⟩ eq
    change c.val.f z = x at eq
    obtain ⟨i,u,rfl⟩ := c.val.rim z ((s.rim_net c.property z).mp (eq.symm ▸ onet))
    exact mem_iUnion.mpr ⟨⟨c,i⟩,u,(c.val.on_edge i.val i.isLt u).symm.trans eq,rfl⟩
  · apply Set.Subsingleton.finite
    exact fun _ h _ k => (s.one onet).unique h k

end Mosaic

end


section
namespace Mosaic
open Polygon Schema
open scoped Classical
variable {S : Type} [TopologicalSpace S] {a b : PathEdge S} {W : List (PathEdge S)} {x : S}
variable {c : Plaque S} {L R : List (Plaque S)}

theorem Sheets.lift [T2Space S] (s : Sheets L) (r : Regular (words L))
    (ha : IsEmbedding a) (avoid : ∀ u, Patch.Interior u → a u ∉ net (words L)) :
    ∃ c ∈ L, ∃ b : unitInterval → Disk, IsEmbedding b ∧ c.f ∘ b = a ∧
      ∀ u, Patch.Interior u → ‖(b u).val‖ < 1 := by
  letI : Fintype (Faces L) := (List.finite_toSet L).fintype
  letI : TopologicalSpace (Faces L) := ⊥
  letI : DiscreteTopology (Faces L) := ⟨rfl⟩
  have ct : Continuous (project L) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have n : Prod.fst ⁻¹' {z.1} ∈ 𝓝 z :=
      ((isOpen_discrete _).preimage continuous_fst).mem_nhds rfl
    apply (z.1.val.cont.comp continuous_snd).continuousAt.congr
    filter_upwards [n] with w hw
    change w.1 = z.1 at hw
    simp [project,hw]
  obtain ⟨b,cb,eq⟩ := compact_lift _ ct a ha.continuous (fun _ => s.fibers r _)
    (fun u hu => s.one (avoid u hu))
  let c := (b 0).1
  have act (u) : c.val.f (b u).2 = a u := by
    have e : c = (b u).1 :=
      isPreconnected_univ.constant cb.fst.continuousOn (mem_univ 0) (mem_univ u)
    rw [e];exact eq u
  refine ⟨c.val,c.property,(fun u => (b u).2),(cb.snd.isClosedEmbedding ?_).isEmbedding,
    funext act,?_⟩
  · intro u v e
    apply ha.injective
    exact (act u).symm.trans ((congrArg c.val.f e).trans (act v))
  · intro u hu
    exact (b u).2.property.lt_of_ne fun h =>
      avoid _ hu ((act u) ▸ ((s.rim_net c.property _).mpr h))

theorem Paved.attach [T2Space S] (p : Paved W) (r : Regular W) (J : DiskStar.DiskCrosscut)
    (ha : IsEmbedding a) (avoid : ∀ u, Patch.Interior u → a u ∉ net W)
    (first : a 0 ∈ base W) (last : a 1 ∈ net W → a 1 ∈ base W) :
    Paved (a :: rev a :: W) := by
  obtain ⟨L,s,perm⟩ := p
  rw [← net_perm perm] at avoid last
  rw [← base_perm perm] at first last
  have reg := r.perm perm.symm
  obtain ⟨c,hc,b,emb,rfl,inb⟩ := s.lift reg ha avoid
  have co := s.corner reg hc first
  have split : ∃ R : List (Plaque S), Replacement c R ∧
      (words R).Perm ((c.f ∘ b) :: rev (c.f ∘ b) :: c.word) := by
    rcases (b 1).property.eq_or_lt with eq|lt
    · have q := s.corner reg hc (last ((s.rim_net hc _).mpr eq))
      exact chord_patch J c (s.single hc) b ⟨emb,(s.rim_net hc _).mp
        (base_net _ first),eq,fun u hu hv => inb _ ⟨lt_of_le_of_ne u.2.1
          (fun e => hu (Subtype.ext e.symm)),lt_of_le_of_ne u.2.2
          (fun e => hv (Subtype.ext e))⟩⟩ co q
    · apply slit_patch J c (s.single hc) b emb co
      intro u hu
      by_cases h : u = 1
      · subst u; exact lt
      exact inb _ ⟨lt_of_le_of_ne u.2.1 (fun e => hu (Subtype.ext e.symm)),
        lt_of_le_of_ne u.2.2 (fun e => h (Subtype.ext e))⟩
  obtain ⟨R,rr,rp⟩ := split
  obtain ⟨M,N,eq⟩ := List.mem_iff_append.mp hc
  let T := M ++ N
  have h : L.Perm (c::T) := eq ▸ List.perm_middle
  have old : (c.word ++ words T).Perm W := (h.symm.flatMap_right _).trans perm
  have nc : c ∉ T := by
    have dis := (List.nodup_append.mp (old.nodup_iff.mpr r.nd)).2.2
    have mem : c.word[0]'c.pos ∈ c.word := List.getElem_mem c.pos
    exact fun ct => dis _ mem _ (List.mem_flatMap.mpr ⟨c,ct,mem⟩) rfl
  refine ⟨R ++ T,(s.perm h).replace nc rr,?_⟩
  rw [words,List.flatMap_append]
  exact (rp.append_right (words T)).trans (List.Perm.cons _ (List.Perm.cons _ old))

end Mosaic

end

end GridGenus.Top


end
end

-- PortSplit
section


/-!
Subdivide one oriented edge at an arbitrary interior parameter.
Use edge-length units before normalizing the cyclic parameter. Both outer
affine pieces are continued past the ends, so the same formula works at
the first and last edge, including the one-edge polygon.
-/
noncomputable section
open Set Topology Function
namespace GridGenus.Top.Schema
open Polygon
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace PortSplit
open Rim.Piece

private theorem reshape (i u : ℝ) (hu : 0 < u) (hu' : u < 1) :
    ∃ f : ℝ → ℝ, Continuous f ∧ StrictMono f ∧
      (∀ x, x ≤ i → f x = x) ∧
      (∀ x, i + 2 ≤ x → f x = x - 1) ∧
      (∀ t ∈ Icc (0:ℝ) 1, f (i + t) = i + u*t) ∧
      (∀ t ∈ Icc (0:ℝ) 1, f (i + 1 + t) = i + (u + (1-u)*t)) := by
  let L : Rim.Piece (i-1) i (i-1) i :=
    ⟨by linarith,id,continuous_id,strictMono_id,rfl,rfl⟩
  let R : Rim.Piece (i+2) (i+3) (i+1) (i+2) :=
    ⟨by linarith,fun x => x-1,continuous_id.sub continuous_const,
      fun _ _ h => sub_lt_sub_right h _,by ring,by ring⟩
  have a : i < i+1 := by linarith
  have b : i+1 < i+2 := by linarith
  have c : i < i+u := by linarith
  have d : i+u < i+1 := by linarith
  let F := join L (join (Rim.Piece.line a c) (join (Rim.Piece.line b d) R))
  refine ⟨F.f,F.cont,F.mono,?_,?_,?_,?_⟩
  · intro x h
    exact join_le _ _ h
  · intro x h
    unfold F
    rw [join_ge _ _ (by linarith),join_ge _ _ (by linarith),join_ge _ _ h]
  · rintro t ⟨lo,hi⟩
    unfold F
    rw [join_ge _ _ (by linarith),join_le _ _ (by linarith),
      show i+t = i+(i+1-i)*t by ring,line_at]
    ring
  · rintro t ⟨lo,hi⟩
    unfold F
    rw [join_ge _ _ (by linarith),join_ge _ _ (by linarith),join_le _ _ (by linarith),
      show i+1+t = i+1+(i+2-(i+1))*t by ring,line_at]
    ring

private theorem lift (n : ℕ) (hn : 0 < n) (f : ℝ → ℝ) (hc : Continuous f) (hm : StrictMono f)
    (zero : f 0 = 0) (last : f ((n:ℝ)+1) = n) :
    ∃ e : Disk ≃ₜ Disk, (∀ z : Disk, ‖(e z).val‖ = ‖z.val‖) ∧
      ∀ (j : ℕ) (hj : j < n+1) (t : unitInterval),
        (e (port (n+1) j hj t)).val = ray 1 0 1 (f ((j:ℝ)+t.val)/n) := by
  have pos : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have next : 0 < (n:ℝ)+1 := by linarith
  let p : Rim.Piece 0 1 0 1 := {
    ord := zero_lt_one
    f := fun x => f (((n:ℝ)+1)*x)/n
    cont := (hc.comp (continuous_const.mul continuous_id)).div_const _
    mono := fun _ _ h => div_lt_div_of_pos_right (hm (mul_lt_mul_of_pos_left h next)) pos
    left := by rw [mul_zero,zero,zero_div]
    right := by rw [mul_one,last,div_self pos.ne'] }
  obtain ⟨e,norm,act⟩ := p.ascend
  refine ⟨e,norm,?_⟩
  intro j hj t
  have h : (j:ℝ)+1 ≤ (n:ℝ)+1 := by exact_mod_cast hj
  have shape : (port (n+1) j hj t).val = ray 1 0 1 (((j:ℝ)+t.val)/((n:ℝ)+1)) := by
    rw [port_val]
    push_cast
    rfl
  have lo := div_nonneg (add_nonneg (Nat.cast_nonneg (α:=ℝ) j) t.property.1) next.le
  have hi : ((j:ℝ)+t.val)/((n:ℝ)+1) ≤ 1 := (div_le_one next).mpr (by linarith [t.property.2])
  rw [act _ _ lo hi shape]
  change ray 1 0 1 (f (((n:ℝ)+1)*(((j:ℝ)+t.val)/((n:ℝ)+1)))/n) = _
  rw [mul_div_cancel₀ _ next.ne']

end PortSplit

/-- The longer polygon uses two consecutive sides for the two parts
of the old side. Every other side keeps its entire parametrization. -/
theorem port_split (n i : ℕ) (hi : i < n) (u : unitInterval) (hu : 0 < u.val)
    (hu' : u.val < 1) :
    ∃ e : Disk ≃ₜ Disk, (∀ z : Disk, ‖(e z).val‖ = ‖z.val‖) ∧
      (∀ (j : ℕ) (hj : j < i) (t : unitInterval),
        e (port (n+1) j (by omega) t) = port n j (by omega) t) ∧
      (∀ (j : ℕ) (_hij : i < j) (hj : j < n) (t : unitInterval),
        e (port (n+1) (j+1) (by omega) t) = port n j hj t) ∧
      (∀ t s : unitInterval, s.val = u.val*t.val →
        e (port (n+1) i (by omega) t) = port n i hi s) ∧
      (∀ t s : unitInterval, s.val = u.val+(1-u.val)*t.val →
        e (port (n+1) (i+1) (by omega) t) = port n i hi s) := by
  obtain ⟨f,hc,hm,left,right,part₁,part₂⟩ := PortSplit.reshape i u.val hu hu'
  have le : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
  have last : f ((n:ℝ)+1) = n := by rw [right _ (by linarith),add_sub_cancel_right]
  obtain ⟨e,norm,act⟩ := PortSplit.lift n (by omega) f hc hm (left 0 (Nat.cast_nonneg i)) last
  refine ⟨e,norm,?_,?_,?_,?_⟩
  · intro j hj t
    have a : (j:ℝ)+1 ≤ i := by exact_mod_cast hj
    apply Subtype.ext
    rw [act,left _ (by linarith [t.property.2]),port_val]
  · intro j hij hj t
    have a : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    apply Subtype.ext
    rw [act,port_val]
    push_cast
    rw [right _ (by linarith [t.property.1]),show (j:ℝ)+1+t.val-1 = j+t.val by ring]
  · intro t s hs
    apply Subtype.ext
    rw [act,port_val,part₁ _ t.property,hs]
  · intro t s hs
    apply Subtype.ext
    rw [act,port_val]
    push_cast
    rw [part₂ _ t.property,hs]

#print axioms port_split
end GridGenus.Top.Schema
end

end

-- RefineEdges
section




/-!
Simultaneously subdivide both occurrences of one unoriented edge.
The reversed occurrence is split at the complementary parameter. Its
first piece is the reverse of the second original piece, pointwise.
-/
noncomputable section
open Set Topology Function
namespace GridGenus.Top.Mosaic
open Polygon Schema ExitParam
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {S : Type} {a b : PathEdge S} {u : unitInterval}

def tail (u t : unitInterval) : unitInterval :=
  unitInterval.symm (shorten (unitInterval.symm u) (unitInterval.symm t))

theorem tail_val (u t : unitInterval) : (tail u t).val = u.val + (1-u.val)*t.val := by
  change 1-(1-u.val)*(1-t.val) = _
  ring

@[simp] theorem tail_zero (u : unitInterval) : tail u 0 = u := by
  apply Subtype.ext
  rw [tail_val]
  simp

@[simp] theorem tail_one (u : unitInterval) : tail u 1 = 1 := by
  apply Subtype.ext
  rw [tail_val]
  simp

theorem reverse_head (a : PathEdge S) (u : unitInterval) :
    rev a ∘ shorten (unitInterval.symm u) = rev (a ∘ tail u) := by
  funext t
  simp [rev,tail]

theorem reverse_tail (a : PathEdge S) (u : unitInterval) :
    rev a ∘ tail (unitInterval.symm u) = rev (a ∘ shorten u) := by
  funext t
  simp [rev,tail]

namespace Refinement
variable [TopologicalSpace S]

private theorem split_face (c : Plaque S) (single : Single c) (P Q : List (PathEdge S))
    (hw : c.word = P ++ a :: Q) (hu : Patch.Interior u) :
    ∃ R : List (Plaque S), Replacement c R ∧
      (words R).Perm ([a ∘ shorten u,a ∘ tail u] ++ (P ++ Q)) := by
  let V := P ++ a :: Q
  let U := P ++ (a ∘ shorten u) :: (a ∘ tail u) :: Q
  have len : U.length = V.length+1 := by simp [U,V];omega
  have idx : P.length < V.length := by simp [V]
  have old : Schema.Trace id V c.f := by unfold V;rw [← hw];exact c.tr
  obtain ⟨e,norm,before,after,left,right⟩ := port_split V.length P.length idx u hu.1 hu.2
  have tr : Schema.Trace id U (c.f ∘ e) := by
    intro j hj t
    have port_eq : port U.length j hj t = port (V.length+1) j (by omega) t := by
      apply Subtype.ext
      change ray U.length j 1 t.val = ray (V.length+1) j 1 t.val
      rw [len]
    rw [comp_apply,port_eq]
    by_cases low : j < P.length
    · rw [before j low,old]
      simp only [id_eq,U,V,List.getElem_append_left low]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt low)
    match k with
    | 0 =>
      erw [left t (shorten u t) rfl,old]
      simp [U,V]
    | 1 =>
      rw [right t (tail u t) (tail_val _ _),old]
      simp [U,V]
    | k+2 =>
      erw [after (P.length+(k+1)) (by omega) (by omega),old]
      simp [U,V]
  let d : Plaque S := ⟨U,c.f ∘ e,by omega,c.cont.comp e.continuous,tr⟩
  refine ⟨[d],⟨?_,?_,?_,?_⟩,?_⟩
  · intro z
    exact ⟨d,List.mem_singleton_self _,e.symm z,congrArg c.f (e.apply_symm_apply z)⟩
  · intro f hf z
    obtain rfl := List.mem_singleton.mp hf
    exact ⟨e z,rfl⟩
  · intro f hf z hz
    obtain rfl := List.mem_singleton.mp hf
    exact ⟨e z,(norm z).trans_lt hz,rfl⟩
  · intro f hf z hz g hg w h
    have fd := List.mem_singleton.mp hf
    have gd := List.mem_singleton.mp hg
    rw [fd,gd] at h
    exact ⟨fd.trans gd.symm,e.injective (single _ _ ((norm z).trans_lt hz) h)⟩
  · change (U ++ []).Perm ((a ∘ shorten u) :: (a ∘ tail u) :: (P ++ Q))
    rw [List.append_nil]
    exact List.perm_middle.trans (.cons _ List.perm_middle)

end Refinement

theorem Paved.split_one [TopologicalSpace S] {W : List (PathEdge S)} (p : Paved (a :: W))
    (fresh : a ∉ W) (u : unitInterval) (hu : Patch.Interior u) :
    Paved ((a ∘ shorten u) :: (a ∘ tail u) :: W) :=
  p.substitute (Z := [a ∘ shorten u,a ∘ tail u]) fresh
    (fun c h P Q hw => Refinement.split_face c h P Q hw hu)

namespace Refinement

private theorem symm_inside {t : unitInterval} (h : Patch.Interior t) :
    Patch.Interior (unitInterval.symm t) :=
  ⟨sub_pos.mpr h.2,sub_lt_self _ h.1⟩

private theorem head_inside {t : unitInterval} (hu : Patch.Interior u)
    (ht : Patch.Interior t) : Patch.Interior (shorten u t) :=
  ⟨mul_pos hu.1 ht.1,(mul_lt_of_lt_one_right hu.1 ht.2).trans hu.2⟩

private theorem tail_inside {t : unitInterval} (hu : Patch.Interior u)
    (ht : Patch.Interior t) : Patch.Interior (tail u t) :=
  symm_inside (head_inside (symm_inside hu) (symm_inside ht))

private theorem tail_inj (hu : Patch.Interior u) : Injective (tail u) := by
  intro s t e
  exact unitInterval.symm_involutive.injective
    (shorten_inj (symm_inside hu).1 (unitInterval.symm_involutive.injective e))

private theorem head_lt (hu : Patch.Interior u) {t : unitInterval} (ht : Patch.Interior t) :
    (shorten u t).val < u.val := mul_lt_of_lt_one_right hu.1 ht.2

private theorem tail_gt (hu : Patch.Interior u) {t : unitInterval} (ht : Patch.Interior t) :
    u.val < (tail u t).val := by
  rw [tail_val]
  exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hu.2) ht.1)

private def Good (a b : PathEdge S) : Prop :=
  ∀ s t, Patch.Interior s → a s = b t →
    (a = b ∧ s = t) ∨ (rev a = b ∧ unitInterval.symm s = t)

private theorem Good.left (h : Good a b) : Good (rev a) b := by
  intro s t hs e
  rcases h _ _ (symm_inside hs) e with ⟨eq,et⟩|⟨eq,et⟩
  · exact .inr ⟨(rev_rev _).trans eq,et⟩
  · exact .inl ⟨eq,(unitInterval.symm_involutive _).symm.trans et⟩

private theorem Good.right (h : Good a b) : Good a (rev b) := by
  intro s t hs e
  rcases h s (unitInterval.symm t) hs e with ⟨eq,et⟩|⟨eq,et⟩
  · exact .inr ⟨congrArg rev eq,(congrArg unitInterval.symm et).trans
      (unitInterval.symm_involutive _)⟩
  · exact .inl ⟨(rev_rev _).symm.trans (congrArg rev eq),
      unitInterval.symm_involutive.injective et⟩

private def splitList (a : PathEdge S) (u : unitInterval) (V : List (PathEdge S)) :=
  rev (a ∘ tail u) :: rev (a ∘ shorten u) :: (a ∘ shorten u) :: (a ∘ tail u) :: V

private theorem cover (a : PathEdge S) (hu : Patch.Interior u) :
    range (a ∘ shorten u) ∪ range (a ∘ tail u) = range a := by
  ext y
  constructor
  · rintro (⟨s,rfl⟩|⟨s,rfl⟩)
    · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
  · rintro ⟨t,rfl⟩
    rcases lt_or_ge t u with h|h
    · obtain ⟨s,hs⟩ := shorten_exists hu.1 h
      exact .inl ⟨s,congrArg a hs⟩
    · have p := sub_pos.mpr hu.2
      let s : unitInterval := ⟨(t.val-u.val)/(1-u.val),div_nonneg (sub_nonneg.mpr h) p.le,
        (div_le_one p).mpr (sub_le_sub_right t.property.2 _)⟩
      have hs : tail u s = t := by
        apply Subtype.ext
        rw [tail_val]
        dsimp only [s]
        rw [mul_div_cancel₀ _ p.ne',add_sub_cancel]
      exact .inr ⟨s,congrArg a hs⟩

private theorem net_cons (a : PathEdge S) (V : List (PathEdge S)) :
    net (a :: V) = range a ∪ net V := by
  ext z
  simp [net]

private theorem split_net (a : PathEdge S) (V : List (PathEdge S)) (hu : Patch.Interior u) :
    net (splitList a u V) = net (a :: rev a :: V) := by
  simp only [splitList,net_cons,range_rev]
  rw [← union_assoc (range (a ∘ shorten u)) (range (a ∘ tail u)),cover a hu,
    ← union_assoc,union_comm (range (a ∘ tail u)) (range (a ∘ shorten u)),cover a hu]

private theorem rev_free (e : Injective a) : rev a ≠ a :=
  fun h => one_ne_zero (e ((rev_zero _).symm.trans (congrFun h 0)))

private theorem simple (e : Injective a) : Good a a :=
  fun _ _ _ h => .inl ⟨rfl,e h⟩

variable [TopologicalSpace S] {V : List (PathEdge S)}

private theorem old_avoids (r : Regular (a :: rev a :: V)) (hb : b ∈ V)
    {s t : unitInterval} (h : a s = b t) : ¬Patch.Interior s ∧ ¬Patch.Interior t := by
  have hn := List.nodup_cons.mp r.nd
  have na : a ≠ b := by
    rintro rfl
    exact hn.1 (.tail _ hb)
  have nr : rev a ≠ b := fun e => (List.nodup_cons.mp hn.2).1 (e.symm ▸ hb)
  have full : b ∈ a :: rev a :: V := .tail _ (.tail _ hb)
  constructor
  · intro hs
    rcases r.meet _ (.head _) _ full s t hs h with ⟨e,-⟩|⟨e,-⟩
    · exact na e
    · exact nr e
  · intro ht
    rcases r.meet _ full _ (.head _) t s ht h.symm with ⟨e,-⟩|⟨e,-⟩
    · exact na e.symm
    · exact nr (by rw [← e,rev_rev])

private theorem short_emb (e : IsEmbedding a) (hu : Patch.Interior u) :
    IsEmbedding (a ∘ shorten u) :=
  e.comp ((shorten_cont u).isClosedEmbedding (shorten_inj hu.1)).isEmbedding

private theorem tail_emb (e : IsEmbedding a) (hu : Patch.Interior u) :
    IsEmbedding (a ∘ tail u) := by
  have ct : Continuous (tail u) := unitInterval.continuous_symm.comp
    ((shorten_cont _).comp unitInterval.continuous_symm)
  exact e.comp (ct.isClosedEmbedding (tail_inj hu)).isEmbedding

private theorem meet_core (r : Regular (a :: rev a :: V)) (hu : Patch.Interior u)
    {f g : PathEdge S} (hf : f ∈ (a ∘ shorten u) :: (a ∘ tail u) :: V)
    (hg : g ∈ (a ∘ shorten u) :: (a ∘ tail u) :: V) : Good f g := by
  have e := r.emb a (.head _)
  simp only [List.mem_cons] at hf hg
  rcases hf with rfl|rfl|hf <;> rcases hg with rfl|rfl|hg
  · exact simple (short_emb e hu).injective
  · intro s t h eq
    have same : shorten u s = tail u t := e.injective eq
    have lt := head_lt hu h
    rw [same,tail_val] at lt
    exact (not_le_of_gt lt (le_add_of_nonneg_right (mul_nonneg (sub_pos.mpr hu.2).le t.2.1))).elim
  · exact fun _ _ h eq => ((old_avoids r hg eq).1 (head_inside hu h)).elim
  · intro s t h eq
    have same : tail u s = shorten u t := e.injective eq
    have lt := tail_gt hu h
    rw [same] at lt
    exact (not_le_of_gt lt (mul_le_of_le_one_right u.2.1 t.2.2)).elim
  · exact simple (tail_emb e hu).injective
  · exact fun _ _ h eq => ((old_avoids r hg eq).1 (tail_inside hu h)).elim
  · exact fun _ _ h eq => ((old_avoids r hf eq.symm).2 h).elim
  · exact fun _ _ h eq => ((old_avoids r hf eq.symm).2 h).elim
  · exact r.meet _ (.tail _ (.tail _ hf)) _ (.tail _ (.tail _ hg))

omit [TopologicalSpace S] in
private theorem rev_inj : Injective (rev (S:=S)) :=
  fun _ _ h => by simpa only [rev_rev] using congrArg rev h

private theorem split_regular (r : Regular (a :: rev a :: V)) (hu : Patch.Interior u) :
    Regular (splitList a u V) := by
  let p := a ∘ shorten u
  let q := a ∘ tail u
  let U := rev q :: rev p :: p :: q :: V
  have old (b : PathEdge S) (hb : b ∈ V) : b ∈ a :: rev a :: V := .tail _ (.tail _ hb)
  have old_pair (b : PathEdge S) (hb : b ∈ V) : rev b ∈ V := by
    have hn := List.nodup_cons.mp r.nd
    have e := r.pair _ (old b hb)
    simp only [List.mem_cons] at e
    rcases e with e|e|e
    · have k : rev a = b := by rw [← e,rev_rev]
      exact ((List.nodup_cons.mp hn.2).1 (k.symm ▸ hb)).elim
    · exact (hn.1 (.tail _ ((rev_inj e) ▸ hb))).elim
    · exact e
  have ea := r.emb a (.head _)
  have ep : IsEmbedding p := short_emb ea hu
  have eq : IsEmbedding q := tail_emb ea hu
  have p0 : p 0 = a 0 := congrArg a (shorten_zero _)
  have p1 : p 1 = a u := congrArg a (shorten_one _)
  have q0 : q 0 = a u := congrArg a (tail_zero _)
  have q1 : q 1 = a 1 := congrArg a (tail_one _)
  have pq : p ≠ q := by
    intro h
    have h0 : (0 : unitInterval) = u := ea.injective (p0.symm.trans ((congrFun h 0).trans q0))
    exact hu.1.ne (congrArg Subtype.val h0)
  have rq_p : rev q ≠ p := by
    intro h
    have e : a 1 = a 0 := q1.symm.trans ((rev_zero q).symm.trans ((congrFun h 0).trans p0))
    exact one_ne_zero (ea.injective e)
  have rp_q : rev p ≠ q := fun h => rq_p (by rw [← h,rev_rev])
  have rq_rp : rev q ≠ rev p := fun h => pq (rev_inj h).symm
  have np : p ∉ V := fun h => (old_avoids r h p1.symm).1 hu
  have nq : q ∉ V := fun h => (old_avoids r h q0.symm).1 hu
  have nrp : rev p ∉ V := fun h => np (by simpa only [rev_rev] using old_pair _ h)
  have nrq : rev q ∉ V := fun h => nq (by simpa only [rev_rev] using old_pair _ h)
  have choices (b : PathEdge S) (hb : b ∈ U) :
      ∃ f ∈ p :: q :: V, b = f ∨ b = rev f := by
    simp only [U,List.mem_cons] at hb
    rcases hb with rfl|rfl|rfl|rfl|h
    · exact ⟨q,.tail _ (.head _),.inr rfl⟩
    · exact ⟨p,.head _,.inr rfl⟩
    · exact ⟨p,.head _,.inl rfl⟩
    · exact ⟨q,.tail _ (.head _),.inl rfl⟩
    · exact ⟨b,.tail _ (.tail _ h),.inl rfl⟩
  change Regular U
  constructor
  · simp only [U,List.nodup_cons,List.mem_cons,not_or]
    exact ⟨⟨rq_rp,rq_p,rev_free eq.injective,nrq⟩,⟨rev_free ep.injective,rp_q,nrp⟩,
      ⟨pq,np⟩,nq,(List.nodup_cons.mp (List.nodup_cons.mp r.nd).2).2⟩
  · intro b hb
    obtain ⟨f,hf,h⟩ := choices b hb
    have ef : IsEmbedding f := by
      simp only [List.mem_cons] at hf
      rcases hf with rfl|rfl|hv
      · exact ep
      · exact eq
      · exact r.emb _ (old _ hv)
    rcases h with rfl|rfl
    · exact ef
    · exact ef.comp unitInterval.symmHomeomorph.isEmbedding
  · intro b hb
    simp only [U,List.mem_cons] at hb ⊢
    rcases hb with rfl|rfl|rfl|rfl|hv
    · exact .inr (.inr (.inr (.inl (rev_rev _))))
    · exact .inr (.inr (.inl (rev_rev _)))
    · exact .inr (.inl rfl)
    · exact .inl rfl
    · exact .inr (.inr (.inr (.inr (old_pair _ hv))))
  · intro b hb c hc
    obtain ⟨f,hf,fb⟩ := choices b hb
    obtain ⟨g,hg,gc⟩ := choices c hc
    have h := meet_core r hu hf hg
    rcases fb with rfl|rfl <;> rcases gc with rfl|rfl
    · exact h
    · exact h.right
    · exact h.left
    · exact h.left.right

private theorem paved_perm {W : List (PathEdge S)} (p : Paved W) (e : W.Perm V) : Paved V := by
  obtain ⟨L,h,q⟩ := p
  exact ⟨L,h,q.trans e⟩

private theorem split_paved (r : Regular (a :: rev a :: V)) (hu : Patch.Interior u)
    (p : Paved (a :: rev a :: V)) : Paved (splitList a u V) := by
  have nd := List.nodup_cons.mp r.nd
  have one := p.split_one nd.1 u hu
  let l := a ∘ shorten u
  let k := a ∘ tail u
  have two : Paved (rev a :: l :: k :: V) :=
    paved_perm one (List.perm_middle (l₁ := [l,k]) (a := rev a) (l₂ := V))
  have inj := (r.emb a (.head _)).injective
  have fresh : rev a ∉ l :: k :: V := by
    simp only [List.mem_cons,not_or]
    refine ⟨?_,?_,(List.nodup_cons.mp nd.2).1⟩
    · intro e
      have j : a 1 = a 0 := (rev_zero a).symm.trans
        ((congrFun e 0).trans (congrArg a (shorten_zero _)))
      exact one_ne_zero (inj j)
    · intro e
      have j : a 1 = a u := (rev_zero a).symm.trans
        ((congrFun e 0).trans (congrArg a (tail_zero _)))
      exact hu.2.ne (congrArg Subtype.val (inj j).symm)
  have three := two.split_one fresh (unitInterval.symm u) (symm_inside hu)
  rw [reverse_head,reverse_tail] at three
  exact three

omit [TopologicalSpace S] in
private theorem split_carries {W : List (PathEdge S)} (order : W.Perm (a :: rev a :: V))
    (hu : Patch.Interior u) (A : Set S) (carry : Carries W A) :
    Carries (splitList a u V) A := by
  intro y hy
  obtain ⟨b,hb,hit,sub⟩ := carry y hy
  have here : y ∈ range a → range a ⊆ A →
      ∃ f ∈ splitList a u V, y ∈ range f ∧ range f ⊆ A := by
    intro h k
    rw [← cover a hu] at h k
    rcases h with h|h
    · exact ⟨a ∘ shorten u,.tail _ (.tail _ (.head _)),h,fun _ z => k (.inl z)⟩
    · exact ⟨a ∘ tail u,.tail _ (.tail _ (.tail _ (.head _))),h,fun _ z => k (.inr z)⟩
  have where_b := order.subset hb
  simp only [List.mem_cons] at where_b
  rcases where_b with e|e|e
  · subst b
    exact here hit sub
  · subst b
    rw [range_rev] at hit sub
    exact here hit sub
  · exact ⟨b,.tail _ (.tail _ (.tail _ (.tail _ e))),hit,sub⟩

end Refinement

open Refinement in
theorem regular_split {S : Type} [TopologicalSpace S] {W : List (PathEdge S)}
    {a : PathEdge S} (r : Regular W) (ha : a ∈ W) (u : unitInterval) (hu : Patch.Interior u) :
    ∃ U : List (PathEdge S), Regular U ∧ net U = net W ∧ base W ⊆ base U ∧
      a u ∈ base U ∧ (Paved W → Paved U) ∧ ∀ A, Carries W A → Carries U A := by
  have first := List.perm_cons_erase ha
  have member : rev a ∈ W.erase a :=
    (List.mem_cons.mp (first.subset (r.pair a ha))).resolve_left (rev_free (r.emb a ha).injective)
  let V := (W.erase a).erase (rev a)
  have order : W.Perm (a :: rev a :: V) :=
    first.trans (.cons a (List.perm_cons_erase member))
  have arranged : Regular (a :: rev a :: V) := {
    nd := order.nodup_iff.mp r.nd
    emb := fun b hb => r.emb b (order.symm.subset hb)
    pair := fun b hb => order.subset (r.pair b (order.symm.subset hb))
    meet := fun b hb c hc => r.meet b (order.symm.subset hb) c (order.symm.subset hc) }
  have net_eq : net (a :: rev a :: V) = net W := by
    ext y
    constructor
    · rintro ⟨b,hb,k⟩
      exact ⟨b,order.symm.subset hb,k⟩
    · rintro ⟨b,hb,k⟩
      exact ⟨b,order.subset hb,k⟩
  refine ⟨splitList a u V,split_regular arranged hu,(split_net a V hu).trans net_eq,?_,?_,
    fun p => split_paved arranged hu (paved_perm p order),split_carries order hu⟩
  · rintro _ ⟨b,hb,rfl⟩
    have mem := order.subset hb
    simp only [List.mem_cons] at mem
    rcases mem with e|e|e
    · subst b
      exact ⟨a ∘ shorten u,.tail _ (.tail _ (.head _)),congrArg a (shorten_zero _)⟩
    · subst b
      exact ⟨rev (a ∘ tail u),.head _,by rw [rev_zero,rev_zero,comp_apply,tail_one]⟩
    · exact ⟨b,.tail _ (.tail _ (.tail _ (.tail _ e))),rfl⟩
  · exact ⟨a ∘ tail u,.tail _ (.tail _ (.tail _ (.head _))),congrArg a (tail_zero _)⟩

#print axioms Paved.split_one
#print axioms regular_split
end GridGenus.Top.Mosaic
end

end

-- Tether
section



/-!
A connecting arc from the existing pavement to a disjoint closed set.
Only its initial endpoint belongs to the pavement's edge set. Only its
final endpoint belongs to the target. The old face may have self-gluings.
-/
noncomputable section
open Set Topology Function
namespace GridGenus.Top.Mosaic
open Polygon Schema ExitParam
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Move the disk center to a chosen target point and follow an inward
radius from a marked corner up to its very first contact with the target. -/
theorem tether {S : Type} [TopologicalSpace S] [T2Space S] {W : List (PathEdge S)}
    (p : Paved W) {G : Set S} (cl : IsClosed G) (ne : G.Nonempty)
    (off : Disjoint (net W) G) :
    ∃ a : unitInterval → S, IsEmbedding a ∧ a 0 ∈ base W ∧ a 1 ∈ G ∧
      (∀ u, u ≠ 0 → a u ∉ net W) ∧ (∀ u, u ≠ 1 → a u ∉ G) := by
  obtain ⟨L,sh,perm⟩ := p
  obtain ⟨y,hy⟩ := ne
  obtain ⟨c,hc,z,rfl⟩ := sh.onto y
  have edge (i : ℕ) (hi : i < c.word.length) : c.word[i] ∈ W :=
    perm.mem_iff.mp (List.mem_flatMap.mpr ⟨c,hc,List.getElem_mem ..⟩)
  have hz : ‖z.val‖ < 1 := by
    refine lt_of_le_of_ne z.property fun rim => ?_
    obtain ⟨i,u,e⟩ := c.rim z rim
    have hit : c.f z ∈ net W :=
      ⟨_,edge _ i.isLt,u,(c.on_edge _ i.isLt u).symm.trans (congrArg c.f e)⟩
    exact disjoint_left.mp off hit hy
  -- No open-disk point can project to an edge, even on a different face.
  have clear (w : Disk) (hw : ‖w.val‖ < 1) : c.f w ∉ net W := by
    rintro ⟨b,hb,u,e⟩
    obtain ⟨d,hd,m⟩ := List.mem_flatMap.mp (perm.mem_iff.mpr hb)
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp m
    have eq : d.f (port _ i.val i.isLt u) = c.f w :=
      (d.on_edge _ i.isLt u).trans ((congrFun hi u).trans e)
    have same := (sh.unique c hc w hw d hd _ eq.symm).2
    exact hw.ne (by rw [same,port_norm])
  let v := port c.word.length 0 c.pos 0
  have unit : ‖v.val‖ = 1 := port_norm ..
  let rad (u : unitInterval) : Disk := ⟨(1-u.val) • v.val,by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr u.2.2),unit,mul_one]
    exact sub_le_self _ u.2.1⟩
  have cr : Continuous rad :=
    ((continuous_const.sub continuous_subtype_val).smul continuous_const).subtype_mk _
  have radius (u : unitInterval) : ‖(rad u).val‖ = 1-u.val := by
    change ‖(1-u.val) • v.val‖ = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr u.2.2),unit,mul_one]
  have ir : Injective rad := by
    intro u t e
    have eq : 1-u.val = 1-t.val := by rw [← radius,← radius,e]
    exact Subtype.ext (sub_right_injective eq)
  obtain ⟨h,mid,fix⟩ := DiskStar.move_center z.val hz
  let b := c.f ∘ h ∘ rad
  have cb : Continuous b := c.cont.comp (h.continuous.comp cr)
  have start : b 0 = (c.word[0]'c.pos) 0 := by
    have r : rad 0 = v := Subtype.ext (by simp [rad])
    rw [show b 0 = c.f (h (rad 0)) from rfl,r,fix v unit]
    exact c.on_edge 0 c.pos 0
  have stop : b 1 ∈ G := by
    have r : rad 1 = ⟨0,by simp⟩ := Subtype.ext (by simp [rad])
    have e : h ⟨0,by simp⟩ = z := mid
    rw [show b 1 = c.f (h (rad 1)) from rfl,r,e]
    exact hy
  have away : b 0 ∉ G :=
    disjoint_left.mp off (show b 0 ∈ net W from ⟨_,edge 0 c.pos,0,start.symm⟩)
  have inside (u : unitInterval) (nu : u ≠ 0) : ‖(h (rad u)).val‖ < 1 := by
    refine lt_of_le_of_ne (h (rad u)).property fun eq => ?_
    have same : h (rad u) = rad u := h.injective (fix _ eq)
    rw [same,radius] at eq
    exact nu (Subtype.ext (show u.val = 0 from by linarith))
  have ib : Injective b := by
    intro u t e
    by_cases nu : u = 0
    · by_cases nt : t = 0
      · exact nu.trans nt.symm
      · exact ir (h.injective (sh.unique c hc _ (inside _ nt) c hc _ e.symm).2.symm)
    · exact ir (h.injective (sh.unique c hc _ (inside _ nu) c hc _ e).2)
  obtain ⟨s,hs,first⟩ := (cl.preimage cb).isCompact.exists_isLeast ⟨1,stop⟩
  have pos : 0 < s.val := lt_of_le_of_ne s.2.1 (fun h0 => away
    ((show s = 0 from Subtype.ext h0.symm) ▸ (show b s ∈ G from hs)))
  have inj := shorten_inj pos
  refine ⟨b ∘ shorten s,((cb.comp (shorten_cont s)).isClosedEmbedding (ib.comp inj)).isEmbedding,
    ?_,?_,?_,?_⟩
  · exact ⟨_,edge 0 c.pos,by rw [comp_apply,shorten_zero,start]⟩
  · rw [comp_apply,shorten_one]
    exact hs
  · intro u hu
    exact clear _ (inside (shorten s u) (fun e => hu (inj (e.trans (shorten_zero s).symm))))
  · intro u hu hit
    have lt : u.val < 1 := lt_of_le_of_ne u.2.2 (fun e => hu (Subtype.ext e))
    have before : shorten s u < s := (show s.val * u.val < s.val from
      mul_lt_of_lt_one_right pos lt)
    exact not_le_of_gt before (first hit)

end GridGenus.Top.Mosaic

#print axioms GridGenus.Top.Mosaic.tether


end
end

-- OrderArcs
section


/-!
Grow a connected network from an arbitrary fixed set meeting it in
finitely many points. The fixed set need not itself be closed or connected.
-/

noncomputable section
open Set Topology Function
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 900000

/-- After subdivision at the contacts with K, orient each next arc
so that its initial point lies on K or on the network already grown. -/
theorem ArcNetwork.grow {S : Type} [TopologicalSpace S] [T2Space S] {G K : Set S}
    (n : ArcNetwork G) (conn : IsConnected G) (fin : (K ∩ G).Finite)
    (hit : (K ∩ G).Nonempty) (P : Set S → Prop) (start : P ∅)
    (step : ∀ A, P A → ∀ a : unitInterval → S, IsEmbedding a →
      a 0 ∈ K ∪ A → (∀ u, Patch.Interior u → a u ∉ K ∪ A) → P (A ∪ range a)) :
    P G := by
  classical
  obtain ⟨I,fi,a,total,emb,meet,avoid,_⟩ := n.chop fin
  let part := fun J : Set I => ⋃ i ∈ J, range (a i)
  have whole : part univ = G := by simpa [part] using total.symm
  have inG (i : I) (u : unitInterval) : a i u ∈ G := by
    rw [total]
    exact mem_iUnion.mpr ⟨i,u,rfl⟩
  have closed (J : Set I) : IsClosed (part J) :=
    (Set.toFinite J).isClosed_biUnion (fun i _ => (isCompact_range (emb i).continuous).isClosed)
  let good : Set (Set I) := {J | P (part J)}
  have seed : good.Nonempty := ⟨∅,show P (part ∅) by simpa [part] using start⟩
  obtain ⟨J,hp,maxJ⟩ := (Set.toFinite good).exists_maximal seed
  suffices h : J = univ by
    change P (part J) at hp
    rwa [h,whole] at hp
  by_contra hJ
  obtain ⟨j,hj⟩ := not_forall.mp (mt eq_univ_iff_forall.mpr hJ)
  -- The contact set K ∩ G supplies the first point even for J = ∅.
  -- Keeping only this finite set makes the first side of the cover closed.
  have cov : G ⊆ ((K ∩ G) ∪ part J) ∪ part Jᶜ := by
    rw [total]
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    by_cases h : i ∈ J
    · exact .inl (.inr (mem_iUnion₂.mpr ⟨i,h,hi⟩))
    · exact .inr (mem_iUnion₂.mpr ⟨i,h,hi⟩)
  obtain ⟨x,hx,hxG⟩ := hit
  obtain ⟨z,_,hz,hw⟩ := isPreconnected_closed_iff.mp conn.isPreconnected
    _ _ (fin.isClosed.union (closed J)) (closed Jᶜ) cov
    ⟨x,hxG,.inl ⟨hx,hxG⟩⟩ ⟨a j 0,inG j 0,mem_iUnion₂.mpr ⟨j,hj,0,rfl⟩⟩
  obtain ⟨i,hi,u,rfl⟩ := mem_iUnion₂.mp hw
  have fresh : i ∉ J := hi
  have touch : a i u ∈ K ∪ part J := hz.elim (fun h => .inl h.1) Or.inr
  have free (v : unitInterval) (hv : Patch.Interior v) : a i v ∉ K ∪ part J := by
    rintro (bad | bad)
    · exact avoid i v hv ⟨bad,inG i v⟩
    · obtain ⟨k,hk,w,e⟩ := mem_iUnion₂.mp bad
      exact fresh ((meet i k v w hv e.symm).1.symm ▸ hk)
  have ends : a i 0 ∈ K ∪ part J ∨ a i 1 ∈ K ∪ part J := by
    rcases u.property.1.eq_or_lt with h|lo
    · have eq : u = 0 := Subtype.ext h.symm
      exact .inl (eq ▸ touch)
    rcases u.property.2.eq_or_lt with h|up
    · have eq : u = 1 := Subtype.ext h
      exact .inr (eq ▸ touch)
    exact (free u ⟨lo,up⟩ touch).elim
  have more : insert i J ∈ good := by
    change P (part (insert i J))
    have added : part (insert i J) = part J ∪ range (a i) := by
      unfold part
      rw [biUnion_insert,union_comm]
    rw [added]
    rcases ends with left|right
    · exact step (part J) hp _ (emb i) left free
    · have rev : range (a i ∘ unitInterval.symm) = range (a i) :=
        unitInterval.symm_involutive.surjective.range_comp (a i)
      rw [← rev]
      exact step (part J) hp _ ((emb i).comp unitInterval.symmHomeomorph.isEmbedding)
        (by rw [comp_apply,unitInterval.symm_zero]; exact right)
        (fun t ht => free _ ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩)
  have equal : J = insert i J := Subset.antisymm (subset_insert _ _) (maxJ more (subset_insert _ _))
  exact fresh (equal.symm ▸ mem_insert i J)

end GridGenus.Top

#print axioms GridGenus.Top.ArcNetwork.grow

end
end

-- ExtendEdges
section





noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000

section
namespace Mosaic
open Polygon Schema
open scoped Classical
variable {S : Type} [TopologicalSpace S] {a b : PathEdge S} {W : List (PathEdge S)} {x : S}
variable {c : Plaque S} {L R : List (Plaque S)}

omit [TopologicalSpace S] in
theorem absent (avoid : ∀ u, Patch.Interior u → a u ∉ net W) : a ∉ W := by
  let u : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
  have m : Patch.Interior u := by
    change (0:ℝ) < 1/2 ∧ (1:ℝ)/2 < 1
    constructor <;> norm_num
  exact fun ha => avoid u m ⟨a,ha,mem_range_self _⟩

theorem no_cross (r : Regular W) (hb : b ∈ W)
    (avoid : ∀ u, Patch.Interior u → a u ∉ net W)
    (ends : ∀ u, ¬Patch.Interior u → a u ∈ net W → a u ∈ base W)
    {u v : unitInterval} (hu : Patch.Interior u) (e : b u = a v) : False := by
  have m : a v ∈ net W := ⟨b,hb,u,e⟩
  exact r.avoid hb hu (e.symm ▸ ends v (fun h => avoid v h m) m)

theorem Regular.attach (r : Regular W) (ha : IsEmbedding a)
    (avoid : ∀ u, Patch.Interior u → a u ∉ net W)
    (first : a 0 ∈ base W) (last : a 1 ∈ net W → a 1 ∈ base W) :
    Regular (a :: rev a :: W) := by
  have harev : IsEmbedding (rev a) := ha.comp unitInterval.symmHomeomorph.isEmbedding
  have ne : a ≠ rev a := fun e => zero_ne_one (ha.injective ((congrFun e 0).trans (rev_zero _)))
  have ends (u : unitInterval) (h : ¬ Patch.Interior u) : a u ∈ net W → a u ∈ base W := by
    rcases in_between h with rfl|rfl
    · exact fun _ => first
    · exact last
  have av (u) (h : Patch.Interior u) : rev a u ∉ net W := avoid _ (inner_flip h)
  constructor
  · exact List.nodup_cons.mpr ⟨fun m => (List.mem_cons.mp m).elim ne (absent avoid),
      List.nodup_cons.mpr ⟨absent av,r.nd⟩⟩
  · intro b h
    rcases List.mem_cons.mp h with rfl|k
    · exact ha
    rcases List.mem_cons.mp k with rfl|k
    · exact harev
    · exact r.emb _ k
  · intro b h
    rcases List.mem_cons.mp h with rfl|k
    · exact .tail _ (.head _)
    rcases List.mem_cons.mp k with rfl|k
    · rw [rev_rev]; exact .head _
    · exact .tail _ (.tail _ (r.pair _ k))
  · intro c hc d hd u v hu e
    rcases List.mem_cons.mp hc with eq|hc
    · subst c
      rcases List.mem_cons.mp hd with eq|hd
      · subst d; exact .inl ⟨rfl,ha.injective e⟩
      rcases List.mem_cons.mp hd with eq|hd
      · subst d
        exact .inr ⟨rfl,harev.injective (by rw [rev,comp_apply,unitInterval.symm_symm];exact e)⟩
      · exact (avoid _ hu ⟨d,hd,v,e.symm⟩).elim
    rcases List.mem_cons.mp hc with eq|hc
    · subst c
      rcases List.mem_cons.mp hd with eq|hd
      · subst d;exact .inr ⟨rev_rev _,ha.injective e⟩
      rcases List.mem_cons.mp hd with eq|hd
      · subst d;exact .inl ⟨rfl,harev.injective e⟩
      · exact (av _ hu ⟨d,hd,v,e.symm⟩).elim
    rcases List.mem_cons.mp hd with eq|hd
    · subst d;exact (no_cross r hc avoid ends hu e).elim
    rcases List.mem_cons.mp hd with eq|hd
    · subst d;exact (no_cross r hc avoid ends hu (v:=unitInterval.symm v) e).elim
    · exact r.meet _ hc _ hd _ _ hu e

end Mosaic

end


section
namespace Mosaic
open Polygon Schema
open scoped Classical
variable {S : Type} [TopologicalSpace S] {a b : PathEdge S} {W : List (PathEdge S)} {x : S}

theorem Complete.mark (q : Complete W) (x : S) :
    ∃ U, Complete U ∧ net U = net W ∧ base W ⊆ base U ∧
      (x ∈ net W → x ∈ base U) ∧ ∀ A, Carries W A → Carries U A := by
  by_cases h : x ∈ net W → x ∈ base W
  · exact ⟨W,q,rfl,Subset.rfl,h,fun _ k => k⟩
  have hit := Classical.not_imp.mp h
  obtain ⟨a,ha,u,rfl⟩ := hit.1
  have hu : Patch.Interior u := by
    apply Classical.byContradiction
    intro e
    apply hit.2
    rcases in_between e with rfl|rfl
    · exact ⟨a,ha,rfl⟩
    · exact ⟨rev a,q.2.pair a ha,rev_zero a⟩
  obtain ⟨U,r,n,b,m,p,keep⟩ := regular_split q.2 ha u hu
  exact ⟨U,⟨p q.1,r⟩,n,b,fun _ => m,keep⟩

variable [T2Space S]
open DiskStar
theorem Complete.extend (q : Complete W) (J : DiskCrosscut)
    (ha : IsEmbedding a) (first : a 0 ∈ net W)
    (avoid : ∀ u, Patch.Interior u → a u ∉ net W) :
    ∃ Z, Complete Z ∧ net Z = net W ∪ range a ∧
      ∀ A, Carries W A → Carries Z (A ∪ range a) := by
  obtain ⟨U,p,netU,_,start,cU⟩ := q.mark (a 0)
  obtain ⟨V,v,netV,sub,last,cV⟩ := p.mark (a 1)
  have h : net V = net W := netV.trans netU
  have av (u) (hu : Patch.Interior u) : a u ∉ net V := h ▸ avoid _ hu
  have f := sub (start first)
  have l (e : a 1 ∈ net V) := last (netV ▸ e)
  refine ⟨a :: rev a :: V,
    ⟨v.1.attach v.2 J ha av f l,v.2.attach ha av f l⟩,?_,?_⟩
  · rw [← h]
    ext y
    constructor
    · rintro ⟨b,hb,hy⟩
      simp only [List.mem_cons] at hb
      rcases hb with rfl|rfl|k
      · exact .inr hy
      · exact .inr (by rwa [range_rev] at hy)
      · exact .inl ⟨b,k,hy⟩
    · rintro (⟨b,k,m⟩|k)
      · exact ⟨b,.tail _ (.tail _ k),m⟩
      · exact ⟨a,.head _,k⟩
  · intro A c y hy
    rcases hy with old|new
    · obtain ⟨b,hb,m,k⟩ := cV _ (cU _ c) _ old
      exact ⟨b,.tail _ (.tail _ hb),m,k.trans subset_union_left⟩
    · exact ⟨a,.head _,new,subset_union_right⟩

theorem Complete.grow (q : Complete W) (J : DiskCrosscut)
    {G : Set S} (n : ArcNetwork G) (conn : IsConnected G)
    (fin : (net W ∩ G).Finite) (hit : (net W ∩ G).Nonempty) : Filled G := by
  let P := fun A : Set S => ∃ Z, Complete Z ∧ net Z = net W ∪ A ∧ Carries Z A
  have start : P ∅ := ⟨W,q,by simp,by intro x hx;cases hx⟩
  have step : ∀ A, P A → ∀ a : unitInterval → S, IsEmbedding a → a 0 ∈ net W ∪ A →
      (∀ u, Patch.Interior u → a u ∉ net W ∪ A) → P (A ∪ range a) := by
    rintro A ⟨Z,v,h,c⟩ a ha first avoid
    rw [← h] at first avoid
    obtain ⟨D,p,k,g⟩ := v.extend J ha first avoid
    exact ⟨D,p,by rw [k,h,union_assoc],g _ c⟩
  obtain ⟨_,p,_,m⟩ := n.grow conn fin hit P start step
  exact p.filled m

theorem Complete.triangulate (q : Complete W) (J : DiskCrosscut)
    {G : Set S} (n : ArcNetwork G) (conn : IsConnected G)
    (fin : (net W ∩ G).Finite) : Filled G := by
  by_cases hit : (net W ∩ G).Nonempty
  · exact q.grow J n conn fin hit
  have dis : Disjoint (net W) G := disjoint_left.mpr (fun x u v => hit ⟨x,u,v⟩)
  obtain ⟨a,ha,z,o,ak,ag⟩ := tether q.1 n.isCompact.isClosed conn.nonempty dis
  obtain ⟨Z,v,h,_⟩ := q.extend J ha (base_net _ z)
    (fun u hu => ak u (fun e => hu.1.ne' (congrArg Subtype.val e)))
  apply v.grow J n conn
  · rw [h]
    apply (finite_singleton (a 1)).subset
    rintro y ⟨b,g⟩
    rcases b with k|⟨t,rfl⟩
    · exact (hit ⟨_,k,g⟩).elim
    · exact congrArg a (Classical.byContradiction (fun ne => ag _ ne g))
  · exact ⟨a 1,by rw [h];exact .inr (mem_range_self _),o⟩

end Mosaic

end

end GridGenus.Top


end
end

-- InitialTiles
section


noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000

section
namespace Mosaic
open Polygon Schema
open scoped Classical

open Schema.Chamber
namespace Initial
variable {X S : Type} [TopologicalSpace X] [Fintype X] [DiscreteTopology X]
  [TopologicalSpace S] [T2Space S] {p : Pattern X} (t : Tiling p S)

def edge (x : X) (u : unitInterval) : S := t.tile (x,Skeleton.seg (view p x u))
def inventory (t : Tiling p S) := ((all p).map word).flatten.map (edge t)

omit [T2Space S] [DiscreteTopology X] [Fintype X] in
theorem edir (x : X) :
    edge t (p.wall 2 x) = rev (edge t x) := by
  funext u
  simp only [edge,rev,comp_apply,Chamber.reverse]
  symm
  apply (t.seams _ _).mpr
  exact ⟨rfl,p.seam (l:=2) (Skeleton.seg₂ _) x⟩

omit [DiscreteTopology X] [Fintype X] in
theorem embedding (x : X) : IsEmbedding (edge t x) := by
  have c : Continuous (view p x) := by
    unfold view
    cases p.sign x <;> simp
    all_goals first | exact unitInterval.symmHomeomorph.continuous | fun_prop
  have ct : Continuous (edge t x) :=
    t.cont.comp (continuous_const.prodMk (Skeleton.seg_cont.comp c))
  apply (ct.isClosedEmbedding _).isEmbedding
  intro u v e
  have h : view p x u = view p x v := Skeleton.seg_injective ((t.seams _ _).mp e).1
  exact (twice p x u).symm.trans ((congrArg (view p x) h).trans (twice p x v))

omit [T2Space S] [DiscreteTopology X] in
theorem meet {x y : X} {u v : unitInterval}
    (hu : Patch.Interior u) (e : edge t x u = edge t y v) :
    x = y ∧ u = v ∨ p.wall 2 x = y ∧ unitInterval.symm u = v := by
  obtain ⟨ez,h⟩ := (t.seams (x,Skeleton.seg (view p x u)) (y,Skeleton.seg (view p y v))).mp e
  have eq : view p x u = view p y v := Skeleton.seg_injective ez
  have pu : Patch.Interior (view p x u) := by
    unfold view; split
    · exact hu
    · exact inner_flip hu
  let z := Skeleton.seg (view p x u)
  have h0 : 0 < z.val 0 := sub_pos.mpr pu.2
  have h1 : 0 < z.val 1 := pu.1
  rcases p.normal.mp h with same|⟨i,zero,side⟩|⟨m,hm,_⟩
  · change x = y at same
    subst y
    exact .inl ⟨rfl,(twice p x u).symm.trans ((congrArg _ eq).trans (twice p x v))⟩
  · have i2 : i = 2 := by
      fin_cases i
      · exact (h0.ne' zero).elim
      · exact (h1.ne' zero).elim
      · rfl
    subst i
    change p.wall 2 x = y at side
    subst y
    rw [Chamber.reverse] at eq
    have ueq := (twice p x u).symm.trans ((congrArg _ eq).trans (twice p x (unitInterval.symm v)))
    exact .inr ⟨rfl,(congrArg unitInterval.symm ueq).trans (unitInterval.symm_symm v)⟩
  · exact (zero_ne_one ((Tri.unique z m hm h0).trans (Tri.unique z m hm h1).symm)).elim

omit [T2Space S] [DiscreteTopology X] in
theorem inj : Injective (edge t) := by
  intro x y e
  let u : unitInterval := ⟨1/3,by constructor <;> norm_num⟩
  have hu : Patch.Interior u := by
    change (0:ℝ) < 1/3 ∧ (1:ℝ)/3 < 1
    constructor <;> norm_num
  rcases meet t hu (congrFun e u) with ⟨h,_⟩|⟨_,k⟩
  · exact h
  · have q : (1:ℝ)-1/3 = 1/3 := congrArg Subtype.val k
    norm_num at q

omit [T2Space S] [DiscreteTopology X] in
theorem mem (x : X) : edge t x ∈ inventory t := List.mem_map_of_mem (every x)

omit [DiscreteTopology X] in
theorem regular : Regular (inventory t) := by
  constructor
  · exact (distinct (p:=p)).map (inj t)
  · intro a h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    exact embedding t _
  · intro a h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    rw [← edir]; exact mem _ _
  · intro a h b k u v hu e
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp k
    rcases meet t hu e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨(edir t x).symm,rfl⟩

omit [T2Space S] [DiscreteTopology X] in
theorem skeleton : net (inventory t) = t.frame 2 := by
  ext y
  constructor
  · rintro ⟨a,ha,u,rfl⟩
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨_,rfl,rfl⟩
  · rintro ⟨⟨x,v⟩,rfl,hv⟩
    obtain ⟨u,rfl⟩ := Skeleton.seg_onto (show v.val 2 = 0 from hv)
    exact ⟨_,mem t x,view p x u,by simp [edge,twice]⟩

end Initial

end Mosaic

end


section
namespace Mosaic
open Polygon Schema
open scoped Classical

open Schema.Chamber
namespace Initial
variable {X S : Type} [TopologicalSpace X] [Fintype X] [DiscreteTopology X]
  [TopologicalSpace S] [T2Space S] {p : Pattern X} (t : Tiling p S)

theorem complete : Complete (inventory t) := by
  refine ⟨?_,regular t⟩
  choose F cf hf using fun c : Face p => LeafChart.fan t (num c)
  have at_point (c : Face p) (x : X) (v : Tri) (e : idx p x = c) :
      F c (paint c x v) = t.tile (x,v) := hf c _ x v (idx_eq.mp e) rfl
  have hit (c : Face p) (z : Disk) :
      ∃ (x : X) (v : Tri), idx p x = c ∧ paint c x v = z := by
    obtain ⟨⟨x,v⟩,hx,e⟩ := (num c).plot_onto z.val z.property
    exact ⟨x,v,idx_eq.mpr hx,Subtype.ext e⟩
  have tr (c : Face p) : Schema.Trace (edge t) (word c) (F c) :=
    trace_face.mpr (fun x hx _ => at_point _ _ _ hx)
  have tt (c : Face p) : Schema.Trace id ((word c).map (edge t)) (F c) := by
    simp only [Schema.Trace,List.length_map,List.getElem_map,id_eq]
    exact tr c
  let tile : Face p → Plaque S := fun c =>
    ⟨(word c).map (edge t),F c,by simp [word,(num c).pos],cf c,tt c⟩
  let L := (all p).map tile
  refine ⟨L,⟨?_,?_⟩,?_⟩
  · intro y
    obtain ⟨⟨x,v⟩,rfl⟩ := t.onto y
    exact ⟨_,List.mem_map_of_mem (all_mem (idx p x)),_,at_point (idx p x) x v rfl⟩
  · intro c hc z hz d hd w eq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hd
    obtain ⟨x,v,hx,rfl⟩ := hit i z
    obtain ⟨y,q,hy,rfl⟩ := hit j w
    change F i _ = F j _ at eq
    rw [at_point i x v hx,at_point j y q hy] at eq
    obtain ⟨e,tie⟩ := (t.seams _ _).mp eq
    change v = q at e
    subst q
    change ‖(num i).plot (x,v)‖ < 1 at hz
    rw [Numbering.plot_norm,Pattern.rad] at hz
    have pos : 0 < v.val 2 := by change 1-v.val 2 < 1 at hz;linarith
    have step : p.link 2 x y := p.link_at tie pos
    have ij : i = j := hx.symm.trans ((Quotient.sound (s:=rel p) step).trans hy)
    rw [← ij] at hy ⊢
    exact ⟨rfl,Subtype.ext (((num i).interior_eq (idx_eq.mp hx) (idx_eq.mp hy) pos).mp
      ((p.proj_eq (u:=(x,v)) (w:=(y,v))).mpr ⟨rfl,tie⟩))⟩
  · unfold inventory words L
    suffices h : ∀ l : List (Face p), (l.map tile).flatMap Plaque.word =
        ((l.map word).flatten.map (edge t)) by rw [h]
    intro l
    induction l with
    | nil => rfl
    | cons i l ih => simp only [List.map_cons,List.flatMap_cons,List.flatten_cons,List.map_append,ih];rfl

end Initial

end Mosaic

end

end GridGenus.Top


end
end

-- GoodArc
section


/-!
Finite intersections with a prescribed set are preserved when two
embedded arcs are spliced. No finiteness assumption on the intersection
of the two arcs with one another is used.
-/
noncomputable section
open Set Topology Function
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1000000

def Good {S : Type} [TopologicalSpace S] (G U : Set S) (x y : S) : Prop :=
  x = y ∨ ∃ b : unitInterval → S, IsEmbedding b ∧ b 0 = x ∧ b 1 = y ∧
    range b ⊆ U ∧ (range b ∩ G).Finite

namespace Good
variable {S : Type} [TopologicalSpace S] {G U : Set S} {x y z : S}
  {a b : unitInterval → S}

theorem refl (G U : Set S) (x : S) : Good G U x x := .inl rfl

theorem symm (h : Good G U x y) : Good G U y x := by
  rcases h with rfl|⟨a,ha,h0,h1,sub,fin⟩
  · exact .inl rfl
  · have eq : range (a ∘ unitInterval.symm) = range a :=
      unitInterval.symm_involutive.surjective.range_comp a
    refine .inr ⟨a ∘ unitInterval.symm,ha.comp unitInterval.symmHomeomorph.isEmbedding,
      by rw [comp_apply,unitInterval.symm_zero,h1],
      by rw [comp_apply,unitInterval.symm_one,h0],?_,?_⟩
    · rwa [eq]
    · rwa [eq]

/-- Rescale the interval onto [s,1]. A singleton tail is never used
as a parametrized embedded arc. -/
private def tail (s t : unitInterval) : unitInterval :=
  ⟨s.val+(1-s.val)*t.val,
    add_nonneg s.2.1 (mul_nonneg (sub_nonneg.mpr s.2.2) t.2.1),
    by linarith [mul_le_of_le_one_right (sub_nonneg.mpr s.2.2) t.2.2]⟩

private theorem tail_start (s : unitInterval) : tail s 0 = s := by
  apply Subtype.ext
  simp [tail]

private theorem tail_finish (s : unitInterval) : tail s 1 = 1 := by
  apply Subtype.ext
  simp [tail]

private theorem tail_le (s t : unitInterval) : s ≤ tail s t :=
  le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr s.2.2) t.2.1)

private theorem tail_emb {s : unitInterval} (hs : s < 1) : IsEmbedding (tail s) := by
  have c : Continuous (tail s) :=
    (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _
  have i : Injective (tail s) := by
    intro u v eq
    have h : s.val+(1-s.val)*u.val = s.val+(1-s.val)*v.val := congrArg Subtype.val eq
    exact Subtype.ext (mul_left_cancel₀ (sub_ne_zero.mpr
      (show s.val < 1 from hs).ne') (add_left_cancel h))
  exact (c.isClosedEmbedding i).isEmbedding

open ExitParam

private theorem head_emb {s : unitInterval} (hs : 0 < s) : IsEmbedding (shorten s) :=
  ((shorten_cont s).isClosedEmbedding (shorten_inj hs)).isEmbedding

variable [T2Space S]

/-- Ordinary path concatenation is embedded when only the initial point
of the second arc belongs to the first arc. -/
private theorem concat (ha : IsEmbedding a) (hb : IsEmbedding b) (meet : a 1 = b 0)
    (only : ∀ u v, a u = b v → v = 0) :
    ∃ c : unitInterval → S, IsEmbedding c ∧ c 0 = a 0 ∧ c 1 = b 1 ∧
      range c ⊆ range a ∪ range b := by
  let A : Path (a 0) (a 1) := ⟨⟨a,ha.continuous⟩,rfl,rfl⟩
  let B : Path (a 1) (b 1) := ⟨⟨b,hb.continuous⟩,meet.symm,rfl⟩
  have inj : Injective (A.trans B) := by
    intro u v eq
    rw [Path.trans_apply,Path.trans_apply] at eq
    by_cases hu : u.val ≤ 1/2
    · by_cases hv : v.val ≤ 1/2
      · rw [dif_pos hu,dif_pos hv] at eq
        have e : 2*u.val = 2*v.val := congrArg Subtype.val (ha.injective eq)
        exact Subtype.ext (by linarith)
      · rw [dif_pos hu,dif_neg hv] at eq
        have e : 2*v.val-1 = 0 := congrArg Subtype.val (only _ _ eq)
        exact (hv (by linarith)).elim
    · by_cases hv : v.val ≤ 1/2
      · rw [dif_neg hu,dif_pos hv] at eq
        have e : 2*u.val-1 = 0 := congrArg Subtype.val (only _ _ eq.symm)
        exact (hu (by linarith)).elim
      · rw [dif_neg hu,dif_neg hv] at eq
        have e : 2*u.val-1 = 2*v.val-1 := congrArg Subtype.val (hb.injective eq)
        exact Subtype.ext (by linarith)
  refine ⟨A.trans B,((A.trans B).continuous.isClosedEmbedding inj).isEmbedding,
    (A.trans B).source,(A.trans B).target,?_⟩
  rintro _ ⟨u,rfl⟩
  rw [Path.trans_apply]
  split
  · exact .inl (mem_range_self _)
  · exact .inr (mem_range_self _)

/-- Splice at the last point of the second arc on the first arc. Either
retained piece may consist of a single point, in which case we return
the other piece. The endpoint hypothesis rules out two singleton pieces. -/
theorem splice (ha : IsEmbedding a) (hb : IsEmbedding b) (meet : a 1 = b 0)
    (ne : a 0 ≠ b 1) :
    ∃ c : unitInterval → S, IsEmbedding c ∧ c 0 = a 0 ∧ c 1 = b 1 ∧
      range c ⊆ range a ∪ range b := by
  have closed : IsClosed (b ⁻¹' range a) :=
    (isCompact_range ha.continuous).isClosed.preimage hb.continuous
  obtain ⟨v,hv,last⟩ := closed.isCompact.exists_isGreatest ⟨0,1,meet⟩
  obtain ⟨u,at_cut⟩ := (show b v ∈ range a from hv)
  rcases (show 0 ≤ u from u.2.1).eq_or_lt with hu|hu
  · subst u
    have lt : v < 1 := lt_of_le_of_ne v.2.2 (fun eq => ne (eq ▸ at_cut))
    refine ⟨b ∘ tail v,hb.comp (tail_emb lt),?_,?_,?_⟩
    · rw [comp_apply,tail_start,at_cut]
    · rw [comp_apply,tail_finish]
    · rintro _ ⟨t,rfl⟩
      exact .inr ⟨tail v t,rfl⟩
  rcases (show v ≤ 1 from v.2.2).eq_or_lt with end_v|lt
  · subst v
    refine ⟨a ∘ shorten u,ha.comp (head_emb hu),?_,?_,?_⟩
    · rw [comp_apply,shorten_zero]
    · rw [comp_apply,shorten_one,at_cut]
    · rintro _ ⟨t,rfl⟩
      exact .inl ⟨shorten u t,rfl⟩
  have cut : (a ∘ shorten u) 1 = (b ∘ tail v) 0 := by
    rw [comp_apply,comp_apply,shorten_one,tail_start,at_cut]
  have unique (s t : unitInterval) (e : (a ∘ shorten u) s = (b ∘ tail v) t) :
      t = 0 := by
    have back : tail v t ≤ v := last (show b (tail v t) ∈ range a from ⟨shorten u s,e⟩)
    exact (tail_emb lt).injective ((le_antisymm back (tail_le v t)).trans (tail_start v).symm)
  obtain ⟨c,hc,h0,h1,sub⟩ := concat (ha.comp (head_emb hu)) (hb.comp (tail_emb lt))
    cut unique
  refine ⟨c,hc,by simpa only [comp_apply,shorten_zero] using h0,
    by simpa only [comp_apply,tail_finish] using h1,sub.trans ?_⟩
  rintro _ (⟨t,rfl⟩|⟨t,rfl⟩)
  · exact .inl ⟨shorten u t,rfl⟩
  · exact .inr ⟨tail v t,rfl⟩

theorem trans (h : Good G U x y) (k : Good G U y z) : Good G U x z := by
  rcases h with rfl|⟨a,ha,h0,h1,sa,fa⟩
  · exact k
  rcases k with rfl|⟨b,hb,k0,k1,sb,fb⟩
  · exact .inr ⟨a,ha,h0,h1,sa,fa⟩
  by_cases eq : x = z
  · exact .inl eq
  have ne : a 0 ≠ b 1 := fun e => eq (h0.symm.trans (e.trans k1))
  obtain ⟨c,hc,c0,c1,sub⟩ := splice ha hb (h1.trans k0.symm) ne
  refine .inr ⟨c,hc,c0.trans h0,c1.trans k1,sub.trans (union_subset sa sb),
    (fa.union fb).subset ?_⟩
  rintro w ⟨hw,hg⟩
  exact (sub hw).imp (fun he => ⟨he,hg⟩) (fun he => ⟨he,hg⟩)

/-- Local access gives global access. Both the reachable set and its
complement contain neighborhoods of all their points in U. -/
theorem of_connected (h : IsConnected U)
    (loc : ∀ x ∈ U, ∃ V : Set S, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, Good G U x y)
    (hx : x ∈ U) (hy : y ∈ U) : Good G U x y := by
  let P := {z | Good G U x z}
  have left (z : S) (hz : z ∈ U) (hz' : z ∈ P) : z ∈ interior P := by
    obtain ⟨V,o,v,ok⟩ := loc z hz
    exact mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (o.mem_nhds v) (fun w hw => trans hz' (ok w hw)))
  have right (z : S) (hz : z ∈ U) (hz' : z ∉ P) : z ∈ interior Pᶜ := by
    obtain ⟨V,o,v,ok⟩ := loc z hz
    exact mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (o.mem_nhds v)
        (fun w hw hit => hz' (trans hit (symm (ok w hw)))))
  have cover : U ⊆ interior P ∪ interior Pᶜ := by
    intro w hw
    exact (em (w ∈ P)).imp (left w hw) (right w hw)
  by_contra bad
  obtain ⟨w,_,l,r⟩ := h.isPreconnected _ _ isOpen_interior isOpen_interior cover
    ⟨x,hx,left x hx (refl G U x)⟩ ⟨y,hy,right y hy bad⟩
  exact (show w ∉ P from interior_subset r) (interior_subset l)

end Good
end GridGenus.Top


end
end

-- SpiralArc
section


/-!
Local arcs of finite intersection with a radial network.  A straight
segment is inadequate when its endpoint belongs to one of the spokes.
Instead we make one turn while increasing the radius strictly.
-/

noncomputable section
open Set Topology Function Filter Metric
namespace GridGenus.Top
open Polygon
set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem spiral (z : Disk) (nz : z.val ≠ 0) :
    ∃ b : unitInterval → Disk, IsEmbedding b ∧ (b 0).val = 0 ∧ b 1 = z ∧
      ∀ p : Plane, ‖p‖ = 1 → {u | (b u).val ∈ range (DiskStar.spoke p)}.Finite := by
  have pos : 0 < ‖z.val‖ := norm_pos_iff.mpr nz
  have unit : ‖‖z.val‖⁻¹ • z.val‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr pos).le,inv_mul_cancel₀ pos.ne']
  obtain ⟨d,cd,nd,_,de,onto,fib⟩ := DiskStar.angle_exists _ unit
  have norm_eq (u : unitInterval) : ‖(u.val * ‖z.val‖) • d u‖ = u.val * ‖z.val‖ := by
    rw [norm_smul,nd,mul_one,Real.norm_of_nonneg (mul_nonneg u.property.1 pos.le)]
  let b : unitInterval → Disk := fun u =>
    ⟨(u.val * ‖z.val‖) • d u, (norm_eq u).le.trans
      ((mul_le_of_le_one_left pos.le u.property.2).trans z.property)⟩
  have cb : Continuous b :=
    ((continuous_subtype_val.mul continuous_const).smul cd).subtype_mk _
  have nb (u : unitInterval) : ‖(b u).val‖ = u.val * ‖z.val‖ := norm_eq u
  have inj : Injective b := by
    intro u v h
    apply Subtype.ext
    apply mul_right_cancel₀ pos.ne'
    rw [← nb,← nb,h]
  refine ⟨b,(cb.isClosedEmbedding inj).isEmbedding,?_,?_,?_⟩
  · change ((0:ℝ) * ‖z.val‖) • d 0 = 0
    rw [zero_mul,zero_smul]
  · apply Subtype.ext
    change ((1:ℝ) * ‖z.val‖) • d 1 = z.val
    rw [one_mul,de,smul_inv_smul₀ pos.ne']
  · intro p hp
    obtain ⟨s,hs⟩ := onto p hp
    apply (show ({0,1,s} : Set unitInterval).Finite by simp).subset
    rintro u ⟨v,hv⟩
    by_cases hu : u = 0
    · simp [hu]
    have pu : 0 < u.val :=
      lt_of_le_of_ne u.property.1 (fun e => hu (Subtype.ext e.symm))
    have ne := (mul_pos pu pos).ne'
    have rad := nb u
    rw [← hv,DiskStar.spoke,norm_smul,hp,mul_one,Real.norm_of_nonneg v.property.1] at rad
    change v.val • p = (u.val * ‖z.val‖) • d u at hv
    rw [rad] at hv
    have eq : d u = d s := by
      rw [hs,← inv_smul_smul₀ ne (d u),← hv,inv_smul_smul₀ ne]
    rcases fib u s eq with e | ⟨e,_⟩ | ⟨e,_⟩ <;> simp [e]

variable {S : Type} [TopologicalSpace S] {G : Set S}

/-- A neighbourhood basis in which any point can be joined to the centre by
an embedded arc meeting the network only finitely, even at radial endpoints. -/
theorem LocallyRadial.finite_arc_nhds [T2Space S] [ChartedSpace Plane S]
    (h : LocallyRadial G) (hc : IsClosed G) {U : Set S} (ho : IsOpen U) {x : S} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, x = y ∨ ∃ b : unitInterval → S, IsEmbedding b ∧ b 0 = x ∧ b 1 = y ∧
      range b ⊆ U ∧ (range b ∩ G).Finite := by
  by_cases hG : x ∈ G
  · obtain ⟨I,fi,_,⟨R⟩⟩ := h x hG U ho hx
    filter_upwards [R.core_open.mem_nhds R.center_core] with y hy
    obtain ⟨z,rfl⟩ := R.core_disk hy
    by_cases e : x = R.diskMap z
    · exact Or.inl e
    have nz : z.val ≠ 0 :=
      fun H => e (R.disk_center.symm.trans (congrArg R.diskMap (Subtype.ext H.symm)))
    obtain ⟨b,emb,b0,b1,fin⟩ := spiral z nz
    refine Or.inr ⟨R.diskMap ∘ b,R.embedding.comp emb,?_,?_,?_,?_⟩
    · exact (congrArg R.diskMap (Subtype.ext b0)).trans R.disk_center
    · exact congrArg R.diskMap b1
    · rintro _ ⟨u,rfl⟩
      exact R.disk_within ⟨b u,rfl⟩
    · have ft := Set.finite_iUnion (fun i : I => fin _ (R.norm i))
      apply (ft.image (R.diskMap ∘ b)).subset
      rintro _ ⟨⟨u,rfl⟩,hg⟩
      obtain ⟨i,hi⟩ := (R.disk_trace (b u)).mp hg
      exact ⟨u,mem_iUnion.mpr ⟨i,hi⟩,rfl⟩
  · let c := chartAt Plane x
    have cs : x ∈ c.source := mem_chart_source Plane x
    have op := c.symm.isOpen_inter_preimage (ho.inter hc.isOpen_compl)
    have cen : c x ∈ c.target ∩ c.symm ⁻¹' (U ∩ Gᶜ) := by
      refine ⟨c.map_source cs,?_⟩
      change c.symm (c x) ∈ U ∩ Gᶜ
      rw [c.left_inv cs]
      exact ⟨hx,hG⟩
    obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp op (c x) cen
    have ob : IsOpen (ball (c x) r) := Metric.isOpen_ball
    filter_upwards [(c.isOpen_inter_preimage ob).mem_nhds ⟨cs,mem_ball_self hr⟩] with y hy
    by_cases e : x = y
    · exact Or.inl e
    have ne : c y ≠ c x := fun he => e (c.injOn hy.1 cs he).symm
    let k : unitInterval → Plane := fun u => u.val • (c y - c x) + c x
    have ck : Continuous k := (continuous_subtype_val.smul continuous_const).add continuous_const
    have dist_eq (u : unitInterval) : dist (k u) (c x) = u.val * dist (c y) (c x) := by
      unfold k
      rw [dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_of_nonneg u.property.1,dist_eq_norm]
    have within (u : unitInterval) : k u ∈ ball (c x) r := by
      rw [mem_ball,dist_eq]
      exact (mul_le_of_le_one_left dist_nonneg u.property.2).trans_lt hy.2
    have cb : Continuous (c.symm ∘ k) :=
      c.symm.continuousOn.comp_continuous ck (fun u => (sub (within u)).1)
    have inj : Injective (c.symm ∘ k) := by
      intro u v huv
      have eq := c.symm.injOn (sub (within u)).1 (sub (within v)).1 huv
      apply Subtype.ext
      apply mul_right_cancel₀ (dist_pos.mpr ne).ne'
      rw [← dist_eq,← dist_eq,eq]
    refine Or.inr ⟨c.symm ∘ k,(cb.isClosedEmbedding inj).isEmbedding,?_,?_,?_,?_⟩
    · rw [comp_apply,show k 0 = c x by simp [k],c.left_inv cs]
    · rw [comp_apply,show k 1 = c y by simp [k],c.left_inv hy.1]
    · rintro _ ⟨u,rfl⟩
      exact (sub (within u)).2.1
    · apply Set.finite_empty.subset
      rintro _ ⟨⟨u,rfl⟩,hg⟩
      exact False.elim ((sub (within u)).2.2 hg)

end GridGenus.Top

#print axioms GridGenus.Top.LocallyRadial.finite_arc_nhds

end
end

-- MoveChord
section




noncomputable section
open Set Topology Function Filter Module
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 1200000

section
variable {S : Type} [TopologicalSpace S] [T2Space S]
variable {U V G : Set S} {x y : S}

omit [T2Space S] in
theorem Good.enlarge (h : Good G U x y) (sub : U ⊆ V) : Good G V x y := by
  rcases h with e|⟨b,hb,e,f,s,t⟩
  · exact .inl e
  · exact .inr ⟨b,hb,e,f,s.trans sub,t⟩

theorem LocallyRadial.access [ChartedSpace Plane S] (rad : LocallyRadial G)
    (hc : IsClosed G) (ho : IsOpen U) (conn : IsConnected U)
    (hx : x ∈ U) (hy : y ∈ U) : Good G U x y := by
  refine Good.of_connected conn ?_ hx hy
  intro z hz
  obtain ⟨T,hT,o,m⟩ := mem_nhds_iff.mp (rad.finite_arc_nhds hc ho hz)
  exact ⟨T,o,m,fun w hw => hT hw⟩

open ExitParam
omit [T2Space S] in
theorem Good.enter (hc : IsClosed G) {a : unitInterval → S} (h : IsEmbedding a)
    (off : a 0 ∉ G) (keep : a 0 ∈ V) (ins : ∀ t, t ≠ 0 → t ≠ 1 → a t ∈ U)
    (sub : U ⊆ V) : ∃ y ∈ U, Good G V (a 0) y := by
  have nh : a ⁻¹' Gᶜ ∈ 𝓝 (0:unitInterval) :=
    (hc.isOpen_compl.preimage h.continuous).mem_nhds off
  obtain ⟨ε,pos,ball⟩ := Metric.mem_nhds_iff.mp nh
  obtain ⟨q,qp,qs⟩ := exists_between (lt_min pos zero_lt_one)
  obtain ⟨qe,q1⟩ := lt_min_iff.mp qs
  let u : unitInterval := ⟨q,qp.le,q1.le⟩
  have near (t : unitInterval) : a (shorten u t) ∉ G := by
    apply ball
    rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq,show (0:unitInterval).val = 0 from rfl,
        sub_zero,abs_of_nonneg (shorten u t).property.1]
    exact (mul_le_of_le_one_right qp.le t.2.2).trans_lt qe
  have ub : u ≠ 1 := fun h => q1.ne (congrArg Subtype.val h)
  refine ⟨a u,ins u (fun e => qp.ne' (congrArg Subtype.val e)) ub,
    .inr ⟨a ∘ shorten u,h.comp ((shorten_cont u).isClosedEmbedding (shorten_inj qp)).isEmbedding,
      congrArg a (shorten_zero u),congrArg a (shorten_one u),?_,?_⟩⟩
  · rintro _ ⟨t,rfl⟩
    rw [comp_apply]
    by_cases e : shorten u t = 0
    · rwa [e]
    exact sub (ins _ e (fun e' => not_le.mpr q1 (by
      have eq := congrArg Subtype.val e'
      change q*t.val = 1 at eq
      rw [← eq]
      exact mul_le_of_le_one_right qp.le t.2.2)))
  · apply finite_empty.subset
    rintro _ ⟨⟨t,rfl⟩,m⟩
    exact (near t m).elim

end


section
variable {S : Type} [TopologicalSpace S] [T2Space S]
variable {U V G : Set S} {x y : S}
open Polygon
open DiskStar

/-- Two possibly inaccessible boundary endpoints can be joined through U
when the original chord provides a way in and its tips miss G. -/
theorem LocallyRadial.reattach [ChartedSpace Plane S] (rad : LocallyRadial G)
    (hc : IsClosed G) (ho : IsOpen U) (conn : IsConnected U)
    {a : unitInterval → S} (ha : IsEmbedding a) (l : a 0 ∉ G) (r : a 1 ∉ G)
    (ins : ∀ t, t ≠ 0 → t ≠ 1 → a t ∈ U) :
    ∃ b : unitInterval → S, IsEmbedding b ∧ b 0 = a 0 ∧ b 1 = a 1 ∧
      range b ⊆ U ∪ {a 0,a 1} ∧ (range b ∩ G).Finite := by
  let V := U ∪ {a 0,a 1}
  have sub : U ⊆ V := subset_union_left
  obtain ⟨z,hz,h⟩ := Good.enter hc ha l (by simp [V] : a 0 ∈ V) ins sub
  let k := a ∘ unitInterval.symm
  have k0 : k 0 = a 1 := by simp [k]
  have rev (t : unitInterval) (p : t ≠ 0) (q : t ≠ 1) : k t ∈ U :=
    ins _ (fun e => q (unitInterval.symm_involutive.injective (e.trans unitInterval.symm_one.symm)))
      (fun e => p (unitInterval.symm_involutive.injective (e.trans unitInterval.symm_zero.symm)))
  obtain ⟨w,hw,g⟩ := Good.enter hc (ha.comp unitInterval.symmHomeomorph.isEmbedding)
    (show k 0 ∉ G by rwa [k0]) (show k 0 ∈ V by simp [V,k0]) rev sub
  change Good G V (k 0) w at g
  rw [k0] at g
  exact ((h.trans ((rad.access hc ho conn hz hw).enlarge sub)).trans g.symm).resolve_left
    (fun e => zero_ne_one (ha.injective e))

def OpenCore (d : Disk → S) := d '' {z : Disk | ‖z.val‖ < 1}

omit [T2Space S] in
theorem openCore_connected {d : Disk → S} (hd : IsEmbedding d) : IsConnected (OpenCore d) := by
  have cv : IsConnected disk := ⟨nonempty_disk,preconnected_disk⟩
  letI : ConnectedSpace ↥disk := isConnected_iff_connectedSpace.mp cv
  let f : ↥disk → Disk := fun x => ⟨x.val,(disk_mem x.val |>.mp x.property).le⟩
  have cf : Continuous f := continuous_subtype_val.subtype_mk _
  have eq : OpenCore d = range (d ∘ f) := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨z.val,(disk_mem _).mpr hz⟩,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨f x,(disk_mem _).mp x.property,rfl⟩
  rw [eq]
  exact isConnected_range (hd.continuous.comp cf)

end


section
variable {S : Type} [TopologicalSpace S] [T2Space S]
variable {U V G : Set S} {x y : S}
open Polygon
open DiskStar

/-- Relative general position for a proper crosscut. There is no
condition on how often G meets either the old chord or the rim. -/
theorem LocallyRadial.move_chord [ChartedSpace Plane S] (rad : LocallyRadial G)
    (hc : IsClosed G) (J : DiskCrosscut) {d : Disk → S} (hd : IsEmbedding d)
    (ho : IsOpen (OpenCore d)) {a : unitInterval → Disk} (ha : Chord a)
    (l : d (a 0) ∉ G) (r : d (a 1) ∉ G) :
    ∃ H : S ≃ₜ S, (∀ x ∉ OpenCore d, H x = x) ∧
      (H '' range (d ∘ a) ∩ G).Finite := by
  obtain ⟨b,hb,h0,h1,sub,fin⟩ := rad.reattach hc ho (openCore_connected hd)
    (hd.comp ha.1) l r (fun u p q => ⟨a u,ha.2.2.2 u p q,rfl⟩)
  have into (u) : b u ∈ range d := by
    rcases sub (mem_range_self u) with h|h|h
    · exact image_subset_range _ _ h
    · exact ⟨a 0,h.symm⟩
    · exact ⟨a 1,h.symm⟩
  let c : unitInterval → Disk := fun u => hd.toHomeomorph.symm ⟨b u, into u⟩
  have app (u) : d (c u) = b u :=
    congrArg Subtype.val (hd.toHomeomorph.apply_symm_apply ⟨b u,into u⟩)
  have z0 : c 0 = a 0 := hd.injective ((app _).trans h0)
  have z1 : c 1 = a 1 := hd.injective ((app _).trans h1)
  have ch : Chord c := by
    have cc : Continuous c := hd.toHomeomorph.symm.continuous.comp (hb.continuous.subtype_mk _)
    refine ⟨(cc.isClosedEmbedding ?_).isEmbedding,by rw [z0];exact ha.2.1,
      by rw [z1];exact ha.2.2.1,?_⟩
    · intro u v e
      exact hb.injective ((app u).symm.trans ((congrArg d e).trans (app v)))
    · intro u p q
      rcases sub (mem_range_self u) with ⟨z,hz,e⟩|e|e
      · rwa [hd.injective ((app u).trans e.symm)]
      · exact (p (hb.injective (e.trans h0.symm))).elim
      · exact (q (hb.injective (e.trans h1.symm))).elim
  obtain ⟨h,f,act⟩ := J a c ha ch z0.symm z1.symm
  obtain ⟨H,e,fix⟩ := support_disk hd ho h f
  refine ⟨H,fix,fin.subset ?_⟩
  rintro _ ⟨⟨_,⟨u,rfl⟩,rfl⟩,hG⟩
  exact ⟨⟨u,by rw [comp_apply,e,act,app]⟩,hG⟩

end

end GridGenus.Top


end
end

-- EdgeBand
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

def vert (δ : ℝ) (z : Disk) : ℝ := δ/2 * |z.val.1|
def along (δ : ℝ) (z : Disk) : ℝ := 1/2 - (1/2 - δ)*z.val.2

structure Width (δ : ℝ) : Prop where
  pos : 0 < δ
  small : δ < 1/2

theorem Width.box (h : Width δ) (z : Disk) :
    0 ≤ vert δ z ∧ vert δ z ≤ δ/2 ∧ δ ≤ along δ z ∧ along δ z ≤ 1-δ := by
  have b := z.property
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at b
  have c := abs_le.mp b.2
  unfold vert along
  refine ⟨mul_nonneg (half_pos h.pos).le (abs_nonneg _),
    mul_le_of_le_one_right (half_pos h.pos).le b.1,?_,?_⟩ <;> nlinarith [h.small,c.1,c.2]

def cell (i : Fin 3) (h : Width δ) (z : Disk) : Tri :=
  (Tri.mk i (1-vert δ z) (along δ z) (sub_le_self _ (h.box z).1)
    (h.pos.le.trans (h.box z).2.2.1) ((h.box z).2.2.2.trans
      (sub_le_sub_left ((h.box z).2.1.trans (half_le_self h.pos.le)) _))).choose

theorem coords (i : Fin 3) (h : Width δ) (z : Disk) :
    (cell i h z).val i = vert δ z ∧ (cell i h z).val (j i) = 1-vert δ z-along δ z ∧
    (cell i h z).val (k i) = along δ z := by
  unfold cell
  generalize_proofs a
  have v := a.choose_spec
  exact ⟨v.1.trans (sub_sub_cancel _ _),v.2⟩

theorem side_pos (i : Fin 3) (h : Width δ) (z : Disk) :
    0 < (cell i h z).val (j i) ∧ 0 < (cell i h z).val (k i) := by
  rw [(coords i h z).2.1,(coords i h z).2.2]
  exact ⟨by linarith [h.pos,(h.box z).2.1,(h.box z).2.2.2],h.pos.trans_le (h.box z).2.2.1⟩

theorem cell_cont (i : Fin 3) (h : Width δ) : Continuous (cell i h) := by
  have cv : Continuous (vert δ) := continuous_const.mul continuous_subtype_val.fst.abs
  have ca : Continuous (along δ) :=
    continuous_const.sub (continuous_const.mul continuous_subtype_val.snd)
  apply IsEmbedding.subtypeVal.continuous_iff.mpr
  apply continuous_pi
  intro a
  change Continuous (fun z => (cell i h z).val a)
  rcases cases3 i a with e|e|e <;> subst a
  · simp_rw [fun z => (coords i h z).1]
    exact cv
  · simp_rw [fun z => (coords i h z).2.1]
    exact (continuous_const.sub cv).sub ca
  · simp_rw [fun z => (coords i h z).2.2]
    exact ca

end Band

end


section
namespace Band
open Polygon
open scoped Classical
variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S] {p : Pattern X}
variable {δ : ℝ} {i : Fin 3}
variable (t : Tiling p S) (a : X) (i : Fin 3) (h : Width δ)

def side (p : Pattern X) (a : X) (i : Fin 3) (z : Disk) :=
  if 0 ≤ z.val.1 then a else p.wall i a

def chart (t : Tiling p S) (a : X) (i : Fin 3) (h : Width δ) (z : Disk) :=
  t.tile (side p a i z, cell i h z)

theorem tiled (z : Disk) (hz : z.val.1 = 0) :
    t.tile (a,cell i h z) = t.tile (p.wall i a,cell i h z) := by
  apply (t.seams _ _).mpr
  refine ⟨rfl,p.seam (l:=i) ?_ a⟩
  simp only [(coords i h z).1,vert,hz,abs_zero,mul_zero]

theorem front (z : Disk) (hz : 0 ≤ z.val.1) :
    chart t a i h z = t.tile (a,cell i h z) := by simp only [chart,side,if_pos hz]

theorem back (z : Disk) (hz : z.val.1 ≤ 0) :
    chart t a i h z = t.tile (p.wall i a,cell i h z) := by
  rcases hz.eq_or_lt with e|e
  · rw [front _ _ _ _ _ e.ge,tiled _ _ _ _ _ e]
  · simp only [chart,side,if_neg (not_le.mpr e)]

theorem chart_cont : Continuous (chart t a i h) := by
  have cont (b : X) : Continuous (fun z => t.tile (b,cell i h z)) :=
    t.cont.comp (continuous_const.prodMk (cell_cont i h))
  let pos := {z : Disk | 0 ≤ z.val.1}
  let neg := {z : Disk | z.val.1 ≤ 0}
  have cp : ContinuousOn (chart t a i h) pos :=
    (cont a).continuousOn.congr (fun z hz => front _ _ _ _ z hz)
  have cn : ContinuousOn (chart t a i h) neg :=
    (cont _).continuousOn.congr (fun z hz => back _ _ _ _ z hz)
  apply continuous_iff_continuousAt.mpr
  intro x
  suffices ContinuousOn (chart t a i h) univ from this.continuousAt Filter.univ_mem
  rw [show univ = pos ∪ neg from
    (show pos ∪ neg = univ from eq_univ_of_forall (fun z => le_total 0 z.val.1)).symm]
  exact cp.union_of_isClosed cn (isClosed_le continuous_const continuous_subtype_val.fst)
    (isClosed_le continuous_subtype_val.fst continuous_const)

omit [TopologicalSpace X] in
theorem seam_only [Fintype X] {b c : X} {v : Tri}
    (hj : 0 < v.val (j i)) (hk : 0 < v.val (k i)) (hit : p.Tied v b c) :
    b = c ∨ v.val i = 0 ∧ p.wall i b = c := by
  rcases p.normal.mp hit with e | ⟨l,hl,e⟩ | ⟨m,hm,_⟩
  · exact .inl e
  · rcases cases3 i l with eq|eq|eq <;> subst l
    · exact .inr ⟨hl,e⟩
    · exact (hj.ne' hl).elim
    · exact (hk.ne' hl).elim
  · exact ((distinct3 i).2.2 ((Tri.unique v m hm hk).trans (Tri.unique v m hm hj).symm)).elim

theorem chart_inj [Fintype X] : Injective (chart t a i h) := by
  intro z w e
  obtain ⟨eq,tie⟩ := (t.seams (side p a i z,cell i h z) (side p a i w,cell i h w)).mp e
  change cell i h z = cell i h w at eq
  have v := ((coords i h z).1.symm.trans (congrArg (fun c : Tri => c.val i) eq)).trans (coords i h w).1
  have q := ((coords i h z).2.2.symm.trans (congrArg (fun c : Tri => c.val (k i)) eq)).trans (coords i h w).2.2
  have az := mul_left_cancel₀ (half_pos h.pos).ne' (show δ/2*|z.val.1| = δ/2*|w.val.1| from v)
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · rcases seam_only i (side_pos i h z).1 (side_pos i h z).2 tie with same|⟨hz,_⟩
    · have ne : p.wall i a ≠ a := by
        intro e'
        have u := p.opposite i a
        rw [e'] at u
        exact (Bool.not_eq_self _).mp u.symm
      change side p a i z = side p a i w at same
      unfold side at same
      split_ifs at same with u b b
      · rwa [abs_of_nonneg u,abs_of_nonneg b] at az
      · exact (ne same.symm).elim
      · exact (ne same).elim
      · rw [abs_of_neg (lt_of_not_ge u),abs_of_neg (lt_of_not_ge b)] at az
        exact neg_injective az
    · have zero : δ/2 * |z.val.1| = 0 := (coords i h z).1.symm.trans hz
      have zx : |z.val.1| = 0 := (mul_eq_zero.mp zero).resolve_left (half_pos h.pos).ne'
      exact (abs_eq_zero.mp zx).trans (abs_eq_zero.mp (az.symm.trans zx)).symm
  · unfold along at q
    exact mul_left_cancel₀ (sub_pos.mpr h.small).ne' (sub_right_inj.mp q)

theorem chart_emb [Fintype X] [T2Space S] : IsEmbedding (chart t a i h) :=
  ((chart_cont t a i h).isClosedEmbedding (chart_inj t a i h)).isEmbedding

end Band

end


section
namespace Band
open Polygon
open scoped Classical
variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S] {p : Pattern X}
variable {δ : ℝ} {i : Fin 3}
variable (t : Tiling p S) (a : X) (i : Fin 3) (h : Width δ)

omit [TopologicalSpace X] in
theorem on_sides [Fintype X] {a b c : X} {v : Tri}
    (hj : 0 < v.val (j i)) (hk : 0 < v.val (k i)) (hit : p.Tied v b c)
    (s : b = a ∨ b = p.wall i a) : c = a ∨ c = p.wall i a := by
  rcases seam_only i hj hk hit with rfl|⟨_,rfl⟩
  · exact s
  rcases s with rfl|rfl
  · exact .inr rfl
  · exact .inl (p.flip i _)

theorem tri_eq {v w : Tri} (hi : v.val i = w.val i)
    (hk : v.val (k i) = w.val (k i)) : v = w := by
  apply Subtype.ext
  funext l
  rcases cases3 i l with e|e|e <;> subst l
  · exact hi
  · linarith [Tri.sum v i,Tri.sum w i]
  · exact hk

theorem inside {v : Tri} (vi : v.val i < δ/2)
    (lo : δ < v.val (k i)) (hi : v.val (k i) < 1-δ) :
    ∃ z w : Disk, ‖z.val‖ < 1 ∧ ‖w.val‖ < 1 ∧ 0 ≤ z.val.1 ∧ w.val.1 ≤ 0 ∧
      cell i h z = v ∧ cell i h w = v := by
  let b := v.val i / (δ/2)
  let c := (1/2 - v.val (k i)) / (1/2-δ)
  have dp := half_pos h.pos
  have ep := sub_pos.mpr h.small
  have bn : 0 ≤ b := div_nonneg (Tri.nn v i) dp.le
  have bl : |b| < 1 := by rw [abs_of_nonneg bn];exact (div_lt_one dp).mpr vi
  have cl : |c| < 1 := by
    rw [abs_lt]
    exact ⟨(lt_div_iff₀ ep).mpr (by linarith),(div_lt_iff₀ ep).mpr (by linarith)⟩
  have bp : ‖(b,c)‖ < 1 := by simpa [Prod.norm_def,Real.norm_eq_abs] using And.intro bl cl
  have bm : ‖(-b,c)‖ < 1 := by simpa [Prod.norm_def,Real.norm_eq_abs] using And.intro bl cl
  have key (z : Disk) (e : |z.val.1| = b) (e' : z.val.2 = c) : cell i h z = v := by
    apply tri_eq i
    · rw [(coords i h z).1,vert,e]
      exact mul_div_cancel₀ _ dp.ne'
    · rw [(coords i h z).2.2,along,e']
      unfold c
      rw [mul_div_cancel₀ _ ep.ne',sub_sub_cancel]
  exact ⟨⟨_,bp.le⟩,⟨_,bm.le⟩,bp,bm,bn,neg_nonpos.mpr bn,
    key _ (abs_of_nonneg bn) rfl,key _ ((abs_neg b).trans (abs_of_nonneg bn)) rfl⟩

theorem inside_iff [Fintype X] (b : X) (v : Tri) :
    t.tile (b,v) ∈ OpenCore (chart t a i h) ↔
      (b = a ∨ b = p.wall i a) ∧ v.val i < δ/2 ∧
        δ < v.val (k i) ∧ v.val (k i) < 1-δ := by
  constructor
  · rintro ⟨z,hz,he⟩
    obtain ⟨e,hb⟩ := (t.seams (side p a i z,cell i h z) (b,v)).mp he
    change cell i h z = v at e
    subst v
    have pos := side_pos i h z
    refine ⟨on_sides i pos.1 pos.2 hb (by unfold side;split <;> simp),?_⟩
    change ‖z.val‖ < 1 at hz
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff] at hz
    rw [(coords i h z).1,(coords i h z).2.2]
    have bounds := abs_lt.mp hz.2
    unfold vert along
    exact ⟨mul_lt_of_lt_one_right (half_pos h.pos) hz.1,
      by nlinarith [h.small,bounds.2],by nlinarith [h.small,bounds.1]⟩
  · rintro ⟨s,vi,lo,hi⟩
    obtain ⟨z,w,l,r,x,y,f,g⟩ := inside i h vi lo hi
    rcases s with e|e <;> subst b
    · exact ⟨z,l,by rw [front _ _ _ _ _ x,f]⟩
    · exact ⟨w,r,by rw [back _ _ _ _ _ y,g]⟩

theorem core_open [Fintype X] [DiscreteTopology X] [T2Space S] :
    IsOpen (OpenCore (chart t a i h)) := by
  rw [← t.quotient.isOpen_preimage]
  have e : t.tile ⁻¹' OpenCore (chart t a i h) =
      Prod.fst ⁻¹' {b | b=a ∨ b=p.wall i a} ∩
      Prod.snd ⁻¹' {v : Tri | v.val i < δ/2 ∧ δ < v.val (k i) ∧ v.val (k i) < 1-δ} := by
    ext u
    exact inside_iff t a i h u.1 u.2
  rw [e]
  exact ((isOpen_discrete _).preimage continuous_fst).inter
    (((isOpen_lt (Tri.coord i) continuous_const).inter
      ((isOpen_lt continuous_const (Tri.coord (k i))).inter (isOpen_lt (Tri.coord (k i))
        continuous_const))).preimage continuous_snd)

end Band

end

end GridGenus.Top


end
end

