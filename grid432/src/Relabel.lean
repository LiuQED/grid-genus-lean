import LongFaces
/-!
Transport a rotation, its facial walks and its Euler count through
a coordinate transposition. No ordering assumption on the axes is used.
-/
namespace GridGenus
open List
set_option autoImplicit false
set_option maxHeartbeats 2000000

def feasible (A B C g : Nat) : Prop :=
  ∃ (R : Rotation A B C) (fs : List (List Corner)), Faces R fs ∧
    2*g + A*B*C + fs.length = 2 + edges A B C

namespace Relabel

variable {A B C U V W g : Nat}

structure Exchange (A B C U V W : Nat) where
  φ : Point → Point
  undo : ∀ x, φ (φ x) = x
  pts : ∀ x, inside U V W (φ x) ↔ inside A B C x
  step : ∀ x y, Step (φ x) (φ y) ↔ Step x y
  vol : A*B*C = U*V*W
  size : edges A B C = edges U V W

namespace Exchange

variable (e : Exchange A B C U V W) {p q v : Point}

theorem injective (h : e.φ p = e.φ q) : p = q := by
  simpa only [e.undo] using congrArg e.φ h

theorem pull (h : inside U V W p) : inside A B C (e.φ p) :=
  (e.pts _).mp (by rw [e.undo]; exact h)

theorem iterate_map (R : Rotation A B C) (n : Nat) (p v : Point) :
    Upper.iterate (fun x => e.φ (R.next (e.φ x) (e.φ v))) n p =
      e.φ (Upper.iterate (fun x => R.next x (e.φ v)) n (e.φ p)) := by
  induction n with
  | zero => exact (e.undo p).symm
  | succ n ih => simp only [Upper.iterate, ih, e.undo]

def rotation (R : Rotation A B C) : Rotation U V W where
  next p v := e.φ (R.next (e.φ p) (e.φ v))
  ok := by
    intro p v hp hv hs
    obtain ⟨hq,ht,ne⟩ := R.ok (e.pull hp) (e.pull hv) ((e.step p v).mpr hs)
    refine ⟨(e.pts _).mpr hq, ?_, ?_⟩
    · simpa only [e.undo] using (e.step _ _).mpr ht
    · intro he
      exact ne ((congrArg e.φ he).trans (e.undo _))
  inj := by
    intro p v q hp hv hs hq ht he
    exact e.injective (R.inj (e.pull hp) (e.pull hv) ((e.step _ _).mpr hs)
      (e.pull hq) ((e.step _ _).mpr ht) (e.injective he))
  cycle := by
    intro p v q hp hv hs hq ht
    obtain ⟨n,hn⟩ := R.cycle (e.pull hp) (e.pull hv) ((e.step _ _).mpr hs)
      (e.pull hq) ((e.step _ _).mpr ht)
    exact ⟨n, (e.iterate_map R n p v).trans ((congrArg e.φ hn).trans (e.undo q))⟩

def dart (d : Dart) : Dart := (e.φ d.1, e.φ d.2)
def corner (d : Corner) : Corner := ⟨e.φ d.p, e.φ d.v, e.φ d.q⟩

theorem dart_twice (d : Dart) : e.dart (e.dart d) = d := by
  simp only [dart,e.undo]

theorem perm_darts :
    ((darts A B C).map e.dart).Perm (darts U V W) := by
  refine same_list (ndmap (nd_darts ..) ?_) (nd_darts ..) ?_
  · intro d _ t _ eq
    simpa only [e.dart_twice] using congrArg e.dart eq
  · intro d
    constructor
    · intro hd
      obtain ⟨⟨p,v⟩,h,rfl⟩ := mem_map.mp hd
      obtain ⟨hp,hv,hs⟩ := mem_darts.mp h
      exact mem_darts.mpr ⟨(e.pts _).mpr hp, (e.pts _).mpr hv, (e.step _ _).mpr hs⟩
    · intro hd
      obtain ⟨p,v⟩ := d
      obtain ⟨hp,hv,hs⟩ := mem_darts.mp hd
      exact mem_map.mpr ⟨e.dart (p,v),
        mem_darts.mpr ⟨e.pull hp,e.pull hv,(e.step _ _).mpr hs⟩,
        e.dart_twice _⟩

theorem perm_corners (R : Rotation A B C) :
    ((corners R).map e.corner).Perm (corners (e.rotation R)) := by
  have h := e.perm_darts.map (cornerOf (e.rotation R))
  simpa only [corners,map_map,Function.comp_def,cornerOf,corner,rotation,dart,e.undo] using h

theorem carry_walk {s t : Dart} {w : List Corner} (h : walk s w t) :
    walk (e.dart s) (w.map e.corner) (e.dart t) := by
  induction w generalizing s with
  | nil => exact congrArg e.dart h
  | cons d w ih =>
    obtain ⟨rfl,hw⟩ := h
    exact ⟨rfl,ih hw⟩

theorem carry_faces {R : Rotation A B C} {fs : List (List Corner)} (hf : Faces R fs) :
    Faces (e.rotation R) (fs.map (map e.corner)) := by
  constructor
  · have h := hf.perm.map e.corner
    rw [map_flatten] at h
    exact h.trans (e.perm_corners R)
  · intro w hw
    obtain ⟨s,hs,rfl⟩ := mem_map.mp hw
    obtain ⟨ne,d,walked⟩ := hf.cycles s hs
    exact ⟨by simp [ne],e.dart d,e.carry_walk walked⟩

include e in
theorem transport (h : feasible A B C g) : feasible U V W g := by
  obtain ⟨R,fs,hf,he⟩ := h
  refine ⟨e.rotation R,fs.map (map e.corner),e.carry_faces hf,?_⟩
  rw [length_map,←e.vol,←e.size]
  exact he

def xy (A B C : Nat) : Exchange A B C B A C where
  φ p := ⟨p.y,p.x,p.z⟩
  undo _ := rfl
  pts _ := by simp [inside,and_left_comm]
  step _ _ := by simp [Step,and_comm,and_left_comm,and_assoc,or_comm,or_left_comm,or_assoc]
  vol := by ac_rfl
  size := by unfold edges; ac_rfl

def yz (A B C : Nat) : Exchange A B C A C B where
  φ p := ⟨p.x,p.z,p.y⟩
  undo _ := rfl
  pts _ := by simp [inside,and_comm]
  step _ _ := by simp [Step,and_comm,and_left_comm,and_assoc,or_comm,or_left_comm,or_assoc]
  vol := by ac_rfl
  size := by unfold edges; ac_rfl

end Exchange
end Relabel

theorem swapAB (A B C g : Nat) : feasible A B C g ↔ feasible B A C g :=
  ⟨(Relabel.Exchange.xy A B C).transport, (Relabel.Exchange.xy B A C).transport⟩

theorem swapBC (A B C g : Nat) : feasible A B C g ↔ feasible A C B g :=
  ⟨(Relabel.Exchange.yz A B C).transport, (Relabel.Exchange.yz A C B).transport⟩

end GridGenus

