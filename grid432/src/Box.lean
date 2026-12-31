import Sums
namespace GridGenus
open List
set_option autoImplicit false
set_option grind.warning false
set_option maxHeartbeats 1000000
variable {α β : Type} {A B C : Nat}

def line (n t : Nat) : List Nat :=
  (if t = 0 then [] else [t-1]) ++ (if t+1<n then [t+1] else [])

theorem mem_line {n t x : Nat} (ht : t < n) :
    x ∈ line n t ↔ x < n ∧ close x t := by
  unfold line close
  split <;> split <;> simp <;> omega

theorem nd_line (n t : Nat) : (line n t).Nodup := by
  unfold line; split <;> split <;> simp <;> omega

def deg (n t : Nat) := (line n t).length

theorem deg_at {n t : Nat} (h : t < n) :
    deg n t + (delta 0 t + delta (n-1) t) = 2 := by
  unfold deg line delta
  split <;> split <;> simp <;> (repeat' first | split) <;> omega

theorem deg_end {n t : Nat} (h : 2 ≤ n) (ht : t = 0 ∨ t+1 = n) :
    deg n t = 1 := by
  have hx := deg_at (t := t) (n := n) (by omega)
  unfold delta at hx; split at hx <;> split at hx <;> omega

theorem deg_mid {n t : Nat} (h : 1 ≤ t) (ht : t+1 < n) :
    deg n t = 2 := by
  have hx := deg_at (t := t) (n := n) (by omega)
  unfold delta at hx; split at hx <;> split at hx <;> omega

theorem deg_sum {n : Nat} (h : 2 ≤ n) :
    foldSum (range n) (deg n) = 2*(n-1) := by
  have H := sum_eq (range n) (f := fun t => deg n t + (delta 0 t + delta (n-1) t))
    (g := fun _ => 2) (fun t ht => deg_at (mem_range.mp ht))
  rw [distribute, distribute, delta_sum (by omega), delta_sum (by omega),
      sum_const, length_range] at H
  omega

def nbrs (A B C : Nat) (v : Point) : List Point :=
  ((line A v.x).map (fun x => ⟨x,v.y,v.z⟩)) ++
    ((line B v.y).map (fun y => ⟨v.x,y,v.z⟩)) ++
    ((line C v.z).map (fun z => ⟨v.x,v.y,z⟩))

theorem mem_nbrs {v p : Point} (hv : inside A B C v) :
    p ∈ nbrs A B C v ↔ inside A B C p ∧ Step p v := by
  obtain ⟨ha,hb,hc⟩ := hv
  cases p
  simp only [nbrs, mem_append, mem_map, Point.mk.injEq, mem_line ha, mem_line hb,
    mem_line hc, inside, Step, close]
  constructor
  · intro h
    rcases h with ((⟨x, hx, eq⟩ | ⟨x,hx,eq⟩) | ⟨x,hx,eq⟩) <;> omega
  · rintro ⟨hi, hx | hy | hz⟩
    · left; left; refine ⟨_, ⟨hi.1,hx.1⟩, rfl, hx.2.1.symm,hx.2.2.symm⟩
    · left; right; refine ⟨_, ⟨hi.2.1,hy.1⟩, hy.2.1.symm,rfl,hy.2.2.symm⟩
    · right; refine ⟨_, ⟨hi.2.2,hz.1⟩, hz.2.1.symm,hz.2.2.symm,rfl⟩

theorem nd_nbrs {v : Point} (hv : inside A B C v) : (nbrs A B C v).Nodup := by
  obtain ⟨ha,hb,hc⟩ := hv
  unfold nbrs
  refine ndcat (ndcat (ndmap (nd_line ..) ?_) (ndmap (nd_line ..) ?_) ?_)
    (ndmap (nd_line ..) ?_) ?_
  all_goals
    simp only [mem_map, mem_append, Point.mk.injEq, mem_line ha, mem_line hb,
      mem_line hc, close]
    first | exact fun _ _ _ _ h => by omega
          | (intro p; cases p; simp; grind)

def points (A B C : Nat) : List Point :=
  (range A).flatMap fun x => (range B).flatMap fun y => (range C).map fun z => ⟨x,y,z⟩

@[simp] theorem mem_points {p : Point} : p ∈ points A B C ↔ inside A B C p := by
  cases p; simp [points, inside]; grind

theorem nd_points (A B C : Nat) : (points A B C).Nodup := by
  unfold points
  refine ndflat nodup_range (fun _ _ => ndflat nodup_range
    (fun _ _ => ndmap nodup_range ?_) ?_) ?_
  · simp
  · intro x _ y _ b h k
    rcases mem_map.mp h with ⟨u,_,rfl⟩
    rcases mem_map.mp k with ⟨v,_,e⟩
    simp at e; exact e.1.symm
  · intro x _ y _ b h k
    rcases mem_flatMap.mp h with ⟨u,_,hu⟩
    rcases mem_flatMap.mp k with ⟨v,_,hv⟩
    rcases mem_map.mp hu with ⟨i,_,rfl⟩
    rcases mem_map.mp hv with ⟨j,_,e⟩
    simp at e; exact e.1.symm

theorem box_product (A B C : Nat) (f g h : Nat → Nat) :
    foldSum (points A B C) (fun v => f v.x * g v.y * h v.z) =
    foldSum (range A) f * foldSum (range B) g * foldSum (range C) h := by
  simp only [points, sum_flat, sum_map, mul_sum, sum_mul]

abbrev Dart := Point × Point

def darts (A B C : Nat) : List Dart :=
  (points A B C).flatMap fun v => (nbrs A B C v).map (fun p => (p,v))

theorem step_rev {a b : Point} (h : Step a b) : Step b a := by
  unfold Step close at *; omega

@[simp] theorem mem_darts {p v : Point} :
    (p,v) ∈ darts A B C ↔ inside A B C p ∧ inside A B C v ∧ Step p v := by
  simp only [darts, mem_flatMap, mem_map, Prod.mk.injEq, mem_points]
  constructor
  · rintro ⟨_,hv,_,hp,rfl,rfl⟩
    obtain ⟨u,w⟩ := (mem_nbrs hv).mp hp
    exact ⟨u,hv,w⟩
  · rintro ⟨hp,hv,hs⟩
    exact ⟨v,hv,p,(mem_nbrs hv).mpr ⟨hp,hs⟩,rfl,rfl⟩

theorem nd_darts (A B C : Nat) : (darts A B C).Nodup := by
  refine ndflat (nd_points ..) (fun v hv => ndmap (nd_nbrs (mem_points.mp hv)) ?_) ?_
  · simp
  · intro x _ y _ b h k
    rcases mem_map.mp h with ⟨u,_,rfl⟩
    rcases mem_map.mp k with ⟨v,_,e⟩
    exact (congrArg Prod.snd e).symm

def edges (A B C : Nat) := (A-1)*B*C + A*(B-1)*C + A*B*(C-1)

theorem sum_darts (A B C : Nat) (f : Dart → Nat) :
    foldSum (darts A B C) f =
      foldSum (points A B C) (fun v =>
        foldSum (line A v.x) (fun x => f (⟨x,v.y,v.z⟩,v)) +
        foldSum (line B v.y) (fun y => f (⟨v.x,y,v.z⟩,v)) +
        foldSum (line C v.z) (fun z => f (⟨v.x,v.y,z⟩,v))) := by
  simp only [darts, sum_flat, sum_map, nbrs, sum_cat]

theorem dart_count (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C) :
    (darts A B C).length = 2 * edges A B C := by
  have h := sum_darts A B C (fun _ => 1)
  simp only [sum_const, Nat.mul_one, distribute] at h
  have x := box_product A B C (deg A) (fun _ => 1) (fun _ => 1)
  have y := box_product A B C (fun _ => 1) (deg B) (fun _ => 1)
  have z := box_product A B C (fun _ => 1) (fun _ => 1) (deg C)
  simp only [sum_range, deg_sum ha, deg_sum hb, deg_sum hc, Nat.one_mul, Nat.mul_one, deg] at x y z
  rw [h, x, y, z]
  unfold edges
  simp only [Nat.mul_add]; ac_rfl

end GridGenus

