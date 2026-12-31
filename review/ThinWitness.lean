import GridTheorem

/-!
Counterexample to extending the *first* inequality in Section 7 to C = 2.
For this finite certificate we use the project's actual Rotation, Faces,
quota and oddFaces. No external Boolean oracle or native compilation.
The id of a point (x,y,z) in the 3 by 5 by 2 grid is 10*x + 2*y + z.
-/
namespace ThinWitness
open GridGenus List
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

def loc (n : Nat) : Point := ⟨n/10,(n/2)%5,n%2⟩
def idx (v : Point) := 10*v.x + 2*v.y + v.z
def successor (i : Nat) : Nat → Nat
  | 0 => if i = 1 then 2 else if i = 2 then 10 else if i = 10 then 1 else 0
  | 1 => if i = 0 then 11 else if i = 3 then 0 else if i = 11 then 3 else 0
  | 2 => if i = 0 then 4 else if i = 3 then 12 else if i = 4 then 3 else if i = 12 then 0 else 0
  | 3 => if i = 1 then 13 else if i = 2 then 5 else if i = 5 then 1 else if i = 13 then 2 else 0
  | 4 => if i = 2 then 6 else if i = 5 then 2 else if i = 6 then 14 else if i = 14 then 5 else 0
  | 5 => if i = 3 then 4 else if i = 4 then 15 else if i = 7 then 3 else if i = 15 then 7 else 0
  | 6 => if i = 4 then 7 else if i = 7 then 8 else if i = 8 then 16 else if i = 16 then 4 else 0
  | 7 => if i = 5 then 17 else if i = 6 then 5 else if i = 9 then 6 else if i = 17 then 9 else 0
  | 8 => if i = 6 then 9 else if i = 9 then 18 else if i = 18 then 6 else 0
  | 9 => if i = 7 then 19 else if i = 8 then 7 else if i = 19 then 8 else 0
  | 10 => if i = 0 then 12 else if i = 11 then 0 else if i = 12 then 20 else if i = 20 then 11 else 0
  | 11 => if i = 1 then 10 else if i = 10 then 21 else if i = 13 then 1 else if i = 21 then 13 else 0
  | 12 => if i = 2 then 13 else if i = 10 then 2 else if i = 13 then 14 else if i = 14 then 22 else if i = 22 then 10 else 0
  | 13 => if i = 3 then 11 else if i = 11 then 23 else if i = 12 then 3 else if i = 15 then 12 else if i = 23 then 15 else 0
  | 14 => if i = 4 then 16 else if i = 12 then 4 else if i = 15 then 24 else if i = 16 then 15 else if i = 24 then 12 else 0
  | 15 => if i = 5 then 13 else if i = 13 then 25 else if i = 14 then 17 else if i = 17 then 5 else if i = 25 then 14 else 0
  | 16 => if i = 6 then 18 else if i = 14 then 6 else if i = 17 then 14 else if i = 18 then 26 else if i = 26 then 17 else 0
  | 17 => if i = 7 then 15 else if i = 15 then 16 else if i = 16 then 27 else if i = 19 then 7 else if i = 27 then 19 else 0
  | 18 => if i = 8 then 19 else if i = 16 then 8 else if i = 19 then 28 else if i = 28 then 16 else 0
  | 19 => if i = 9 then 17 else if i = 17 then 29 else if i = 18 then 9 else if i = 29 then 18 else 0
  | 20 => if i = 10 then 22 else if i = 21 then 10 else if i = 22 then 21 else 0
  | 21 => if i = 11 then 20 else if i = 20 then 23 else if i = 23 then 11 else 0
  | 22 => if i = 12 then 24 else if i = 20 then 12 else if i = 23 then 20 else if i = 24 then 23 else 0
  | 23 => if i = 13 then 21 else if i = 21 then 22 else if i = 22 then 25 else if i = 25 then 13 else 0
  | 24 => if i = 14 then 26 else if i = 22 then 14 else if i = 25 then 22 else if i = 26 then 25 else 0
  | 25 => if i = 15 then 23 else if i = 23 then 24 else if i = 24 then 27 else if i = 27 then 15 else 0
  | 26 => if i = 16 then 28 else if i = 24 then 16 else if i = 27 then 24 else if i = 28 then 27 else 0
  | 27 => if i = 17 then 25 else if i = 25 then 26 else if i = 26 then 29 else if i = 29 then 17 else 0
  | 28 => if i = 18 then 29 else if i = 26 then 18 else if i = 29 then 26 else 0
  | 29 => if i = 19 then 27 else if i = 27 then 28 else if i = 28 then 19 else 0
  | _ => 0

def turn (p v : Point) := loc (successor (idx p) (idx v))
def c (i j k : Nat) : Corner := ⟨loc i, loc j, loc k⟩
def fs : List (List Corner) :=
  [ [c 14 4 5, c 4 5 15, c 5 15 13, c 15 13 12, c 13 12 14, c 12 14 4],
    [c 4 2 3, c 2 3 5, c 3 5 4, c 5 4 2],
    [c 1 0 2, c 0 2 4, c 2 4 6, c 4 6 7, c 6 7 5, c 7 5 3, c 5 3 1, c 3 1 0],
    [c 11 1 3, c 1 3 13, c 3 13 11, c 13 11 1],
    [c 10 0 1, c 0 1 11, c 1 11 10, c 11 10 0],
    [c 2 0 10, c 0 10 12, c 10 12 2, c 12 2 0],
    [c 3 2 12, c 2 12 13, c 12 13 3, c 13 3 2],
    [c 12 10 20, c 10 20 22, c 20 22 12, c 22 12 10],
    [c 20 10 11, c 10 11 21, c 11 21 20, c 21 20 10],
    [c 21 11 13, c 11 13 23, c 13 23 21, c 23 21 11],
    [c 22 20 21, c 20 21 23, c 21 23 22, c 23 22 20],
    [c 14 12 22, c 12 22 24, c 22 24 14, c 24 14 12],
    [c 23 13 15, c 13 15 25, c 15 25 23, c 25 23 13],
    [c 24 22 23, c 22 23 25, c 23 25 24, c 25 24 22],
    [c 26 24 25, c 24 25 27, c 25 27 26, c 27 26 24],
    [c 17 7 9, c 7 9 19, c 9 19 17, c 19 17 7],
    [c 7 6 8, c 6 8 9, c 8 9 7, c 9 7 6],
    [c 9 8 18, c 8 18 19, c 18 19 9, c 19 9 8],
    [c 8 6 16, c 6 16 18, c 16 18 8, c 18 8 6],
    [c 6 4 14, c 4 14 16, c 14 16 6, c 16 6 4],
    [c 15 5 7, c 5 7 17, c 7 17 15, c 17 15 5],
    [c 16 14 15, c 14 15 17, c 15 17 16, c 17 16 14],
    [c 15 14 24, c 14 24 26, c 24 26 16, c 26 16 17, c 16 17 27, c 17 27 25, c 27 25 15, c 25 15 14],
    [c 18 16 26, c 16 26 28, c 26 28 18, c 28 18 16],
    [c 27 17 19, c 17 19 29, c 19 29 27, c 29 27 17],
    [c 19 18 28, c 18 28 29, c 28 29 19, c 29 19 18],
    [c 28 26 27, c 26 27 29, c 27 29 28, c 29 28 26] ]

theorem local_orders : ∀ v ∈ points 3 5 2, ∀ p ∈ nbrs 3 5 2 v,
    turn p v ∈ nbrs 3 5 2 v ∧ ∀ q ∈ nbrs 3 5 2 v, ∃ n ∈ [0,1,2,3,4],
      Upper.iterate (fun x => turn x v) n p = q := by decide +kernel

theorem rotations : ∃ R : Rotation 3 5 2, R.next = turn := by
  apply of_cyclic_orders 3 5 2 (by decide) (by decide) (by decide)
  · intro p v hp hv hs
    have h := local_orders v (mem_points.mpr hv) p ((mem_nbrs hv).mpr ⟨hp,hs⟩)
    exact ⟨((mem_nbrs hv).mp h.1).1, step_rev ((mem_nbrs hv).mp h.1).2⟩
  · intro p v q hp hv hs hq ht
    have h := local_orders v (mem_points.mpr hv) p ((mem_nbrs hv).mpr ⟨hp,hs⟩)
    obtain ⟨n,_,e⟩ := h.2 q ((mem_nbrs hv).mpr ⟨hq,ht⟩)
    exact ⟨n,e⟩

def testWalk (s : Dart) : List Corner → Dart → Bool
  | [], t => decide (s = t)
  | d::ds, t => decide (s = entry d) && testWalk (leave d) ds t

theorem testWalk_ok (s : Dart) (w : List Corner) (t : Dart) :
    testWalk s w t = true → walk s w t := by
  induction w generalizing s with
  | nil => simp [testWalk,walk]
  | cons d ds ih =>
    simp only [testWalk,Bool.and_eq_true,decide_eq_true_eq,walk]
    exact fun h => ⟨h.1,ih _ h.2⟩

def testClosed : List Corner → Bool
  | [] => false
  | a::as => testWalk (entry a) (a::as) (entry a)

theorem loops : ∀ w ∈ fs, closed w := by
  have allOk : fs.all testClosed = true := by decide +kernel
  intro w hw
  have h := List.all_eq_true.mp allOk w hw
  cases w with
  | nil => contradiction
  | cons a as => exact ⟨by simp, entry a, testWalk_ok _ _ _ h⟩

def enter (d : Dart) : Corner := ⟨d.1,d.2,turn d.1 d.2⟩

theorem cover : fs.flatten.Perm ((darts 3 5 2).map enter) := by
  decide +kernel

def extra := foldSum (needs 3 5 2) (fun t => oddFaces 5 2 fs t - 1)

theorem census : genus 3 5 2 = 2 ∧ 2*2 + 3*5*2 + fs.length = 2 + edges 3 5 2 ∧
    fs.flatten.length = 118 ∧ fs.length = 27 ∧ quota 3 5 2 = 8 ∧ extra = 4 := by
  decide +kernel

theorem counterexample :
    (∃ R : Rotation 3 5 2, Faces R fs) ∧
    (2*2 + 3*5*2 + fs.length = 2 + edges 3 5 2) ∧
    (∀ g, feasible 3 5 2 g → 2 ≤ g) ∧
    ¬ (extra + quota 3 5 2 + 4*fs.length ≤ fs.flatten.length) := by
  obtain ⟨R,hr⟩ := rotations
  obtain ⟨low,e,n,f,q,x⟩ := census
  refine ⟨⟨R,⟨?_,loops⟩⟩,e,?_,by omega⟩
  · unfold corners cornerOf
    rw [hr]
    exact cover
  · rw [← low]
    exact (grid_genus 3 5 2 (by decide) (by decide) (by decide)).2.2

#check counterexample
#print axioms counterexample
end ThinWitness
