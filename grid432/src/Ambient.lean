import Maps
import Restrict
namespace GridGenus
open List
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {α β : Type} {A B C : Nat}

namespace Surface
open Thin
variable {es : List Dart} {f : Dart → Dart}

theorem grid_to_map (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C) {g : Nat}
    (h : feasible A B C g) : embeds A B C g := by
  obtain ⟨R,fs,hf,he⟩ := h
  have hcar : Carries A B C [] (vert R) := by
    have u : flags A B C [] = darts A B C := by simp [flags,slots]
    constructor
    · rw [u]; exact vertex_valid R
    · exact fun _ hx _ hy => vert_orbit R hx hy
    · rw [u]; exact grid_connected ha hb hc R
  refine ⟨[],vert R,hcar,?_⟩
  have u : flags A B C [] = darts A B C := by simp [flags,slots]
  rw [u, vertex_cycles R ha hb hc, points_len]
  change 2*g + A*B*C + cycles (darts A B C) (full R) = _
  rw [faces_cycles hf (faces_valid hf)]; exact he

/-- Restriction at grid vertices is by first return, not by imposing
    that the old and new orders coincide on every consecutive pair. -/
theorem restriction (h : Carries A B C es f) (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C) :
    ∃ (R : Rotation A B C) (fs : List (List Corner)),
      Faces R fs ∧
      cycles (flags A B C es) f = A*B*C + extra (flags A B C es) (darts A B C) f ∧
      cycles (flags A B C es) (activateK (darts A B C) f) =
        fs.length + extra (flags A B C es) (darts A B C) f := by
  have s := grid_sub A B C es
  have nd := nd_darts A B C
  have hv := return_valid h.valid s nd
  obtain ⟨R,hr⟩ := restrict_rotation ha hb hc _ hv
    (fun x hx y hy => (return_orbit h.valid s hx hy).trans (h.incidence _ hx _ hy))
  obtain ⟨fs,hf⟩ := has_faces R
  refine ⟨R,fs,hf,?_,?_⟩
  · rw [cycles_return h.valid s nd, cycles_agree hv hr, vertex_cycles R ha hb hc, points_len]
  · have eq : ∀ x ∈ darts A B C, rtr (darts A B C) (activateK (darts A B C) f) x = full R x :=
      fun x hx => (return_swap h.valid s hx (grid_rev hx)).trans (hr _ (grid_rev hx))
    rw [cycles_return h.active s nd, extra_swap h.valid s nd h.active,
      cycles_agree (return_valid h.active s nd) eq, faces_cycles hf (faces_valid hf)]

theorem added_edges (h : Carries A B C es f) (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C) :
    cycles (flags A B C es) (facePerm f) + 2 * extra (flags A B C es) (darts A B C) f ≤
      cycles (flags A B C es) (activateK (darts A B C) f) + es.length := by
  have s := grid_sub A B C es
  obtain ⟨Z,hz,hn,hi,ho,_,_,len⟩ := extra_rec h.valid s (nd_darts ..)
  rw [len,← h.face_count]
  exact attach_bound h.valid h.active s (fun _ hd => if_neg hd)
      h.disjoint hz hn hi ho (h.attached ha hb hc)

/-- In any finite connected oriented map containing the grid, the
    ambient orientable genus exists and dominates a cellular grid genus. -/
theorem cellular_reduction (h : Carries A B C es f) (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C) :
    ∃ g k : Nat, feasible A B C k ∧ k ≤ g ∧
      2*g + cycles (flags A B C es) f + cycles (flags A B C es) (facePerm f) =
        2 + edges A B C + es.length := by
  obtain ⟨R,fs,hf,vertCount,activeCount⟩ := restriction h ha hb hc
  obtain ⟨k,hk⟩ := euler_genus hf ha hb hc
  have parity := turn_parity h.active (other_sub A B C es) h.disjoint.1
  rw [h.face_count] at parity
  have bound := added_edges h ha hb hc
  refine ⟨(2 + edges A B C + es.length - cycles (flags A B C es) f -
    cycles (flags A B C es) (facePerm f))/2,k,⟨R,fs,hf,hk⟩,?_⟩
  omega

/-- A universal minimum for the ambient map model, with arbitrary
    additional edges and vertices. Sizes are vertex counts in any order. -/
theorem minimum_orientable_genus (A B C : Nat) (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C) :
    4*(genus A B C : Int) = fourGenus A B C ∧
    embeds A B C (genus A B C) ∧
    ∀ g, embeds A B C g → genus A B C ≤ g := by
  obtain ⟨eq,h,lo⟩ := grid_genus A B C ha hb hc
  refine ⟨eq,grid_to_map ha hb hc h,?_⟩
  rintro g ⟨es,f,hf,he⟩
  obtain ⟨n,k,hk,hle,hn⟩ := cellular_reduction hf ha hb hc
  have bound := lo k hk
  omega

#print axioms cellular_reduction
#print axioms minimum_orientable_genus
/-- In the source paper the parameters are numbers of EDGES per path.
    Move the -1 to the left so that no truncated subtraction is involved.
    We prove each of the three recurrences after clearing the factor 4. -/
theorem prop3_one (x y z : Nat) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (px : x%2=1) (py : y%2=1) (pz : z%2=0) :
    4 * (genus (x+1) (y+1) (z+1) + 1) =
    4 * genus (x+1) (y+1) z + (x+1)*(y+1) := by
  have a := (minimum_orientable_genus (x+1) (y+1) (z+1) (by omega) (by omega) (by omega)).1
  have b := (minimum_orientable_genus (x+1) (y+1) z (by omega) (by omega) (by omega)).1
  have ex : (x+1)%2=0 := by omega
  have ey : (y+1)%2=0 := by omega
  have ez : (z+1)%2=1 := by omega
  have d : (4:Int) * (genus (x+1) (y+1) (z+1) + 1 : Int) =
      4 * (genus (x+1) (y+1) z : Int) + ↑((x+1)*(y+1)) := by
    rw [Int.mul_add, a, b]
    simp [fourGenus, answer, ex,ey,ez,pz,
      Int.mul_add,Int.add_mul,Int.sub_mul,Int.mul_sub,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
    <;> omega
  omega

theorem prop3_two (x y z : Nat) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (px : x%2=1) (py : y%2=0) (pz : z%2=0) :
    4 * (genus (x+1) (y+1) (z+1) + 1) =
    4 * genus (x+1) y z + (x+1)*(y+z) := by
  have a := (minimum_orientable_genus (x+1) (y+1) (z+1) (by omega) (by omega) (by omega)).1
  have b := (minimum_orientable_genus (x+1) y z (by omega) (by omega) (by omega)).1
  have ex : (x+1)%2=0 := by omega
  have ey : (y+1)%2=1 := by omega
  have ez : (z+1)%2=1 := by omega
  have d : (4:Int) * (genus (x+1) (y+1) (z+1) + 1 : Int) =
      4 * (genus (x+1) y z : Int) + ↑((x+1)*(y+z)) := by
    rw [Int.mul_add, a, b]
    simp [fourGenus, answer, ex,ey,ez,py,pz,
      Int.mul_add,Int.add_mul,Int.sub_mul,Int.mul_sub,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
    <;> omega
  omega

theorem prop3_three (x y z : Nat) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (px : x%2=0) (py : y%2=0) (pz : z%2=0) :
    4 * (genus (x+1) (y+1) (z+1) + 1) =
    4 * genus x y z + (x*y + x*z + y*z) := by
  have a := (minimum_orientable_genus (x+1) (y+1) (z+1) (by omega) (by omega) (by omega)).1
  have b := (minimum_orientable_genus x y z (by omega) (by omega) (by omega)).1
  have ex : (x+1)%2=1 := by omega
  have ey : (y+1)%2=1 := by omega
  have ez : (z+1)%2=1 := by omega
  have d : (4:Int) * (genus (x+1) (y+1) (z+1) + 1 : Int) =
      4 * (genus x y z : Int) + ↑(x*y + x*z + y*z) := by
    rw [Int.mul_add, a, b]
    simp [fourGenus, answer, ex,ey,ez,px,py,pz,
      Int.mul_add,Int.add_mul,Int.sub_mul,Int.mul_sub,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
    <;> omega
  omega

#print axioms prop3_one
#print axioms prop3_two
#print axioms prop3_three
end Surface

end GridGenus

