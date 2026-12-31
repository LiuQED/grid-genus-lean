import Formula
import Relabel
import ThinBound
import EulerParity
import Multiplicity
namespace GridGenus
open List
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {α β : Type} {A B C : Nat}

variable {R : Rotation A B C} {fs : List (List Corner)}

theorem base_nonneg (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C) : 0 ≤ baseTerm A B C := by
  have h : 0 ≤ (B:Int)*C-B-C := by
    have u := Int.mul_nonneg (a:=(B:Int)-2) (b:=(C:Int)-2) (by omega) (by omega)
    simp only [Int.mul_sub,Int.sub_mul] at u
    omega
  have v := Int.mul_nonneg (a:=(A:Int)-2) (by omega) h
  have u := Int.mul_nonneg (a:=(B:Int)-2) (b:=(C:Int)-2) (by omega) (by omega)
  simp only [Int.mul_sub,Int.sub_mul,←Int.mul_assoc] at v u
  rw [Int.mul_assoc 2 (B:Int) (C:Int)] at v
  unfold baseTerm; omega

/-- All grid rotations yield integral nonnegative orientable genera.
    This supplies g, even for an arbitrary input. -/
theorem euler_genus (hf : Faces R fs) (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C) :
    ∃ g : Nat, 2*g + A*B*C + fs.length = 2 + edges A B C := by
  have hp := Thin.euler_parity R ha hb hc
  change (Thin.cycles (darts A B C) (Thin.full R) + _) % 2 = _ at hp
  rw [Thin.faces_cycles hf (Thin.faces_valid hf),Thin.points_len] at hp
  have hn := base_nonneg ha hb hc
  rw [euler_identity ha hb hc] at hn
  have hi := min_four hf
  rw [hf.length ha hb hc] at hi
  exact ⟨(2 + edges A B C - A*B*C - fs.length)/2, by omega⟩

theorem excess_identity (hf : Faces R fs) (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C)
    {g : Nat} (hg : 2*g + A*B*C + fs.length = 2 + edges A B C) :
    8*(g:Int) + 4*fs.length = baseTerm A B C + fs.flatten.length := by
  rw [euler_identity ha hb hc,hf.length ha hb hc]; omega

theorem perimeter_gap (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 3 ≤ C) (ho : A%2=1) :
    Upper.perimeter A B C - 4 ≤ quota A B C + 6 := by
  unfold Upper.perimeter quota
  split <;> (try split) <;> (try split) <;> omega

theorem two_layers (hf : Faces R fs) (ha : 2 ≤ A) (hb : 2 ≤ B)
    (hc : C = 2) (ho : A%2 = 1) (hp : B%2 = 1)
    {g : Nat} (hg : 2*g + A*B*C + fs.length = 2 + edges A B C) :
    answer A B C ≤ 4*(g:Int) := by
  subst C
  obtain ⟨a,hx⟩ : ∃ a : Nat, A = 2*a+1 := ⟨A/2,by omega⟩
  obtain ⟨b,hy⟩ : ∃ b : Nat, B = 2*b+1 := ⟨B/2,by omega⟩
  subst A B
  have ht := Thin.thin_bound hf (by omega) (by omega)
  have bound : (a:Int)*b ≤ g := Int.ofNat_le.mpr (by omega : a*b ≤ g)
  simp only [answer,ho,hp,show (1:Nat) ≠ 0 by decide,if_false,Int.natCast_add,Int.natCast_mul,
    show ((2:Nat):Int)=(2:Int) by rfl,Int.natCast_one,Int.add_sub_cancel,show (2:Int)-1=1 by decide,Int.mul_one]
  have eq : (2:Int)*a*(2*b) = 4*((a:Int)*b) := by
    change (2:Int)*a*(2*b) = (2*2)*((a:Int)*b)
    ac_rfl
  rw [eq]; omega

/-- Lower bound when odd orders come first and, in the one-odd case,
    the two even orders have been placed with the larger one last. -/
theorem lower_sorted (hf : Faces R fs) (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C)
    (h₁ : A%2=0 → B%2=0) (h₂ : B%2=0 → C%2=0)
    (h₃ : A%2=1 → B%2=0 → C=2 → B=2)
    {g : Nat} (hg : 2*g + A*B*C + fs.length = 2 + edges A B C) :
    answer A B C ≤ 4*(g:Int) := by
  have ⟨_,div,ar⟩ := arithmetic ha hb hc h₁ h₂
  have ei := excess_identity hf ha hb hc hg
  have lo := min_four hf
  by_cases ae : A%2=0
  · simp [Upper.perimeter,ae] at ar; omega
  have ao : A%2=1 := by omega
  by_cases ch : 3 ≤ C
  · have demand := actual_quota hf ha hb ch ao
    have gap := perimeter_gap ha hb ch ao
    omega
  have c₂ : C=2 := by omega
  by_cases be : B%2=0
  · have b₂ := h₃ ao be c₂
    have per : Upper.perimeter A B C = 4 := by simp [Upper.perimeter,ae,be]; omega
    omega
  exact two_layers hf ha hb c₂ ao (by omega) hg

theorem constructed (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C)
    (h₁ : A%2=0 → B%2=0) (h₂ : B%2=0 → C%2=0) :
    ∃ (fs : List (List Corner)) (g : Nat), Faces (cubes ha hb hc) fs ∧
      2*g + A*B*C + fs.length = 2 + edges A B C ∧ 4*(g:Int) ≤ answer A B C := by
  obtain ⟨fs,hf⟩ := has_faces (cubes ha hb hc)
  obtain ⟨g,hg⟩ := euler_genus hf ha hb hc
  have hi := total_long ha hb hc (Upper.rimWeight A B C)
    (fun p v h => by unfold Upper.rimWeight; exact if_pos h) _
    (Upper.rim_count ha hb hc h₁ h₂)
  have len := face_budget hf _ hi
  have ar := (arithmetic ha hb hc h₁ h₂).2.2
  have ei := excess_identity hf ha hb hc hg
  exact ⟨fs,g,hf,hg,by omega⟩

def least4 (A B C : Nat) (n : Int) :=
  ∃ g : Nat, 4*(g:Int)=n ∧ feasible A B C g ∧ ∀ k, feasible A B C k → g ≤ k

theorem ordered (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C)
    (h₁ : A%2=0 → B%2=0) (h₂ : B%2=0 → C%2=0)
    (h₃ : A%2=1 → B%2=0 → C=2 → B=2) : least4 A B C (answer A B C) := by
  obtain ⟨fs,g,hf,hg,hu⟩ := constructed ha hb hc h₁ h₂
  have lo := lower_sorted hf ha hb hc h₁ h₂ h₃ hg
  refine ⟨g,by omega,⟨_,_,hf,hg⟩,?_⟩
  rintro k ⟨R',fs',hf',he⟩
  have l := lower_sorted hf' ha hb hc h₁ h₂ h₃ he
  omega

theorem rigidity (hf : Faces R fs) (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 3 ≤ C)
    (ho : A%2=1) (h₂ : B%2=0 → C%2=0)
    {g : Nat} (hg : 2*g + A*B*C + fs.length = 2 + edges A B C)
    (best : 4*(g:Int) = answer A B C) :
    foldSum (needs A B C) (fun t => oddFaces B C fs t - 1) ≤ 6 ∧
    ((needs A B C).filter (fun t => decide (1 < oddFaces B C fs t))).length ≤ 3 := by
  have ar := (arithmetic ha hb (by omega : 2 ≤ C) (by omega) h₂).2.2
  have gap := perimeter_gap ha hb hc ho
  have ei := excess_identity hf ha hb (by omega) hg
  exact multiplicity hf ha hb hc ho (by omega)

end GridGenus

