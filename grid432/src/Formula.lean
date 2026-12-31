import UpperCount
import Parity
/-!
Arithmetic for boxes with odd-sized axes placed first.
The closed formula uses four times the genus to avoid fractions.
-/
namespace GridGenus
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {A B C : Nat}

def answer (A B C : Nat) : Int :=
  let a : Int := A
  let b : Int := B
  let c : Int := C
  if A%2 = 0 then a*b*c - a*b - a*c - b*c + 4
  else if B%2 = 0 then (a-1)*(b*c-b-c)
  else (a-1)*(b-1)*(c-1)

theorem euler_identity (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C) :
    baseTerm A B C = 8 + 2 * (↑(edges A B C) - 2*(↑(A*B*C) : Int)) := by
  have ua : 1 ≤ A := by omega
  have ub : 1 ≤ B := by omega
  have uc : 1 ≤ C := by omega
  unfold baseTerm edges
  simp only [Int.natCast_add, Int.natCast_mul, Int.ofNat_sub ua, Int.ofNat_sub ub,
    Int.ofNat_sub uc, Int.natCast_one, Int.mul_sub, Int.sub_mul, Int.one_mul, Int.mul_one]
  omega

private theorem four_prod {a b : Int} (ha : a%2=0) (hb : b%2=0) :
    (a*b)%4 = 0 := by
  obtain ⟨x,ex⟩ : ∃ x : Int, a = 2*x := ⟨a/2,by omega⟩
  obtain ⟨y,ey⟩ : ∃ y : Int, b = 2*y := ⟨b/2,by omega⟩
  have h : 2*x*(2*y) = 4*(x*y) := by
    change 2*x*(2*y) = (2*2)*(x*y)
    ac_rfl
  rw [ex,ey,h,Int.mul_emod_right]

private theorem last_prod {a b : Int} (ha : a%4=0) : (a*b)%4=0 := by
  rw [Int.mul_emod,ha,Int.zero_mul]; rfl

private theorem bc_nonneg {b c : Int} (hb : 2 ≤ b) (hc : 2 ≤ c) : 0 ≤ b*c-b-c := by
  have u := Int.mul_nonneg (a:=b-2) (b:=c-2) (by omega) (by omega)
  simp only [Int.mul_sub,Int.sub_mul] at u
  omega

private theorem all_even_nonneg {a b c : Int} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    0 ≤ a*b*c-a*b-a*c-b*c+4 := by
  have v := Int.mul_nonneg (a:=a-2) (by omega) (bc_nonneg hb hc)
  have u := Int.mul_nonneg (a:=b-2) (b:=c-2) (by omega) (by omega)
  simp only [Int.mul_sub,Int.sub_mul,←Int.mul_assoc] at v u
  rw [Int.mul_assoc 2 b c] at v
  omega

theorem arithmetic (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C)
    (h₁ : A%2=0 → B%2=0) (h₂ : B%2=0 → C%2=0) :
    0 ≤ answer A B C ∧ answer A B C % 4 = 0 ∧
    2 * answer A B C = baseTerm A B C + (↑(Upper.perimeter A B C - 4) : Int) := by
  simp only [answer, Upper.perimeter, baseTerm]
  split
  · have ea : (A:Int)%2=0 := by omega
    have eb : (B:Int)%2=0 := by omega
    have ec : (C:Int)%2=0 := by omega
    have ab := four_prod ea eb
    have ac := four_prod ea ec
    have bc := four_prod eb ec
    have abc := last_prod (b:=C) ab
    refine ⟨all_even_nonneg (by omega) (by omega) (by omega), ?_, ?_⟩ <;> omega
  · split
    · have eb : (B:Int)%2=0 := by omega
      have bc : ((B:Int)*C)%2=0 := by rw [Int.mul_emod,eb,Int.zero_mul]; rfl
      refine ⟨Int.mul_nonneg (by omega) (bc_nonneg (by omega) (by omega)),
        four_prod (by omega) (by omega), ?_⟩
      simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one, ← Int.mul_assoc]
      omega
    · refine ⟨Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega),
        last_prod (four_prod (by omega) (by omega)), ?_⟩
      simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one, ← Int.mul_assoc]
      omega

end GridGenus

