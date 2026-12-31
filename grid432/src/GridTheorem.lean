import Minimum
import RotationSpec
import ExactHits
namespace GridGenus
open List
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {α β : Type} {A B C : Nat}

theorem least4_AB (A B C : Nat) (n : Int) : least4 A B C n ↔ least4 B A C n := by
  unfold least4
  simp only [swapAB A B C]

theorem least4_BC (A B C : Nat) (n : Int) : least4 A B C n ↔ least4 A C B n := by
  unfold least4
  simp only [swapBC A B C]

/-- The formula in manuscript order. Only the odd-before-even convention
    is needed. The choice of the larger even order for the counting proof
    is internal to this lemma. -/
theorem sorted_formula (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C)
    (h₁ : A%2=0 → B%2=0) (h₂ : B%2=0 → C%2=0) : least4 A B C (answer A B C) := by
  by_cases w : A%2=1 → B%2=0 → C=2 → B=2
  · exact ordered ha hb hc h₁ h₂ w
  have ao : A%2=1 := by omega
  have be : B%2=0 := by omega
  have ce : C%2=0 := by omega
  have e : answer A B C = answer A C B := by
    simp [answer,ao,be,ce,Int.mul_comm (B:Int) (C:Int)]
    rw [Int.sub_sub,Int.sub_sub,Int.add_comm (B:Int)]
  rw [e,least4_BC]
  exact ordered ha hc hb (by omega) (by omega) (by omega)

/-- Four times the predicted genus for arbitrary input order. We only
    permute axes to move odd orders to the front. -/
def fourGenus (A B C : Nat) : Int :=
  if A%2=1 then
    if B%2=1 ∨ C%2=0 then answer A B C else answer A C B
  else if B%2=1 then
    if C%2=1 then answer B C A else answer B A C
  else if C%2=1 then answer C A B else answer A B C

theorem arbitrary_order (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C) :
    least4 A B C (fourGenus A B C) := by
  unfold fourGenus
  split
  · split
    · exact sorted_formula ha hb hc (by omega) (by omega)
    · rw [least4_BC]
      exact sorted_formula ha hc hb (by omega) (by omega)
  · split
    · rw [least4_AB]
      split
      · rw [least4_BC]
        exact sorted_formula hb hc ha (by omega) (by omega)
      · exact sorted_formula hb ha hc (by omega) (by omega)
    · split
      · rw [least4_BC,least4_AB]
        exact sorted_formula hc ha hb (by omega) (by omega)
      · exact sorted_formula ha hb hc (by omega) (by omega)

def genus (A B C : Nat) := (fourGenus A B C).toNat / 4

/-- No order, nonempty-face, label-count, integrality or embedding
    assumptions. The witness is a concrete, finite rotation system. -/
theorem grid_genus (A B C : Nat) (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C) :
    4*(genus A B C : Int) = fourGenus A B C ∧
    feasible A B C (genus A B C) ∧
    ∀ g, feasible A B C g → genus A B C ≤ g := by
  obtain ⟨g,he,hf,hl⟩ := arbitrary_order ha hb hc
  have eq : genus A B C = g := by unfold genus; omega
  rw [eq]
  exact ⟨he,hf,hl⟩

theorem each_rotation (A B C : Nat) (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C)
    (R : Rotation A B C) :
    (∃ fs, Faces R fs) ∧
    ∀ fs, Faces R fs → ∃ g, 2*g + A*B*C + fs.length = 2 + edges A B C ∧ genus A B C ≤ g := by
  refine ⟨has_faces R,?_⟩
  intro fs hf
  obtain ⟨g,hg⟩ := euler_genus hf ha hb hc
  exact ⟨g,hg,(grid_genus A B C ha hb hc).2.2 g ⟨R,fs,hf,hg⟩⟩

example : genus 7 7 8 = 63 := by decide
example : genus 2 3 3 = 1 := by decide
example : genus 3 6 2 = 2 := by decide
example : genus 9 4 3 = 12 := by decide
example : genus 2 2 2 = 0 := by decide

#print axioms grid_genus
#print axioms each_rotation
#print axioms rigidity

end GridGenus

