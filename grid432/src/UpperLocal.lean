import UpperBase
/-!
Certify the six-slot cycle with omissions. Each of the three axes has
one of three possible local masks. All checks below reduce in the kernel.
-/
namespace GridGenus.Upper
open Dir
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000

inductive PairMask where
  | both | onlyP | onlyN
  deriving DecidableEq
open PairMask

private instance allMaskDecidable (P : PairMask → Prop) [DecidablePred P] : Decidable (∀ m, P m) :=
  decidable_of_iff (P both ∧ P onlyP ∧ P onlyN)
    ⟨fun ⟨h₁,h₂,h₃⟩ m => by cases m <;> assumption, fun h => ⟨h both,h onlyP,h onlyN⟩⟩

private def mask (x y z : PairMask) : Dir → Bool
| px => x != onlyN
| nx => x != onlyP
| py => y != onlyN
| ny => y != onlyP
| pz => z != onlyN
| nz => z != onlyP

private theorem express (p n : Bool) (h : p = true ∨ n = true) :
    ∃ x : PairMask, (p = (x != onlyN) ∧ n = (x != onlyP)) := by
  cases p <;> cases n
  · simp at h
  · exact ⟨onlyN,rfl,rfl⟩
  · exact ⟨onlyP,rfl,rfl⟩
  · exact ⟨both,rfl,rfl⟩

variable {A B C : Nat} {p v q : Point} {i j : Dir}

private theorem express_mask (hA : 2 ≤ A) (hB : 2 ≤ B) (hC : 2 ≤ C)
    (hv : Inside A B C v) : ∃ x y z, active A B C v = mask x y z := by
  obtain ⟨x,x₁,x₂⟩ := express _ _ (at_least_one hA hv.1)
  obtain ⟨y,y₁,y₂⟩ := express _ _ (at_least_one hB hv.2.1)
  obtain ⟨z,z₁,z₂⟩ := express _ _ (at_least_one hC hv.2.2)
  exact ⟨x,y,z, by funext i; cases i <;> assumption⟩

private theorem finite_step : ∀ (x y z : PairMask) (b : Bool) (d : Dir),
    mask x y z d = true →
      mask x y z (slot (mask x y z) b d) = true ∧
      d ≠ slot (mask x y z) b d ∧
      slot (mask x y z) (!b) (slot (mask x y z) b d) = d := by
  decide +kernel

private theorem finite_reach : ∀ (x y z : PairMask) (b : Bool) (d e : Dir),
    mask x y z d = true → mask x y z e = true →
      let f := slot (mask x y z) b
      d = e ∨ f d = e ∨ f (f d) = e ∨ f (f (f d)) = e ∨
      f (f (f (f d))) = e ∨ f (f (f (f (f d)))) = e := by
  decide +kernel

private theorem step_data (hA : 2 ≤ A) (hB : 2 ≤ B) (hC : 2 ≤ C)
    (hv : Inside A B C v) (hi : active A B C v i = true) (b : Bool) :
    let m := active A B C v
    m (slot m b i) = true ∧ i ≠ slot m b i ∧ slot m (!b) (slot m b i) = i := by
  obtain ⟨x,y,z,h⟩ := express_mask hA hB hC hv
  rw [h] at hi ⊢
  exact finite_step x y z b i hi

private theorem reach_data (hA : 2 ≤ A) (hB : 2 ≤ B) (hC : 2 ≤ C)
    (hv : Inside A B C v) (hi : active A B C v i = true) (hj : active A B C v j = true)
    (b : Bool) : ∃ n, iterate (slot (active A B C v) b) n i = j := by
  obtain ⟨x,y,z,h⟩ := express_mask hA hB hC hv
  rw [h] at hi hj ⊢
  rcases finite_reach x y z b i j hi hj with h | h | h | h | h | h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩
  · exact ⟨4,h⟩
  · exact ⟨5,h⟩

private theorem iter_go (hA : 2 ≤ A) (hB : 2 ≤ B) (hC : 2 ≤ C)
    (hv : Inside A B C v) (hi : active A B C v i = true) (n : Nat) :
    let m := active A B C v
    let k := iterate (slot m (phase v)) n i
    m k = true ∧ iterate (fun x => nxt A B C x v) n (go i v) = go k v := by
  induction n with
  | zero => exact ⟨hi,rfl⟩
  | succ n ih =>
    obtain ⟨hk,he⟩ := ih
    refine ⟨(step_data hA hB hC hv hk (phase v)).1, ?_⟩
    simp only [iterate,nxt] at he ⊢
    rw [he, identify hk]

theorem local_ok (hA : 2 ≤ A) (hB : 2 ≤ B) (hC : 2 ≤ C)
    (hp : Inside A B C p) (hv : Inside A B C v) (s : Step p v) :
    Inside A B C (nxt A B C p v) ∧ Step v (nxt A B C p v) ∧ p ≠ nxt A B C p v := by
  have hi := (decode hp hv s).1
  obtain ⟨hj,hne,_⟩ := step_data hA hB hC hv hi (phase v)
  obtain ⟨hq,t,_⟩ := back hv hj
  refine ⟨hq, step_rev t, fun h => hne ?_⟩
  exact (congrArg (fun r => idx r v) h).trans (identify hj)

theorem local_cycle (hA : 2 ≤ A) (hB : 2 ≤ B) (hC : 2 ≤ C)
    (hp : Inside A B C p) (hv : Inside A B C v) (s : Step p v)
    (hq : Inside A B C q) (t : Step q v) :
    ∃ n : Nat, iterate (fun x => nxt A B C x v) n p = q := by
  obtain ⟨hi,ei⟩ := decode hp hv s
  obtain ⟨hj,ej⟩ := decode hq hv t
  obtain ⟨n,hn⟩ := reach_data hA hB hC hv hi hj (phase v)
  have h := (iter_go hA hB hC hv hi n).2
  rw [ei,hn,ej] at h
  exact ⟨n,h⟩

theorem local_inj (hA : 2 ≤ A) (hB : 2 ≤ B) (hC : 2 ≤ C)
    (hp : Inside A B C p) (hv : Inside A B C v) (s : Step p v)
    (hq : Inside A B C q) (t : Step q v)
    (h : nxt A B C p v = nxt A B C q v) : p = q := by
  obtain ⟨hi,ei⟩ := decode hp hv s
  obtain ⟨hj,ej⟩ := decode hq hv t
  obtain ⟨hi',_,li⟩ := step_data hA hB hC hv hi (phase v)
  obtain ⟨hj',_,lj⟩ := step_data hA hB hC hv hj (phase v)
  have e := congrArg (fun r => idx r v) h
  simp only [nxt, identify hi', identify hj'] at e
  rw [e,lj] at li
  rw [li,ei] at ej
  exact ej

theorem local_surj (hA : 2 ≤ A) (hB : 2 ≤ B) (hC : 2 ≤ C)
    (hp : Inside A B C p) (hv : Inside A B C v) (s : Step p v) :
    ∃ q, Inside A B C q ∧ Step q v ∧ nxt A B C q v = p := by
  obtain ⟨hi,ei⟩ := decode hp hv s
  obtain ⟨hj,_,h⟩ := step_data hA hB hC hv hi (!(phase v))
  obtain ⟨hq,t,_⟩ := back hv hj
  refine ⟨_,hq,t,?_⟩
  rw [Bool.not_not] at h
  unfold nxt
  rw [identify hj,h,ei]

end GridGenus.Upper

