import Swap
/-!
Compress an orbit to selected marked slots. A gap is a nonempty directed
walk with no marked strict interior point. Its initial edge may be
rewired without changing any of the subsequent edges.
-/
namespace GridGenus.Thin
open List Upper
set_option autoImplicit false
set_option maxHeartbeats 1000000

inductive Gap (f : Dart → Dart) (M : List Dart) : Dart → Dart → Prop where
  | one (x : Dart) : Gap f M x (f x)
  | more {x y : Dart} (h : f x ∉ M) (t : Gap f M (f x) y) : Gap f M x y

variable {L M N : List Dart} {f g : Dart → Dart} {a b c : Dart}

private theorem step_tail (f : Dart → Dart) (n : Nat) (a : Dart) :
    iterate f (n+1) a = iterate f n (f a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate, ih]; rfl

theorem gap_of_iterate (n : Nat) (h : iterate f (n+1) a = b)
    (hp : ∀ k < n, iterate f (k+1) a ∉ M) : Gap f M a b := by
  induction n generalizing a with
  | zero => subst b; exact .one a
  | succ n ih =>
    refine .more (hp 0 (by omega)) (ih ?_ ?_)
    · exact (step_tail f (n+1) a).symm.trans h
    · intro k hk
      rw [← step_tail]
      exact hp (k+1) (by omega)

theorem Gap.orbit (h : Gap f M a b) : orbit f a b := by
  induction h with
  | one => exact orbit_step ..
  | more _ _ ih => exact orbit_trans (orbit_step ..) ih

theorem Gap.mono (h : Gap f M a b) (hs : N ⊆ M) : Gap f N a b := by
  induction h with
  | one => exact .one _
  | more ht _ ih => exact .more (fun x => ht (hs x)) ih

theorem Gap.rewire (h : Gap f M a b) (s : g c = f a) (off : ∀ z, z ∉ M → g z = f z) :
    Gap g M c b := by
  induction h generalizing c with
  | one => rw [← s]; exact .one _
  | more ht _ ih =>
    refine .more (by rw [s]; exact ht) ?_
    rw [s]
    exact ih (off _ ht)

private theorem Gap.skip {n : Nat} (h : Gap f M a b) (hc : c ∈ M)
    (e : iterate f (n+1) a = c) : ∃ k ≤ n, iterate f k b = c := by
  induction h generalizing n with
  | one => exact ⟨n,Nat.le_refl n, (step_tail _ _ _).symm.trans e⟩
  | more ht _ ih =>
    rw [step_tail] at e
    cases n with
    | zero => simp only [iterate] at e; exact False.elim (ht (e.symm ▸ hc))
    | succ n =>
      obtain ⟨k,hk,h⟩ := ih e
      exact ⟨k,by omega,h⟩

theorem gap_closed (P : Dart → Prop)
    (h : ∀ x, P x → ∃ y, P y ∧ Gap f M x y)
    (ha : P a) (hb : b ∈ M) (ho : orbit f a b) : P b := by
  obtain ⟨n,hn⟩ := ho
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    cases n with
    | zero => exact (show a = b from hn) ▸ ha
    | succ n =>
      obtain ⟨y,hy,g⟩ := h a ha
      obtain ⟨k,hk,he⟩ := g.skip hb hn
      exact ih k (by omega) hy he

theorem gap_two (hab : Gap f M a b) (hba : Gap f M b a)
    (hc : c ∈ M) (ho : orbit f a c) : c = a ∨ c = b := by
  refine gap_closed (fun x => x = a ∨ x = b) ?_ (.inl rfl) hc ho
  rintro _ (rfl|rfl)
  · exact ⟨_,.inr rfl,hab⟩
  · exact ⟨_,.inl rfl,hba⟩

theorem gap_three {d : Dart} (hab : Gap f M a b) (hbc : Gap f M b c) (hca : Gap f M c a)
    (hd : d ∈ M) (ho : orbit f a d) : d = a ∨ d = b ∨ d = c := by
  refine gap_closed (fun x => x = a ∨ x = b ∨ x = c) ?_ (.inl rfl) hd ho
  rintro _ (rfl|rfl|rfl)
  · exact ⟨_,.inr (.inl rfl),hab⟩
  · exact ⟨_,.inr (.inr rfl),hbc⟩
  · exact ⟨_,.inl rfl,hca⟩

private theorem first_hit {n : Nat} (hb : b ∈ M) (he : iterate f (n+1) a = b) :
    ∃ z, z ∈ M ∧ Gap f M a z ∧ ∃ k ≤ n, iterate f k z = b := by
  induction n generalizing a with
  | zero =>
    subst b
    exact ⟨f a,hb,.one _,0,by omega,rfl⟩
  | succ n ih =>
    rw [step_tail] at he
    by_cases h : f a ∈ M
    · exact ⟨f a,h,.one _,n+1,by omega,he⟩
    · obtain ⟨z,hz,g,k,hk,e⟩ := ih he
      exact ⟨z,hz,.more h g,k,by omega,e⟩

theorem first_gap (hb : b ∈ M) (he : a ≠ b) (ho : orbit f a b) :
    ∃ z, z ∈ M ∧ a ≠ z ∧ Gap f M a z := by
  obtain ⟨n,hn⟩ := ho
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact False.elim (he hn)
    | succ n =>
      obtain ⟨z,hz,g,k,hk,e⟩ := first_hit hb hn
      by_cases hs : a = z
      · subst z; exact ih k (by omega) e
      · exact ⟨z,hz,hs,g⟩

theorem leaf_gap (hv : Valid L f) (ha : a ∈ L) (hb : b ∈ L) (he : a ≠ b) (ho : orbit f a b)
    (M : List Dart) (u : Dart)
    (hc : ∀ x ∈ L, orbit f a x → (x ∈ M ∧ x ≠ b) → x = u) :
    Gap f M a b ∨ Gap f M b a := by
  let N := a::b::M
  have an : a ∈ N := by simp [N]
  have bn : b ∈ N := by simp [N]
  have sub : M ⊆ N := fun _ h => mem_cons_of_mem _ (mem_cons_of_mem _ h)
  have hba := orbit_symm hv ha ho
  obtain ⟨x,hx,ex,gx⟩ := first_gap bn he ho
  obtain ⟨y,hy,ey,gy⟩ := first_gap an he.symm hba
  by_cases xb : x = b
  · subst x; exact .inl (gx.mono sub)
  by_cases ya : y = a
  · subst y; exact .inr (gy.mono sub)
  have xu : x = u := hc _ (orbit_mem hv ha gx.orbit) gx.orbit
    ⟨by simpa [N,ex.symm,xb] using hx,xb⟩
  have yu : y = u := hc _ (orbit_mem hv hb gy.orbit) (orbit_trans ho gy.orbit)
    ⟨by simpa [N,ya,ey.symm] using hy,ey.symm⟩
  subst x y
  obtain ⟨z,hz,ez,gz⟩ := first_gap an ex.symm (orbit_symm hv ha gx.orbit)
  rcases mem_cons.mp hz with rfl | hz
  · exact False.elim ((gap_two gx gz bn ho).elim he.symm ey)
  rcases mem_cons.mp hz with rfl | hz
  · exact False.elim ((gap_two gy gz an hba).elim he ex)
  have zz := orbit_trans gx.orbit gz.orbit
  have zb : z ≠ b := by
    intro eq; subst z
    exact (gap_two gy gz an hba).elim he ex
  exact False.elim (ez (hc _ (orbit_mem hv ha zz) zz ⟨hz,zb⟩).symm)

end GridGenus.Thin

