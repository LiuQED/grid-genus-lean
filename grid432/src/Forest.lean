import Activate
namespace GridGenus
open List
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {α β : Type} {A B C : Nat}

namespace Thin
variable {L : List Dart} {f : Dart → Dart} {es : List Dart} {R : Rotation A B C}

theorem combine_turn (f : Dart → Dart) (e g : List Dart) :
    turn f (e ++ g) = turn (turn f e) g := foldl_append

def clean (R : Rotation A B C) (f : Dart → Dart) (p : Point) :=
  ∀ d : Dart, d.2 = p → f d = vert R d

theorem at_clean {d e : Dart} (hd : d ∈ darts A B C) (he : e ∈ darts A B C)
    (hc : clean R f d.2) : orbit f d e ↔ d.2 = e.2 := by
  have aux : ∀ n, Upper.iterate f n d = Upper.iterate (vert R) n d ∧
      (Upper.iterate f n d).2 = d.2 := by
    intro n; induction n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n h =>
      rw [Upper.iterate, Upper.iterate,hc _ h.2]
      exact ⟨congrArg (vert R) h.1,h.2⟩
  rw [← vert_orbit R hd he]
  unfold orbit
  exact exists_congr (fun i => by rw [(aux i).1])

theorem inv_turn (P : Dart → Prop) (h : ∀ d, P (f d) ↔ P d)
    (hs : ∀ d ∈ es, P d ↔ P d.swap) : ∀ d, P (turn f es d) ↔ P d := by
  induction es generalizing f with
  | nil => exact h
  | cons a l ih =>
    rw [turn_cons]
    apply ih _ (fun x hx => hs x (mem_cons_of_mem _ hx))
    intro d
    have h' := hs a (by simp)
    unfold swapF
    split
    · next e => subst d; exact (h _).trans h'.symm
    · split
      · next e => subst d; exact (h _).trans h'
      · exact h _

theorem inv_orb {d e : Dart} (P : Dart → Prop) (h : ∀ d, P (f d) ↔ P d)
    (he : orbit f d e) : P e ↔ P d := by
  obtain ⟨n,rfl⟩ := he
  induction n with
  | zero => rfl
  | succ _ ih => exact (h _).trans ih

/-- Activate a forest of stars, one fresh leaf at each transposition. -/
theorem forest (hv : Valid (darts A B C) f) (hs : slots es ⊆ darts A B C)
    (hc : ∀ d ∈ es, clean R f d.2) (hn : (es.map Prod.snd).Nodup)
    (hdis : ∀ d ∈ es, ∀ e ∈ es, d.2 ≠ e.1) :
    cycles (darts A B C) (turn f es) + es.length ≤ cycles (darts A B C) f ∧
    (∀ {a b}, orbit f a b → orbit (turn f es) a b) ∧
    (∀ d ∈ es, orbit (turn f es) d d.swap) := by
  induction es generalizing f with
  | nil => exact ⟨Nat.le_refl _,fun h => h,by simp⟩
  | cons a es ih =>
    obtain ⟨no,nd⟩ := nodup_cons.mp hn
    have ha := hs (show a ∈ slots (a::es) by simp [slots_cons])
    have hb := hs (show a.swap ∈ slots (a::es) by simp [slots_cons])
    have clean_a := hc a (by simp)
    have sep : ¬ orbit f a a.swap := by
      rw [at_clean ha hb clean_a]
      exact hdis a (by simp) a (by simp)
    have h₁ := cycles_merge hv ha hb sep
    have h₂ := orbit_merge hv ha hb sep
    have next : ∀ d ∈ es, clean R (swapF f a a.swap) d.2 := by
      intro d hd x hx
      have hc' := hc d (mem_cons_of_mem _ hd) x hx
      have ne : x ≠ a := by
        intro e; subst x; exact no (mem_map.mpr ⟨d,hd,hx.symm⟩)
      have ne' : x ≠ a.swap := by
        intro e; subst x; exact hdis d (mem_cons_of_mem _ hd) a (by simp) hx.symm
      simp only [swapF, if_neg ne, if_neg ne',hc']
    obtain ⟨count,mono,link⟩ := ih (valid_swap hv ha hb)
      (fun _ h => hs (by simp [slots_cons,h])) next nd
      (fun d hd e he => hdis d (mem_cons_of_mem _ hd) e (mem_cons_of_mem _ he))
    rw [turn_cons, length_cons]
    refine ⟨by omega,fun h => mono (orbit_preserved hv ha hb sep h),?_⟩
    intro d hd
    rcases mem_cons.mp hd with rfl | he
    · exact mono h₂
    · exact link d he

end Thin

end GridGenus

