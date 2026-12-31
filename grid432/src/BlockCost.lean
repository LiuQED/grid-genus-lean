import StarJoin
namespace GridGenus
open List
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {α β : Type} {A B C : Nat}

namespace Thin
variable {L : List Dart} {f : Dart → Dart} {es : List Dart} {R : Rotation A B C}

variable {b : Block} {vs : List Point}

theorem block_cost (ho : b.ok vs) (hv : Valid (darts A B C) f)
    (free : ∀ p ∈ b.fresh, clean R f p)
    (inv : ∀ P : List Point, P ⊆ b.fresh → ∀ x, (f x).2 ∈ P ↔ x.2 ∈ P)
    (hs : slots b.links ⊆ darts A B C) :
    cycles (darts A B C) (turn f b.links) + 6 ≤ cycles (darts A B C) f := by
  let g := turn f b.stars
  have ss : slots b.stars ⊆ darts A B C := fun _ h => hs (star_sub b h)
  have sf : ∀ d ∈ b.stars, clean R f d.2 := by
    intro d hd
    apply free
    simp only [Block.stars,star,mem_append,mem_cons,not_mem_nil,or_false] at hd
    rcases hd with (rfl|rfl|rfl)|(rfl|rfl|rfl) <;> simp [Block.fresh]
  have vg : Valid (darts A B C) g := turn_valid hv ss
  obtain ⟨nd,dis⟩ := star_tags ho
  obtain ⟨bound,mono,link⟩ := forest hv ss sf nd dis
  have sd (i : Fin 3) : b.d i ∈ darts A B C := hs (in_slot b i).2
  have sr (i : Fin 3) : (b.d i).swap ∈ darts A B C := hs (slots_swap (in_slot b i).2)
  have sw (i : Fin 3) : (b.a i).swap ∈ darts A B C := hs (slots_swap (in_slot b i).1)
  have left (i : Fin 3) : orbit g (b.d 0) (b.d i) := by
    refine arm_conn vg ss sf mono link (free b.m (by simp [Block.fresh])) (sd 0) (sd i)
      (by simp [Block.stars,star,Block.d]) ?_
    have k : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases k with rfl|rfl|rfl <;> simp [Block.stars,star,Block.d]
  have right (i : Fin 3) : orbit g (b.d 0).swap (b.d i).swap := by
    refine arm_conn vg ss sf mono link (free b.r (by simp [Block.fresh])) (sr 0) (sr i)
      (by simp [Block.stars,star,Block.d]) ?_
    have k : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases k with rfl|rfl|rfl <;> simp [Block.stars,star,Block.d]
  have sep : ¬orbit g (b.d 0) (b.d 0).swap := by
    intro o
    have h := inv_orb (fun x => x.2 ∈ mid b)
      (inv_stars ho _ (.inl rfl) (inv _ (mid_part b))) o
    have y : b.v 0 ∈ mid b := h.mpr (by simp [Block.d,mid])
    have nd' : (mid b ++ [b.r,b.v 0,b.v 1,b.v 2]).Nodup := (pairwise_append.mp ho.1).1
    exact (pairwise_append.mp nd').2.2 _ y _ (show b.v 0 ∈ [b.r,b.v 0,b.v 1,b.v 2] by simp) rfl
  have md : b.M ⊆ darts A B C := fun _ h => hs (marks_sub b h)
  have gap := arm_gap ho hv free hs
  have outside (i : Fin 3) : (b.a i).swap.2 ∉ b.fresh := fun h =>
    (pairwise_append.mp ho.1).2.2 _ h _ (ho.2.1 i) rfl
  have cost := theta_count (d₀ := b.d 0) (d₁ := b.d 1) (d₂ := b.d 2)
    (r₀ := (b.d 0).swap) (r₁ := (b.d 1).swap) (r₂ := (b.d 2).swap)
    (l₀ := b.a 0) (l₁ := b.a 1) (l₂ := b.a 2) vg (mark_nd ho) md
    (left 1) (left 2) (right 1) (right 2) sep (gap 0) (gap 1) (gap 2)
    (sw 0) (sw 1) (sw 2) (fun x => x.2 ∈ b.fresh)
    (fun x _ => inv_stars ho _ (.inr rfl) (inv _ (fun _ h => h)) x)
    (by simp [Block.d,Block.fresh]) (by simp [Block.d,Block.fresh])
    (by simp [Block.a,Block.fresh]) ⟨outside 0,outside 1,outside 2⟩
  have c : cycles (darts A B C) (turn f b.links) ≤ cycles (darts A B C) g := cost
  exact Nat.le_trans (Nat.add_le_add_right c 6) bound

end Thin

end GridGenus

