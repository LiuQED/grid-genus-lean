import Forest
import BlockTags
import ThetaCount
namespace GridGenus
open List
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {α β : Type} {A B C : Nat}

namespace Thin
variable {L : List Dart} {f : Dart → Dart} {es : List Dart} {R : Rotation A B C}

variable {b : Block} {vs : List Point}

theorem mem_slots {x : Dart} (h : x ∈ es) : x ∈ slots es :=
  mem_flatMap.mpr ⟨x,h,mem_cons_self ..⟩

theorem arm_conn {x y : Dart} (hv : Valid (darts A B C) (turn f es))
    (hs : slots es ⊆ darts A B C)
    (hc : ∀ z ∈ es, clean R f z.2)
    (mono : ∀ {a b}, orbit f a b → orbit (turn f es) a b)
    (link : ∀ d ∈ es, orbit (turn f es) d d.swap)
    {m : Point} (hm : clean R f m)
    (hx : x ∈ darts A B C) (hy : y ∈ darts A B C)
    (a : (m,x.2) ∈ es) (c : (m,y.2) ∈ es) :
    orbit (turn f es) x y := by
  have ha := hs (mem_slots a)
  have hc' := hs (mem_slots c)
  have hai := hs (slots_swap (mem_slots a))
  have hci := hs (slots_swap (mem_slots c))
  exact orbit_trans (mono ((at_clean hx ha (hc (m,x.2) a)).mpr rfl))
    (orbit_trans (link _ a)
    (orbit_trans (mono ((at_clean hai hci hm).mpr rfl))
    (orbit_trans (orbit_symm hv hc' (link _ c)) (mono ((at_clean hc' hy (hc (m,y.2) c)).mpr rfl)))))

theorem star_sub (b : Block) : slots b.stars ⊆ slots b.links := by
  intro d hd
  change d ∈ slots ((b.stars ++ _) ++ _)
  rw [slots_cat, slots_cat]
  exact mem_append.mpr (.inl (mem_append.mpr (.inl hd)))

theorem in_slot (b : Block) (i : Fin 3) : b.a i ∈ slots b.links ∧ b.d i ∈ slots b.links := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h with rfl|rfl|rfl <;> constructor <;> apply mem_slots <;>
    simp [Block.links,Block.a,Block.d]

theorem marks_sub (b : Block) : b.M ⊆ slots b.links := by
  intro d hd
  simp only [Block.M,mem_cons,not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact (in_slot b _).2 | exact slots_swap (in_slot b _).2

theorem arm_gap (ho : b.ok vs) (hv : Valid (darts A B C) f)
    (free : ∀ p ∈ b.fresh, clean R f p) (hs : slots b.links ⊆ darts A B C)
    (i : Fin 3) :
    b.a i ∈ darts A B C ∧ b.a i ∉ b.M ∧
      (Gap (turn f b.stars) b.M (b.a i) (b.d i) ∨ Gap (turn f b.stars) b.M (b.d i) (b.a i)) := by
  obtain ⟨na,oa,od,key⟩ := leaf_tag ho i
  have h := in_slot b i
  have ha := hs h.1
  have hd := hs h.2
  refine ⟨ha,na,?_⟩
  have he : b.a i ≠ b.d i := by
    intro e; apply na; rw [e]
    have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases h with rfl | rfl | rfl <;> simp [Block.M]
  have hi : b.u i ∈ b.fresh := (Codes.edge_info ho (show b.a i ∈ b.links by
    have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases h with rfl | rfl | rfl <;> simp [Block.links,Block.a])).2.2
  have k := free _ hi
  have h₁ := (at_clean ha hd k).mpr rfl
  have g := leaf_gap hv ha hd he h₁ (b.M ++ slots b.stars) (b.m,b.u i)
    (fun x hx hx' h => key x h.1 ((at_clean ha hx k).mp hx').symm h.2)
  have off : ∀ z, z ∉ b.M ++ slots b.stars → turn f b.stars z = f z :=
    fun z h => turn_off (fun e => h (mem_append.mpr (.inr e)))
  have sm : b.M ⊆ b.M ++ slots b.stars := fun _ e => mem_append.mpr (.inl e)
  rcases g with g|g
  · exact .inl ((g.rewire (turn_off oa) off).mono sm)
  · exact .inr ((g.rewire (turn_off od) off).mono sm)

def mid (b : Block) := [b.m,b.u 0,b.u 1,b.u 2]
theorem mid_part (b : Block) : mid b ⊆ b.fresh := by
  intro x hx
  change x ∈ mid b ++ [b.r,b.v 0,b.v 1,b.v 2]
  exact mem_append.mpr (.inl hx)

theorem inv_stars (ho : b.ok vs) (P : List Point) (hP : P = mid b ∨ P = b.fresh)
    (hf : ∀ x, (f x).2 ∈ P ↔ x.2 ∈ P) :
    ∀ x, (turn f b.stars x).2 ∈ P ↔ x.2 ∈ P := by
  have hn : ∀ x ∈ [b.r,b.v 0,b.v 1,b.v 2], x ∉ mid b := by
    intro x hx hm
    have nd : (mid b ++ [b.r,b.v 0,b.v 1,b.v 2]).Nodup := (pairwise_append.mp ho.1).1
    exact (pairwise_append.mp nd).2.2 _ hm _ hx rfl
  apply inv_turn (fun d => d.2 ∈ P) hf
  intro d hd
  simp only [Block.stars,star,mem_append,mem_cons,not_mem_nil,or_false] at hd
  rcases hP with rfl|rfl
  · rcases hd with (rfl|rfl|rfl)|(rfl|rfl|rfl)
    all_goals first | (simp [mid]; done) | (apply iff_of_false <;> apply hn <;> simp)
  · rcases hd with (rfl|rfl|rfl)|(rfl|rfl|rfl) <;> simp [Block.fresh]

end Thin

end GridGenus

