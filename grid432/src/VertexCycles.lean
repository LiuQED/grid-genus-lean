import Swap
import LongFaces

namespace GridGenus.Thin
open List
set_option autoImplicit false
variable {A B C : Nat}

/-- Rotate only at the terminal vertex, without traversing the edge. -/
def vert (R : Rotation A B C) (d : Dart) : Dart := (R.next d.1 d.2,d.2)

theorem vertex_valid (R : Rotation A B C) : Valid (darts A B C) (vert R) := by
  have h := (leave_perm R).map Prod.swap
  rw [corners,map_map,map_map] at h
  exact ⟨h.trans (rev_perm A B C),nd_darts ..⟩

theorem vert_iter (R : Rotation A B C) (n : Nat) (p v : Point) :
    Upper.iterate (vert R) n (p,v) =
      (Upper.iterate (fun x => R.next x v) n p,v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Upper.iterate,ih]; rfl

theorem vert_orbit (R : Rotation A B C) {d e : Dart}
    (hd : d ∈ darts A B C) (he : e ∈ darts A B C) :
    orbit (vert R) d e ↔ d.2 = e.2 := by
  obtain ⟨p,v⟩ := d
  obtain ⟨q,w⟩ := e
  constructor
  · rintro ⟨n,h⟩
    rw [vert_iter] at h
    exact (Prod.mk.inj h).2
  · intro eq
    change v = w at eq
    subst w
    obtain ⟨hp,hv,hs⟩ := mem_darts.mp hd
    obtain ⟨hq,_,ht⟩ := mem_darts.mp he
    obtain ⟨n,h⟩ := R.cycle hp hv hs hq ht
    exact ⟨n,by rw [vert_iter,h]⟩

/-- Choose a single incoming x-edge at every grid vertex. -/
private def seed (v : Point) : Dart :=
  ({v with x := if v.x = 0 then 1 else v.x-1},v)

private theorem seed_in (ha : 2 ≤ A) {v : Point} (hv : v ∈ points A B C) :
    seed v ∈ darts A B C := by
  obtain ⟨hx,hy,hz⟩ := mem_points.mp hv
  unfold seed
  apply mem_darts.mpr
  exact ⟨⟨by simp only; split <;> omega,hy,hz⟩,⟨hx,hy,hz⟩,
    Or.inl ⟨by simp only [close]; split <;> omega,rfl,rfl⟩⟩

theorem vertex_cycles (R : Rotation A B C) (ha : 2 ≤ A) (_hb : 2 ≤ B) (_hc : 2 ≤ C) :
    cycles (darts A B C) (vert R) = (points A B C).length := by
  let S := (points A B C).map seed
  have sub : S ⊆ darts A B C := by
    intro d hd
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hd
    exact seed_in ha hv
  have hn : S.Nodup := ndmap (nd_points ..) (fun _ _ _ _ e => congrArg Prod.snd e)
  have hi : ∀ a ∈ S, ∀ b ∈ S, orbit (vert R) a b → a = b := by
    intro a ha' b hb' h
    have eq := (vert_orbit R (sub ha') (sub hb')).mp h
    obtain ⟨v,_,rfl⟩ := mem_map.mp ha'
    obtain ⟨w,_,rfl⟩ := mem_map.mp hb'
    exact congrArg seed eq
  have cover : Covers (darts A B C) (vert R) S := by
    rintro ⟨p,v⟩ hd
    have hv := mem_points.mpr (mem_darts.mp hd).2.1
    exact ⟨seed v,mem_map_of_mem hv,(vert_orbit R (seed_in ha hv) hd).mpr rfl⟩
  rw [cycles_eq (vertex_valid R) sub hn hi cover]
  exact length_map seed

#print axioms vertex_cycles
end GridGenus.Thin
