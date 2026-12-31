import YoungsCuts
/-!
Euler comparison independent of the shape of the designated graph.
A dart is just a label with the specified reversal. For an orientable
connected map without fixed reversal slots, the deficit equals twice
the genus. We use integer subtraction, never truncated subtraction.
-/
namespace GridGenus.Top
open List GridGenus.Thin GridGenus.Surface
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {L K es : List Dart} {f : Dart → Dart} {g k : Nat}

noncomputable def eulerDeficit (L : List Dart) (f : Dart → Dart) : Int :=
  2 + (↑(L.length / 2) : Int) - ↑(cycles L f) - ↑(cycles L (facePerm f))

theorem euler_value :
    eulerDeficit L f = 2*(g:Int) ↔
    2*g + cycles L f + cycles L (facePerm f) = 2 + L.length / 2 := by
  unfold eulerDeficit
  omega

/-- This arithmetic step allows additional vertex orbits. -/
theorem euler_from_faces (hv : Valid L f) (hs : K ⊆ L) (hn : K.Nodup)
    (he : L = K ++ slots es)
    (gain : cycles L (facePerm f) + extra L K f + 2 ≤
      cycles K (facePerm (rtr K f)) + es.length) :
    eulerDeficit K (rtr K f) + 2 ≤ eulerDeficit L f := by
  have len : L.length = K.length + 2*es.length := by rw [he,length_append,slots_length]
  have vert := cycles_return hv hs hn
  unfold eulerDeficit
  omega

theorem euler_strict_dual (hv : Valid L f) (hs : K ⊆ L) (hn : K.Nodup)
    (rev : ∀ d ∈ K, d.swap ∈ K) (he : L = K ++ slots es)
    (hit : ∀ x ∈ L, ∃ y ∈ K, orbit f x y)
    (cyc : DualCycle (facePerm f) es) :
    eulerDeficit K (rtr K f) + 2 ≤ eulerDeficit L f := by
  apply euler_from_faces hv hs hn he
  rw [no_extra hv hs hn hit, Nat.add_zero]
  exact strict_faces_dual hv hs hn rev he hit cyc

theorem euler_strict (hv : Valid L f) (hs : K ⊆ L) (hn : K.Nodup)
    (rev : ∀ d ∈ K, d.swap ∈ K) (he : L = K ++ slots es)
    (hit : ∀ x ∈ L, ∃ y ∈ K, orbit f x y)
    (same : ∃ e ∈ es, orbit (facePerm f) e e.swap) :
    eulerDeficit K (rtr K f) + 2 ≤ eulerDeficit L f :=
  euler_strict_dual hv hs hn rev he hit (dual_loop same)

theorem genus_strict (hv : Valid L f) (hs : K ⊆ L) (hn : K.Nodup)
    (rev : ∀ d ∈ K, d.swap ∈ K) (he : L = K ++ slots es)
    (hit : ∀ x ∈ L, ∃ y ∈ K, orbit f x y)
    (same : ∃ e ∈ es, orbit (facePerm f) e e.swap)
    (ambient : 2*g + cycles L f + cycles L (facePerm f) = 2 + L.length / 2)
    (submap : 2*k + cycles K (rtr K f) + cycles K (facePerm (rtr K f)) = 2 + K.length / 2) :
    k < g := by
  have gain := euler_strict hv hs hn rev he hit same
  rw [euler_value.mpr submap, euler_value.mpr ambient] at gain
  omega

theorem min_dual_forest (hv : Valid L f) (hs : K ⊆ L) (hn : K.Nodup)
    (rev : ∀ d ∈ K, d.swap ∈ K) (he : L = K ++ slots es)
    (hit : ∀ x ∈ L, ∃ y ∈ K, orbit f x y)
    (minimal : eulerDeficit L f ≤ eulerDeficit K (rtr K f)) :
    ¬ DualCycle (facePerm f) es := by
  intro cyc
  have h := euler_strict_dual hv hs hn rev he hit cyc
  omega

theorem min_cuts_empty (hv : Valid L f) (hs : K ⊆ L) (hn : K.Nodup)
    (rev : ∀ d ∈ K, d.swap ∈ K) (he : L = K ++ slots es)
    (hit : ∀ x ∈ L, ∃ y ∈ K, orbit f x y)
    (minimal : eulerDeficit L f ≤ eulerDeficit K (rtr K f))
    (cuts : ∀ e ∈ es, orbit (facePerm f) e e.swap) : es = [] := by
  by_cases ne : es = []
  · exact ne
  · obtain ⟨d,hd⟩ := exists_mem_of_ne_nil es ne
    exact False.elim (min_dual_forest hv hs hn rev he hit minimal (dual_loop ⟨d,hd,cuts d hd⟩))

end GridGenus.Top

