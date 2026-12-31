import SurfaceSpace

/-!
Integral two-chains on the given finite triangles. The boundary is a
coefficient function on *actual parametrized edges in the target space*.
We prove cancellation and describe all closed two-chains on this tiling.
No identification with general singular or local homology is used here.
-/
noncomputable section
namespace GridGenus.Top
open Function Set
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Tri

def vertex (i : Fin 3) : Tri :=
  ⟨fun l => if l = i then 1 else 0,
    by intro l; dsimp; split <;> norm_num, by fin_cases i <;> norm_num <;> decide⟩

/-- Ordered faces [1,2], [0,2], [0,1] of the ordered triangle [0,1,2]. -/
def start (i : Fin 3) : Fin 3 := if i = 0 then 1 else 0
def finish (i : Fin 3) : Fin 3 := if i = 2 then 1 else 2

def face (i : Fin 3) : unitInterval → Tri :=
  segment (vertex (start i)) (vertex (finish i))

theorem face_cont (i : Fin 3) : Continuous (face i) := (segment _ _).continuous

theorem face_coord (i : Fin 3) (u : unitInterval) (l : Fin 3) :
    (face i u).val l =
      (1-u.val) * (if l = start i then 1 else 0) +
      u.val * (if l = finish i then 1 else 0) := rfl

theorem face_zero (i : Fin 3) (u : unitInterval) : (face i u).val i = 0 := by
  have h : ∀ i, i ≠ start i ∧ i ≠ finish i := by decide
  simp [face_coord,(h i).1,(h i).2]

def mid : unitInterval := ⟨1/2,by constructor <;> norm_num⟩

theorem midpoint (i l : Fin 3) :
    (face i mid).val l = if l = i then 0 else (1:ℝ)/2 := by
  rw [face_coord]
  fin_cases i <;> fin_cases l <;> norm_num [start,finish,mid] <;> decide
end Tri

variable {X S : Type}

namespace Pattern
variable (p : Pattern X)

def orientation (x : X) : ℤ := if p.sign x then 1 else -1

theorem orientation_wall (i : Fin 3) (x : X) :
    p.orientation (p.wall i x) = - p.orientation x := by
  simp only [orientation,p.opposite]
  cases p.sign x <;> simp

theorem wall_ne (i : Fin 3) (x : X) : p.wall i x ≠ x := by
  intro e
  have h := p.opposite i x
  rw [e] at h
  exact (Bool.not_eq_self _).mp h.symm

theorem tied_mid [Fintype X] (i : Fin 3) (x y : X) :
    p.Tied (Tri.face i Tri.mid) x y ↔ x = y ∨ p.wall i x = y := by
  constructor
  · intro h
    rcases p.normal.mp h with he | ⟨l,hl,he⟩ | ⟨m,hm,_⟩
    · exact .inl he
    · by_cases e : l = i
      · exact .inr (e ▸ he)
      · norm_num [Tri.midpoint,e] at hl
    · rw [Tri.midpoint] at hm
      split at hm <;> norm_num at hm
  · rintro (rfl|rfl)
    · exact .refl
    · exact p.seam (Tri.face_zero _ _) _
end Pattern

namespace Tiling
variable [TopologicalSpace X] [TopologicalSpace S] {p : Pattern X} (t : Tiling p S)

def chamber (x : X) (v : Tri) : S := t.tile (x,v)

theorem chamber_cont (x : X) : Continuous (t.chamber x) :=
  t.cont.comp (continuous_const.prodMk continuous_id)

theorem chamber_embedding [T2Space S] (x : X) : Topology.IsClosedEmbedding (t.chamber x) :=
  (t.chamber_cont x).isClosedEmbedding (fun _ _ e => ((t.seams _ _).mp e).1)

def edge (i : Fin 3) (x : X) : unitInterval → S := t.chamber x ∘ Tri.face i

theorem edge_cont (i : Fin 3) (x : X) : Continuous (t.edge i x) :=
  (t.chamber_cont x).comp (Tri.face_cont i)

theorem edge_wall (i : Fin 3) (x : X) : t.edge i x = t.edge i (p.wall i x) := by
  funext u
  exact (t.seams _ _).mpr ⟨rfl,p.seam (Tri.face_zero i u) x⟩

variable [Fintype X]

theorem edge_eq_iff (i l : Fin 3) (x y : X) :
    t.edge i x = t.edge l y ↔ i = l ∧ (x = y ∨ p.wall i x = y) := by
  constructor
  · intro e
    obtain ⟨a,b⟩ := (t.seams _ _).mp (congrFun e Tri.mid)
    change Tri.face i Tri.mid = Tri.face l Tri.mid at a
    refine ⟨?_,(p.tied_mid i x y).mp b⟩
    by_contra h
    have z := congrArg (fun v : Tri => v.val i) a
    norm_num [Tri.midpoint,h] at z
  · rintro ⟨rfl,rfl|rfl⟩
    · rfl
    · exact t.edge_wall _ _

/-- The coefficient of each parametrized interval in the alternating sum
of the three faces of every tile. Non-edges have coefficient zero. -/
def boundary (c : X → ℤ) (e : unitInterval → S) : ℤ := by
  classical
  exact ∑ i : Fin 3, ∑ x : X, if t.edge i x = e then (-1:ℤ)^i.val * c x else 0

theorem boundary_edge (c : X → ℤ) (i : Fin 3) (x : X) :
    t.boundary c (t.edge i x) = (-1:ℤ)^i.val * (c x + c (p.wall i x)) := by
  classical
  unfold boundary
  rw [Finset.sum_eq_single i]
  · rw [← Finset.sum_filter]
    have pair : Finset.univ.filter (fun y => t.edge i y = t.edge i x) = {x,p.wall i x} := by
      ext y
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
      rw [eq_comm,t.edge_eq_iff]
      simp [eq_comm]
    rw [pair,Finset.sum_insert (by simp [(p.wall_ne i x).symm]),Finset.sum_singleton,mul_add]
  · intro l _ hl
    exact Finset.sum_eq_zero (fun y _ => if_neg (fun e => hl ((t.edge_eq_iff _ _ _ _).mp e).1))
  · simp

theorem cycle_iff (c : X → ℤ) :
    t.boundary c = 0 ↔ ∀ i x, c (p.wall i x) = -c x := by
  constructor
  · intro h i x
    have hb := congrFun h (t.edge i x)
    rw [t.boundary_edge,Pi.zero_apply] at hb
    have hsum := (mul_eq_zero.mp hb).resolve_left (pow_ne_zero _ (by norm_num))
    omega
  · intro h
    funext e
    by_cases he : ∃ i x, t.edge i x = e
    · obtain ⟨i,x,rfl⟩ := he
      simp [t.boundary_edge,h]
    · exact Finset.sum_eq_zero fun i _ =>
        Finset.sum_eq_zero fun x _ => if_neg (fun eq => he ⟨i,x,eq⟩)

theorem boundary_orientation : t.boundary p.orientation = 0 :=
  (t.cycle_iff p.orientation).mpr p.orientation_wall

/-- The chosen sign vector generates exactly the closed integral two-chains
supported on the given finite connected family of triangles. -/
theorem generator [Nonempty X] (hc : ChamberConnected p) (c : X → ℤ) :
    t.boundary c = 0 ↔ ∃! a : ℤ, ∀ x, c x = a * p.orientation x := by
  obtain ⟨x⟩ := ‹Nonempty X›
  constructor
  · intro h
    let a := if p.sign x then c x else -c x
    have h₀ : c x = a * p.orientation x := by
      cases hx : p.sign x <;> simp [a,Pattern.orientation,hx]
    have h₁ : ∀ y, c y = a * p.orientation y := by
      apply hc (fun y => c y = a * p.orientation y) ⟨x,h₀⟩
      intro i y hy
      rw [(t.cycle_iff c).mp h i y,hy,p.orientation_wall,mul_neg]
    refine ⟨a,h₁,?_⟩
    intro b hb
    have eq := (hb x).symm.trans h₀
    cases hx : p.sign x <;> simpa [Pattern.orientation,hx] using eq
  · rintro ⟨a,h,_⟩
    apply (t.cycle_iff c).mpr
    intro i y
    rw [h,h,p.orientation_wall,mul_neg]

end Tiling

#print axioms Tiling.chamber_embedding
#print axioms Tiling.edge_eq_iff
#print axioms Tiling.boundary_edge
#print axioms Tiling.boundary_orientation
#print axioms Tiling.generator
end GridGenus.Top
end
