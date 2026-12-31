import Quilt
import Polar

noncomputable section
open Set Topology Function
namespace GridGenus.Top
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Pattern
variable {X : Type} (p : Pattern X) {i : Fin 3} {x y z : X} {v : Tri}

/-- The side through which a positively ordered fan leaves this triangle. -/
def exitSide (i : Fin 3) (x : X) := if p.sign x then j i else k i
def entrySide (i : Fin 3) (x : X) := if p.sign x then k i else j i

theorem walk : p.wall (p.exitSide i x) x = p.step i x := by
  simp only [exitSide, step]
  split <;> rfl

theorem across : p.entrySide i (p.step i x) = p.exitSide i x := by
  simp [entrySide,exitSide,p.sign_step]
  cases p.sign x <;> rfl

theorem before : p.exitSide i (p.wall (p.entrySide i x) x) = p.entrySide i x := by
  simp [entrySide,exitSide,p.opposite]
  cases p.sign x <;> rfl

theorem different : p.exitSide i x ≠ i ∧ p.entrySide i x ≠ i := by
  obtain ⟨a,b,_⟩ := distinct3 i
  simp [exitSide, entrySide]
  split <;> simp [a,b]

theorem three (l : Fin 3) : l = i ∨ l = p.exitSide i x ∨ l = p.entrySide i x := by
  unfold exitSide entrySide
  split
  · exact cases3 i l
  · exact (cases3 i l).imp_right Or.symm

def rad (i : Fin 3) (v : Tri) := 1 - v.val i
def turnCoord (i : Fin 3) (x : X) (v : Tri) := v.val (p.entrySide i x)

theorem span (i : Fin 3) (x : X) (v : Tri) :
    v.val (p.exitSide i x) + p.turnCoord i x v = rad i v := by
  unfold turnCoord exitSide entrySide rad
  split <;> linarith [Tri.sum v i]

theorem angle (i : Fin 3) (x : X) (v : Tri) :
    0 ≤ p.turnCoord i x v ∧ p.turnCoord i x v ≤ rad i v := by
  exact ⟨Tri.nn v _,by linarith [p.span i x v,Tri.nn v (p.exitSide i x)]⟩

theorem locate {w : Tri} (hr : rad i v = rad i w)
    (ht : p.turnCoord i x v = p.turnCoord i x w) : v = w := by
  apply Subtype.ext
  funext l
  rcases p.three (i := i) (x := x) l with rfl|rfl|rfl
  · unfold rad at hr
    linarith
  · linarith [p.span i x v,p.span i x w]
  · exact ht

theorem step_tied (h : p.turnCoord i x v = rad i v) :
    p.Tied v x (p.step i x) := by
  rw [← p.walk]
  exact p.seam (by linarith [p.span i x v]) x

theorem end_coord (h : p.turnCoord i x v = rad i v) :
    p.turnCoord i (p.step i x) v = 0 := by
  unfold turnCoord
  rw [p.across]
  linarith [p.span i x v]

theorem realize (i : Fin 3) (x : X) {r t : ℝ} (hr : r ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ r) :
    ∃ v, rad i v = r ∧ p.turnCoord i x v = t := by
  unfold turnCoord entrySide rad
  by_cases h : p.sign x = true
  · obtain ⟨v,hi,_,hk⟩ := Tri.mk i r t hr ht ht'
    exact ⟨v,by rw [hi];ring,by rw [if_pos h,hk]⟩
  · obtain ⟨v,hi,hj,_⟩ := Tri.mk i r (r-t) hr (sub_nonneg.mpr ht') (by linarith)
    exact ⟨v,by rw [hi];ring,by rw [if_neg h,hj];ring⟩

end Pattern


namespace Numbering
open Pattern
variable {X : Type} {p : Pattern X} {i : Fin 3} {a x y : X} {v w : Tri}
variable (N : Numbering p i a)

def plot (u : X × Tri) : ℝ × ℝ :=
  ray N.n (N.id u.1) (rad i u.2) (p.turnCoord i u.1 u.2)

theorem plot_cont [TopologicalSpace X] [DiscreteTopology X] : Continuous N.plot := by
  apply continuous_prod_of_discrete_left.mpr
  intro b
  exact (ray_cont N.n (N.id b)).comp
    ((continuous_const.sub (Tri.coord i)).prodMk (Tri.coord (p.entrySide i b)))

theorem plot_norm (u : X × Tri) : ‖N.plot u‖ = rad i u.2 :=
  ray_norm N.pos _ (sub_nonneg.mpr (Tri.bound u.2 i))
    (p.angle i u.1 u.2).1 (p.angle i u.1 u.2).2

theorem plot_onto (z : ℝ × ℝ) (hz : ‖z‖ ≤ 1) :
    ∃ u : X × Tri, p.link i a u.1 ∧ N.plot u = z := by
  obtain ⟨d,hd,t,ht,ht',he⟩ := ray_cover N.pos z
  obtain ⟨x,hx,hid⟩ := N.onto d hd
  obtain ⟨v,hr,hv⟩ := p.realize i x hz ht ht'
  refine ⟨(x,v),hx,?_⟩
  change ray N.n (N.id x) (rad i v) (p.turnCoord i x v) = z
  rwa [hr,hv,hid]

theorem plot_step (hx : p.link i a x) (hr : 0 < rad i v)
    (ht : p.turnCoord i x v = rad i v) : N.plot (x,v) = N.plot (p.step i x,v) :=
  (ray_eq N.pos (N.lt x) (N.lt (p.step i x)) hr (p.angle i x v).1 (p.angle i x v).2
    (p.angle i (p.step i x) v).1 (p.angle i (p.step i x) v).2).mpr
    (.inr (.inl ⟨ht,p.end_coord ht,(N.advance x hx).symm⟩))

theorem plot_respects [Fintype X] (hx : p.link i a x) (hv : 0 < v.val i) (h : p.Tied v x y) :
    N.plot (x,v) = N.plot (y,v) := by
  by_cases hr : rad i v = 0
  · have h0 (s : X) : N.plot (s,v) = 0 :=
      norm_eq_zero.mp ((N.plot_norm (s,v)).trans hr)
    rw [h0,h0]
  have hp : 0 < rad i v := lt_of_le_of_ne (sub_nonneg.mpr (Tri.bound v i)) (Ne.symm hr)
  induction h with
  | refl => rfl
  | @tail z b path edge ih =>
    obtain ⟨l,hl,rfl⟩ := edge
    have hz := p.link_trans hx (p.link_at path hv)
    apply ih.trans
    rcases p.three (i := i) (x := z) l with rfl|rfl|rfl
    · exact (hv.ne' hl).elim
    · rw [p.walk]
      exact N.plot_step hz hp (by linarith [p.span i z v])
    · symm
      have hz' := p.link_trans hz (p.link_wall (p.different (i := i) (x := z)).2 z)
      have step : p.step i (p.wall (p.entrySide i z) z) = z := by
        rw [← p.walk,p.before,p.flip]
      have h1 := p.span i (p.wall (p.entrySide i z) z) v
      rw [p.before,hl,zero_add] at h1
      exact (N.plot_step hz' hp h1).trans (congrArg (fun b => N.plot (b,v)) step)

end Numbering


namespace Numbering
open Pattern
variable {X : Type} {p : Pattern X} {i : Fin 3} {a x y : X} {v w : Tri}
variable (N : Numbering p i a)

theorem proj_step (hx : p.link i a x) (hy : p.link i a y) (hr : rad i v = rad i w)
    (h : p.turnCoord i x v = rad i v ∧ p.turnCoord i y w = 0 ∧
      (N.id x + 1) % N.n = N.id y) : p.proj (x,v) = p.proj (y,w) := by
  obtain ⟨ht,hu,he⟩ := h
  obtain rfl := (N.successor_iff hx hy).mp he.symm
  obtain rfl := p.locate hr ((p.end_coord ht).trans hu.symm)
  exact p.proj_eq.mpr ⟨rfl,p.step_tied ht⟩

theorem plot_inj [Fintype X] (hx : p.link i a x) (hy : p.link i a y)
    (he : N.plot (x,v) = N.plot (y,w)) : p.proj (x,v) = p.proj (y,w) := by
  have hr : rad i v = rad i w := by
    simpa only [N.plot_norm] using congrArg norm he
  by_cases h0 : rad i v = 0
  · have hv : v.val i = 1 := sub_eq_zero.mp h0 |>.symm
    obtain ⟨a₁,a₂⟩ := p.angle i x v
    obtain ⟨b₁,b₂⟩ := p.angle i x w
    obtain rfl := p.locate (x:=x) hr (by linarith)
    exact p.proj_eq.mpr ⟨rfl,p.tied_corner hv (p.link_trans (p.link_symm hx) hy)⟩
  have hp : 0 < rad i v := lt_of_le_of_ne (sub_nonneg.mpr (Tri.bound v i)) (Ne.symm h0)
  change ray _ _ (rad i v) _ = ray _ _ (rad i w) _ at he
  rw [← hr] at he
  rcases (ray_eq N.pos (N.lt x) (N.lt y) hp (p.angle i x v).1 (p.angle i x v).2
    (p.angle i y w).1 ((p.angle i y w).2.trans_eq hr.symm)).mp he with h|h|h
  · obtain rfl := N.inj x hx y hy h.1
    obtain rfl := p.locate hr h.2
    rfl
  · exact N.proj_step hx hy hr h
  · exact (N.proj_step hy hx hr.symm ⟨h.1.trans hr,h.2⟩).symm

theorem interior_eq [Fintype X] (hx : p.link i a x) (hy : p.link i a y)
    (hv : 0 < v.val i) : p.proj (x,v) = p.proj (y,w) ↔ N.plot (x,v) = N.plot (y,w) := by
  refine ⟨fun he => ?_,N.plot_inj hx hy⟩
  obtain ⟨h,g⟩ := p.proj_eq.mp he
  change v = w at h
  subst w
  exact N.plot_respects hx hv g

end Numbering

end GridGenus.Top

