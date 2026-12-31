import Flag
import Quilt
/-!
Path connectedness of a signed triangle quotient is detected by chamber
connectivity. The forward direction uses actual affine paths in the triangle.
The converse uses clopen saturated unions of chambers.
-/
noncomputable section
namespace GridGenus.Top
open Set Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Tri

def segment (u v : Tri) : Path u v where
  toFun t := ⟨fun i => (1-t.val) * u.val i + t.val * v.val i, by
    constructor
    · intro i
      exact add_nonneg
        (mul_nonneg (sub_nonneg.mpr (unitInterval.le_one t)) (nn u i))
        (mul_nonneg (unitInterval.nonneg t) (nn v i))
    · change (1-t.val)*u.val 0 + t.val*v.val 0 +
        ((1-t.val)*u.val 1 + t.val*v.val 1) + ((1-t.val)*u.val 2 + t.val*v.val 2) = 1
      calc
        _ = (1-t.val)*(u.val 0+u.val 1+u.val 2) + t.val*(v.val 0+v.val 1+v.val 2) := by ring
        _ = 1 := by rw [u.property.2,v.property.2];ring⟩
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro i
    exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  source' := by apply Subtype.ext;funext i;simp
  target' := by apply Subtype.ext;funext i;simp

instance pathConnected : PathConnectedSpace Tri where
  nonempty := ⟨⟨fun _ => 1/3,fun _ => by norm_num, by norm_num⟩⟩
  joined u v := ⟨segment u v⟩
end Tri

namespace Pattern
variable {X : Type} (p : Pattern X) [TopologicalSpace X]

theorem in_chamber (x : X) (u v : Tri) :
    Joined (p.proj (x,u)) (p.proj (x,v)) := by
  have h : Continuous (fun t : Tri => p.proj (x,t)) :=
    p.quotient.continuous.comp (continuous_const.prodMk continuous_id)
  exact ⟨(Tri.segment u v).map h⟩

theorem path_connected [Nonempty X] (hc : ChamberConnected p) :
    PathConnectedSpace p.Space := by
  constructor
  · obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨t⟩ := (inferInstance : Nonempty Tri)
    exact ⟨p.proj (x,t)⟩
  · intro a b
    obtain ⟨⟨x,u⟩,rfl⟩ := p.onto a
    obtain ⟨⟨y,v⟩,rfl⟩ := p.onto b
    let P := fun z : X => ∀ t : Tri, Joined (p.proj (x,u)) (p.proj (z,t))
    have base : ∃ z, P z := ⟨x, fun t => p.in_chamber x u t⟩
    have prop : ∀ l z, P z → P (p.wall l z) := by
      intro l z hz t
      obtain ⟨s,hs,_,_⟩ := Tri.mk l 1 0 le_rfl le_rfl zero_le_one
      have zero : s.val l = 0 := hs.trans (sub_self _)
      have eq : p.proj (z,s) = p.proj (p.wall l z,s) :=
        p.proj_eq.mpr ⟨rfl,p.seam zero z⟩
      have join := hz s
      rw [eq] at join
      exact join.trans (p.in_chamber _ s t)
    exact hc P base prop y v

/-- A wall-invariant predicate on the discrete family descends to a clopen set.
    No compactness or finiteness assumption on the family is needed. -/
theorem chambers_of_preconnected [DiscreteTopology X] [PreconnectedSpace p.Space] :
    ChamberConnected p := by
  rintro P ⟨a,ha⟩ stable
  let S : Set p.Space := {z | ∃ t : X × Tri, p.proj t = z ∧ P t.1}
  have pull : p.proj ⁻¹' S = Prod.fst ⁻¹' {x | P x} := by
    ext t
    constructor
    · rintro ⟨s,e,h⟩
      have tie := (p.proj_eq.mp e).2
      change P t.1
      generalize t.1 = y at tie ⊢
      induction tie with
      | refl => exact h
      | tail _ edge ih =>
        obtain ⟨l,_,rfl⟩ := edge
        exact stable l _ ih
    · intro h
      exact ⟨t,rfl,h⟩
  have hc : IsClopen (p.proj ⁻¹' S) := by
    rw [pull]
    exact (isClopen_discrete _).preimage continuous_fst
  have openClosed : IsClopen S :=
    ⟨p.quotient.isClosed_preimage.mp hc.1,p.quotient.isOpen_preimage.mp hc.2⟩
  obtain ⟨u⟩ := (inferInstance : Nonempty Tri)
  have eq : S = univ := openClosed.eq_univ ⟨p.proj (a,u),(a,u),rfl,ha⟩
  intro x
  have h : (x,u) ∈ p.proj ⁻¹' S := by rw [eq];simp
  rw [pull] at h
  exact h

theorem connected_iff [DiscreteTopology X] [Nonempty X] :
    ConnectedSpace p.Space ↔ ChamberConnected p := by
  constructor
  · intro h
    exact p.chambers_of_preconnected
  · intro h
    letI := p.path_connected h
    infer_instance

theorem path_connected_iff [DiscreteTopology X] [Nonempty X] :
    PathConnectedSpace p.Space ↔ ChamberConnected p := by
  constructor
  · intro h
    exact p.chambers_of_preconnected
  · exact p.path_connected
end Pattern

#print axioms Tri.pathConnected
#print axioms Pattern.path_connected
#print axioms Pattern.connected_iff
#print axioms Pattern.path_connected_iff
end GridGenus.Top
end
