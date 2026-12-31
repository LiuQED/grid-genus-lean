import OpenDisk

open Topology
namespace GridGenus.Top.DiskStar
set_option autoImplicit false

abbrev SquareRim := {z : Plane // ‖z‖ = 1}

/-- Ambient Jordan–Schönflies, in the special form extending an
embedding of the boundary of the max-norm unit ball in the plane. -/
def PlaneSchoenflies : Prop :=
  ∀ c : SquareRim → Plane, IsEmbedding c → ∃ e : Plane ≃ₜ Plane, ∀ z, e z.val = c z

end GridGenus.Top.DiskStar
