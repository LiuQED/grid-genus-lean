import Atlas
import Connected

/-!
Point-set properties of an actual target admitting the specified triangular
maps. Compactness and paths only need the indicated continuous surjections.
Second countability uses the disk charts already constructed from gluings.
-/
noncomputable section
namespace GridGenus.Top
open TopologicalSpace
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Tiling
variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
  {p : Pattern X} (t : Tiling p S)

include t in
theorem compact [Fintype X] : CompactSpace S := by
  constructor
  rw [← t.onto.range_eq]
  exact isCompact_range t.cont

include t in
theorem paths [Nonempty X] (hc : ChamberConnected p) : PathConnectedSpace S := by
  letI := p.path_connected hc
  exact t.surjective.pathConnectedSpace t.continuous

variable [Fintype X] [DiscreteTopology X] [T2Space S]

include t in
theorem secondCountable : SecondCountableTopology S := by
  letI := t.compact
  letI := t.atlas
  exact ChartedSpace.secondCountable_of_sigmaCompact Plane S

include t in
theorem chambers_of_preconnected [PreconnectedSpace S] : ChamberConnected p := by
  letI : PreconnectedSpace p.Space := by
    constructor
    rw [← t.homeo.symm.surjective.range_eq]
    exact isPreconnected_range t.homeo.symm.continuous
  exact p.chambers_of_preconnected

include t in
theorem connected_iff [Nonempty X] : ConnectedSpace S ↔ ChamberConnected p := by
  refine ⟨fun _ => t.chambers_of_preconnected, fun hc => ?_⟩
  letI := t.paths hc
  infer_instance

include t in
theorem paths_iff [Nonempty X] : PathConnectedSpace S ↔ ChamberConnected p :=
  ⟨fun _ => t.chambers_of_preconnected, t.paths⟩

end Tiling

#print axioms Tiling.compact
#print axioms Tiling.paths
#print axioms Tiling.secondCountable
#print axioms Tiling.connected_iff
#print axioms Tiling.paths_iff
end GridGenus.Top
end
