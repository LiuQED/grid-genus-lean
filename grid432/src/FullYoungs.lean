import PlaneExtension
import Relative02

/-! The public statements below have no additional hypotheses. -/
noncomputable section
open Set Topology
namespace GridGenus.Top
open DiskStar
set_option autoImplicit false

theorem insertLinear : InsertLinear :=
  insertLinear_of_crosscut planeSchoenflies.crosscut

theorem insertRadial : InsertRadial :=
  insertRadial_of_crosscut planeSchoenflies.crosscut

theorem relativeTriangulation : RelativeTriangulation :=
  (relative_iff_linear planeSchoenflies).mpr insertLinear

theorem insertOne : InsertOne :=
  relative_iff_insert.mp relativeTriangulation

theorem fullYoungs : FullYoungsStatement :=
  youngs_of_relative relativeTriangulation

theorem youngsVerified : YoungsStatement := full_iff.mp fullYoungs

theorem classicalYoungs {Y : Type} [TopologicalSpace Y] [T2Space Y] {k : ℕ}
    (hg : Polygon.HasGenus Y k) {A : Set Y} (conn : IsConnected A)
    (input : FiniteGraphImage A ∨ ∃ p, A = {p})
    (min : ClassicalMinimum A k) : Cellular A :=
  fullYoungs hg A conn input min

theorem finiteGraphTriangulation {Y : Type} [TopologicalSpace Y] [T2Space Y] {k : ℕ}
    (hg : Polygon.HasGenus Y k) {A : Set Y} (conn : IsConnected A)
    (fg : FiniteGraphImage A) : Compatible A :=
  relativeTriangulation hg A conn (graph_in_charts hg fg)

theorem classicalYoungsCuts {Y : Type} [TopologicalSpace Y] [T2Space Y] {k : ℕ}
    (hg : Polygon.HasGenus Y k) {A : Set Y} (conn : IsConnected A)
    (fg : FiniteGraphImage A) (min : ClassicalMinimum A k) : Cellular A ∧ DiskCuts A :=
  classical_youngs_compatible hg conn (finiteGraphTriangulation hg conn fg) min

/-- A non-cellular embedding of the connected graph can be replaced by
an embedding of that same graph in a strictly lower standard surface. -/
theorem lowerFiniteGraph {Y : Type} [TopologicalSpace Y] {g : ℕ}
    (hg : Polygon.HasGenus Y g) {A : Set Y} (conn : IsConnected A)
    (fg : FiniteGraphImage A) (bad : ¬ Cellular A) :
    ∃ k, k < g ∧ ∃ f : ↥A → Polygon.Surface k, IsEmbedding f := by
  letI := (Polygon.surface g).1.1
  letI : T2Space Y := (Classical.choice hg).isEmbedding.t2Space
  exact lower_classical hg conn (finiteGraphTriangulation hg conn fg) bad

/-- Direct version on a graph with at least one edge. Neither the input
embedding nor competitors are supplied with charts, cuts or a tiling.
The competitors have exactly the original graph as their domain. -/
theorem youngsEmbedding {D : Type} [Fintype D] [TopologicalSpace D] [DiscreteTopology D]
    {R : D → D → Prop} {rev : D → D} (eqv : Equivalence R) (inv : Function.Involutive rev)
    (fixed : ∀ d, rev d ≠ d) [ConnectedSpace (Skeleton.Space R rev)]
    {Y : Type} [TopologicalSpace Y] {g : ℕ} (hg : Polygon.HasGenus Y g)
    (f : Skeleton.Space R rev → Y) (hf : IsEmbedding f)
    (min : ∀ k, ∀ j : Skeleton.Space R rev → Polygon.Surface k, IsEmbedding j → g ≤ k) :
    ∀ s ∈ (range f)ᶜ, IsOpen (connectedComponentIn (range f)ᶜ s) ∧
      Nonempty ((connectedComponentIn (range f)ᶜ s) ≃ₜ roundDisk) := by
  letI := (Polygon.surface g).1.1
  letI : T2Space Y := (Classical.choice hg).isEmbedding.t2Space
  have fg : FiniteGraphImage (range f) :=
    ⟨D,inferInstance,inferInstance,inferInstance,R,rev,eqv,inv,fixed,f,hf,rfl⟩
  apply classicalYoungs hg (isConnected_range hf.continuous) (Or.inl fg)
  exact minimum_models.mpr (fun k j hj =>
    min k (j ∘ hf.toHomeomorph) (hj.comp hf.toHomeomorph.isEmbedding))

#check lowerFiniteGraph
#check youngsEmbedding
#print axioms lowerFiniteGraph
#print axioms youngsEmbedding
#print axioms Schoenflies.jordan_schoenflies_of_homeomorph
#check DiskStar.planeSchoenflies
#check insertLinear
#check relativeTriangulation
#check polygonClassification
#check fullYoungs
#check classicalYoungs
#check classicalYoungsCuts
#print axioms DiskStar.planeSchoenflies
#print axioms insertLinear
#print axioms insertRadial
#print axioms relativeTriangulation
#print axioms insertOne
#print axioms polygonClassification
#print axioms fullYoungs
#print axioms youngsVerified
#print axioms classicalYoungs
#print axioms finiteGraphTriangulation
#print axioms classicalYoungsCuts

end GridGenus.Top

