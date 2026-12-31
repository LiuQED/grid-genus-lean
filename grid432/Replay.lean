import Lean.Replay
open Lean

/-- Walk the *replayed* kernel declarations, including values of
opaque definitions. This check does not use the exported axiom cache. -/
def checkDependencies (env : Kernel.Environment) (roots : List Name)
    (mustUse : List Name) : IO Unit := do
  let mut todo := roots
  let mut seen : Std.HashSet Name := {}
  let mut axs : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n
      | throw <| IO.userError s!"Missing dependency {n}"
    if let .axiomInfo _ := ci then
      unless [`Classical.choice, `propext, `Quot.sound].contains n do
        throw <| IO.userError s!"Unexpected transitive axiom {n}"
      axs := axs.insert n
    for u in ci.getUsedConstantsAsSet do
      if !seen.contains u then todo := u :: todo
  for name in mustUse do
    unless seen.contains name do
      throw <| IO.userError s!"Missing proof dependency {name}"
    IO.println s!"REACHED {name}"
  IO.println s!"DEPENDENCY PASS  roots={roots.length}  constants={seen.size}  axioms={axs.toList}"

/-! Recheck all newly declared constants against the imported Mathlib dependencies, independent of the
    elaborator sessions that produced the object files. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Init},
    {module := `Std},
    {module := `Mathlib.Algebra.BigOperators.Group.Finset.Piecewise},
    {module := `Mathlib.Analysis.Convex.PathConnected},
    {module := `Mathlib.Analysis.Convex.Topology},
    {module := `Mathlib.Analysis.InnerProductSpace.PiL2},
    {module := `Mathlib.Analysis.Normed.Affine.AddTorsor},
    {module := `Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle},
    {module := `Mathlib.Combinatorics.Graph.Delete},
    {module := `Mathlib.Combinatorics.Graph.Maps},
    {module := `Mathlib.Combinatorics.Graph.Subgraph},
    {module := `Mathlib.Data.List.Basic},
    {module := `Mathlib.Data.Set.Card},
    {module := `Mathlib.Data.Set.Finite.Basic},
    {module := `Mathlib.Data.ZMod.Basic},
    {module := `Mathlib.Geometry.Euclidean.Inversion.Basic},
    {module := `Mathlib.Geometry.Manifold.ChartedSpace},
    {module := `Mathlib.GroupTheory.Perm.Cycle.Type},
    {module := `Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional},
    {module := `Mathlib.LinearAlgebra.Dimension.Constructions},
    {module := `Mathlib.LinearAlgebra.Dual.Lemmas},
    {module := `Mathlib.LinearAlgebra.FiniteDimensional.Lemmas},
    {module := `Mathlib.Tactic.Abel},
    {module := `Mathlib.Tactic.FieldSimp},
    {module := `Mathlib.Tactic.FinCases},
    {module := `Mathlib.Tactic.Linarith},
    {module := `Mathlib.Tactic.Positivity},
    {module := `Mathlib.Tactic.Ring},
    {module := `Mathlib.Topology.Connected.LocallyConnected},
    {module := `Mathlib.Topology.Homeomorph.Lemmas},
    {module := `Mathlib.Topology.Homotopy.Basic},
    {module := `Mathlib.Topology.Maps.Basic},
    {module := `Mathlib.Topology.MetricSpace.Thickening},
    {module := `Mathlib.Topology.Order.Bornology},
    {module := `Mathlib.Topology.Order.ProjIcc},
    {module := `Mathlib.Topology.Path},
    {module := `Mathlib.Topology.Separation.Connected},
    {module := `Mathlib.Topology.UnitInterval}] {} (trustLevel := 0)
  let all ← importModules #[{module := `MinimumEmbedding}] {} (trustLevel := 0)
  let mut verified := base
  let mut roots : List Name := []
  let mut n := 0
  let mut num := 0
  let mut thms := 0
  let mut skip := 0
  for name in all.header.moduleNames, data in all.header.moduleData do
    if base.header.moduleNames.contains name then continue
    let mut fresh : Std.HashMap Name ConstantInfo := {}
    for info in data.constants do
      if info.isUnsafe || info.isPartial then
        IO.println s!"Compiler support {name}  {info.name}"
        skip := skip + 1
        continue
      if verified.constants.contains info.name then continue
      match info with
      | .axiomInfo _ => throw <| IO.userError s!"Additional axiom {info.name}"
      | .thmInfo _ => thms := thms+1
      | _ => pure ()
      roots := info.name :: roots
      fresh := fresh.insert info.name info
    -- A fresh elaborator index for each module avoids collisions of private
    -- names after normalization. Only the verified kernel state is carried on.
    verified := Environment.ofKernelEnv (← verified.replay fresh).toKernelEnv
    for (decl, _) in fresh do
      unless (verified.toKernelEnv.find? decl).isSome do throw <| IO.userError s!"Missing replay result {decl}"
    n := n + 1
    num := num + fresh.size
    IO.println s!"Replay {name}  {fresh.size}"
    (← IO.getStdout).flush
  let target := `GridGenus.Top.MillichapSalinas.conjecture_one
  unless (verified.toKernelEnv.find? target).isSome do throw <| IO.userError "Missing final theorem"
  for name in [`GridGenus.Top.MillichapSalinas.continuous_embedding,
      `GridGenus.Top.MillichapSalinas.sharp,
      `GridGenus.Top.MillichapSalinas.optimal,
      `GridGenus.Top.fullYoungs,
      `GridGenus.Top.Suppression.branch,
      `GridGenus.Top.Suppression.chain,
      `GridGenus.Top.Suppression.Chain.faces,
      `GridGenus.Top.Suppression.Chain.counts,
      `GridGenus.Top.Suppression.suppress_counts,
      `GridGenus.Top.Suppression.suppress_deficit,
      `GridGenus.Top.Suppression.restriction_le,
      `GridGenus.Top.Suppression.recover,
      `GridGenus.Top.Suppression.recover_embedding,
      `GridGenus.Top.grid_lower,
      `GridGenus.Top.grid_attained,
      `GridGenus.Top.grid_least,
      `GridGenus.Top.grid_minimum_cellular,
      `GridGenus.Top.grid_end_to_end,
      `GridGenus.Top.MillichapSalinas.evaluate,
      `GridGenus.Top.MillichapSalinas.least,
      `GridGenus.Top.MillichapSalinas.one_even,
      `GridGenus.Top.MillichapSalinas.two_even,
      `GridGenus.Top.MillichapSalinas.three_even,
      `GridGenus.Top.MillichapSalinas.conjecture_one,
      `GridGenus.Top.MillichapSalinas.axes,
      `GridGenus.Top.MillichapSalinas.all_orders,
      `Schoenflies.jordan_schoenflies_of_homeomorph,
      `GridGenus.Top.DiskStar.planeSchoenflies, `GridGenus.Top.insertLinear,
      `GridGenus.Top.insertRadial, `GridGenus.Top.relativeTriangulation,
      `GridGenus.Top.insertOne, `GridGenus.Top.youngsVerified, `GridGenus.Top.classicalYoungs,
      `GridGenus.Top.finiteGraphTriangulation, `GridGenus.Top.classicalYoungsCuts,
      `GridGenus.Top.lowerFiniteGraph, `GridGenus.Top.youngsEmbedding,
      `GridGenus.Top.grid_continuous, `GridGenus.Top.Code.youngs_connected, `GridGenus.Top.Ribbon.classification,
      `GridGenus.Top.GeometryBridge.correspondence, `GridGenus.Top.GeometryBridge.youngs,
      `GridGenus.Top.Periods.euler_periods,
      `GridGenus.Top.Tiling.deficit_invariant,
      `GridGenus.Top.Polygon.polygon_euler,
      `GridGenus.Top.Polygon.classified_iff,
      `GridGenus.Top.Polygon.HasGenus.euler,
      `GridGenus.Top.Polygon.euler_genus_iff,
      `GridGenus.Top.Polygon.roundSphere_iff,
      `GridGenus.Top.OrientableSurface.rank_even,
      `GridGenus.Top.period_euler,
      `GridGenus.Top.Polygon.HasGenus.period,
      `GridGenus.Top.dual_component_iff,
      `GridGenus.Top.Patch.absorb_disk,
      `GridGenus.Top.forest_cellular,
      `GridGenus.Top.cut_to_disks,
      `GridGenus.Top.minimum_ordered,
      `GridGenus.Top.Radial.StarDisk.collapse,
      `GridGenus.Top.Collapse.push_cuts,
      `GridGenus.Top.youngs_tiled,
      `GridGenus.Top.cuts_subcomplex,
      `GridGenus.Top.youngs_subcomplex,
      `GridGenus.Top.youngs_period,
      `GridGenus.Top.grid_presented_min,
      `GridGenus.Top.GeometryBridge.youngs_marked,
      `GridGenus.Top.Charts.chart_subdivision,
      `GridGenus.Top.graph_in_charts,
      `GridGenus.Top.finite_youngs,
      `GridGenus.Top.finite_sphere,
      `GridGenus.Top.lower_embedding,
      `GridGenus.Top.minimum_iff,
      `GridGenus.Top.relative_cuts,
      `GridGenus.Top.youngs_reduction,
      `GridGenus.Top.Puncture.youngs_singleton,
      `GridGenus.Top.DiskCuts.one_disk,
      `GridGenus.Top.full_iff,
      `GridGenus.Top.full_reduction,
      `GridGenus.Top.Schema.rim_shift,
      `GridGenus.Top.Schema.rim_four,
      `GridGenus.Top.Schema.disk_cut,
      `GridGenus.Top.Schema.fold_disk,
      `GridGenus.Top.Schema.Cut.presents,
      `GridGenus.Top.Schema.Presents.exchange,
      `GridGenus.Top.Schema.Moves.realize,
      `GridGenus.Top.Schema.normalize,
      `GridGenus.Top.Schema.merge_faces,
      `GridGenus.Top.Schema.Chamber.present,
      `GridGenus.Top.Schema.quotient_of_word,
      `GridGenus.Top.Schema.genus_of_normal,
      `GridGenus.Top.Tiling.exists_genus,
      `GridGenus.Top.polygonClassification,
      `GridGenus.Top.OrientableSurface.standard_genus,
      `GridGenus.Top.OrientableSurface.homeo_iff,
      `GridGenus.Top.classical_minimum_iff,
      `GridGenus.Top.classical_youngs_compatible,
      `GridGenus.Top.youngs_of_relative,
      `GridGenus.Top.finite_pinch,
      `GridGenus.Top.Schema.Frame.chart_descend,
      `GridGenus.Top.Schema.Frame.Filling.realize,
      `GridGenus.Top.Schema.Frame.Filling.compatible,
      `GridGenus.Top.Compatible.filling,
      `GridGenus.Top.compatible_iff_filled,
      `GridGenus.Top.classical_youngs_filled,
      `GridGenus.Top.ArcNetwork.induct_connected,
      `GridGenus.Top.Insertion.extend,
      `GridGenus.Top.relative_iff_insert,
      `GridGenus.Top.youngs_of_insert,
      `GridGenus.Top.ArcNetwork.local_star_at,
      `GridGenus.Top.LocalStar.first_exit,
      `GridGenus.Top.FirstExit.smaller_disk,
      `GridGenus.Top.ArcNetwork.straight_chart,
      `GridGenus.Top.DiskStar.straighten_of_add,
      `GridGenus.Top.DiskStar.angle_sector,
      `GridGenus.Top.DiskStar.sector_extend,
      `GridGenus.Top.DiskStar.double_cover,
      `GridGenus.Top.DiskStar.DoubleDisk.lift,
      `GridGenus.Top.DiskStar.odd_extension,
      `GridGenus.Top.DiskStar.DiskCrosscut.triangle,
      `GridGenus.Top.DiskStar.DiskCrosscut.slit,
      `GridGenus.Top.DiskStar.DiskCrosscut.stars,
      `GridGenus.Top.relative_from_crosscuts,
      `GridGenus.Top.youngs_from_crosscuts,
      `GridGenus.Top.DiskStar.fixed_disk_onto,
      `GridGenus.Top.DiskStar.endpoints_move,
      `GridGenus.Top.DiskStar.half_glue,
      `GridGenus.Top.DiskStar.PlaneSchoenflies.crosscut,
      `GridGenus.Top.relative_iff_radial,
      `GridGenus.Top.youngs_from_schoenflies,
      `GridGenus.Top.Oscillation.obstruction,
      `GridGenus.Top.OrientableSurface.unique_genus,
      `GridGenus.Top.lower_classical,
      `GridGenus.Top.minimum_models,
      `GridGenus.Top.classical_youngs_models,
      `GridGenus.Top.ArcNetwork.chop,
      `GridGenus.Top.LocallyRadial.cover,
      `GridGenus.Top.RadialChart.on_spoke,
      `GridGenus.Top.linearize_arc,
      `GridGenus.Top.LinearCover.chart_piece,
      `GridGenus.Top.ArcNetwork.linear_cover,
      `GridGenus.Top.FiniteGraphImage.linear_cover,
      `GridGenus.Top.relative_iff_linear,
      `GridGenus.Top.youngs_from_linear] do
    unless (verified.toKernelEnv.find? name).isSome do throw <| IO.userError s!"Missing {name}"
    IO.println s!"KERNEL REPLAY PASS  {name}"
  IO.println "Checking Conjecture 1"
  checkDependencies verified.toKernelEnv [target]
    [`Schoenflies.jordan_schoenflies_of_homeomorph,
     `GridGenus.Top.DiskStar.planeSchoenflies,
     `GridGenus.Top.insertLinear,
     `GridGenus.Top.relativeTriangulation,
     `GridGenus.Top.finiteGraphTriangulation,
     `GridGenus.Top.Tiling.exists_genus,
     `GridGenus.Top.Polygon.HasGenus.euler,
     `GridGenus.Top.Polygon.euler_genus_iff,
     `GridGenus.Top.upper_continuous,
     `GridGenus.Top.Suppression.branch,
     `GridGenus.Top.Suppression.chain,
     `GridGenus.Top.Suppression.Chain.faces,
     `GridGenus.Top.Suppression.Chain.counts,
     `GridGenus.Top.Suppression.suppress_counts,
     `GridGenus.Top.Suppression.suppress_deficit,
     `GridGenus.Top.Suppression.restriction_le,
     `GridGenus.Top.Suppression.recover,
     `GridGenus.Top.Suppression.recover_embedding,
     `GridGenus.Top.grid_lower,
     `GridGenus.Top.grid_attained,
     `GridGenus.Top.grid_least,
     `GridGenus.grid_genus,
     `GridGenus.Surface.prop3_one,
     `GridGenus.Surface.prop3_two,
     `GridGenus.Surface.prop3_three,
     `GridGenus.Top.MillichapSalinas.one_even,
     `GridGenus.Top.MillichapSalinas.two_even,
     `GridGenus.Top.MillichapSalinas.three_even]
  IO.println "Checking the value, lower bound, witness and cellularity"
  checkDependencies verified.toKernelEnv [`GridGenus.Top.grid_end_to_end]
    [`GridGenus.Top.grid_lower, `GridGenus.Top.grid_attained,
     `GridGenus.Top.grid_minimum_cellular, `GridGenus.Top.classicalYoungsCuts]
  IO.println "Checking the minimum among continuous injections"
  checkDependencies verified.toKernelEnv [`GridGenus.Top.MillichapSalinas.sharp]
    [`GridGenus.Top.MillichapSalinas.all_orders, `GridGenus.Top.MillichapSalinas.least,
     `GridGenus.Top.MillichapSalinas.continuous_embedding,
     `GridGenus.Top.Suppression.recover_embedding, `GridGenus.Top.grid_attained]
  IO.println "Checking minimality at the stated value"
  checkDependencies verified.toKernelEnv [`GridGenus.Top.MillichapSalinas.optimal]
    [`GridGenus.Top.grid_lower, `GridGenus.Top.grid_minimum_cellular,
     `GridGenus.Top.MillichapSalinas.continuous_embedding,
     `GridGenus.Top.MillichapSalinas.all_orders]
  IO.println "Checking Youngs"
  checkDependencies verified.toKernelEnv [`GridGenus.Top.fullYoungs]
    [`Schoenflies.jordan_schoenflies_of_homeomorph,
     `GridGenus.Top.DiskStar.planeSchoenflies, `GridGenus.Top.insertLinear,
     `GridGenus.Top.relativeTriangulation, `GridGenus.Top.polygonClassification]
  checkDependencies verified.toKernelEnv roots []
  IO.println s!"Modules {n}; safe additions {num}; theorem declarations incl. generated {thms}"
  IO.println s!"Compiler support (unsafe or partial) excluded by Lean.Replay: {skip}"
  IO.println s!"KERNEL REPLAY PASS  {target}"

