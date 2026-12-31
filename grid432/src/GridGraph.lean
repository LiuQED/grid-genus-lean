import Flag
import Skeleton
import Connected
/-!
A fixed topological realization of the grid, independent of all rotations.
Every dart contributes one closed half-edge. The two endpoint relations
read only the terminal vertex and the reversal of the dart.
-/
noncomputable section
namespace GridGenus.Top
open GridGenus.Thin GridGenus.Surface Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000

instance pointTopology : TopologicalSpace Point := ⊥
instance pointDiscrete : DiscreteTopology Point := ⟨rfl⟩

variable {A B C : ℕ} {es : List Dart} {f : Dart → Dart}

theorem grid_flags (A B C : ℕ) : flags A B C [] = darts A B C := by
  simp [flags,slots]

theorem flag_nonempty (es : List Dart) (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C) :
    Nonempty (Flag A B C es) := by
  obtain ⟨x,hx⟩ := grid_nonempty ha hb hc
  exact ⟨⟨x,grid_sub _ _ _ es hx⟩⟩

theorem grid_flag_mem (d : Flag A B C []) : d.val ∈ darts A B C :=
  (grid_flags A B C) ▸ d.property

def endRel (A B C : ℕ) (d e : Flag A B C []) : Prop := d.val.2 = e.val.2

def gridRev (A B C : ℕ) (d : Flag A B C []) : Flag A B C [] :=
  ⟨d.val.swap,grid_sub _ _ _ [] (grid_rev (grid_flag_mem d))⟩

theorem gridRev_twice (d : Flag A B C []) : gridRev A B C (gridRev A B C d) = d :=
  Subtype.ext (Prod.swap_swap d.val)

theorem gridRev_free (d : Flag A B C []) : gridRev A B C d ≠ d := by
  intro e
  have eq : d.val.2 = d.val.1 := (Prod.mk.inj (congrArg Subtype.val e)).1
  obtain ⟨⟨p,v⟩,hd⟩ := d
  change v = p at eq
  subst v
  have s := (mem_darts.mp (grid_flag_mem (⟨(p,p),hd⟩ : Flag A B C []))).2.2
  unfold Step close at s
  omega

def gridIn (es : List Dart) (d : Flag A B C []) : Flag A B C es :=
  ⟨d.val,grid_sub A B C es (grid_flag_mem d)⟩

theorem gridIn_injective (es : List Dart) :
    Function.Injective (gridIn (A:=A) (B:=B) (C:=C) es) :=
  fun _ _ h => Subtype.ext (congrArg (fun x : Flag A B C es => x.val) h)

theorem gridIn_rev (h : Carries A B C es f) (d : Flag A B C []) :
    (flagRibbon h).rev (gridIn es d) = gridIn es (gridRev A B C d) := rfl

theorem grid_witness (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C) :
    ∃ f : Dart → Dart, Carries A B C [] f ∧
      2*genus A B C + cycles (darts A B C) f + cycles (darts A B C) (facePerm f)
      = 2 + edges A B C := by
  obtain ⟨R,fs,hf,he⟩ := (grid_genus A B C ha hb hc).2.1
  refine ⟨vert R,?_,?_⟩
  · constructor
    · rw [grid_flags]; exact vertex_valid R
    · exact fun _ hx _ hy => vert_orbit R hx hy
    · rw [grid_flags]; exact grid_connected ha hb hc R
  · rw [vertex_cycles R ha hb hc,points_len]
    change 2*genus A B C + A*B*C + cycles (darts A B C) (full R) = _
    rw [faces_cycles hf (faces_valid hf)]
    exact he

theorem grid_witness_map (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C) :
    ∃ f : Dart → Dart, Carries A B C [] f ∧
      2*genus A B C + cycles (flags A B C []) f + cycles (flags A B C []) (facePerm f)
      = 2 + edges A B C := by
  rw [grid_flags]
  exact grid_witness ha hb hc

/-- The realization is fixed once the three orders are fixed. -/
abbrev GridGraph (A B C : ℕ) := Skeleton.Space (endRel A B C) (gridRev A B C)

theorem grid_fits (h : Carries A B C es f) :
    Skeleton.Fits (flagRibbon h).pattern (endRel A B C) (gridRev A B C)
      (fun d => (gridIn es d,true)) := by
  apply Skeleton.Fits.of_positive
  · intro d e eq
    exact gridIn_injective es (Prod.mk.inj eq).1
  · intro d e
    rw [flag_link_zero]
    exact h.incidence _ (grid_flag_mem d) _ (grid_flag_mem e)
  · intro d e
    rw [Ribbon.link_one_iff,gridIn_rev]
    exact or_congr (gridIn_injective es).eq_iff (gridIn_injective es).eq_iff
  · intro d; rfl

def gridEmbed (h : Carries A B C es f) :
    GridGraph A B C → (flagRibbon h).pattern.Space := (grid_fits h).embed

@[simp] theorem gridEmbed_proj (h : Carries A B C es f)
    (d : Flag A B C []) (t : Skeleton.Segment) :
    gridEmbed h (Skeleton.proj (endRel A B C) (gridRev A B C) (d,t)) =
      (flagRibbon h).pattern.proj ((gridIn es d,true),Skeleton.seg t) := rfl

theorem grid_embedding (h : Carries A B C es f) : IsEmbedding (gridEmbed h) :=
  (grid_fits h).embedding

theorem grid_closed_embedding (h : Carries A B C es f) : IsClosedEmbedding (gridEmbed h) :=
  (grid_fits h).closed_embedding

theorem grid_range (h : Carries A B C es f) :
    Set.range (gridEmbed h) =
      {s | ∃ (d : Flag A B C []) (v : Tri), v.val 2 = 0 ∧
         (flagRibbon h).pattern.proj ((gridIn es d,true),v) = s} :=
  (grid_fits h).range_embed

theorem grid_range_all (h : Carries A B C [] f) :
    Set.range (gridEmbed h) = {s | (flagRibbon h).pattern.weight 2 s = 0} := by
  apply (grid_fits h).range_all
  rintro ⟨d,s⟩
  cases s
  · exact ⟨d,.inr rfl⟩
  · exact ⟨d,.inl rfl⟩

theorem grid_surface_connected (h : Carries A B C es f)
    (ha : 2 ≤ A) (hb : 2 ≤ B) (hc : 2 ≤ C) :
    PathConnectedSpace (flagRibbon h).pattern.Space := by
  letI := flag_nonempty es ha hb hc
  exact (flagRibbon h).pattern.path_connected (flag_connected h)

end GridGenus.Top
end

