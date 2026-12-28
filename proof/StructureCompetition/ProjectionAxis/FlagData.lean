module

public import StructureCompetition.Triangulation.Realization

/-! The marked complex restricted to the compact base of the vertical decomposition. -/
@[expose] public section
namespace StructureCompetition.ProjectionAxis
open Set Filter Topology RealProjection SemiGeometry Intrinsic.Marked Triangulation
open scoped Classical
noncomputable section

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {D : I → Set (E × ℝ)} {n : ℕ}

structure BaseFlags (b : Bands D n) (V : Type) [Fintype V] [PartialOrder V] where
  K : Set (V → ℝ)
  compact : IsCompact K
  definable : Semi (fun x => x ∈ K)
  simplex : ∀ x ∈ K, normalized x
  faces : ∀ x ∈ K, ∀ y, normalized y → support y ⊆ support x → y ∈ K
  g : (V → ℝ) → E
  continuous : ContinuousOn g K
  graph : Semi (fun z : (V → ℝ) × E => z.1 ∈ K ∧ g z.1 = z.2)
  inj : InjOn g K
  chain : ∀ x ∈ K, ∀ i ∈ support x, ∀ j ∈ support x, i ≤ j ∨ j ≤ i
  greatest : ∀ x ∈ K, ∃ i, IsGreatest (support x) i
  image : g '' K = b.base
  marks : ∀ x ∈ K, ∀ y ∈ K, ∀ i, IsGreatest (support x) i → IsGreatest (support y) i →
    SameTests b.tests (g x) (g y)

variable {V : Type}

def vertex (v : V) : V → ℝ := fun i => if i = v then 1 else 0

theorem support_vertex (v : V) : support (vertex v) = {v} := by
  ext i
  by_cases h : i = v <;> simp [support,vertex,h]

theorem vertex_normalized [Fintype V] (v : V) : normalized (vertex v) := by
  constructor
  · intro i
    unfold vertex
    split <;> norm_num
  simp [vertex]

theorem greatest_vertex [PartialOrder V] (v : V) : IsGreatest (support (vertex v)) v := by
  rw [support_vertex]
  exact isGreatest_singleton

variable [Fintype V] [PartialOrder V] {b : Bands D n} (r : BaseFlags b V)
variable {x : V → ℝ}

theorem BaseFlags.vertex_mem (hx : x ∈ r.K) {v : V} (hv : v ∈ support x) :
    vertex v ∈ r.K :=
  r.faces x hx _ (vertex_normalized _) (by rw [support_vertex];exact singleton_subset_iff.mpr hv)

theorem BaseFlags.mem_base (hx : x ∈ r.K) : r.g x ∈ b.base :=
  r.image ▸ mem_image_of_mem r.g hx

end
end StructureCompetition.ProjectionAxis
