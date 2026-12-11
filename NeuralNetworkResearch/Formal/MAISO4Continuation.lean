import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sequences

/-!
# Separated limits at the end of an optimal branch
-/

open Filter Set
open scoped Topology

namespace MAIS.O4Continuation

/-- Strict improvements on a compact parameter set have a limiting
co-optimum outside any neighborhood that excludes such improvements. -/
theorem exists_separated_cooptimum {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U)
    {f : ℝ × X → ℝ} (hf : Continuous f) {b : ℝ → ℝ} (hb : Continuous b)
    {q : ℕ → ℝ} {q₀ : ℝ} (hq : Tendsto q atTop (𝓝 q₀))
    {x : ℕ → X} (hx : ∀ n, x n ∈ K)
    (hbetter : ∀ n, f (q n, x n) < b (q n))
    (hlocal : ∀ᶠ n in atTop, ∀ y ∈ K ∩ U, b (q n) ≤ f (q n, y))
    (hmin : ∀ y ∈ K, b q₀ ≤ f (q₀, y)) :
    ∃ y ∈ K, y ∉ U ∧ f (q₀, y) = b q₀ := by
  obtain ⟨y, hyK, φ, hφ, hlim⟩ := hK.tendsto_subseq hx
  have hqφ := hq.comp hφ.tendsto_atTop
  have hfφ := (hf.tendsto (q₀, y)).comp (hqφ.prodMk_nhds hlim)
  have hbφ := (hb.tendsto q₀).comp hqφ
  have hvalue : f (q₀, y) ≤ b q₀ :=
    le_of_tendsto_of_tendsto hfφ hbφ (Eventually.of_forall fun n => (hbetter (φ n)).le)
  refine ⟨y, hyK, ?_, le_antisymm hvalue (hmin y hyK)⟩
  intro hyU
  obtain ⟨n, hnU, hnlocal⟩ := ((hlim.eventually (hU.mem_nhds hyU)).and
    (hφ.tendsto_atTop.eventually hlocal)).exists
  exact (not_le_of_gt (hbetter (φ n))) (hnlocal (x (φ n)) ⟨hx (φ n), hnU⟩)

#print axioms exists_separated_cooptimum

end MAIS.O4Continuation
