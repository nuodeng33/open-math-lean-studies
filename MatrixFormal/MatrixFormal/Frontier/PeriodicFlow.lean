import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic

/-! Analytic shape of a valid return-map proof for a nonstationary periodic
velocity field. The actual Navier--Stokes flow, section and estimates in the
cylinder geometry are additional mathematical obligations. -/
namespace PeriodicFlow

open scoped NNReal

/-- A strict contraction of a *fixed-time map* near a point on a continuous
connected family of fixed points forces the entire family to be constant.
This distinguishes a transverse section from a ball in full phase space. -/
theorem isolated_phase_forces_constant {X T : Type*} [MetricSpace X]
    [TopologicalSpace T] [PreconnectedSpace T] (f : X → X) (u : T → X)
    (hu : Continuous u) (hfixed : ∀ t, f (u t) = u t) (t₀ : T)
    (U : Set X) (hU : IsOpen U) (h₀ : u t₀ ∈ U) (K : ℝ) (hK : K < 1)
    (hc : ∀ x ∈ U, ∀ y ∈ U, dist (f x) (f y) ≤ K * dist x y) :
    ∀ t, u t = u t₀ := by
  have eqpre : u ⁻¹' ({u t₀} : Set X) = u ⁻¹' U := by
    ext t
    change u t = u t₀ ↔ u t ∈ U
    constructor
    · intro eq; simpa [eq] using h₀
    · intro ht
      have hd := hc (u t) ht (u t₀) h₀
      rw [hfixed, hfixed] at hd
      by_contra hne
      have hp := dist_pos.mpr hne
      nlinarith
  have hcl : IsClopen (u ⁻¹' ({u t₀} : Set X)) :=
    ⟨isClosed_singleton.preimage hu, eqpre ▸ hU.preimage hu⟩
  have hall := hcl.eq_univ ⟨t₀, rfl⟩
  intro t
  exact (show t ∈ u ⁻¹' ({u t₀} : Set X) from hall ▸ Set.mem_univ t)

/-- A complete transverse section with a verified contraction, a positive
first-return time and an actual nonstationary excursion yields a forward
periodic orbit of the given semiflow. No discretization or finite projection
appears in the hypotheses. -/
theorem orbit_of_section {X S : Type*} [MetricSpace S] [CompleteSpace S]
    [Nonempty S] (flow : ℝ≥0 → X → X)
    (compose : ∀ t s x, flow (t+s) x = flow t (flow s x))
    (embed : S → X) (P : S → S) (τ : S → ℝ≥0)
    (positive : ∀ s, 0 < τ s) (returns : ∀ s, flow (τ s) (embed s) = embed (P s))
    (excursion : ∀ s, ∃ t : ℝ≥0, flow t (embed s) ≠ embed s)
    {K : ℝ≥0} (contract : ContractingWith K P) :
    ∃ x : X, ∃ period : ℝ≥0, 0 < period ∧
      (∀ t, flow (t+period) x = flow t x) ∧ ∃ t, flow t x ≠ x := by
  let s := ContractingWith.fixedPoint P contract
  have fix : P s = s := contract.fixedPoint_isFixedPt
  refine ⟨embed s, τ s, positive s, ?_, excursion s⟩
  intro t
  rw [compose, returns, fix]

#print axioms isolated_phase_forces_constant
#print axioms orbit_of_section
end PeriodicFlow
