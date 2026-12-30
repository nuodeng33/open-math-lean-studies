import KSFullIntegral

namespace KSEnergy
open KSClifford MeasureTheory
open scoped Matrix
noncomputable section
variable {X N : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [Fintype N] [DecidableEq N]
    {L : X → Type*} [∀ x, Fintype (L x)] {F : ∀ x, L x → Mat ℝ N}
    {G J B J' B' : Mat ℝ N} {Q : Tensor ℝ N}

theorem totalEnergy (record : recorded μ (fun x => uSquare (F x)) Q)
    (a : Adapted G J B) (g : faithful G)
    (skew : ∀ x s, (F x s)ᵀ = -F x s) (zero : ∀ x, hyper J B (F x)) :
    HasValue μ (fun x => intensity G (F x)) ((-1/2)*charge Q B) := by
  have e : (fun x => intensity G (F x)) =
      fun x => (-1/2)*charge (uSquare (F x)) B := by
    funext x
    have z := (sharp a g (F x) (skew x)).mpr (zero x)
    linarith
  rw [e]
  exact (readCharge record B).left _

theorem moveCriterion [μ.IsOpenPosMeasure]
    (record : recorded μ (fun x => uSquare (F x)) Q)
    (a : Adapted G J B) (b : Adapted G J' B') (g : faithful G)
    (skew : ∀ x s, (F x s)ᵀ = -F x s) (zero : ∀ x, hyper J B (F x)) :
    (∀ x, hyper J' B' (F x)) ↔ charge Q B' = charge Q B := by
  constructor
  · intro moved
    have h := (totalEnergy record a g skew zero).value
    have k := (totalEnergy record b g skew moved).value
    linarith
  intro same
  have e := (readCharge record B').sub (readCharge record B)
  have d : (fun x => charge (uSquare (F x)) B' - charge (uSquare (F x)) B) =
      fun x => charge (uSquare (F x)) B' + 2 * intensity G (F x) := by
    funext x
    have z := (sharp a g (F x) (skew x)).mpr (zero x)
    linarith
  rw [same,sub_self,d] at e
  exact fun x => (sharp b g (F x) (skew x)).mp
    (e.zero (fun y => lowerBound b g (F y) (skew y)) x)

theorem integratedLower (record : recorded μ (fun x => uSquare (F x)) Q)
    (b : Adapted G J' B') (g : faithful G) (skew : ∀ x s, (F x s)ᵀ = -F x s)
    (hi : Integrable (fun x => intensity G (F x)) μ) :
    0 ≤ charge Q B' + 2 * ∫ x, intensity G (F x) ∂μ := by
  have q := readCharge record B'
  have z := hi.const_mul 2
  have h : 0 ≤ ∫ x, charge (uSquare (F x)) B' + 2 * intensity G (F x) ∂μ :=
    integral_nonneg fun y => lowerBound b g (F y) (skew y)
  rwa [integral_add q.int z,q.value,integral_const_mul] at h

theorem integratedSharp [μ.IsOpenPosMeasure] (record : recorded μ (fun x => uSquare (F x)) Q)
    (b : Adapted G J B) (g : faithful G) (skew : ∀ x s, (F x s)ᵀ = -F x s)
    (he : HasValue μ (fun x => intensity G (F x)) ((-1/2)*charge Q B)) :
    ∀ x, hyper J B (F x) := by
  have h := (readCharge record B).sub (he.left (-2))
  have k : charge Q B - -2 * (-1/2 * charge Q B) = 0 := by ring
  rw [k] at h
  simp only [neg_mul,sub_neg_eq_add] at h
  exact fun x => (sharp b g _ (skew x)).mp (h.zero (fun y => lowerBound b g _ (skew y)) x)

end
end KSEnergy
