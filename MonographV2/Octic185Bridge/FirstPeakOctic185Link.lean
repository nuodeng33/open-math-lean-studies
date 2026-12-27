import FirstPeakOctic185Pole
import BReflection.OcticDirectRequiredTargets

/-! Transfer the five literal monomial certificates to the normalized Q chart.
The residue characteristic is 10007. The statement for a valued field uses
only the bounds on the six base coordinates. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Q185
open MultiplicationBudget.BReflection.TransferWide
open MultiplicationBudget.BReflection.TransferWide.Reduction
open MultiplicationBudget.BReflection.OcticRank IsLocalRing
noncomputable section
set_option maxRecDepth 65000
set_option maxHeartbeats 4000000

theorem original_eq : orig=qDirectOrig := rfl

theorem excluded : Excluded := by
  have h (j : Fin 5) : MvPolynomial.X (octDirectionIndex j) ∈
      Ideal.span (generators 10007 11 512 orig) := by
    rw [← q185_read_direction j,original_eq]
    apply sys185_reflection_octic_rank_qsq0_dir_ideal
    fin_cases j <;> decide +kernel
  intro K _ _ x hx
  exact exclude_of_ideal (h 0) (h 1) (h 2) (h 3) (h 4) x hx

theorem no_normalized_Q_185 {K : Type} [Field K] [CharP K 10007]
    {x t c u a f s g r n : K} (h : Matrix x t c 1 u a f s 1 g r n 0 1) : False :=
  no_Q excluded h

theorem no_integral_Q_185 {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (V : Valuation K Γ) [CharP (ResidueField V.valuationSubring) 10007]
    {x t c u a f s g r n : K} (h : Matrix x t c 1 u a f s 1 g r n 0 1)
    (hx : V x≤1) (ht : V t≤1) (hc : V c≤1) (hu : V u≤1) (hg : V g≤1)
    (hr : V r≤1) : False :=
  bounded_Q excluded V h one_ne_zero hx ht hc hu hg hr

theorem pole_of_Q_185 {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (V : Valuation K Γ) [CharP (ResidueField V.valuationSubring) 10007]
    {x t c u a f s g r n : K} (h : Matrix x t c 1 u a f s 1 g r n 0 1) :
    1<V x ∨ 1<V t ∨ 1<V c ∨ 1<V u ∨ 1<V g ∨ 1<V r := by
  by_contra! bad
  exact no_integral_Q_185 V h bad.1 bad.2.1 bad.2.2.1 bad.2.2.2.1 bad.2.2.2.2.1 bad.2.2.2.2.2

#print axioms original_eq
#print axioms excluded
#print axioms no_normalized_Q_185
#print axioms no_integral_Q_185
#print axioms pole_of_Q_185
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Q185
