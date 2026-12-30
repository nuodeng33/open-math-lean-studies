import KSFullRisk

namespace KSShear
open Finset
noncomputable section
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem energyNonneg (M : A K) : 0 ≤ energy M :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (M i j)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem oppositeEnergy (M B : A K) :
    2 * (energy (M-B) + energy ((0:A K)-B)) =
       energy M + energy (M - (2:K) • B) := by
  simp only [energy, Matrix.sub_apply,Matrix.zero_apply,Matrix.smul_apply,smul_eq_mul,
    ←sum_add_distrib,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

/-- One predictor must work simultaneously on every frame and input.
No continuity, equivariance or linearity assumption is imposed. -/
def achieves (e : K) (f : View K → A K → A K) :=
  ∀ u v : K, ∀ h : u^2+v^2=1, ∀ M : A K,
     energy (truth u v h M - f (data u v h) M) ≤ e^2 * energy M

theorem lowerHalf (e : K) (he : 0 ≤ e) (f : View K → A K → A K) (h : achieves e f) :
    1/2 ≤ e := by
  let M : A K := T 1 0
  let B := f (data (1:K) 0 (by simp)) M
  have a := h 1 0 (by simp) M
  have b := h 0 1 (by simp) M
  have hM : energy M = 4 := by simp [M,energyT]
  rw [oneView 0 1] at b
  change energy (truth (1:K) 0 _ (T 1 0) - B) ≤ _ at a
  change energy (truth (0:K) 1 _ (T 1 0) - B) ≤ _ at b
  rw [opposite.1,hM] at a
  rw [opposite.2,hM] at b
  have c := oppositeEnergy M B
  have d := energyNonneg (M - (2:K) • B)
  change energy (M-B) ≤ _ at a
  rw [hM] at c
  nlinarith

theorem upperHalf (e : K) (he : 1/2 ≤ e) : achieves e estimator := by
  intro u v h M
  rw [exactRisk]
  have a := energyNonneg (M - T (first M) (second M))
  rw [energyDecomp] at a
  have hq : (1/2:K)^2 ≤ e^2 := by nlinarith
  have b := mul_le_mul_of_nonneg_right hq (energyNonneg M)
  nlinarith

/-- Exact minimax relative Frobenius error on the fixed-period family,
for arbitrary prediction algorithms. -/
theorem exactHalf (e : K) (he : 0 ≤ e) :
    (∃ f, achieves e f) ↔ 1/2 ≤ e := by
  constructor
  · rintro ⟨f,h⟩
    exact lowerHalf _ he f h
  · exact fun h => ⟨estimator,upperHalf _ h⟩

end
end KSShear
