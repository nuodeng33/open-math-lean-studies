module

public import CostFlatness.Deviation

@[expose] public section
namespace MultiplicationBudget.CostFlatness
open ReverseBounds StableProfiles Finset MeasureTheory Filter
noncomputable section

def restricted (P : Sample) (A : Set ℝ) (K : ℝ) :=
  A.indicator (fun t => |P.field t-K|)

def residual (P : Sample) (A : Set ℝ) (K : ℝ) :=
  P.costSum+2*P.N-(∫ t, P.field t^2)+(∫ t in A, (P.field t-K)^2)

def sigma (P : Sample) (A : Set ℝ) (K : ℝ) :=
  residual P A K/(P.N*K)

/-- The variance term is a finite integral. This requirement
excludes the default value of the real integral of a divergent
function. No finite size or boundedness assumption is made on A. -/
structure Test (P : Sample) (A : Set ℝ) (K : ℝ) : Prop where
  nonempty : P.s.Nonempty
  scale : 1 ≤ K
  measurable : MeasurableSet A
  support : ∀ᵐ t ∂volume, P.field t ≠ 0 → t ∈ A
  finite : IntegrableOn (fun t => (P.field t-K)^2) A
  small : sigma P A K ≤ 1

variable {P : Sample} {A : Set ℝ} {K : ℝ}

lemma restricted_square (P : Sample) (A : Set ℝ) (K : ℝ) :
    (fun t => restricted P A K t^2) = A.indicator (fun t => (P.field t-K)^2) := by
  funext t
  by_cases ht : t ∈ A <;> simp [restricted,ht]

namespace Test

variable (h : Test P A K)
include h

lemma n_pos : 0 < P.N := Nat.cast_pos.mpr (card_pos.mpr h.nonempty)
lemma k_pos : 0 < K := zero_lt_one.trans_le h.scale
lemma denom : 0 < P.N*K := mul_pos h.n_pos h.k_pos

lemma restricted_int : Integrable (fun t => restricted P A K t^2) := by
  rw [restricted_square]
  exact (integrable_indicator_iff h.measurable).mpr h.finite

lemma exact_budget : budget P (restricted P A K) = residual P A K := by
  rw [budget,restricted_square,integral_indicator h.measurable,residual]

lemma pos : 0 < sigma P A K := by
  rw [sigma,←h.exact_budget]
  apply div_pos _ h.denom
  exact lt_of_lt_of_le (add_pos_of_pos_of_nonneg
    (add_pos_of_nonneg_of_pos P.slackSum_nonneg h.n_pos) (energy_pos _)) (fund ..)

lemma flat : Flat P K (Real.sqrt (sigma P A K)) (restricted P A K) := by
  refine ⟨h.scale,Real.sqrt_pos_of_pos h.pos,Real.sqrt_le_one.mpr h.small,?_,?_,
    h.restricted_int,?_,?_⟩
  · intro t
    by_cases ht : t ∈ A <;> simp [restricted,ht]
  · unfold restricted
    simp_rw [←Real.norm_eq_abs]
    exact (P.total_integral.aestronglyMeasurable.sub
      (aestronglyMeasurable_const (b := K))).norm.indicator h.measurable
  · filter_upwards [h.support] with t ht
    by_cases hx : P.field t = 0
    · exact .inl hx
    exact .inr (by rw [restricted,Set.indicator_of_mem (ht hx)])
  rw [Real.sq_sqrt h.pos.le,sigma,div_mul_cancel₀ _ h.denom.ne',h.exact_budget]

end Test

end
end MultiplicationBudget.CostFlatness
