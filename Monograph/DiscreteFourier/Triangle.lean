module

public import DiscreteFourier.Short

@[expose] public section
namespace MultiplicationBudget.DiscreteFourier
open FrequencyPacking Finset MeasureTheory
noncomputable section

open scoped BigOperators ComplexConjugate NNRat
variable {A B : Type} [Fintype A] [Fintype B] {x : A → ℤ} {y : B → ℤ}
    {f g : ℝ → ℂ}
variable {M u : ℝ}

lemma translated (pu : 0 < u) (shift : 2*u ≤ 1/(4*M)) (cf : Continuous f)
    (t : ℝ) (ht : t ∈ Set.Icc (-u) u) :
    ‖∫ y in Set.Icc (-u) u, f (y-t)‖ ≤ ∫ y in band M, ‖f y‖ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_sub_right (fun x => ‖f x‖) t,
    intervalIntegral.integral_of_le (by linarith),←integral_Icc_eq_integral_Ioc]
  unfold band
  refine setIntegral_mono_set cf.norm.integrableOn_Icc
    (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) ?_
  refine Filter.Eventually.of_forall fun x hx => ?_
  obtain ⟨h₁,h₂⟩ := ht
  obtain ⟨h₃,h₄⟩ := hx
  exact ⟨by linarith,by linarith⟩

lemma upper (pu : 0 < u) (shift : 2*u ≤ 1/(4*M)) (x : A → ℤ) :
    (𝔼 i, ‖short u (x i)‖^2) ≤ (∫ t in band M, ‖fourier x t‖)*(2*u) := by
  have le := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (s := Set.Icc (-u) u) (by finiteness)
    (translated pu shift (fourier_continuous x))
  rw [triangle,Complex.norm_real,Real.norm_eq_abs,Real.volume_real_Icc,max_eq_left (by linarith),
    show u- -u = 2*u by ring] at le
  exact (le_abs_self _).trans le

end
end MultiplicationBudget.DiscreteFourier
