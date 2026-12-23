module

public import DiscreteFourier.Triangle

@[expose] public section
namespace MultiplicationBudget.DiscreteFourier
open FrequencyPacking Finset MeasureTheory
noncomputable section

open scoped BigOperators ComplexConjugate NNRat
variable {A B : Type} [Fintype A] [Fintype B] {x : A → ℤ} {y : B → ℤ}
    {f g : ℝ → ℂ}
variable {M u : ℝ}

def mass (x : A → ℤ) (a : ℤ) (M : ℝ) :=
  𝔼 i, if |((x i-a:ℤ):ℝ)| ≤ M then (1:ℝ) else 0

lemma lower (pu : 0 < u) (small : u*M ≤ 1/8) (x : A → ℤ) (a : ℤ) :
    mass x a M * u^2 ≤ 𝔼 i, ‖short u (x i-a)‖^2 := by
  rw [mass,Finset.expect_mul]
  apply mean_mono
  intro i
  split
  next ok =>
    rw [one_mul]
    exact pow_le_pow_left₀ pu.le (real_short pu small _ ok) _
  rw [zero_mul]
  positivity

lemma shifted (x : A → ℤ) (a : ℤ) (t : ℝ) :
    ‖fourier (fun i => x i-a) t‖ = ‖fourier x t‖ := by
  simp_rw [fourier,sub_eq_add_neg,tone_add,←Finset.expect_mul,norm_mul,tone_unit,mul_one]

theorem interval_probability (pm : 0 < M) (x : A → ℤ) (a : ℤ) :
    mass x a M ≤ 16*M*(∫ t in band M, ‖fourier x t‖) := by
  let u := 1/(8*M)
  have pu : 0 < u := by unfold u;positivity
  have small : u*M ≤ 1/8 := by unfold u;field_simp;norm_num
  have shift : 2*u ≤ 1/(4*M) := by unfold u;field_simp;norm_num
  have bound := upper pu shift (fun i => x i-a)
  simp_rw [shifted] at bound
  apply le_of_mul_le_mul_right _ (pow_pos pu 2)
  refine ((lower pu small x a).trans bound).trans_eq ?_
  unfold u
  field_simp
  ring

theorem atom_bound (x : A → ℤ) (a : ℤ) :
    atom x a ≤ ∫ t in Set.Icc (0:ℝ) 1, ‖fourier x t‖ := by
  have le := norm_integral_le_integral_norm (μ := volume.restrict (Set.Icc (0:ℝ) 1))
    (fun t => fourier x t*tone (-a) t)
  rw [inversion,Complex.norm_real,Real.norm_eq_abs] at le
  simp only [norm_mul,tone_unit,mul_one] at le
  exact (le_abs_self _).trans le

theorem convolution_bound (x : A → ℤ) (h : ℕ) (a : ℤ) :
    atom (samples x h) a ≤ ∫ t in Set.Icc (0:ℝ) 1, ‖fourier x t‖^h := by
  simpa only [fourier_samples,norm_pow] using atom_bound (samples x h) a

end
end MultiplicationBudget.DiscreteFourier
