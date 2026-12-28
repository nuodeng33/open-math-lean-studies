module

public import DiscreteFourier.Moments

@[expose] public section
namespace MultiplicationBudget.DiscreteFourier
open FrequencyPacking Finset MeasureTheory
noncomputable section

open scoped BigOperators ComplexConjugate NNRat
variable {A B : Type} [Fintype A] [Fintype B] {x : A → ℤ} {y : B → ℤ}
    {f g : ℝ → ℂ}
open Real

def short (u : ℝ) (z : ℤ) : ℂ := ∫ t in Set.Icc (-u) u, tone z t

lemma real_short {u M : ℝ} (pu : 0 < u) (small : u*M ≤ 1/8)
    (z : ℤ) (inRange : |(z:ℝ)| ≤ M) :
    u ≤ ‖short u z‖ := by
  have est (t : ℝ) (ht : t ∈ Set.Icc (-u) u) : 1/2 ≤ (tone z t).re := by
    have bound : |t*(z:ℝ)| ≤ 1/8 := by
      rw [abs_mul]
      exact (mul_le_mul (abs_le.mpr ht) inRange (abs_nonneg _) pu.le).trans small
    rw [tone,phase_re,←Real.cos_abs,←Real.cos_pi_div_three]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos])
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
    linarith only [mul_le_mul_of_nonneg_left bound pi_pos.le,pi_pos]
  have le := setIntegral_mono_on (μ := volume) (f := fun _ => (1:ℝ)/2)
    (g := fun t => (tone z t).re) (by exact continuous_const.integrableOn_Icc)
    (tone_continuous z).re.integrableOn_Icc measurableSet_Icc est
  have pos := pu.le
  rw [setIntegral_const,Real.volume_real_Icc,max_eq_left (by linarith),smul_eq_mul] at le
  have re : (∫ t in Set.Icc (-u) u, (tone z t).re) = (short u z).re :=
    integral_re (𝕜 := ℂ) ((tone_continuous z).integrableOn_Icc)
  exact le_trans (by linarith only [le,re]) (Complex.re_le_norm _)


lemma inner (x : A → ℤ) (u y : ℝ) :
    (∫ t in Set.Icc (-u) u, fourier x (t-y)) =
      𝔼 i, short u (x i)*conj (tone (x i) y) := by
  simp only [fourier,tone_diff]
  rw [integral_average (fun i t => tone (x i) t*conj (tone (x i) y))
    (fun _ => (tone_continuous _).mul continuous_const)]
  simp_rw [short,integral_mul_const]

theorem triangle (x : A → ℤ) (u : ℝ) :
    (∫ y in Set.Icc (-u) u, ∫ t in Set.Icc (-u) u, fourier x (t-y)) =
      ((𝔼 i, ‖short u (x i)‖^2:ℝ):ℂ) := by
  simp_rw [inner]
  rw [integral_average (fun i y => short u (x i)*conj (tone (x i) y))
    (fun _ => continuous_const.mul ((tone_continuous _).star)),average_real]
  simp_rw [integral_const_mul,integral_conj,square_identity,short]

end
end MultiplicationBudget.DiscreteFourier
