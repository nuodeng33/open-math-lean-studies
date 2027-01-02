module

public import LogRank.KelvinFinite
public import LogRank.SignMoments

/-! Dimension-free fourth moment comparison for complex vectors with real signs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Kelvin

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook

variable {I J : Type} [Fintype I] [Fintype J] {d k m n : ℕ}
    {M : Matrix I (I × I) ℝ} {β : I → ℕ} {F G : FieldOf I}
    {r T s t c ε : ℝ}

open SignTest

def combo (z : I → ℂ) (e : I → Bool) : ℂ :=
  ∑ i, (Positive.sign (e i):ℂ) * z i

theorem combo_norm (z : I → ℂ) (e : I → Bool) :
    Complex.normSq (combo z e) =
      (probe univ (fun i => (z i).re) e)^2 + (probe univ (fun i => (z i).im) e)^2 := by
  simp [combo,Complex.normSq_apply,sq,SignTest.probe,Complex.mul_re,Complex.mul_im]

theorem combo_second (z : I → ℂ) :
    ∑ e, Complex.normSq (combo z e) =
      (Fintype.card (I → Bool):ℝ) * ∑ i, Complex.normSq (z i) := by
  simp only [combo_norm,sum_add_distrib,SignTest.second]
  simp only [Complex.normSq_apply,← sq,sum_add_distrib,mul_add]

theorem combo_lower (z : I → ℂ) :
    (Fintype.card (I → Bool):ℝ) * (∑ i, Complex.normSq (z i))^2 ≤
      ∑ e, (Complex.normSq (combo z e))^2 := by
  have hh := sum_nonneg (s := univ) (fun e _ =>
    sq_nonneg (Complex.normSq (combo z e) - ∑ i, Complex.normSq (z i)))
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← sum_mul,← mul_sum,combo_second] at hh
  linarith only [hh]

theorem combo_cross (a b : I → ℝ) :
    ∑ e, (probe univ a e)^2 * (probe univ b e)^2 ≤
      3*(Fintype.card (I → Bool):ℝ) * (∑ i, a i ^ 2) * (∑ i, b i ^ 2) := by
  apply le_of_sq_le_sq _ (by positivity)
  have hh := sum_mul_sq_le_sq_mul_sq univ (fun e => (probe univ a e)^2)
    (fun e => (probe univ b e)^2)
  simp only [← pow_mul,show (2:ℕ)*2=4 from rfl] at hh
  refine hh.trans ?_
  exact (mul_le_mul (SignTest.fourth a univ) (SignTest.fourth b univ)
    (by positivity) (by positivity)).trans_eq (by ring)

theorem combo_upper (z : I → ℂ) :
    (∑ e, (Complex.normSq (combo z e))^2) ≤
      3*(Fintype.card (I → Bool):ℝ) * (∑ i, Complex.normSq (z i))^2 := by
  let a i := (z i).re
  let b i := (z i).im
  have he (e) : (Complex.normSq (combo z e))^2 =
      (probe univ a e)^4 + 2*((probe univ a e)^2 * (probe univ b e)^2)
       + (probe univ b e)^4 := by
    rw [combo_norm]
    unfold a b
    ring
  have ht : ∑ i, Complex.normSq (z i) = (∑ i, a i^2) + ∑ i, b i^2 := by
    simp only [a,b,Complex.normSq_apply,sq,sum_add_distrib]
  simp only [he,ht,sum_add_distrib,← mul_sum]
  linarith only [SignTest.fourth a univ,SignTest.fourth b univ,combo_cross a b]

end LogRank.Kelvin
