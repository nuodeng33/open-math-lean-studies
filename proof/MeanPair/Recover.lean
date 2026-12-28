module

public import MeanPair.Recipe

/-! MEAN-PAIR. Guarded row data determine a unique choice of the six reconstruction parameters. -/
@[expose] public section
namespace MultiplicationBudget.MeanPair
open Polynomial
noncomputable section

variable {m n k i : ℕ} {M D S T L A U V p q : ℝ[X]}

variable {a b d e u v w z μ : ℝ} {H Y r f g P Q : ℝ[X]}

variable {x : Recipe}

lemma Recipe.Fits.pivot_eq (h : x.Fits D r a b) :
    x.z * pivot D r a b = 2*r.coeff 10*r.coeff 9 := by
  unfold pivot
  linear_combination x.z*h.rseven-r.coeff 9*h.rten-r.coeff 10*h.rnine

lemma Recipe.Fits.unique (h : x.Fits D r a b) (he : OpenRows D r a b) :
    x = recover D r a b := by
  have hz : x.z ≠ 0 := by
    intro hz
    exact he.1 (h.rten.trans (by rw [hz,zero_mul]))
  have hz' := (eq_div_iff he.2.2).mpr h.pivot_eq
  have hu : D.coeff 10-a+r.coeff 10/x.z = x.u := by
    rw [h.rten,mul_div_cancel_left₀ _ hz];ring
  have hv : D.coeff 9-b+r.coeff 9/x.z = x.v := by
    rw [h.rnine,mul_div_cancel_left₀ _ hz];ring
  have hd : D.coeff 10-x.u = x.d := by linarith only [h.ten]
  have hk : D.coeff 9-x.v = x.e := by linarith only [h.nine]
  have hw : D.coeff 7-x.u*x.e-x.v*x.d = x.w := by linarith only [h.seven]
  simp only [recover,←hz',hu,hv,hd,hk,hw]

end
end MultiplicationBudget.MeanPair
