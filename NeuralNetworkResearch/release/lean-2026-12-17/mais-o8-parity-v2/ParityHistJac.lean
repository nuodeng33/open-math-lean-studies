import ParityHistProp
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset
variable {ι : Type} {D : Dynamics ι} {n : ℕ} {r s : ℝ} {y : Plane}
  {w : Fin n → ι} {z : ListOf n}

open Real
variable {C κ : ℝ}

theorem exp_near_one {x t T : ℝ} (h : |x| ≤ t) (ht : t ≤ T) :
    |exp x - 1| ≤ exp T * t := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have ht0 : 0 ≤ t := (abs_nonneg _).trans h
  apply abs_le.mpr
  constructor
  · have he : t ≤ exp T * t := le_mul_of_one_le_left ht0 (one_le_exp_iff.mpr (ht0.trans ht))
    linarith [add_one_le_exp x]
  · have he : exp x * (-x+1) ≤ 1 := by
      have hl := mul_le_mul_of_nonneg_left (add_one_le_exp (-x)) (exp_pos x).le
      rwa [←exp_add,add_neg_cancel,exp_zero] at hl
    exact (show exp x - 1 ≤ exp x * x by linarith only [he]).trans
      ((mul_le_mul_of_nonneg_left hu (exp_pos x).le).trans (mul_le_mul_of_nonneg_right
        (exp_le_exp.mpr (hu.trans ht)) ht0))

theorem rel_approx {a b t T : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : |log a - log b| ≤ t) (ht : t ≤ T) :
    abs (|a|⁻¹ / |b|⁻¹ - 1) ≤ exp T * t := by
  have hl : abs (log |b| - log |a|) ≤ t := by rwa [log_abs,log_abs,abs_sub_comm]
  have hr := exp_near_one hl ht
  rw [inv_div_inv]
  rwa [exp_sub,exp_log (abs_pos.mpr hb),exp_log (abs_pos.mpr ha)] at hr

def ratioCost (G : Cone D) (C κ : ℝ) := exp (budget G C κ * D.R) * budget G C κ

/-- Reciprocal absolute determinant of the actual forward map on the
initial fixed-radius slice. This is the change of variables weight. -/
def jac (D : Dynamics ι) (w : Fin n → ι) (r : ℝ) (i : Fin (n+1))
    (v : Base) : ℝ := |(fderiv ℝ (baseMap D w r i) v).det|⁻¹

theorem C7 (L : Local D) (G : Cone D) (c : InverseControl D C κ)
    (e : EndData D r s y) {x : ListOf n} (h : path D w r s y x) (h' : path D w 0 s y z)
    (j : Fin (n+1)) :
    DifferentiableAt ℝ (baseMap D w r j) (x 0).2 ∧
    DifferentiableAt ℝ (baseMap D w 0 j) (z 0).2 ∧
    0 < jac D w r j (x 0).2 ∧ 0 < jac D w 0 j (z 0).2 ∧
    |jac D w r j (x 0).2 / jac D w 0 j (z 0).2 - 1| ≤ ratioCost G C κ * r := by
  obtain ⟨_,U,V,_,hu,hv,h1,h2,hb⟩ := propagated L G c e h h' j
  have hx := carries_base hu
  have hz := carries_base hv
  refine ⟨hx.differentiableAt,hz.differentiableAt,?_⟩
  unfold jac
  rw [hx.fderiv,hz.fderiv]
  refine ⟨inv_pos.mpr (abs_pos.mpr h1),inv_pos.mpr (abs_pos.mpr h2),?_⟩
  have hg := budget_nn G c
  have hnn : 0 ≤ scaleAt G r j.val := mul_nonneg e.hr.1 (pow_nonneg D.ht.le _)
  have hb' := hb.trans (mul_le_mul_of_nonneg_left (sub_le_self r hnn) hg)
  rw [ratioCost,mul_assoc]
  exact rel_approx h1 h2 hb' (mul_le_mul_of_nonneg_left e.hr.2 hg)

theorem baseMap_last (h : path D w r s y z) :
    baseMap D w r (Fin.last n) (z 0).2 = (s,y) := by
  rw [baseMap,run_path h,h.2.2.1]

end MAIS.CoinLine.Parity.History

