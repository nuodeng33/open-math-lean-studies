import MAISO4Strong
/-! # Orthogonal singleton with two arbitrary small nuisance coefficients -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform

variable {q K a g b t : ℝ}

theorem center_gap (hq : 0 ≤ q) (hu : q ≤ 1) (x g b : ℝ) :
    (∫ y, q * gap x (g*y+b) ∂coordinateLaw (1-q)) =
      q*(gap x (off q g b)+(255/256)*g^2*sigma q) := by
  rw [integral_const_mul]
  congr 1
  rw [←center_two hq hu _ (x*g+2*(255/256)*g*off q g b) _]
  apply integral_congr_ae
  filter_upwards with y
  unfold gap off
  ring

theorem single_strong (h : Reference q K) (ha : 1/2 ≤ a)
    (hn : ∀ y ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1, -1/1024 ≤ g*y+(t*x+b)) :
    q/100*penalty (a-1) (off q (g+t) b) +
      (3/10)*q^2*(g^2+t^2) ≤ L q a g t b := by
  have hq := h.hq
  have hu : q ≤ 1 := by linarith only [h.hu]
  have hS : 0 ≤ 1-q := sub_nonneg.mpr hu
  letI := coordinateLaw_probability hS (sub_le_self _ hq.le)
  have inner (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      q*(gap (a-1) (off q g (t*x+b))+(255/256)*g^2*sigma q) ≤ T q a g (t*x+b) := by
    rw [← center_gap hq.le hu]
    refine integral_mono_ae (coordinate_integrable _ (by unfold gap; fun_prop))
      (coordinate_integrable _ (by fun_prop)) ?_
    filter_upwards [coordinateLaw_ae_unit (1-q)] with y hy
    have hh := U_touch ha (b:=0) le_rfl (hn y hy x hx) 1
    rw [R]
    refine le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left ?_ hq.le)
    simpa [gap,base] using hh
  have hh : q*(gap (a-1) (off q (g+t) b)+(255/256)*t^2*sigma q)+
      q*((255/256)*g^2*sigma q) ≤ L q a g t b := by
    rw [show off q (g+t) b = off q t (off q g b) by unfold off;ring, ←center_gap hq.le hu]
    have hn' : q*(255/256*g^2*sigma q) =
        (∫ _ : ℝ, q*(255/256*g^2*sigma q) ∂coordinateLaw (1-q)) := by simp
    rw [hn',←integral_add (coordinate_integrable _ (by unfold gap; fun_prop)) (integrable_const _)]
    refine integral_mono_ae (coordinate_integrable _ (by unfold gap; fun_prop))
      (coordinate_integrable _ (by fun_prop)) ?_
    filter_upwards [coordinateLaw_ae_unit (1-q)] with x hx
    rw [←mul_add,show t*x+off q g b = off q g (t*x+b) by unfold off;ring]
    exact inner x hx
  have he : 3/10*q^2 ≤ q*(255/256)*sigma q := by
    linarith only [mul_le_mul_of_nonneg_left (sig_floor hq h.hu) hq.le,sq_nonneg q]
  unfold penalty
  linarith only [hh,mul_le_mul_of_nonneg_right he (show 0 ≤ g^2+t^2 by positivity),
    mul_le_mul_of_nonneg_left (gap_bound (a-1) (off q (g+t) b)) hq.le,
    mul_nonneg hq.le (show 0 ≤ (a-1)^2+(off q (g+t) b)^2 by positivity)]

#print axioms single_strong

end
end MAIS.O4.Endpoint
