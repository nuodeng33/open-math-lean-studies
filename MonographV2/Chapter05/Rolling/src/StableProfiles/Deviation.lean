module

public import StableProfiles.Top

@[expose] public section
namespace MultiplicationBudget.StableProfiles
open ReverseBounds LocalFlags Finset MeasureTheory
noncomputable section

namespace Row

variable (p q : Row)

lemma dev_integrable (a : ℝ) :
    Integrable (fun t => p.ρ t * |q.ρ t-a|) := by
  have h := ((p.density.product _ q.int).sub (p.int.mul_const a)).abs
  convert h using 1
  funext t
  change _ = |p.ρ t*q.ρ t-p.ρ t*a|
  rw [←mul_sub,abs_mul,abs_of_nonneg (p.bounds _).1]

lemma dev_nonneg : 0 ≤ p.dev q := integral_nonneg fun t =>
  mul_nonneg (p.bounds t).1 (abs_nonneg _)

lemma dev_at (a : ℝ) : p.dev q ≤ 2*∫ t, p.ρ t * |q.ρ t-a| := by
  have cmp : |p.E q-a| ≤ ∫ t, p.ρ t * |q.ρ t-a| := by
    have eq : ∫ t, (p.ρ t*q.ρ t-p.ρ t*a) = p.E q-a := by
      rw [integral_sub (p.density.product _ q.int) (p.int.mul_const a),integral_mul_const,
        p.unit,one_mul,E,overlap]
    rw [←eq]
    apply (abs_integral_le_integral_abs).trans_eq
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t => by
      dsimp only
      rw [←mul_sub,abs_mul,abs_of_nonneg (p.bounds _).1]
  have h : p.dev q ≤ ∫ t, p.ρ t * |q.ρ t-a| + p.ρ t*|p.E q-a| := by
    apply integral_mono (p.dev_integrable q _) ((p.dev_integrable q a).add
      (p.int.mul_const _))
    intro t
    change p.ρ t * |q.ρ t-p.E q| ≤ _ + _
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left (by
      rw [abs_sub_comm (p.E q) a]
      exact abs_sub_le _ _ _) (p.bounds t).1
  rw [integral_add (p.dev_integrable q a) (p.int.mul_const _),integral_mul_const,p.unit,
    one_mul] at h
  linarith only [cmp,h]

lemma dev_small : p.dev q ≤ 2*p.E q := by
  have h := p.dev_at q 0
  simp_rw [sub_zero,abs_of_nonneg (q.bounds _).1] at h
  exact h

lemma dev_large : p.dev q ≤ 2*(1-p.E q) := by
  apply (p.dev_at q 1).trans_eq
  have eq (t : ℝ) : p.ρ t*|q.ρ t-1| = p.ρ t-p.ρ t*q.ρ t := by
    rw [abs_of_nonpos (sub_nonpos.mpr (q.bounds _).2)]
    ring
  simp_rw [eq]
  rw [integral_sub p.int (p.density.product _ q.int),p.unit]
  rfl

lemma dev_mid : p.dev q ≤ 1-2*p.E q+2*q.x := by
  apply (p.dev_at q (1/2)).trans
  rw [←integral_const_mul]
  have h : ∫ t, 2*(p.ρ t*|q.ρ t-1/2|) ≤
      ∫ t, (p.ρ t-2*(p.ρ t*q.ρ t))+2*q.top t := by
    apply integral_mono ((p.dev_integrable q _).const_mul _)
      ((p.int.sub ((p.density.product _ q.int).const_mul _)).add (q.top_int.const_mul _))
    intro t
    change 2*(p.ρ t*|q.ρ t-1/2|) ≤ (p.ρ t-2*(p.ρ t*q.ρ t))+2*q.top t
    rw [mul_left_comm,q.half_gap]
    have le := mul_le_of_le_one_left (show 0 ≤ q.top t from (band_bounds ..).1) (p.bounds t).2
    linarith only [le]
  rw [integral_add (f := fun t => p.ρ t-2*(p.ρ t*q.ρ t)) (p.int.sub ((p.density.product _ q.int).const_mul _))
    (q.top_int.const_mul _),integral_sub p.int ((p.density.product _ q.int).const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,q.top_area,p.unit] at h
  rw [integral_const_mul]
  exact h

end Row

end
end MultiplicationBudget.StableProfiles
