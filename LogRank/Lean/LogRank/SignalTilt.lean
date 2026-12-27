module

public import LogRank.LogCharge

/-! A linear estimate for the change of one bounded test between
uniform input and the law conditioned on an error. Costs need not
share an upper bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open LogRank.Positive Finset Correlation

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {b : Bool} {e C : ℝ} {K p : ℕ}
    {z : X → Y → ℝ} {u : X → ℝ} {v : Y → ℝ}

theorem tilted (h : Calibrated f b K p e) (hu : Law u) (hv : Law v)
    (hz : ∀ x y, z x y ∈ Set.Icc (0:ℝ) 1) (hC : 1 ≤ C) (hc : LogRank.Positive.Cost z C) :
    mass (pair u v*z*gain f b e (Correlation.exponent K p)) ≤
      (5+2*(div u+div v))*area X Y + Real.log C*mass (pair u v*z) := by
  let G := gain f b e (Correlation.exponent K p)
  let F x y := u x*v y*(0+logCharge (u x)+logCharge (v y))
  let A x y := v y*(u x*(z x y*(G x y-Real.log C*1) -
    logCharge (u x)*(z x y*1)) - logCharge (v y)*(u x*(z x y*1)))
  have ha := (discounted h).multiply (area_pos _ _).le hC hc
  have hb := ha.left (area_pos _ _).le
    (fun x y => show 0 ≤ z x y*1 by simpa using (hz x y).1) hu.pos
  have hh := hb.right (area_pos _ _).le
    (fun x y => mul_nonneg (hu.pos x) (show 0 ≤ z x y*1 by simpa using (hz x y).1)) hv.pos
    1 le_rfl univ univ
  have hs : mass A ≤ area X Y := by
    simp only [Real.log_one,zero_mul,sub_zero,div_one] at hh
    exact hh
  have he : pair u v*z*G = A + z*F + Real.log C • (pair u v*z) := by
    funext x y
    simp only [pair,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,A,F]
    ring
  have hp x y : 0 ≤ F x y := by
    have h₁ := Real.log_nonneg (le_add_of_nonneg_right (hu.pos x) : 1 ≤ 1+u x)
    have h₂ := Real.log_nonneg (le_add_of_nonneg_right (hv.pos y) : 1 ≤ 1+v y)
    exact mul_nonneg (mul_nonneg (hu.pos _) (hv.pos _))
      (add_nonneg (add_nonneg (le_refl _) (mul_nonneg (by norm_num) h₁))
        (mul_nonneg (by norm_num) h₂))
  have ht : mass (z*F) ≤ mass F :=
    mass_mono (fun x y => mul_le_of_le_one_left (hp x y) (hz x y).2)
  change mass (pair u v*z*G) ≤ _
  rw [he,mass,box_add,box_add,← mass,← mass]
  have hw : box (Real.log C • (pair u v*z)) univ univ = Real.log C*mass (pair u v*z) := by
    simp only [box,mass,Pi.smul_apply,smul_eq_mul,mul_sum]
  rw [hw]
  apply add_le_add_left
  apply (add_le_add hs (ht.trans (price_total hu hv 0))).trans_eq
  ring

end LogRank.Signal
