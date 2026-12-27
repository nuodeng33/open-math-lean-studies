module

public import LogRank.GridContraction
public import LogRank.RelativeSignal

/-! Uniform moment estimate for a single row. The additive floor
is charged only after the common neighborhood becomes very small. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grid

open Finset LogRank.Positive Correlation
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {b : Bool} {n m k D R : ℕ}

open Signal

omit [Nonempty X] in
theorem avg_le {g h : X → ℝ} (hh : ∀ i, g i ≤ h i) : avg g ≤ avg h :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => hh i) (by positivity)

theorem avg_const (X : Type) [Fintype X] [Nonempty X] (z : ℝ) :
    avg (fun _ : X => z) = z := by
  rw [avg,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]

theorem avg_affine (g : X → ℝ) (a c : ℝ) :
    avg (fun i => a*g i + c) = a*avg g + c := by
  rw [avg,sum_add_distrib,← mul_sum,add_div,mul_div_assoc]
  exact congrArg (fun u : ℝ => a*avg g + u) (avg_const X c)

theorem DenseErrors.shrink (h : DenseErrors f b D n) (hn : 0 < n) (hd : 0 < D)
    (B : Finset Y) :
    avg (fun x => frac (neighbors f b x B) ^ side D n) ≤
      (scale n)⁻¹ * frac B ^ side D n + ((scale n)⁻¹ ^ 2)^side D n := by
  classical
  let A := Grid.slow f b D B
  let z := frac B
  let t := (scale n)⁻¹
  let M := side D n
  have ht : 0 < t := inv_pos.mpr (scale_pos _)
  have hz : 0 ≤ z := (frac_range _).1
  have sub (x : X) : frac (neighbors f b x B) ≤ z :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)
  by_cases hb : t^2 < z
  · let g (x : X) : ℝ := if x ∈ A then 1 else 0
    have hg : avg g = frac A := by
      simp only [avg,g,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,
        mul_one,frac]
    have hh (x : X) :
        frac (neighbors f b x B) ^ M ≤ z^M * g x + t^2*z^M := by
      by_cases he : x ∈ A
      · rw [show g x = 1 from ite_eq_left he,mul_one]
        exact (pow_le_pow_left₀ (frac_range _).1 (sub x) _).trans (le_add_of_nonneg_right
          (by positivity))
      rw [show g x = 0 from ite_eq_right he,mul_zero,zero_add]
      have hr : frac (neighbors f b x B) ≤ keep D*z := le_of_not_ge
        fun hge => he (mem_filter.mpr ⟨mem_univ _,hge⟩)
      apply (pow_le_pow_left₀ (frac_range _).1 hr M).trans
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (keep_pow hd n) (pow_nonneg hz _)
    apply (avg_le hh).trans
    rw [avg_affine,hg]
    have hx : 2*t^2 ≤ t := by
      rw [show 2*t^2=2/(scale n)^2 by unfold t; field_simp [(scale_pos n).ne']]
      rw [div_le_iff₀ (pow_pos (scale_pos _) _),sq,← mul_assoc]
      simpa only [t,inv_mul_cancel₀ (scale_pos n).ne',one_mul] using scale_two hn
    apply le_trans _ (le_add_of_nonneg_right (pow_nonneg (sq_nonneg _) M))
    change z^M * frac A + t^2*z^M ≤ t*z^M
    have hm : frac A ≤ t^2 := h.slow B hb
    linarith only [mul_le_mul_of_nonneg_left hm (pow_nonneg hz M),
      mul_le_mul_of_nonneg_right hx (pow_nonneg hz M)]
  apply (avg_le (fun x => pow_le_pow_left₀ (frac_range (neighbors f b x B)).1
    ((sub x).trans (le_of_not_gt hb)) M)).trans
  rw [avg_const]
  exact le_add_of_nonneg_left (mul_nonneg ht.le (pow_nonneg hz _))

end LogRank.Grid
