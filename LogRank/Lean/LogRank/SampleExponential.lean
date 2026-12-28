module

public import LogRank.SampleTail

/-! A finite sum over exponential levels, with no limiting interchange. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Moment

open Finset Matrix Real
variable {I J Y : Type} [Fintype I] [Fintype J]
  {U V T : Finset Y} {K : ℝ} {w : Y → I → ℝ}

theorem exp_small {a b : ℝ} (hb : 0 ≤ b) (h : 1 ≤ b * (-a+1)) : exp a ≤ b := by
  apply le_of_mul_le_mul_right _ (exp_pos (-a))
  rw [← exp_add,add_neg_cancel,exp_zero]
  exact h.trans (mul_le_mul_of_nonneg_left (add_one_le_exp _) hb)

theorem exp_margin (n : ℕ) :
    (exp ((10+6*((n:ℝ)+1))/64) - exp ((10+6*(n:ℝ))/64)) * (2 * exp (-(n:ℝ))) ≤
      3/4 * exp ((6/64-1)*(n:ℝ)) - 3/4 * exp ((6/64-1)*((n:ℝ)+1)) := by
  have h₁ : exp ((6:ℝ)/64) ≤ 1+1/8 := exp_small (by norm_num) (by norm_num)
  have h₂ : exp ((10:ℝ)/64) ≤ 6/5 := exp_small (by norm_num) (by norm_num)
  have h₃ : exp ((6:ℝ)/64-1) ≤ 3/5 := exp_small (by norm_num) (by norm_num)
  have hf : exp ((10+6*(n:ℝ))/64) * exp (-(n:ℝ)) =
      exp (10/64) * exp ((6/64-1)*(n:ℝ)) := by rw [← exp_add,← exp_add]; congr 1; ring
  have he : exp ((10+6*((n:ℝ)+1))/64) - exp ((10+6*(n:ℝ))/64) =
      (exp (6/64)-1)*exp ((10+6*(n:ℝ))/64) := by
    rw [sub_mul,← exp_add,one_mul]
    congr 2
    ring
  rw [he,show (6/64-1)*((n:ℝ)+1) = (6/64-1)*(n:ℝ) + (6/64-1) by ring,exp_add]
  have hs : exp (6/64)-1 ≤ (1:ℝ)/8 := by linarith only [h₁]
  have h := mul_le_mul hs h₂ (exp_pos _).le (by norm_num)
  have hu := mul_le_mul_of_nonneg_right h (exp_pos ((6/64-1)*(n:ℝ))).le
  rw [mul_assoc _ (exp (10/64)),← hf] at hu
  linarith only [hu,mul_le_mul_of_nonneg_left h₃ (exp_pos ((6/64-1)*(n:ℝ))).le]

def capAt (n : ℕ) (v : ℝ) := exp (min v (10+6*(n:ℝ))/64)

theorem cap_step (v : ℝ) (n : ℕ) :
    capAt (n+1) v ≤ capAt n v +
      (exp ((10+6*((n:ℝ)+1))/64) - exp ((10+6*(n:ℝ))/64)) *
        (if 10+6*(n:ℝ) < v then 1 else 0) := by
  unfold capAt
  rw [Nat.cast_add,Nat.cast_one]
  split
  · rename_i h
    rw [min_eq_right h.le,mul_one,add_sub_cancel]
    exact exp_le_exp.mpr (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  rename_i h
  rw [min_eq_left (le_of_not_gt h),min_eq_left (by linarith only [h]),mul_zero,add_zero]

theorem cap_average {g : Y → ℝ} (hu : U.Nonempty)
    (h : ∀ s : ℝ, avg U (fun i => if 10+6*s < g i then 1 else 0) ≤ 2 * exp (-s))
    (n : ℕ) :
    avg U (fun i => capAt n (g i)) ≤ 2-3/4 * exp ((6/64-1)*(n:ℝ)) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,mul_zero,exp_zero]
    apply avg_le hu
    intro y _
    apply le_trans _ (exp_small (a := 10/64) (by norm_num) (by norm_num))
    apply exp_le_exp.mpr
    simp only [Nat.cast_zero,mul_zero,add_zero]
    exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  | succ n ih =>
    have hstep := avg_mono (U := U) fun i _ => cap_step (g i) n
    rw [avg_add,avg_mul] at hstep
    have hp : 0 ≤ exp ((10+6*((n:ℝ)+1))/64) - exp ((10+6*(n:ℝ))/64) :=
      sub_nonneg.mpr (exp_le_exp.mpr (by linarith))
    rw [Nat.cast_succ]
    exact hstep.trans ((add_le_add ih ((mul_le_mul_of_nonneg_left (h n) hp).trans
      (exp_margin n))).trans (by linarith))

theorem tail_to_exp {g : Y → ℝ} (hu : U.Nonempty)
    (h : ∀ s : ℝ, avg U (fun i => if 10+6*s < g i then 1 else 0) ≤ 2 * exp (-s)) :
    avg U (fun i => exp (g i / 64)) ≤ 2 := by
  obtain ⟨y,_,hy⟩ := exists_max_image U g hu
  obtain ⟨n,hn⟩ := exists_nat_gt (g y)
  have he : avg U (fun i => exp (g i / 64)) = avg U (fun i => capAt n (g i)) := by
    apply avg_congr
    intro i hi
    unfold capAt
    rw [min_eq_left (by linarith only [hy i hi,hn,Nat.cast_nonneg (α := ℝ) n])]
  rw [he]
  exact (cap_average hu h n).trans (sub_le_self _ (by positivity))

theorem Regular.pair_exp {Q : Matrix J (I × I) ℝ} (h : Regular K w U) (hK : 1 < K)
    (hw : ∀ i, w i ⬝ᵥ w i ≤ 1) (hQ : Contractive Q)
    (hg : avg U (fun i => avg U (paired Q w i)) ≤ K⁻¹) :
    avg U (fun i => avg U (fun j => exp (K * paired Q w i j / 64))) ≤ 2 := by
  change both U (fun i j => exp (K * paired Q w i j / 64)) ≤ 2
  rw [both_prod]
  apply tail_to_exp (h.1.product h.1)
  intro s
  rw [← both_prod U (fun i j => if 10+6*s < K*paired Q w i j then 1 else 0)]
  exact h.pair_tail hK hw hQ hg s

end LogRank.Moment
