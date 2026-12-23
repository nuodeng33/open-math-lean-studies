module

public import DiffuseObstruction.FiniteLaw

@[expose] public section
namespace MultiplicationBudget.DiffuseObstruction
open Packing Packing.Scale Pools CutRanks Variations AlgebraicBoundary Finset SharpLimits Specialization
noncomputable section

open Filter Topology SecondTerm

structure Parameters (K h R j : ℕ) (γ C₀ C η : ℝ) : Prop where
  capacity : K ≤ h
  large : 12 ≤ h
  early : K+2 ≤ γ*(h:ℝ)
  first : 2*C₀ ≤ 32*h
  strong : 2 ≤ η*h
  exponent : 0 < η
  depth : 0 ≤ C
  launch : 0 < j
  enough : 256*budget h ≤ 2^j
  length : 256*(C*rate h) ≤ (2:ℝ)^j
  wide : 8 ≤ R
  narrow : (toll R^3)^(2^j) ≤ 2

variable {m n h R j t r p K : ℕ} {γ C₀ C η : ℝ}

theorem parameters (K : ℕ) (hg : 0 < γ) (hp : 0 ≤ C) (C₀ : ℝ) (he : 0 < η) :
    ∃ h R j : ℕ, Parameters K h R j γ C₀ C η := by
  obtain ⟨h,hb⟩ := exists_nat_gt
    (max (max (K:ℝ) 12) (max (((K:ℝ)+2)/γ) (max C₀ (2/η))))
  simp only [max_lt_iff] at hb
  obtain ⟨⟨hK,hL⟩,hγ,h₀,hη⟩ := hb
  let d := ⌈256*(C*rate h)⌉₊
  let j := 256*budget h+d+1
  have hj : 256*budget h+d ≤ 2^j := (Nat.le_succ _).trans Nat.lt_two_pow_self.le
  obtain ⟨R,hr,nr⟩ := narrow j
  refine ⟨h,R,j,by exact_mod_cast hK.le,by exact_mod_cast hL.le,?_,?_,?_,he,hp,
    by unfold j;omega,by omega,?_,hr,nr⟩
  · linarith only [(div_lt_iff₀ hg).mp hγ]
  · linarith only [h₀,hL]
  · linarith only [(div_lt_iff₀ he).mp hη]
  apply (Nat.le_ceil _).trans
  exact_mod_cast (show d ≤ 2^j by omega)

lemma full_scale (lh : 12 ≤ h) :
    ∀ᶠ n : ℕ in atTop, Efficient n (totalCost n) h (cycles n h) := by
  have ph : 0 < h := by omega
  have hp : (0:ℝ) < h := by positivity
  have lim : Tendsto (fun n : ℕ => T n/n) atTop (𝓝 0) := by
    simpa only [pow_one] using BudgetAsymptotics.Segment.negligible_power 1
  have small := (lim.const_mul (2*(h:ℝ)))
  rw [mul_zero] at small
  filter_upwards [eventually_gt_atTop 0,T_atTop.eventually_gt_atTop (rate h:ℝ),
    small.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<2)),enough_time ph]
    with n pn tn cheap high
  have top := lt_of_le_of_lt (Nat.cast_nonneg _) tn
  obtain ⟨_,tm,pt⟩ := time ph top
  refine ⟨lh,pt,high,(cap ph pn top).1,?_⟩
  have cost : 2*(h:ℝ)*(T n/n) < 2 := cheap
  rw [←mul_div_assoc,div_lt_iff₀ (by positivity)] at cost
  have hle : (10:ℝ)+2 ≤ h := by norm_num; exact_mod_cast lh
  have le : (h:ℝ)*steps h (cycles n h)+10*n ≤ h*(n:ℝ) := by
    linarith only [cost,mul_lt_mul_of_pos_left (show (steps h (cycles n h):ℝ) < 2*T n by
      linarith only [tm,tn]) hp,mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg (α:=ℝ) n)]
  rw [sub_self,zero_add]
  linarith only [mul_le_mul_of_nonneg_right le (Nat.cast_nonneg (α:=ℝ) n)]

end
end MultiplicationBudget.DiffuseObstruction
