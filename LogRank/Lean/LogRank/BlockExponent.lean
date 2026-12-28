module

public import LogRank.BlockQuadratic
public import LogRank.ExponentFloor

/-! Arbitrarily large counterexamples to every subquadratic exponent, with additive slack. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset
variable {n m : ℕ}


open LogRankConjecture Real

variable {C c : ℝ}

theorem choose_scale (hC : 0 < C) (hc : 0 < c) (h : c < 2) (N : ℕ) :
    ∃ m : ℕ, N ≤ m ∧ 16 ≤ m ∧
      ∀ u : ℝ, 0 ≤ u → u ≤ 262658*m → C * u^c + C < (m:ℝ)*m := by
  let a : ℝ := C * 262658^c+C
  have ha : 0 < a := by unfold a; positivity
  have he := sub_pos.mpr h
  obtain ⟨j,hj⟩ := exists_nat_gt (a^((2-c)⁻¹))
  let m := j+N+16
  have hp : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by unfold m; omega)
  have hm : (0:ℝ) < m := zero_lt_one.trans_le hp
  have hg : a^((2-c)⁻¹) < (m:ℝ) := hj.trans_le
    (by exact_mod_cast (show j ≤ m by unfold m; omega))
  have h₁ := rpow_lt_rpow (by positivity) hg he
  rw [rpow_inv_rpow ha.le he.ne', rpow_sub hm, lt_div_iff₀ (by positivity),rpow_two,sq] at h₁
  refine ⟨m,by unfold m; omega,by unfold m; omega,fun u hu ht => ?_⟩
  apply lt_of_le_of_lt _ h₁
  unfold a
  rw [add_mul,mul_assoc,← Real.mul_rpow (by norm_num) (by positivity)]
  exact add_le_add (mul_le_mul_of_nonneg_left (rpow_le_rpow hu ht hc.le) hC.le)
    (le_mul_of_one_le_right hC.le (one_le_rpow hp hc.le))

theorem beyond_square_price (hC : 0 < C) (hc : 0 < c) (h : c < 2) (N : ℕ) :
    ∃ (m : ℕ) (f : Square (64*m) → Square (64*m) → Bool),
      N ≤ m ∧ Family m f ∧
      C * (logb 2 (commMatrix f).rank)^c + C < (m:ℝ)*m ∧
      C * (262656*(m:ℝ)+2)^c + C < (m:ℝ)*m := by
  obtain ⟨m,hn,hm,h₁⟩ := choose_scale hC hc h N
  obtain ⟨f,hf⟩ := family_exists hm
  obtain ⟨hl,hu⟩ := hf.log_shape
  have hp : 16 ≤ (m:ℝ) := by exact_mod_cast hm
  exact ⟨m,f,hn,hf,h₁ _ (by linarith only [hp,hl]) (by linarith only [hp,hu]),
    h₁ _ (by positivity) (by linarith only [hp])⟩

theorem necessary_two (hC : 0 < C) (hc : 0 < c) (h : ParityGrid.WitnessAt C c) : 2 ≤ c := by
  by_contra! he
  obtain ⟨m,f,_,hf,hl,_⟩ := beyond_square_price hC hc he 0
  exact (hl.trans_le (by exact_mod_cast hf.2.1.1 :
    (m:ℝ)*m ≤ detCommComplexity f)).not_ge (h _ _ f)

theorem claim_with_two : Claim ↔
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 2 ≤ c ∧ ParityGrid.WitnessAt C c := by
  constructor
  · rintro ⟨C,hC,c,hc,h⟩
    exact ⟨C,hC,c,necessary_two hC hc h,h⟩
  rintro ⟨C,hC,c,hc,h⟩
  exact ⟨C,hC,c,by linarith only [hc],h⟩

end LogRank.BlockLift
