module

public import MAISO2Propagation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! Numerical conversion: any fixed positive separation forces
strictly positive excess and a uniform b⁻² log(1/excess) cost. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)] {Q I : Type} [Fintype I]
variable {ζ : ℝ} {n : ℕ} {g : Payoff Q K}

open Real
variable {m γ : ℝ} {J : ℕ}

def amp (J : ℕ) := 2+8*(2*growth J)^2
theorem amp_pos (J : ℕ) : 0 < amp J := by unfold amp; positivity

theorem choose_depth (hm : 0 < m) (hu : m ≤ 1) (J n : ℕ) (ζ : ℝ) :
    ∃ k : ℕ, 0 < k ∧ noiseTail J k n ζ ≤ m/2 ∧
      (k:ℝ) ≤ (log (8/m^2) + amp J * ((n:ℝ)*(1-2*ζ)^2))/log 4 + 1 := by
  have h4 : 0 < log 4 := log_pos (by norm_num)
  have h8 : 0 < log (8/m^2) := log_pos ((lt_div_iff₀ (by positivity)).mpr (by nlinarith))
  let Y := (log (8/m^2) + amp J * ((n:ℝ)*(1-2*ζ)^2))/log 4
  have hY : 0 < Y := by have := amp_pos J; unfold Y; positivity
  let k := ⌈Y⌉₊
  have hk : Y ≤ (k:ℝ) := Nat.le_ceil Y
  refine ⟨k,by exact_mod_cast hY.trans_le hk,?_,(Nat.ceil_lt_add_one hY.le).le⟩
  let D := momentRate (2*growth J) ζ
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (momentRate_ge _ _)
  have hlog : log D ≤ amp J*(1-2*ζ)^2 := by
    simpa [D,momentRate,amp] using log_le_sub_one_of_pos hD
  have hh : 8/m^2 * D^n ≤ (4:ℝ)^k := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
    unfold Y at hk
    apply le_trans _ ((div_le_iff₀ h4).mp hk)
    linarith only [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n)]
  unfold noiseTail
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  change D^n * (2*(1/4:ℝ)^k) ≤ _
  rw [div_pow,one_pow]
  field_simp at hh ⊢
  linarith

#print axioms choose_depth

def deficitLaw (m γ ζ : ℝ) (J n : ℕ) :=
  ∀ k : ℕ, 0 < k → m ≤ noiseTail J k n ζ + growth J ^ k * γ

theorem deficit_strict (hm : 0 < m) (hu : m ≤ 1) (hd : deficitLaw m γ ζ J n) :
    0 < γ := by
  obtain ⟨k,hk,hh,_⟩ := choose_depth hm hu J n ζ
  have hg := hd k hk
  by_contra! he
  have hc : 0 < growth J := zero_lt_one.trans_le (growth_one J)
  linarith [mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hc.le k) he]

theorem deficit_rate (hm : 0 < m) (hu : m ≤ 1) (hJ : 0 < J) :
    ∃ u c : ℝ, 0 < u ∧ 0 < c ∧
      ∀ γ ≤ u, ∀ (ζ : ℝ) (n : ℕ), deficitLaw m γ ζ J n →
        c * log (1/γ) ≤ n * (1-2*ζ)^2 := by
  let A := (log (8/m^2)/log 4+1)*log (growth J)+log (2/m)
  let B := amp J / log 4 * log (growth J)
  have h4 : 0 < log 4 := log_pos (by norm_num)
  have hG : 1 < growth J := one_lt_pow₀ (by norm_num : (1:ℝ)<3) hJ.ne'
  have hG' := log_pos hG
  have hB : 0 < B := mul_pos (div_pos (amp_pos J) h4) hG'
  refine ⟨exp (-(2*A)),1/(2*B),exp_pos _,by positivity,?_⟩
  intro γ he ζ n hd
  have hg := deficit_strict hm hu hd
  obtain ⟨k,hk,hh,hk'⟩ := choose_depth hm hu J n ζ
  have hdiv : 1/γ ≤ (2/m) * growth J ^ k := by
    rw [div_le_iff₀ hg]
    field_simp
    linarith [hd k hk]
  have hp := zero_lt_one.trans hG
  have ht := log_le_log (by positivity) hdiv
  rw [log_mul (by positivity) (by positivity),log_pow] at ht
  have hU : log (1/γ) ≤ A + B*(n * (1-2*ζ)^2) := by
    unfold A B
    apply ht.trans
    apply le_trans (add_le_add_right (mul_le_mul_of_nonneg_right hk' hG'.le) (log (2/m)))
    exact le_of_eq (by ring)
  have hL : 2*A ≤ log (1/γ) := by
    have h := log_le_log hg he
    rw [log_exp] at h
    rw [one_div,log_inv]
    linarith
  rw [one_div,inv_mul_le_iff₀ (by positivity : 0 < 2*B)]
  linarith

#print axioms deficit_strict
#print axioms deficit_rate

end
end MAIS.O2.Radius
