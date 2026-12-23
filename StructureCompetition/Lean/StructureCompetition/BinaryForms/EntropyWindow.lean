module

public import StructureCompetition.BinaryForms.BinomialPeak

/-! Two-sided binomial entropy bounds including both endpoints and the additive logarithmic loss. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d k : ℕ}

theorem entropy_expand (s : ℝ) : binEntropy s= -(s*log s)-((1-s)*log (1-s)) := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,Real.negMulLog_eq_neg]
  ring

theorem mass_entropy (hk : k<d) :
    binMass d (k/d) k=(d.choose k:ℝ)/exp (d*binEntropy (k/d)) := by
  have hd := Nat.zero_lt_of_lt hk
  by_cases hz : k=0
  · simp [hz,binMass]
  let s := (k:ℝ)/d
  have hs : 0<s := by unfold s;positivity
  have hu : s<1 := (div_lt_one (by positivity : 0<(d:ℝ))).mpr (by exact_mod_cast hk)
  have he : d*s=(k:ℝ) := mul_div_cancel₀ _ (by positivity)
  have ht : -(d*binEntropy s)=k*log s+((d-k:ℕ):ℝ)*log (1-s) := by
    rw [entropy_expand,Nat.cast_sub hk.le,←he]
    ring
  rw [binMass,div_eq_mul_inv (d.choose k:ℝ),←Real.exp_neg]
  change s^k*(1-s)^(d-k)*_=_*exp (-(d*binEntropy s))
  rw [ht,Real.exp_add,Real.exp_natCast_mul,Real.exp_natCast_mul,Real.exp_log hs,
    Real.exp_log (sub_pos.mpr hu),mul_comm]

theorem entropy_window (hd : 0<d) (hk : k≤d) :
    exp (d*binEntropy (k/d))/(d+1)≤(d.choose k:ℝ) ∧
      (d.choose k:ℝ)≤exp (d*binEntropy (k/d)) := by
  rcases hk.eq_or_lt with rfl|hl
  · rw [div_self (by positivity : (k:ℝ)≠0),Real.binEntropy_one,mul_zero,Real.exp_zero,
      Nat.choose_self,Nat.cast_one]
    exact ⟨(div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k]),le_rfl⟩
  obtain ⟨h₁,h₂⟩ := mass_peak hl
  rw [mass_entropy hl,div_le_div_iff₀ (by positivity) (exp_pos _),one_mul] at h₁
  rw [mass_entropy hl,div_le_one (exp_pos _)] at h₂
  exact ⟨(div_le_iff₀ (by positivity)).mpr h₁,h₂⟩

theorem log_entropy_window (hd : 0<d) (hk : k≤d) :
    d*binEntropy (k/d)-log (d+1)≤log (d.choose k) ∧ log (d.choose k)≤d*binEntropy (k/d) := by
  obtain ⟨h₁,h₂⟩ := entropy_window hd hk
  have he := Real.log_le_log (by positivity) h₁
  rw [Real.log_div (exp_pos _).ne' (by positivity),Real.log_exp] at he
  exact ⟨he,(Real.log_le_iff_le_exp (Nat.cast_pos.mpr (Nat.choose_pos hk))).mpr h₂⟩

end
end StructureCompetition.BinaryForms
