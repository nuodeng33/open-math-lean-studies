module

public import LogRank.ScaledRead
public import LogRank.SquareAdvBase

/-! An inverse scaling of the positive coefficients saves one full
factor per occupied slot. Empty rows must vanish for this estimate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.DoubleMark

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z I : Type} [Fintype Z] [Fintype I] {d : ℕ}
    {R c : ℝ} {H : Matrix (Key Z d) I ℝ}

def boost (R : ℝ) (H : Matrix (Key Z d) I ℝ) := R • (damp Z d R * H)

private theorem contract (hR : 1 ≤ R) (v : Key Z d → ℝ) (hv : v (empty Z d) = 0) :
    en (R • (damp Z d R *ᵥ v)) ≤ en v := by
  rw [en_sum,en_sum]
  refine sum_le_sum fun a _ => ?_
  rw [Pi.smul_apply,smul_eq_mul,damp_apply,← mul_assoc]
  by_cases he : a = empty Z d
  · rw [he,hv,mul_zero]
  have hn : a.val.length ≠ 0 := fun h => he (Subtype.ext (List.length_eq_zero_iff.mp h))
  have hp : 0 < R := zero_lt_one.trans_le hR
  have hb : R * (R^a.val.length)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact div_le_one_of_le₀ (le_self_pow₀ hR hn) (by positivity)
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by positivity) hb)

theorem boost_mass (hR : 1 ≤ R) (h₀ : ∀ i, H (empty Z d) i = 0) :
    Angle.mass (boost R H) ≤ Angle.mass H := by
  rw [Compression.mass_cols,Compression.mass_cols]
  exact sum_le_sum fun i _ => contract hR (H.col i) (h₀ i)

theorem boost_apply (hR : 1 ≤ R) (h₀ : ∀ i, H (empty Z d) i = 0) (v : I → ℝ) :
    en (boost R H *ᵥ v) ≤ en (H *ᵥ v) := by
  rw [boost,smul_mulVec,← mulVec_mulVec]
  exact contract hR _ (by simp [mulVec,dotProduct,h₀])

theorem boost_short (hR : 1 ≤ R) (hh : Moment.Contractive H)
    (h₀ : ∀ i, H (empty Z d) i = 0) : Moment.Contractive (boost R H) :=
  fun v => (boost_apply hR h₀ v).trans (hh v)

theorem boost_cost (hR : 1 ≤ R) (hh : Cost H c) (h₀ : ∀ i, H (empty Z d) i = 0) :
    Cost (boost R H) c :=
  fun v => (boost_apply hR h₀ v).trans (hh v)

omit [Fintype I] in
theorem boost_read (R : ℝ) (H : Matrix (Key Z d) I ℝ) (f : Key Z d → ℝ) (s : ℕ) :
    read (boost R H) f s = R^s • read H (damp Z d R *ᵥ f) s := by
  rw [boost,read_probe_smul,Rounds.scale_read]

theorem boost_energy (R : ℝ) (H : Matrix (Key Z d) I ℝ) (f : Key Z d → ℝ) (s : ℕ) :
    en (read (boost R H) f s) = R^(2*s)*en (read H (damp Z d R *ᵥ f) s) := by
  rw [boost_read,en_factor,← pow_mul,Nat.mul_comm s 2]

end LogRank.Square.Fast.DoubleMark
