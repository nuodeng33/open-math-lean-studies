module

public import LogRank.LensLeftRemainder

/-! An exact action of the transpose suffices for the pairing test. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Lens.Left

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression MatchScale
variable {d p t a e r : ℕ}

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {V : Finset Y}

structure Witness (Q : Matrix Z (H × L) ℝ) (d t : ℕ) (V : Finset Y) where
  v : V → H → ℝ
  w : V → L → ℝ
  B : V → Matrix H L ℝ
  c : V → Z → ℝ
  left : ∀ i, v i ⬝ᵥ v i = 1
  right : ∀ i, w i ⬝ᵥ w i = 1
  apply_right : ∀ i, (B i)ᵀ *ᵥ v i = w i
  short : ∀ i, opLE (B i) 2
  budget : ∀ i, c i ⬝ᵥ c i ≤ ((t^d:ℕ):ℝ)^2
  lift : ∀ i, flat (B i) = Qᵀ *ᵥ c i
  tail : (∑ i, ∑ j, if ¬ Frost.Split Q d t (v i) (w j) then (1:ℝ) else 0)
      ≤ 2 * exp (-(t:ℝ)^(2*d+3)) * (V.card:ℝ)^2

open Match
variable {v : H → ℝ} {w : L → ℝ} {B : Matrix H L ℝ}

theorem half_contract (hv : v ⬝ᵥ v = 1) (h : Bᵀ *ᵥ v = w)
    (hb : opLE B 2) :
    Contract (((2:ℝ)⁻¹ • (B - vecMulVec v w))ᵀ) := by
  have hs := (hb.normalize (by norm_num)).trans
  intro x
  have h1 : (B - vecMulVec v w)ᵀ *ᵥ x = Bᵀ *ᵥ x - (v ⬝ᵥ x) • w := by
    rw [transpose_sub, transpose_vecMulVec, sub_mulVec]
    congr 1
    funext i
    simp only [mulVec, vecMulVec_apply, dotProduct, mul_assoc, ← mul_sum,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hh := hs (x - (v ⬝ᵥ x) • v)
  rw [transpose_smul, test_scale, test, mulVec_sub, mulVec_smul, h, ← h1] at hh
  change test _ _ ≤ _
  rw [transpose_smul, test_scale, test]
  refine hh.trans ?_
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_dotProduct, dotProduct_smul, hv, dotProduct_comm x v]
  simp only [smul_eq_mul]
  nlinarith [sq_nonneg (v ⬝ᵥ x)]

theorem mass_sub (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1)
    (h : Bᵀ *ᵥ v = w) :
    mMass (B - vecMulVec v w) = mMass B - 1 := by
  have hm (M : Matrix H L ℝ) : mMass M = mMass Mᵀ := by
    simp only [mMass, transpose_apply]
    exact sum_comm
  rw [hm, transpose_sub, transpose_vecMulVec, Match.mMass_sub hw hv h, ← hm]

theorem match_error (ha : (t^d)^2 ≤ a) :
    (18:ℝ)^((d+1)*a) * ((spread d:ℝ)^((d+1)*a-d*a))⁻¹ *
      exp (((t^d:ℕ):ℝ)^2) ≤ 1/2^(d*a) := by
  have hx : exp (((t^d:ℕ):ℝ)^2) ≤ (4:ℝ)^a := by
    apply le_trans (exp_le_exp.mpr (by rw [mul_one]; exact_mod_cast ha :
      ((t^d:ℕ):ℝ)^2 ≤ (a:ℝ)*1))
    rw [exp_natCast_mul]
    exact pow_le_pow_left₀ (exp_pos _).le exp_unit_bound _
  apply le_trans (mul_le_mul_of_nonneg_left hx (by positivity))
  rw [show (d+1)*a-d*a = a by rw [Nat.add_mul,Nat.one_mul,Nat.add_sub_cancel_left]]
  rw [le_div_iff₀ (by positivity),
    pow_mul, ← inv_pow, pow_mul (2:ℝ), ← mul_pow, ← mul_pow, ← mul_pow]
  apply pow_le_one₀ (by positivity)
  rw [show (18:ℝ)^(d+1) * (spread d:ℝ)⁻¹ * 4 * 2^d = 1 by
    unfold MatchScale.spread
    push_cast
    field_simp]

end LogRank.Lens.Left
