module

public import TR03.ClipEqual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Equalized precision coordinates give a harmonic lower bound for the
maximum-before-minimum objective, without rotating separately for each pick. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Clip
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {i j : ι} {l : ι → ℝ} {k : ℕ}


theorem inverse_diagonal {P : Sq ι} (h : P.PosDef) (z : ι) :
    1 ≤ P z z * P⁻¹ z z := by
  let c := P z z
  have hc : 0 < c := h.diag_pos
  have h₀ : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp h.isUnit
  have h₁ := h.posSemidef.conjTranspose_mul_mul_same (1-c • P⁻¹)
  rw [conjTranspose_eq_transpose_of_trivial,transpose_sub,transpose_one,transpose_smul,
    transpose_pd h.inv,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,
    Matrix.nonsing_inv_mul _ h₀,Matrix.mul_sub,Matrix.mul_one,
    Matrix.mul_smul,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_nonsing_inv _ h₀] at h₁
  have hh := h₁.diag_nonneg (i := z)
  simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul] at hh
  apply le_of_mul_le_mul_left _ hc
  unfold c at *
  linarith only [hh]

private theorem counted (B I : Finset ι) {P : Sq ι} (hP : P.PosDef)
    {c : ℝ} (hc : 0 ≤ c) (hs : ∀ z ∈ B, P z z = c) :
    ((B \ I).card : ℝ) ≤ c * invTrace P Iᶜ := by
  have hh := pos_principal hP Iᶜ
  let f (z : ι) : ℝ := if z ∈ B then 1 else 0
  have he : (∑ z : ↥(Iᶜ), f z) = ((B \ I).card : ℝ) := by
    refine (sum_finset_coe f (Iᶜ : Finset ι)).trans ?_
    unfold f
    rw [sum_boole]
    congr 2
    ext z
    simp [and_comm]
  rw [← he,invTrace,Matrix.trace,mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  unfold f
  split
  next hz =>
    have h := inverse_diagonal hh z
    rwa [show principal P Iᶜ z z = c from hs z hz] at h
  exact mul_nonneg hc hh.inv.diag_pos.le

theorem harmonic (hl : Positive l) (B : Finset ι) (hk : 0 < k) (hb : k ≤ B.card) :
    ((B.card-k : ℕ) : ℝ) * k ≤ x k l * ∑ i ∈ B, (l i)⁻¹ := by
  have hB := card_pos.mp (lt_of_lt_of_le hk hb)
  obtain ⟨W,hw⟩ := equalize (recip l) B hB
  have hn := hb.trans (card_le_univ B)
  obtain ⟨I,hi⟩ := (x_le_iff hl hn _).mp le_rfl W
  rw [err_compl hl] at hi
  have hp : 0 < (B.card : ℝ) := by exact_mod_cast card_pos.mpr hB
  have hc : 0 ≤ (∑ i ∈ B, recip l i) / B.card :=
    div_nonneg (sum_nonneg fun z _ => (recip_pos hl z).le) hp.le
  have hu := (counted B I.val (gram_pos (recip_pos hl) W) hc hw).trans
    (mul_le_mul_of_nonneg_left hi hc)
  have hs : B.card-k ≤ (B \ I.val).card := by
    simpa only [I.property] using le_card_sdiff I.val B
  have ht := (show ((B.card-k : ℕ) : ℝ) ≤ ((B \ I.val).card : ℝ) by exact_mod_cast hs).trans hu
  rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm _ (x k l)] at ht
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb) (by positivity)).trans ht

end TR03.Clip
