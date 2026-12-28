module

public import LogRank.LiftSchedule

/-! Direct rescaling settles the empty measurement schedule through degree five. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset Jet Matrix Square Compression

variable {Z : Type} {d k : ℕ} {L R ε : ℝ}

private theorem short_damp_en [Fintype Z] {p : Key Z d → ℝ}
    (hL : 1 ≤ L) (hp : p (empty Z d) = 0) :
    en (damp Z d L *ᵥ p) ≤ (L⁻¹)^2 * en p := by
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  rw [en_sum, en_sum, mul_sum]
  refine sum_le_sum fun a _ => ?_
  by_cases ha : a = empty Z d
  · simp [ha, damp_empty, hp]
  have hn : 1 ≤ a.val.length := Nat.one_le_iff_ne_zero.mpr fun h =>
    ha (Subtype.ext (List.length_eq_zero_iff.mp h))
  have hpow : (L⁻¹)^a.val.length ≤ L⁻¹ := by
    simpa only [pow_one] using
      pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hL) hn
  rw [damp_apply, ← inv_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hpow 2) (sq_nonneg _)

private theorem short_scales (hk : 1 ≤ k) (hk' : k ≤ 5) (he : 0 < ε)
    (hl : 2*(k:ℝ) ≤ L) (ht : (2*(k:ℝ)/L)^k ≤ ε) (hR : 1 ≤ R)
    (hr : ((d+d:ℕ):ℝ)+1 ≤ ε^2 * (R^(2*k+1))^2) :
    1 ≤ L ∧ (L⁻¹ * R⁻¹)^4 ≤ ε := by
  have hK : 1 ≤ 2*(k:ℝ) := by exact_mod_cast (show 1 ≤ 2*k by omega)
  have hL := hK.trans hl
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have h₁ : (L⁻¹)^5 ≤ ε := by
    refine (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hL) hk').trans ?_
    apply le_trans _ ht
    apply pow_le_pow_left₀ (by positivity)
    rw [← one_div]
    exact div_le_div_of_nonneg_right hK hL₀.le
  have h₂ : (R⁻¹)^20 ≤ ε := by
    refine (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hR)
      (show 2*k+1 ≤ 20 by omega)).trans ?_
    rw [inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [one_pow, mul_pow]
    exact (le_add_of_nonneg_left (by positivity : 0 ≤ ((d+d:ℕ):ℝ))).trans hr
  refine ⟨hL, le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) he.le ?_⟩
  calc
    _ = ((L⁻¹)^5)^4 * (R⁻¹)^20 := by ring
    _ ≤ ε^4 * ε := mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ 4) h₂
      (by positivity) (by positivity)
    _ = ε^5 := (pow_succ ε 4).symm

/-- No measurements are needed in this range, even without the lower bound on d. -/
theorem covers_empty (hk : 1 ≤ k) (hk' : k ≤ 5) : CoversFits ∅ k d 1 := by
  intro X Z _ _ z x f p a L R ε ha hoff _ hl ht hR hr _ hz hn
  dsimp only
  intro _ _ _
  obtain ⟨hL, hprice⟩ := short_scales hk hk' (ha.trans_le hoff) hl ht hR hr
  let u := damp Z d L *ᵥ p
  have hu : en u ≤ (L⁻¹)^2 :=
    (short_damp_en hL hz).trans (mul_le_of_le_one_right (sq_nonneg _) hn)
  have hz' : u (empty Z d) = 0 := (damp_empty L p).trans hz
  have hd : d ≤ d+d := by omega
  refine ⟨prolong (damp Z d R *ᵥ u), ?_, ?_⟩
  · intro i
    rw [Rounds.prolong_eval hd, dotProduct_mulVec, ← mulVec_transpose, damp_symm,
      damp_eval (zero_lt_one.trans_le hR).ne']
  rw [Rounds.prolong_en hd, one_mul]
  calc
    _ ≤ ((R⁻¹)^2 * (L⁻¹)^2)^2 := pow_le_pow_left₀ (en_nn _)
      ((short_damp_en hR hz').trans (mul_le_mul_of_nonneg_left hu (sq_nonneg _))) 2
    _ = (L⁻¹ * R⁻¹)^4 := by ring
    _ ≤ ε := hprice

theorem CoversFits.two_mem {T : Finset ℕ} {C : ℝ} (h : CoversFits T k d C)
    (hk : 6 ≤ k) (hd : 2*k ≤ d) : 2 ∈ T := by
  obtain ⟨t, ht, h₁, h₂⟩ := h.band hd (s := 1) le_rfl (by omega)
  rwa [show 2 = t by omega]

theorem not_covers_empty_six (hd : 12 ≤ d) (C : ℝ) : ¬ CoversFits ∅ 6 d C :=
  fun h => notMem_empty _ (h.two_mem le_rfl hd)

/-- For the usual cap, an empty schedule works with some prefactor exactly up to five. -/
theorem covers_empty_iff (hk : 1 ≤ k) (hd : 2*k ≤ d) :
    (∃ C : ℝ, CoversFits ∅ k d C) ↔ k ≤ 5 := by
  constructor
  · rintro ⟨C, h⟩
    by_contra! hbad
    exact notMem_empty _ (h.two_mem (by omega) hd)
  exact fun hk' => ⟨1, covers_empty hk hk'⟩

end LogRank.NilTest
