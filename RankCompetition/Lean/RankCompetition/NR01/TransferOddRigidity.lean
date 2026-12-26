module

public import RankCompetition.NR01.TransferOddProducts

/-! Every two-by-two minor with nonzero diagonal product
is nonzero at odd order, for distinct rows and columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace RankCompetition.NR01.Transfer.OddPower
open RankCompetition.NR01.Odd Odd.Gon

variable {n : ℕ}

lemma square_injective (hn : Odd n) {v w : ℂ} (hv : v^n = 1) (hw : w^n = 1)
    (he : v^2 = w^2) : v = w := by
  obtain ⟨k,hk⟩ := hn
  rw [hk,pow_succ,pow_mul,he,← pow_mul] at hv
  rw [hk,pow_succ] at hw
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hw) (hv.trans hw.symm)

lemma phase (hn : 0 < n) {x y v : ℂ} (hv : v^n = 1)
    (h : (x * conj v).re = (y * conj v).re) :
    x-y = (conj y - conj x) * v^2 := by
  have he := congrArg (fun z : ℝ => 2 * (z : ℂ)) h
  rw [← trace_real,← trace_real,map_mul,map_mul] at he
  simp only [starRingEnd_self_apply] at he
  linear_combination v*he - (x-y)*unit_root hn hv

lemma unique_phase (hn : Odd n) {x y v w : ℂ} (hv : v^n = 1) (hw : w^n = 1)
    (hne : x ≠ y) (h : (x * conj v).re = (y * conj v).re)
    (g : (x * conj w).re = (y * conj w).re) : v = w := by
  have h₁ := phase hn.pos hv h
  have h₂ := phase hn.pos hw g
  apply square_injective hn hv hw
  have hh : conj y - conj x ≠ 0 := by
    intro e
    rw [e,zero_mul] at h₁
    exact hne (sub_eq_zero.mp h₁)
  exact mul_left_cancel₀ hh (h₁.symm.trans h₂)

lemma re_swap (x v : ℂ) : (x * conj v).re = (v * conj x).re := by
  simp [Complex.mul_re,mul_comm]

lemma rows_equal (hn : Odd n) {a b x y : Fin n} (h : x ≠ y)
    (h₁ : slack n a x = slack n a y) (h₂ : slack n b x = slack n b y) : a = b := by
  let _ : NeZero n := ⟨hn.pos.ne'⟩
  rw [slack_root hn,slack_root hn,sub_left_inj,re_swap,re_swap (opposite a)] at h₁
  rw [slack_root hn,slack_root hn,sub_left_inj,re_swap,re_swap (opposite b)] at h₂
  exact opposite_inj hn.pos (unique_phase hn (opposite_power _) (opposite_power _)
    ((root_inj _).ne h) h₁ h₂)

lemma columns_equal (hn : Odd n) {a b x y : Fin n} (h : a ≠ b)
    (h₁ : slack n a x = slack n b x) (h₂ : slack n a y = slack n b y) : x = y := by
  let _ : NeZero n := ⟨hn.pos.ne'⟩
  rw [slack_root hn,slack_root hn,sub_left_inj] at h₁ h₂
  exact root_inj _ (unique_phase hn (is_root _) (is_root _) ((opposite_inj hn.pos).ne h) h₁ h₂)

theorem minor_ne (ho : Odd n) (hn : 3 ≤ n) {a b x y : Fin n}
    (ha : a ≠ b) (hx : x ≠ y) (hz : slack n a x * slack n b y ≠ 0) :
    slack n a x * slack n b y ≠ slack n a y * slack n b x := by
  intro he
  have hc := two_products ho he hz
  rcases alternatives (mul_pos (by norm_num : (0:ℝ) < 2) (cos_pos hn)).ne' he hc with h|h
  · exact ha (rows_equal ho hx h.1 h.2)
  exact hx (columns_equal ho ha h.1 h.2)

end RankCompetition.NR01.Transfer.OddPower
