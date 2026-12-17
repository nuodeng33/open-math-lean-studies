module

public import MAISO2Compare

@[expose] public section

/-! Explicit logarithmic budget and error conversion, uniform in
the flip rate. No e.g. hidden log-log term from per-cut amplification. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)] {Q I : Type} [Fintype I]
variable {ζ : ℝ} {n : ℕ} {g : Payoff Q K}

open MAIS.O2.Sparse
variable {P H : Type} [Fintype P] [Fintype H] {W : H → Type} [∀ b, Fintype (W b)]
    {A : MatrixData K P W} {N : Family K} {δ ε α h lam L d Z : ℝ}


def comparisons (b ε : ℝ) : ℕ := ⌈72 * Real.log (1/ε)/b^2⌉₊

variable {b : ℝ}

theorem comparisons_bound (hb : 0 < b) (hu : b ≤ 1) (he : 0 < ε)
    (he' : ε ≤ Real.exp (-1)) :
    (comparisons b ε:ℝ)*b^2 ≤ 73*Real.log (1/ε) ∧
    decay b ^ comparisons b ε ≤ ε^3 := by
  have hlog : 1 ≤ Real.log (1/ε) := by
    rw [one_div,Real.log_inv]
    linarith [Real.log_le_log he he',Real.log_exp (-1)]
  have hb' := sq_pos_of_pos hb
  have hlow : 72 * Real.log (1/ε) ≤ (comparisons b ε:ℝ)*b^2 :=
    (div_le_iff₀ hb').mp (Nat.le_ceil _)
  constructor
  · have hg := Nat.ceil_lt_add_one (show 0 ≤ 72*Real.log (1/ε)/b^2 from
      div_nonneg (by linarith) hb'.le)
    have hg' := mul_lt_mul_of_pos_right hg hb'
    rw [add_mul,div_mul_cancel₀ _ hb'.ne'] at hg'
    unfold comparisons
    nlinarith
  · have hd : 0 ≤ decay b := by unfold decay;nlinarith
    have hk : decay b ≤ Real.exp (-(b^2/24)) := by
      unfold decay
      linarith [Real.add_one_le_exp (-(b^2/24))]
    apply le_trans (pow_le_pow_left₀ hd hk _)
    rw [←Real.exp_nat_mul,←Real.exp_log (pow_pos he 3),Real.log_pow,Nat.cast_ofNat,
        Real.exp_le_exp]
    rw [one_div,Real.log_inv] at hlow
    linarith
#print axioms comparisons_bound

theorem decay_bins (hb : 0 < b) (hu : b ≤ 1) (he : 0 < ε)
    (he' : ε ≤ Real.exp (-1)) (hL : 0 < L) (m : ℕ)
    (hm : 2 * m * (16*L+3)*ε ≤ 1) :
    L*(ε/(8*L)) + (m:ℝ)*(decay b ^ comparisons b ε * bins (ε/(8*L))) ≤ ε := by
  have hu' : ε ≤ 1 := he'.trans (by rw [Real.exp_le_one_iff];norm_num)
  have h1 : (bins (ε/(8*L)):ℝ) ≤ (16*L+3)/ε := by
    unfold bins
    push_cast
    rw [div_div_eq_mul_div,show 2*(8*L) = 16*L by ring]
    have h2 := Nat.ceil_lt_add_one (show 0 ≤ 16*L/ε by positivity)
    apply le_trans (show (⌈16*L/ε⌉₊:ℝ)+2 ≤ 16*L/ε+3 by linarith)
    rw [add_div]
    exact add_le_add le_rfl ((le_div_iff₀ he).mpr (by linarith))
  have hd := (comparisons_bound hb hu he he').2
  have h2 := mul_le_mul_of_nonneg_left
    (mul_le_mul hd h1 (Nat.cast_nonneg _) (pow_pos he 3).le)
    (Nat.cast_nonneg (α:=ℝ) m)
  apply le_trans (add_le_add le_rfl h2)
  rw [show L*(ε/(8*L)) = ε/8 by field_simp,
    show (m:ℝ)*(ε^3*((16*L+3)/ε)) = 2*m*(16*L+3)*ε*ε/2 by field_simp]
  linarith only [mul_le_mul_of_nonneg_right hm he.le,he]
#print axioms decay_bins

end
end MAIS.O2.Radius
