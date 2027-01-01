module

public import LogRank.CanopyEasyRectangle

/-! Round logarithmic rank and inverse factorization price without a minimum ambient dimension. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.CanopyEasy

open Finset Real Matrix Compression Moment LogRankConjecture
open scoped Classical
variable {H X Y : Type} [Fintype H] [Fintype X] [Fintype Y]
    {f : X → Y → Bool} {U V : Finset X} {T W : Finset Y}
    {x : X → H → ℝ} {y : Y → H → ℝ} {r n u : ℕ} {c L : ℝ}

theorem round_rank (hl : 16 ≤ L) (hr : log ((r:ℝ)+1) ≤ L) :
    ∃ n : ℕ, 16 ≤ n ∧ r+1 ≤ 2^n ∧ (n:ℝ) ≤ 3*L := by
  have hx : 0 ≤ 2 * L := by linarith
  obtain ⟨n,hn,hx'⟩ : ∃ n : ℕ, 2*L ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*L+1 :=
    ⟨⌈2*L⌉₊,Nat.le_ceil _,(Nat.ceil_lt_add_one hx).le⟩
  refine ⟨n,?_,?_,by linarith⟩
  · exact_mod_cast (show (16:ℝ) ≤ n by linarith)
  have hb : (1/2:ℝ) ≤ log 2 := by linarith only [Real.log_two_gt_d9]
  have h : (r:ℝ)+1 ≤ (2:ℝ)^n := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow]
    exact hr.trans ((by linarith only [hn] : L ≤ (n:ℝ)*(1/2)).trans
      (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n)))
  exact_mod_cast h

theorem round_cost (hc : 0 < c) (hc' : c ≤ 1) :
    ∃ u : ℕ, (c⁻¹)^2 ≤ (u:ℝ) ∧ (u:ℝ) ≤ 2*(c⁻¹)^2 := by
  have h₁ := one_le_pow₀ (n := 2) ((one_le_inv₀ hc).mpr hc')
  exact ⟨⌈(c⁻¹)^2⌉₊,Nat.le_ceil _,(Nat.ceil_lt_add_one (sq_nonneg _)).le.trans (by linarith)⟩

theorem row_cost (hn : (n:ℝ) ≤ 3*L) (hu : (u:ℝ) ≤ 2*(c⁻¹)^2) :
    ((2^42*n^4*u : ℕ):ℝ) ≤ 2^52*L^4*(c⁻¹)^2 := by
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 4) (by positivity : (0:ℝ) ≤ 2^42))
    hu (Nat.cast_nonneg _) (by positivity)).trans
  ring_nf
  gcongr
  norm_num

theorem col_cost (hn : (n:ℝ) ≤ 3*L) : ((80*n:ℕ):ℝ) ≤ 2^10*L := by
  push_cast
  linarith only [hn,Nat.cast_nonneg (α := ℝ) n]

end LogRank.CanopyEasy
