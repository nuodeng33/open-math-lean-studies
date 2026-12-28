module

public import LogRank.RelativeSeparation

/-! A polynomial in the binary height cannot meet even the
necessary price test on the positive family. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Saddle

open Finset Real
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {a b u v : ℝ} {w s t : I → ℝ} {F : Matrix X Y ℝ} {r n k h : ℕ}

open Paths
variable {d m : ℕ} {T : Potential X Y}

open LogRank.Positive PolygonXC

variable {P : Bits d → X → ℝ} {Q : Bits d → Y → ℝ}

theorem log_two_small : log 2 ≤ 1 :=
  (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans (by norm_num)

theorem log_mass (k h : ℕ) :
    log (↑(2^h:ℕ):ℝ) - log (baseMass (2^k)) ≤ h+2*(k:ℝ)+4 := by
  have hv : 1 + (2:ℝ)^k ≤ 2^(k+1) := by
    rw [pow_succ]
    linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := k)]
  have he : 1/(2:ℝ)^(2+2*(k+1)) ≤ baseMass (2^k) := by
    unfold baseMass
    simp only [Nat.cast_pow,Nat.cast_ofNat]
    rw [pow_add, Nat.mul_comm 2 (k+1),pow_mul]
    have hn := pow_le_pow_left₀ (by positivity) hv 2
    exact div_le_div₀ (by norm_num) (by norm_num) (by positivity) (by nlinarith)
  have hh := Real.log_le_log (by positivity) he
  rw [one_div,Real.log_inv,Real.log_pow] at hh
  simp only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,Nat.cast_mul,
    Real.log_pow] at hh ⊢
  nlinarith only [hh,log_two_small,mul_le_mul_of_nonneg_left log_two_small
    (Nat.cast_nonneg (α := ℝ) h),mul_le_mul_of_nonneg_left log_two_small
    (Nat.cast_nonneg (α := ℝ) k)]

theorem rank_scale (hk : 1 ≤ k) :
    height (exampleTable (2^k)).rank ≤ 8*k := by
  have hu : ((2^k:ℕ)^2+1)^2+1 ≤ 2^(4*k+3) := by
    have ht : (2^k:ℕ)^2+1 ≤ 2^(2*k+1) := by
      rw [pow_succ 2 (2*k),Nat.mul_comm 2 k,pow_mul]
      have := Nat.two_pow_pos (k*2)
      rw [pow_mul] at this
      omega
    have hh := Nat.pow_le_pow_left ht 2
    rw [← pow_mul 2 (2*k+1),show (2*k+1)*2 = 4*k+2 by omega] at hh
    rw [pow_succ _ (4*k+2)]
    have := Nat.two_pow_pos (4*k+2)
    omega
  have he := height_mono ((example_rank _).trans hu)
  rw [show height (2^(4*k+3)) = 4*k+3+1 by rw [height,Nat.log_pow (by decide)]] at he
  omega

theorem fee_small (A p B : ℕ) :
    ∃ k₀, 0 < k₀ ∧ ∀ k, k₀ ≤ k →
      B * (A*height (exampleTable (2^k)).rank^p + 2*k + 4) < 2^k := by
  obtain ⟨k₀,hk,hh⟩ := FourTree.beats_polynomial (x := 1) (y := 2) (by decide) (by decide)
    (B * (A*8^p+6)+1) (p+1)
  refine ⟨k₀,hk,fun k hv => ?_⟩
  have he := hh k hv
  rw [one_pow,mul_one,Nat.succ_mul] at he
  have hu : 1 ≤ k := hk.trans_le hv
  have hw : 0 < k^(p+1) := by positivity
  apply lt_of_le_of_lt _ ((Nat.lt_add_of_pos_right hw).trans_le he)
  rw [Nat.mul_assoc B, Nat.add_mul,Nat.mul_assoc A]
  have h₁ := Nat.pow_le_pow_left (rank_scale hu) p
  have h₂ := Nat.pow_le_pow_right hu (show p ≤ p+1 by omega)
  have h₃ := Nat.pow_le_pow_right hu (Nat.le_add_left 1 p)
  rw [pow_one] at h₃
  apply Nat.mul_le_mul_left
  have hx := Nat.mul_le_mul_left A (h₁.trans ((by rw [mul_pow] : (8*k)^p ≤ 8^p*k^p).trans
    (Nat.mul_le_mul_left (8^p) h₂)))
  omega

end LogRank.Saddle
