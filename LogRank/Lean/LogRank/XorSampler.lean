module

public import LogRank.WalshScores

/-! An unconditional exponential rank requirement for any such
sampler with XOR branches, even under arbitrary row preprocessing.
More generally every row forces a high-rank translate family. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Walsh

open Finset Matrix Paths Charts
variable {n d m k r : ℕ} {h : Bits n → Bool} {c : Bits n → ℤ}

open Saddle
variable {J : Type} [Fintype J] {w : J → ℝ} {f : J → Bits (m^2) → Bits (m^2) → Bool}

theorem paid_row (x : Bits n) (w : J → ℝ) (hw : Mass w)
    (F : J → Matrix (Bits n) (Bits n) ℝ) (b : ℝ)
    (hh : ∀ j, 0 < w j →
      avg (fair _) (fun y => -hits x y * F j x y) ≤ b * avg (fair _) (F j x)) :
    avg (fair _) (fun y => -hits x y * lottery w F x y) ≤
      b * avg (fair _) (lottery w F x) := by
  have ht : avg w (fun j => avg (fair _) (fun y => -hits x y * F j x y)) ≤
      avg w (fun j => b * avg (fair _) (F j x)) := by
    apply sum_le_sum
    intro j _
    rcases (hw.1 j).eq_or_lt with he|he
    · simp [← he]
    exact mul_le_mul_of_nonneg_left (hh j he) he.le
  rw [avg_swap,avg_scale,avg_swap w (fair _) (fun j => F j x)] at ht
  simp only [avg_scale] at ht
  exact ht

theorem unpaid {G : Matrix (Bits (m^2)) (Bits (m^2)) ℝ}
    (hm : 1 ≤ m) (hg : Near (exampleTable m) G) (x : Bits (m^2)) :
    (m:ℝ)/4 * avg (fair _) (G x) < avg (fair _) (fun y => -hits x y * G x y) := by
  have hu (y) : G x y ≤ (5/4:ℝ) * exampleTable m x y := by
    linarith only [hg x y,le_abs_self (G x y - exampleTable m x y)]
  have he := avg_mono (fair_mass _) hu
  simp only [exampleTable,Matrix.of_apply,avg_scale,shift_fair,Nat.cast_pow] at he
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  have hw := weight_pos hm
  have hh := mul_le_mul_of_nonneg_left he hm'.le
  linarith only [hh,row_lower hm hg x,mul_pos hw (pow_pos hm' 3)]

theorem necessary_rank (hm : 1 ≤ m) (hs : Samples m w f) (x : Bits (m^2)) :
    ∃ j, 0 < w j ∧ m < 4*Nat.log 2 (bitMatrix (xorTable (f j x))).rank := by
  by_contra! hn
  apply (unpaid hm hs.2 x).not_ge
  refine paid_row x w hs.1 _ _ fun j hj => ?_
  refine row_bound x (f j x) ((bias_rank _).trans (mul_le_mul_of_nonneg_right ?_ ?_))
  · apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    rw [mul_comm]
    exact_mod_cast hn j hj
  unfold weight total values
  exact sum_nonneg fun i _ => by split <;> norm_num

theorem xor_sampler (hm : 1 ≤ m) {g : J → Bits (m^2) → Bool} {s : J → Bits (m^2) → Bits (m^2)}
    (hs : Samples m w (fun j x => xorTable (g j) (s j x))) :
    ∃ j, 0 < w j ∧ m < 4*Nat.log 2 (bitMatrix (xorTable (g j))).rank := by
  obtain ⟨j,hj,hp⟩ := necessary_rank hm hs (fun _ => false)
  exact ⟨j,hj,hp.trans_le (Nat.mul_le_mul_left _ (Nat.log_mono_right (translate_rank _ _)))⟩

end LogRank.Walsh
