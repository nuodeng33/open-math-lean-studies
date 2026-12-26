module

public import TensorFrontiers.TR19.Model

/-!
# Binary modes and complex multiplication

For every format already starting with a binary mode, adding a second one
divides the optimal ratio by `√2`. The construction combines the first two
input vectors by complex multiplication.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TensorFrontiers.TR19

variable {d : ℕ} (n : Fin d → ℕ)

/-- Prepend one binary mode to a format. -/
abbrev binary : Fin (d + 1) → ℕ := Matrix.vecCons 2 n

theorem binary_pos (hn : ∀ i, 0 < n i) : ∀ i, 0 < binary n i :=
  Fin.forall_fin_succ.mpr ⟨show 0 < 2 by decide, hn⟩

namespace Binary

/-- Split off the binary mode of a tensor index. -/
def idx : Fin 2 × Index n ≃ Index (binary n) :=
  Fin.consEquiv (fun i => Fin (binary n i))

/-- Split off the binary mode of an input. -/
def args : (Fin 2 → ℝ) × Inputs n ≃ Inputs (binary n) :=
  Fin.consEquiv (fun i => Fin (binary n i) → ℝ)

/-- Stack two tensors along a new binary mode. -/
def pair (A B : Tensor n) : Tensor (binary n) :=
  fun t => ![A,B] ((idx n).symm t).1 ((idx n).symm t).2

theorem pair_idx (A B : Tensor n) (k : Fin 2) (i : Index n) :
    pair n A B (idx n (k,i)) = ![A,B] k i := by
  simp [pair]

theorem exists_pair (T : Tensor (binary n)) : ∃ A B : Tensor n, T = pair n A B := by
  refine ⟨fun i => T (idx n (0,i)), fun i => T (idx n (1,i)), ?_⟩
  funext t
  obtain ⟨⟨k,i⟩, rfl⟩ := (idx n).surjective t
  rw [pair_idx]
  fin_cases k <;> rfl

theorem frobSq_pair (A B : Tensor n) :
    frobSq (binary n) (pair n A B) = frobSq n A + frobSq n B := by
  unfold frobSq
  rw [← (idx n).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [pair_idx]
  rfl

theorem unit_args (v : Fin 2 → ℝ) (x : Inputs n) :
    unitInputs (binary n) (args n (v,x)) ↔ v 0 ^ 2 + v 1 ^ 2 = 1 ∧ unitInputs n x := by
  unfold unitInputs
  rw [Fin.forall_fin_succ]
  change ((∑ j, v j ^ 2) = 1 ∧ unitInputs n x) ↔ _
  rw [Fin.sum_univ_two]
  rfl

theorem contract_pair (A B : Tensor n) (v : Fin 2 → ℝ) (x : Inputs n) :
    contract (binary n) (pair n A B) (args n (v,x)) =
      v 0 * contract n A x + v 1 * contract n B x := by
  unfold contract
  rw [← (idx n).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [pair_idx, Fin.prod_univ_succ, Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro i _
    exact mul_left_comm (A i) (v 0) _
  · apply Finset.sum_congr rfl
    intro i _
    exact mul_left_comm (B i) (v 1) _

variable (hn : ∀ i, 0 < n i)

include hn

theorem slices_le (A B : Tensor n) :
    spectral n A ≤ spectral (binary n) (pair n A B) ∧
    spectral n B ≤ spectral (binary n) (pair n A B) := by
  constructor
  · obtain ⟨x, hx, hmax⟩ := spectral_attained n hn A
    have hu := (unit_args n ![1,0] x).mpr ⟨by simp, hx⟩
    simpa [contract_pair, hmax] using
      abs_contract_le_spectral _ (binary_pos n hn) (pair n A B) _ hu
  · obtain ⟨x, hx, hmax⟩ := spectral_attained n hn B
    have hu := (unit_args n ![0,1] x).mpr ⟨by simp, hx⟩
    simpa [contract_pair, hmax] using
      abs_contract_le_spectral _ (binary_pos n hn) (pair n A B) _ hu

private theorem slice_bound (T : Tensor n) :
    tau n ^ 2 * frobSq n T ≤ spectral n T ^ 2 := by
  have hF : 0 ≤ frobSq n T := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h := (sq_le_sq₀ (mul_nonneg (tau_pos n hn).le (Real.sqrt_nonneg _))
    (spectral_nonneg n hn T)).mpr ((tau_isGreatest n hn).1 T)
  rwa [mul_pow, Real.sq_sqrt hF] at h

/-- Slicing on a binary mode always gives the lower bound. -/
theorem lower : tau n / Real.sqrt 2 ≤ tau (binary n) := by
  have hpos := binary_pos n hn
  obtain ⟨T, hT, heq⟩ := tau_attained _ hpos
  obtain ⟨A, B, rfl⟩ := exists_pair n T
  obtain ⟨hA, hB⟩ := slices_le n hn A B
  rw [frobSq_pair] at hT
  rw [heq] at hA hB
  have hs (S : Tensor n) (hS : spectral n S ≤ tau (binary n)) :
      tau n ^ 2 * frobSq n S ≤ tau (binary n) ^ 2 :=
    (slice_bound n hn S).trans ((sq_le_sq₀ (spectral_nonneg n hn S) (tau_pos _ hpos).le).mpr hS)
  have h := add_le_add (hs A hA) (hs B hB)
  rw [← mul_add, hT, mul_one, ← two_mul] at h
  rw [div_le_iff₀ (by positivity : 0 < Real.sqrt 2)]
  apply (sq_le_sq₀ (tau_pos n hn).le (mul_nonneg (tau_pos _ hpos).le (Real.sqrt_nonneg _))).mp
  rwa [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), mul_comm]

omit hn in
private theorem neg_contract (A : Tensor n) (x : Inputs n) :
    contract n (-A) x = -contract n A x := by
  simp [contract, Finset.sum_neg_distrib]

omit hn in
private theorem neg_frobSq (A : Tensor n) : frobSq n (-A) = frobSq n A := by
  simp [frobSq]

private theorem lift_le (A B : Tensor n) :
    spectral (binary (binary n)) (pair _ (pair n A B) (pair n B (-A))) ≤
      spectral (binary n) (pair n A B) := by
  have hpos := binary_pos n hn
  obtain ⟨y, hy, hmax⟩ := spectral_attained _ (binary_pos _ hpos)
    (pair _ (pair n A B) (pair n B (-A)))
  obtain ⟨⟨v,z⟩, rfl⟩ := (args (binary n)).surjective y
  obtain ⟨⟨w,x⟩, rfl⟩ := (args n).surjective z
  obtain ⟨hv, hwx⟩ := (unit_args _ _ _).mp hy
  obtain ⟨hw, hx⟩ := (unit_args _ _ _).mp hwx
  let u := ![v 0 * w 0 - v 1 * w 1, v 0 * w 1 + v 1 * w 0]
  have hu : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    calc
      _ = (v 0 ^ 2 + v 1 ^ 2) * (w 0 ^ 2 + w 1 ^ 2) := by simp [u]; ring
      _ = 1 := by rw [hv, hw, one_mul]
  rw [← hmax]
  refine le_trans (le_of_eq ?_) (abs_contract_le_spectral _ hpos (pair n A B) _
    ((unit_args n u x).mpr ⟨hu, hx⟩))
  congr 1
  simp only [contract_pair, neg_contract]
  simp [u]
  ring

/-- Complex multiplication realizes equality when the original first mode is binary. -/
theorem upper : tau (binary (binary n)) ≤ tau (binary n) / Real.sqrt 2 := by
  have hpos := binary_pos n hn
  obtain ⟨T, hT, heq⟩ := tau_attained _ hpos
  obtain ⟨A, B, rfl⟩ := exists_pair n T
  let U := pair _ (pair n A B) (pair n B (-A))
  have hU : frobSq (binary (binary n)) U = 2 := by
    rw [frobSq_pair] at hT
    unfold U
    rw [frobSq_pair, frobSq_pair, frobSq_pair, neg_frobSq]
    linarith
  apply (le_div_iff₀ (by positivity : 0 < Real.sqrt 2)).mpr
  have h := (tau_isGreatest _ (binary_pos _ hpos)).1 U
  rw [hU] at h
  exact h.trans ((lift_le n hn A B).trans_eq heq)

end Binary

theorem tau_binary_twice (hn : ∀ i, 0 < n i) :
    tau (binary (binary n)) = tau (binary n) / Real.sqrt 2 :=
  le_antisymm (Binary.upper n hn) (Binary.lower _ (binary_pos n hn))

/-- Add `k` binary modes, keeping the tail in its original order. -/
def binaryPrefix : (k : ℕ) → Fin (d + k) → ℕ
  | 0 => n
  | k + 1 => binary (binaryPrefix k)

theorem binaryPrefix_pos (hn : ∀ i, 0 < n i) (k : ℕ) : ∀ i, 0 < binaryPrefix n k i := by
  induction k with
  | zero => exact hn
  | succ k ih => exact binary_pos _ ih

theorem tau_binaryPrefix (hn : ∀ i, 0 < n i) (k : ℕ) :
    tau (binary (binaryPrefix n k)) = tau (binary n) / Real.sqrt (2 ^ k) := by
  induction k with
  | zero => simp [binaryPrefix]
  | succ k ih =>
    rw [binaryPrefix, tau_binary_twice _ (binaryPrefix_pos n hn k), ih, pow_succ,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 ^ k)]
    ring

end TensorFrontiers.TR19
