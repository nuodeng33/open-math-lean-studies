module

public import TensorFrontiers.TR19.Model
public import TensorFrontiers.TR19.Hurwitz.Basic

/-!
# Leading slices of a tensor

Split the first axis off a real tensor without changing its index convention.
Reordering the two finite sums gives equivalent descriptions by slices and
by fibers parallel to that axis.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TensorFrontiers.TR19

open Pencil
open scoped Matrix

variable {d : ℕ}

/-- Insert a new first mode of the given size. -/
abbrev prepend (k : ℕ) (n : Fin d → ℕ) : Fin (d + 1) → ℕ := Matrix.vecCons k n

theorem prepend_pos {k : ℕ} {n : Fin d → ℕ} (hk : 0 < k) (hn : ∀ i, 0 < n i) :
    ∀ i, 0 < prepend k n i :=
  Fin.forall_fin_succ.mpr ⟨hk,hn⟩

namespace Extension

variable (k : ℕ) (n : Fin d → ℕ)

def idx : Fin k × Index n ≃ Index (prepend k n) :=
  Fin.consEquiv (fun i => Fin (prepend k n i))

def args : (Fin k → ℝ) × Inputs n ≃ Inputs (prepend k n) :=
  Fin.consEquiv (fun i => Fin (prepend k n i) → ℝ)

def slice (T : Tensor (prepend k n)) (j : Fin k) : Tensor n :=
  fun a => T (idx k n (j,a))

def fiber (T : Tensor (prepend k n)) (a : Index n) : Fin k → ℝ :=
  fun j => slice k n T j a

def stack (F : Fin k → Tensor n) : Tensor (prepend k n) :=
  fun b => F ((idx k n).symm b).1 ((idx k n).symm b).2

theorem slice_stack (F : Fin k → Tensor n) (j : Fin k) :
    slice k n (stack k n F) j = F j := by
  funext a
  simp [slice, stack]

theorem unit_args (v : Fin k → ℝ) (x : Inputs n) :
    unitInputs (prepend k n) (args k n (v,x)) ↔ vecSq v = 1 ∧ unitInputs n x := by
  unfold unitInputs
  rw [Fin.forall_fin_succ]
  rfl

theorem frobSq_slice (T : Tensor (prepend k n)) :
    frobSq (prepend k n) T = ∑ i, frobSq n (slice k n T i) := by
  unfold frobSq
  rw [← (idx k n).sum_comp, Fintype.sum_prod_type]
  rfl

theorem frobSq_fiber (T : Tensor (prepend k n)) :
    frobSq (prepend k n) T = ∑ a, vecSq (fiber k n T a) := by
  rw [frobSq_slice]
  unfold frobSq
  rw [Finset.sum_comm]
  rfl

theorem contract_slice (T : Tensor (prepend k n)) (v : Fin k → ℝ) (x : Inputs n) :
    contract (prepend k n) T (args k n (v,x)) = ∑ i, v i * contract n (slice k n T i) x := by
  unfold contract
  rw [← (idx k n).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.prod_univ_succ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun a _ => mul_left_comm (slice k n T i a) (v i) _

theorem contract_fiber (T : Tensor (prepend k n)) (v : Fin k → ℝ) (x : Inputs n) :
    contract (prepend k n) T (args k n (v,x)) =
      ∑ a, (v ⬝ᵥ fiber k n T a) * ∏ i, x i (a i) := by
  rw [contract_slice]
  simp only [contract, Finset.mul_sum, dotProduct, fiber, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem slice_le (hk : 0 < k) (hn : ∀ i, 0 < n i)
    (T : Tensor (prepend k n)) (j : Fin k) :
    spectral n (slice k n T j) ≤ spectral (prepend k n) T := by
  obtain ⟨x,hx,heq⟩ := spectral_attained n hn (slice k n T j)
  have he : vecSq (Pi.single j (1 : ℝ)) = 1 := by simp [vecSq, Pi.single_apply]
  have hu := (unit_args k n _ _).mpr ⟨he,hx⟩
  have h := abs_contract_le_spectral _ (prepend_pos hk hn) T _ hu
  simpa [contract_slice, Pi.single_apply, heq] using h

end Extension

/-- The universal lower bound for prepending a mode of size `k`. -/
theorem tau_prepend_lower (k : ℕ) (n : Fin d → ℕ) (hk : 0 < k) (hn : ∀ i, 0 < n i) :
    tau n / Real.sqrt k ≤ tau (prepend k n) := by
  have hp := prepend_pos hk hn
  obtain ⟨T,hT,heq⟩ := tau_attained _ hp
  have hterm (j : Fin k) :
      tau n ^ 2 * frobSq n (Extension.slice k n T j) ≤ tau (prepend k n) ^ 2 := by
    let S := Extension.slice k n T j
    have hs : 0 ≤ frobSq n S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h := ((tau_isGreatest n hn).1 S).trans ((Extension.slice_le k n hk hn T j).trans_eq heq)
    have hsq := (sq_le_sq₀ (mul_nonneg (tau_pos n hn).le (Real.sqrt_nonneg _))
      (tau_pos _ hp).le).mpr h
    rwa [mul_pow, Real.sq_sqrt hs] at hsq
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hterm j)
  rw [← Finset.mul_sum, ← Extension.frobSq_slice, hT, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hr : 0 < Real.sqrt k := by positivity
  apply (div_le_iff₀ hr).mpr
  apply (sq_le_sq₀ (tau_pos n hn).le (mul_nonneg (tau_pos _ hp).le hr.le)).mp
  rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]

end TensorFrontiers.TR19
