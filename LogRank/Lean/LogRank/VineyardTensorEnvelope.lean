module

public import LogRank.VineyardTensorBase

/-! Uniform entrywise bounds for the whole joint Gram matrix. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open Finset Matrix Compression Square
open scoped Classical

variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
    {D : ℕ} {r δ θ : ℝ} {z : X → I → ℝ} {B : Fin D → X → J → ℝ}

/-- Common bound independent of passive labels, valid also after restricting the rows. -/
def envelope (D : ℕ) (θ : ℝ) (z : X → I → ℝ) (x y : X) : ℝ :=
  ∑ n : Fin D, (amplitude θ n.val)^2 * |z x ⬝ᵥ z y|^(n.val+1)

omit [Fintype X] in
theorem envelope_nn (D : ℕ) (θ : ℝ) (z : X → I → ℝ) (x y : X) :
    0 ≤ envelope D θ z x y :=
  sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (pow_nonneg (abs_nonneg _) _)

private theorem unit_pair {u v : I → ℝ} (hu : en u ≤ 1) (hv : en v ≤ 1) :
    |u ⬝ᵥ v| ≤ 1 := by
  have h : (u ⬝ᵥ v)^2 ≤ 1 := (Angle.cs u v).trans
    ((mul_le_of_le_one_left (en_nn v) hu).trans hv)
  exact le_of_sq_le_sq (by rw [sq_abs,one_pow]; exact h) zero_le_one

omit [Fintype X] in
theorem tensor_dom (hb : ∀ n x, en (B n x) ≤ 1) (x y : X) :
    |tensor D θ z B x ⬝ᵥ tensor D θ z B y| ≤ envelope D θ z x y := by
  change |(tensor D θ z B * (tensor D θ z B)ᵀ) x y| ≤ _
  rw [tensor_gram]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _),abs_pow]
  exact mul_le_of_le_one_right (by positivity) (unit_pair (hb n x) (hb n y))

private theorem dyadic_sum (D : ℕ) : (∑ n : Fin D, (1/2:ℝ)^(n.val+1)) ≤ 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => (1/2:ℝ)^(n+1)) D]
  have h : (∑ n ∈ range D, (1/2:ℝ)^(n+1)) + (1/2:ℝ)^D = 1 := by
    induction D with
    | zero => simp
    | succ D ih =>
      rw [sum_range_succ,pow_succ]
      linarith
  exact (le_add_of_nonneg_right (by positivity)).trans_eq h

private theorem amplitude_sq (θ : ℝ) (n : ℕ) :
    amplitude θ n ^ 2 = (1/4:ℝ)^(n+1) * (θ⁻¹ ^ 2)^n := by
  rw [amplitude,mul_pow,← pow_mul, Nat.mul_comm (n+1) 2, pow_mul,
      ← pow_mul θ⁻¹, Nat.mul_comm n 2, pow_mul]
  norm_num

omit [Fintype X] in
private theorem envelope_le (D : ℕ) (θ : ℝ) (z : X → I → ℝ) (x y : X)
    {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ n : Fin D, (θ⁻¹ ^ 2)^n.val * |z x ⬝ᵥ z y|^(n.val+1) ≤ M) :
    envelope D θ z x y ≤ M := by
  calc
    _ ≤ ∑ n : Fin D, (1/2:ℝ)^(n.val+1) * M := by
      refine sum_le_sum fun n _ => ?_
      rw [amplitude_sq,mul_assoc]
      exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
        (h n) (by positivity) (by positivity)
    _ ≤ M := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left hm (dyadic_sum D)

omit [Fintype X] in
theorem envelope_good (D : ℕ) (ht : 0 < θ) {x y : X} (h : |z x ⬝ᵥ z y| ≤ θ^2) :
    envelope D θ z x y ≤ |z x ⬝ᵥ z y| := by
  refine envelope_le D θ z x y (abs_nonneg _) fun n => ?_
  rw [pow_succ |z x ⬝ᵥ z y|,← mul_assoc,← mul_pow,inv_pow]
  exact mul_le_of_le_one_left (abs_nonneg _)
    (pow_le_one₀ (by positivity) ((inv_mul_le_iff₀ (by positivity)).mpr (by rwa [mul_one])))

omit [Fintype X] in
theorem envelope_all (D : ℕ) (ht : 0 < θ) (ht' : θ ≤ 1) (hz : ∀ x, en (z x) ≤ 1)
    (x y : X) : envelope D θ z x y ≤ (θ⁻¹ ^ 2)^D := by
  refine envelope_le D θ z x y (by positivity) fun n => ?_
  refine (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (abs_nonneg _) (unit_pair (hz x) (hz y)))).trans ?_
  exact pow_le_pow_right₀ (one_le_pow₀ ((one_le_inv₀ ht).mpr ht')) n.isLt.le

end LogRank.Vineyard
