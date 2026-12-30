module

public import LogRank.VineyardTaylorJoint
public import LogRank.VineyardSmoothEnergy

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open Finset Matrix Real Compression Square
open scoped Classical

variable {I J : Type} [Fintype I] {m n D : ℕ} {a : I → ℝ}

namespace Taylor

private theorem decay {θ : ℝ} (ht : 0 < θ) (hθ : θ ≤ 1/8) (D : ℕ) :
    ∑ n ∈ range D, (2*θ)^(2*(n+1)) ≤ 8*θ^2 := by
  induction D with
  | zero => simp;positivity
  | succ D ih =>
    have hl : (2*θ)^2 ≤ 1/2 := by
      exact (pow_le_pow_left₀ (by positivity : 0 ≤ 2*θ)
        (by linarith only [hθ] : 2*θ ≤ 1/4) 2).trans (by norm_num)
    rw [sum_range_succ']
    have hs (n : ℕ) : (2*θ)^(2*(n+1+1)) = (2*θ)^(2*(n+1)) * (2*θ)^2 := by
      rw [Nat.mul_add 2 (n+1) 1,Nat.mul_one,pow_add]
    simp_rw [hs]
    rw [show 2 * (0+1) = (2:ℕ) by rfl]
    rw [← Finset.sum_mul]
    linarith only [mul_le_mul ih hl (sq_nonneg _) (by positivity)]

theorem smooth_pack (ha : en a ≤ 1) (D : ℕ) (F : Series I)
    {θ : ℝ} (ht : 0 < θ) (hθ : θ ≤ 1/8) :
    en (pack D θ (shift D a F)) ≤
      64*θ^2 * ∑ m ∈ range (D+1), (4:ℝ)^m * en (F m) := by
  let E := ∑ m ∈ range (D+1), (4:ℝ)^m * en (F m)
  have he : 0 ≤ E := sum_nonneg fun m _ =>
    mul_nonneg (by positivity) (en_nn _)
  rw [pack_energy (shift_zero D a F),
    Fin.sum_univ_eq_sum_range (fun n => (2*θ)^(2*(n+1)) * en (shift D a F (n+2))) D]
  apply le_trans _ ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (decay ht hθ D) (by positivity : 0 ≤ 2*E)) (by norm_num : (0:ℝ) ≤ 4)).trans_eq
      (by unfold E;ring))
  rw [Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun n _ =>
    mul_le_mul_of_nonneg_left (smooth_bound ha D F (n+2)) (by positivity)) (by norm_num)

end Taylor

variable {X : Type} {θ : ℝ}

/-- A geometrically weighted coefficient budget gives a uniform translation estimate. -/
theorem smooth_joint (D : ℕ) (F : Series I) (ha : en a ≤ 1) (z : X → I → ℝ)
    (ht : 0 < θ) (hθ : θ ≤ 1/8) :
    ∃ (c : ℝ) (b : I → ℝ) (u : Joint I Unit D → ℝ),
      (∀ x, value D F (z x - a) =
        c + z x ⬝ᵥ b + (tensor D θ z (fun _ _ (_ : Unit) => 1) *ᵥ u) x) ∧
      (∀ v, HasDerivAt (fun h : ℝ => value D F (h • v - a)) (v ⬝ᵥ b) 0) ∧
      en b ≤ 2 * ∑ n ∈ range (D+1), (4:ℝ)^n * en (F n) ∧
      en u ≤ 64*θ^2 * ∑ n ∈ range (D+1), (4:ℝ)^n * en (F n) := by
  let G := Taylor.shift D a F
  have hz : ∀ n, D < n → G n = 0 := Taylor.shift_zero D a F
  refine ⟨G 0 default,coeff₁ G,Taylor.pack D θ G,?_,Taylor.shift_slope D F a,?_,
    Taylor.smooth_pack ha D F ht hθ⟩
  · intro x
    rw [Taylor.shift_eval D F a,value_split G hz,Taylor.pack_value hz ht]
  rw [Taylor.en_coeff]
  exact Taylor.smooth_bound ha D F 1

end LogRank.Vineyard
