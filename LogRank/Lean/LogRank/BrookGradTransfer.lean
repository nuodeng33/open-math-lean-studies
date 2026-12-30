module

public import LogRank.BrookGradSquare

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] {d k m n : ℕ} {F G : FieldOf I}

variable {L : I → FieldOf I → FieldOf I} {b : I → ℝ} {a c : ℝ}

/-- A diagonal estimate for the constant-coefficient operators transfers
to the squared field. The gain on the derivative load is exact. -/
theorem square_transfer_part (hf : Within k F) (hk : k+k ≤ d) (hm : k+m+1 ≤ d)
    (hl : ∀ i, ConstantOp (L i)) (hx : ∀ i, Within m (L i F))
    (he : ∀ Q, Within k Q → |∑ i, bracket d (part i Q) (L i Q)| ≤
      a * sqMean d Q + c * load d b Q) :
    |bracket d (F*F) (F * raiseOne (fun i => L i F))| ≤
      (2*a) * sqMean d (F*F) + (c/2) * load d b (F*F) := by
  rw [bracket_square_raise hf hx hk hm,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
    load_square d b hf]
  exact (mul_le_mul_of_nonneg_left (product_transfer hf hf hk hl he)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem square_transfer (hf : Within k F) (hk : k+k ≤ d) (hm : k+m+1 ≤ d)
    (hl : ∀ i, ConstantOp (L i)) (hx : ∀ Q, Within k Q → ∀ i, Within m (L i Q))
    (he : ∀ Q, Within k Q → |bracket d Q (raiseOne (fun i => L i Q))| ≤
      a * sqMean d Q + c * load d b Q) :
    |bracket d (F*F) (F * raiseOne (fun i => L i F))| ≤
      (2*a) * sqMean d (F*F) + (c/2) * load d b (F*F) := by
  refine square_transfer_part hf hk hm hl (hx F hf) ?_
  intro Q hQ
  have h := he Q hQ
  rw [raiseOne,bracket_sum_right] at h
  have e (i : I) := part_adjoint i hQ (hx Q hQ i)
    (show k ≤ d by omega) (show m+1 ≤ d by omega)
  simpa only [e] using h

end LogRank.Square.Fast.Brook
