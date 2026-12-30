module

public import LogRank.BrookGradValue

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] {d k m n : ℕ} {F G : FieldOf I}

theorem part_square (i : I) (hf : Within k F) :
    part i (F*F) = F * part i F + F * part i F := by
  rw [part_mul i hf hf,mul_comm (part i F)]

theorem load_square (d : ℕ) (b : I → ℝ) (hf : Within k F) :
    load d b (F*F) = 4 * ∑ i, b i * sqMean d (F * part i F) := by
  rw [load,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [part_square i hf,← bracket_self,bracket_add_left,
    bracket_add_right,bracket_self]
  ring

theorem bracket_square_raise {X : I → FieldOf I} (hf : Within k F)
    (hx : ∀ i, Within m (X i)) (hk : k+k ≤ d) (hm : k+m+1 ≤ d) :
    bracket d (F*F) (F * raiseOne X) = 2 * ∑ i, bracket d (F * part i F) (F * X i) := by
  rw [raiseOne,mul_sum,bracket_sum_right,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_left_comm F (variableAt i),← part_adjoint i (hf.mul hf) (hf.mul (hx i)) hk hm,
    part_square i hf,bracket_add_left,two_mul]

variable {L : I → FieldOf I → FieldOf I} {b : I → ℝ} {a c : ℝ}

theorem product_transfer (hf : Within k F) (hg : Within m G) (hk : k+m ≤ d)
    (hl : ∀ i, ConstantOp (L i))
    (he : ∀ Q, Within m Q → |∑ i, bracket d (part i Q) (L i Q)| ≤
      a * sqMean d Q + c * load d b Q) :
    |∑ i, bracket d (F * part i G) (F * L i G)| ≤
      a * sqMean d (F*G) + c * ∑ i, b i * sqMean d (F * part i G) := by
  open GradProof in
    exact (Lifted.cross hl hf hg hk).abs_le (((Lifted.square .id hf hg hk).scale a).add
      ((Lifted.deriv b hf hg hk).scale c)) hf hg (by omega) he

end LogRank.Square.Fast.Brook
