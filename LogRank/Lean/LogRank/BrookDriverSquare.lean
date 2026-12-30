module

public import LogRank.BrookDriverOp

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Equiv Finset Matrix Jet Compression Real
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] {d k m n : ℕ} {F G : FieldOf I}

variable {M : Matrix I (I × I) ℝ} {r : ℝ} {w V' b' a g' : I → ℝ}

namespace Driver

theorem head_pair (hf : Within k F) (hd : 1 ≤ d) (hk : k ≤ d) :
    bracket d F (driver M d r w V' b' a F) =
      ∑ i, bracket d (part i F) (head M d r w V' b' a i F) := by
  rw [expand,raiseOne,bracket_sum_right]
  exact sum_congr rfl fun i _ => (part_adjoint i hf (head_within hf i) hk (by omega)).symm

open GradProof in
theorem square_lower (hf : Within k F) (hd : 1 ≤ d) (hk : k+k ≤ d)
    {s t : ℝ} (he : ∀ Q : FieldOf I, Within k Q →
      s * sqMean d Q + t * load d g' Q ≤ bracket d Q (driver M d r w V' b' a Q)) :
    (2*s) * sqMean d (F*F) + (t/2) * load d g' (F*F) ≤
      bracket d (F*F) (F * driver M d r w V' b' a F) := by
  have hh := (((Lifted.square .id hf hf hk).scale s).add
    ((Lifted.deriv g' hf hf hk).scale t)).mono
    (Lifted.cross (L := head M d r w V' b' a) head_constant hf hf hk)
    hf hf (by omega) (fun Q hQ => by
      rw [← head_pair hQ hd (by omega : k ≤ d)]
      exact he Q hQ)
  rw [expand,bracket_square_raise hf (fun i => head_within hf i) hk (by omega),
    load_square d g' hf]
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2))
  exact le_of_eq (by ring)

end Driver

end LogRank.Square.Fast.Brook
