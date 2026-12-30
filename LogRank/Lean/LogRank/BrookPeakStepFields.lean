module

public import LogRank.BrookPeakStepScalar

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Equiv Finset Matrix Jet Compression Real
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] {d k m n : ℕ} {F G : FieldOf I}

variable {M : Matrix I (I × I) ℝ} {r : ℝ} {w V' b' a g' : I → ℝ}

namespace PeakStep

variable {Γ : I → ℝ} {X S : I → FieldOf I} {P Y O : FieldOf I}

/-- The marked flow loses one small multiple of the total energy to the source. -/
theorem marked {B : FieldOf I → FieldOf I}
    (hg : ∀ i, 0 ≤ g' i) (hc : ∀ i, 1 ≤ Γ i)
    (hd : ∀ i, load d g' (X i) - (sqMean d (X i) + load d g' (X i))/2^140 ≤
      bracket d (X i) (B (X i)))
    (hs : vsq d S ≤ (load d g' Y + sqMean d Y)/2^260) :
    let Z := vsq d X
    let z := ∑ i, load d g' (X i)
    let h := load d g' Y
    let H := sqMean d Y
    z + 2*Z - (z+Z+h+H)/2^120 ≤
      2 * ∑ i, bracket d (X i) (B (X i) + (Γ i:ℂ) • X i - S i) := by
  have hl := sum_le_sum (s := univ) fun i _ => hd i
  rw [sum_sub_distrib,← sum_div,sum_add_distrib] at hl
  have hX : vsq d X ≤ ∑ i, Γ i * sqMean d (X i) :=
    sum_le_sum fun i _ => le_mul_of_one_le_left (sqMean_nn _) (hc i)
  simp only [bracket_sub_right,bracket_add_right,bracket_smul_right,bracket_self,
    sum_sub_distrib,sum_add_distrib]
  exact scalar_mark (sum_nonneg fun _ _ => Driver.load_nn d hg _) (vsq_nn X)
    (Driver.load_nn d hg Y) (sqMean_nn Y) hl hX (sum_bias d X S (1/2^130)) hs

/-- The measured field and the marked discrepancy bound the unmeasured energy. -/
theorem observe {R : FieldOf I} (hg : ∀ i, 0 ≤ g' i) (he : O - Y = R)
    (hr : |bracket d Y R| ≤ 1024 * √(sqMean d Y + load d g' Y) * √(vsq d X)) :
    sqMean d Y ≤ √(sqMean d Y * sqMean d O) +
      1024 * √(sqMean d Y + load d g' Y) * √(vsq d X + ∑ i, load d g' (X i)) := by
  refine scalar_observe (sum_nonneg fun _ _ => Driver.load_nn d hg _)
    (pair d Y O) hr ?_
  rw [← he,bracket_sub_right,bracket_self]

end PeakStep

end LogRank.Square.Fast.Brook
