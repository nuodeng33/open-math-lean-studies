module

public import LogRank.RillDriver
public import LogRank.BrookPeakStepFields

/-! Quadratic loss in the gap suffices for the marked differential inequality. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook.Rill

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate

variable {I J : Type} [Fintype I] {d k m n : ℕ} {F G : FieldOf I}

variable {M : Matrix I (I × I) ℝ} {r : ℝ} {w V' b' a g' : I → ℝ}

variable {δ : ℝ}

theorem weight_mixed {Z h H Y S : ℝ} (hδ : 0 < δ)
    (hy : 2*(δ^2 / 2^130)*Y ≤ (δ^2 / 2^130)^2*Z + S)
    (hs : S ≤ δ^4*(h+H)/2^260) :
    2*Y ≤ δ^2*(Z+h+H)/2^130 := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < δ^2 / 2^130)
  rw [show (2:ℝ)^260 = (2^130)^2 from pow_mul 2 130 2] at hs
  linarith only [hs,hy]

variable {Γ : I → ℝ} {X S : I → FieldOf I} {P Y O : FieldOf I}

/-- The marked flow loses one small multiple of the total energy to the source. -/
theorem marked (hδ : 0 < δ) (hdδ : δ ≤ 1) {B : FieldOf I → FieldOf I}
    (hg : ∀ i, 0 ≤ g' i) (hc : ∀ i, 1 ≤ Γ i)
    (hd : ∀ i, load d g' (X i) - δ^2*(sqMean d (X i) + load d g' (X i))/2^140 ≤
      bracket d (X i) (B (X i)))
    (hs : vsq d S ≤ δ^4*(load d g' Y + sqMean d Y)/2^260) :
    let Z := vsq d X
    let z := ∑ i, load d g' (X i)
    let h := load d g' Y
    let H := sqMean d Y
    z + 2*Z - δ^2*(z+Z+h+H)/2^120 ≤
      2 * ∑ i, bracket d (X i) (B (X i) + (Γ i:ℂ) • X i - S i) := by
  have hl := sum_le_sum (s := univ) fun i _ => hd i
  rw [sum_sub_distrib,← sum_div,← Finset.mul_sum,sum_add_distrib] at hl
  have hX : vsq d X ≤ ∑ i, Γ i * sqMean d (X i) :=
    sum_le_sum fun i _ => le_mul_of_one_le_left (sqMean_nn _) (hc i)
  simp only [bracket_sub_right,bracket_add_right,bracket_smul_right,bracket_self,
    sum_sub_distrib,sum_add_distrib]
  have h := weight_mixed hδ (sum_bias d X S (δ^2/2^130)) hs
  have hz := sum_nonneg (s := univ) fun i _ => Driver.load_nn d hg (X i)
  have h₀ : δ^2 ≤ 1 := pow_le_one₀ hδ.le hdδ
  have he := mul_le_mul_of_nonneg_right h₀ hz
  rw [show (∑ i, sqMean d (X i)) = vsq d X from rfl] at hl
  norm_num at hl h ⊢
  linarith only [h,he,hl,hX,hz,mul_nonneg (sq_nonneg δ) hz,
    mul_nonneg (sq_nonneg δ) (vsq_nn (N := d) X),
    mul_nonneg (sq_nonneg δ) (Driver.load_nn d hg Y),
    mul_nonneg (sq_nonneg δ) (sqMean_nn (N := d) Y)]

end LogRank.Square.Fast.Brook.Rill
