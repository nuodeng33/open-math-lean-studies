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

theorem load_nn (d : ℕ) (hg : ∀ i, 0 ≤ g' i) (F : FieldOf I) :
    0 ≤ load d g' F :=
  sum_nonneg fun i _ => mul_nonneg (hg i) (sqMean_nn _)

theorem count_pair (a : I → ℝ) (hf : Within d F) (hd : 1 ≤ d) :
    bracket d F (countOp a F) = load d a F := by
  rw [countOp,bracket_sum_right,load]
  refine sum_congr rfl fun i _ => ?_
  rw [start,← part_adjoint i hf ((hf.part i).smul _) le_rfl (by omega),
    bracket_smul_right,bracket_self]

def input (b' V' : I → ℝ) (F : FieldOf I) (i : I) : FieldOf I :=
  ((√(b' i) / V' i:ℝ):ℂ) • part i F

theorem input_within (b' V' : I → ℝ) (hf : Within k F) (i : I) :
    Within (k-1) (input b' V' F i) := (hf.part i).smul _

omit [Fintype I] in
theorem input_start (hb : ∀ i, 0 ≤ b' i) (V' : I → ℝ) (F : FieldOf I) :
    (fun i => ((√(b' i):ℝ):ℂ) • input b' V' F i) = start (b'/V') F := by
  funext i
  rw [input,smul_smul,← Complex.ofReal_mul,← mul_div_assoc,
    Real.mul_self_sqrt (hb i),start,Pi.div_apply]

theorem input_count (hb : ∀ i, 0 ≤ b' i) (hv : ∀ i, 1/2 ≤ V' i) (F : FieldOf I) :
    raiseOne (fun i => (V' i:ℂ) • (((√(b' i):ℝ):ℂ) • input b' V' F i)) =
      countOp b' F := by
  rw [raiseOne,countOp]
  refine sum_congr rfl fun i _ => ?_
  have hv' : V' i ≠ 0 := ne_of_gt (by linarith only [hv i])
  rw [congrFun (input_start hb V' F) i,start,start,Pi.div_apply,smul_smul,
    ← Complex.ofReal_mul,← mul_div_assoc,mul_div_cancel_left₀ _ hv']

theorem input_budget (d : ℕ) (F : FieldOf I)
    (hb : ∀ i, 0 ≤ b' i) (hv : ∀ i, 1/2 ≤ V' i) (hg : ∀ i, b' i ≤ g' i) :
    vsq d (input b' V' F) ≤ 4 * load d g' F := by
  rw [vsq,load,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hv' : 0 < V' i := by linarith only [hv i]
  have hu : (√(b' i) / V' i)^2 ≤ 4 * g' i := by
    rw [div_pow,Real.sq_sqrt (hb i),div_le_iff₀ (by positivity)]
    apply (hg i).trans
    calc
      _ = (4 * g' i) * (1/2:ℝ)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) (hv i) _) (mul_nonneg (by norm_num) ((hb i).trans (hg i)))
  rw [input,← bracket_self,bracket_smul_left,bracket_smul_right,bracket_self,
    ← mul_assoc,← sq,← mul_assoc (4:ℝ)]
  exact mul_le_mul_of_nonneg_right hu (sqMean_nn _)

end Driver

end LogRank.Square.Fast.Brook
