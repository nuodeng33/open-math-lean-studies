module

public import LogRank.ArcGateBound

/-! A dimension-free Hilbert bound for the sum of the three higher interactions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
variable {Z : Type} [Fintype Z] {d : ℕ}
    {f g : Coef Z d} {G H J P : Op Z d} {B : Bi Z d}

namespace GateProof

theorem sum_cost {I : Type} [Fintype I] (x y z : I → ℝ) :
    en (x + y + (1/2:ℝ) • z) ≤ 4 * en x + 4 * en y + (1/2:ℝ) * en z := by
  apply (en_add _ _).trans
  rw [en_factor]
  linarith only [en_add x y]

theorem inserts_cost {t : ℝ} (hg : Moment.Contractive G) (hj : Moment.Contractive J)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Cost (inserts Z d * kronecker (dial G J t) (dial G J t)) (1024*t^2) := by
  have hx := first_dial_cost hg hj ht ht'
  have hu := next_dial_cost G t hj
  have hm := link_cost Z d
  have hl := (liftL_cost hm).comp (hu.kron hx (by positivity)) (by norm_num)
  have hr := (liftR_cost hm).comp (hx.kron hu (by norm_num)) (by norm_num)
  have hh := (liftBoth_cost hm (by norm_num)).comp (hu.kron hu (by positivity)) (by norm_num)
  simp only [Matrix.kronecker] at hl hr hh
  rw [inserts,Matrix.add_mul,Matrix.add_mul,Matrix.smul_mul]
  simp only [Matrix.mul_assoc,Matrix.kronecker,← Matrix.mul_kronecker_mul]
  intro x
  rw [add_mulVec,add_mulVec,smul_mulVec]
  apply (sum_cost _ _ _).trans
  have hu' : t^2 * t^2 ≤ t^2 :=
    mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ ht ht')
  have h₀ : 0 ≤ t^2 * en x := mul_nonneg (sq_nonneg _) (en_nn _)
  linarith only [hl x,hr x,hh x,mul_le_mul_of_nonneg_right hu' (en_nn x),h₀]

end GateProof

theorem mixedGate_cost {t : ℝ} (hg : Moment.Contractive G) (hj : Moment.Contractive J)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : Cost (mixedGate G J t) (1024*t^2) := by
  rw [mixedGate,Matrix.mul_assoc]
  simpa only [one_mul] using ((cost_one hg).kron (cost_one hg) zero_le_one).comp
    (GateProof.inserts_cost hg hj ht ht') (by norm_num)

end LogRank.Square.Fast.Arc
