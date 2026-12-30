module

public import LogRank.ArcGateBound

/-! Input restrictions and the one changed projected multiplication. -/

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

variable {I A C X Y : Type} [Fintype I] [Fintype A] [Fintype C] [Fintype X] [Fintype Y]
  {T : Matrix I (A × C) ℝ} {R : Matrix A X ℝ} {S : Matrix C Y ℝ} {a b c t : ℝ}

theorem pair_input (ht : PairCost T c) (hr : Cost R a) (hs : Cost S b)
    (ha : 0 ≤ a) (hc : 0 ≤ c) : PairCost (T * kronecker R S) (c*(a*b)) := by
  intro x y
  rw [← mulVec_mulVec,kron_tens,en_pair,mul_assoc]
  apply (ht _ _).trans
  rw [en_pair]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul (hr x) (hs y) (en_nn _) (mul_nonneg ha (en_nn x))).trans_eq
    (mul_mul_mul_comm _ _ _ _)) hc

theorem patch_left (hpg : P*G = G) (hpj : P*J = P) (t : ℝ) :
    P * patch G J t = patch G P t := by
  rw [patch,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_sub,hpg,hpj,patch]

theorem pair_restricted {M : Bi Z d} (P : Op Z d) (U V : Op Z d)
    (hm : PairCost (M-M*kronecker P P) c)
    (hu : Cost U a) (hv : Cost V b) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    PairCost (M*kronecker U V - M*kronecker (P*U) (P*V)) (c*(a*b)) := by
  have hr := pair_input hm hu hv ha hc
  rw [Matrix.sub_mul,Matrix.mul_assoc] at hr
  simpa only [Matrix.kronecker,Matrix.mul_kronecker_mul] using hr

theorem cost_restricted (hg : Moment.Contractive G) (hj : Moment.Contractive J) :
    Cost (G * Arc.link Z d * kronecker J J) 8 := by
  simpa only [one_mul,mul_one] using ((cost_one hg).comp (link_cost Z d) zero_le_one).comp
    ((cost_one hj).kron (cost_one hj) zero_le_one) (by norm_num)

end GateProof

end LogRank.Square.Fast.Arc
