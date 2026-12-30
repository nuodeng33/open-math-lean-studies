module

public import LogRank.ArcGateLift

/-! The dial gives each two-slot input one factor of the small parameter. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
variable {Z : Type} [Fintype Z] {d : ℕ}
    {f g : Coef Z d} {G H J P : Op Z d} {B : Bi Z d}

def mixedGate (G J : Op Z d) (t : ℝ) :
    Matrix (Duo Z d) (Branch Z d × Branch Z d) ℝ :=
  kronecker G G * inserts Z d * kronecker (dial G J t) (dial G J t)

namespace GateProof

theorem first_cost (Z : Type) [Fintype Z] (d : ℕ) : Cost (firstArm Z d) 1 := by
  intro x
  rw [firstArm_apply,one_mul,en_sum,en_sum,Fintype.sum_sum_type]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

theorem next_cost (Z : Type) [Fintype Z] (d : ℕ) : Cost (nextArm Z d) 1 := by
  intro x
  rw [nextArm_apply,one_mul,en_sum,en_sum,Fintype.sum_sum_type]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)

theorem patch_cost {t : ℝ} (hg : Moment.Contractive G) (hj : Moment.Contractive J)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : Cost (patch G J t) 4 := by
  intro x
  have he : patch G J t = (1-t) • G + t • J := by
    rw [patch,smul_sub,sub_smul,one_smul]
    abel
  rw [he,add_mulVec,smul_mulVec,smul_mulVec]
  apply (en_add _ _).trans
  rw [en_factor,en_factor]
  have hx : en (G *ᵥ x) ≤ en x := hg x
  have hy : en (J *ᵥ x) ≤ en x := hj x
  have ha := (mul_le_of_le_one_left (en_nn _) (pow_le_one₀ (sub_nonneg.mpr ht')
    (sub_le_self 1 ht) (n := 2))).trans hx
  have hb := (mul_le_of_le_one_left (en_nn _) (pow_le_one₀ ht ht' (n := 2))).trans hy
  linarith only [ha,hb]

theorem first_dial (G J : Op Z d) (t : ℝ) :
    firstArm Z d * dial G J t = patch G J t * firstArm Z d := by
  apply mulVec_injective
  funext x i
  rw [← mulVec_mulVec,← mulVec_mulVec,firstArm_apply,firstArm_apply]
  simp [dial,mulVec,dotProduct,Fintype.sum_sum_type]

theorem next_dial (G J : Op Z d) (t : ℝ) :
    nextArm Z d * dial G J t = (t • kronecker J J) * nextArm Z d := by
  apply mulVec_injective
  funext x i
  rw [← mulVec_mulVec,← mulVec_mulVec,nextArm_apply,nextArm_apply]
  simp [dial,mulVec,dotProduct,Fintype.sum_sum_type]

theorem first_dial_cost {t : ℝ} (hg : Moment.Contractive G) (hj : Moment.Contractive J)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : Cost (firstArm Z d * dial G J t) 4 := by
  rw [first_dial]
  simpa only [mul_one] using (patch_cost hg hj ht ht').comp (first_cost Z d) (by norm_num)

theorem next_dial_cost (G : Op Z d) (t : ℝ) (hj : Moment.Contractive J) :
    Cost (nextArm Z d * dial G J t) (t^2) := by
  rw [next_dial]
  intro x
  rw [← mulVec_mulVec,smul_mulVec,en_factor]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simpa only [← mulVec_mulVec,one_mul] using
    (((cost_one hj).kron (cost_one hj) zero_le_one).comp (next_cost Z d) (by norm_num)) x

theorem link_cost (Z : Type) [Fintype Z] (d : ℕ) : Cost (Arc.link Z d) 8 := by
  have hu : Moment.Contractive (1 : Op Z d) := by
    intro x
    simp [Moment.test]
  simpa only [Arc.link,Matrix.mul_one] using Sobolev.blend_bound hu

end GateProof

end LogRank.Square.Fast.Arc
