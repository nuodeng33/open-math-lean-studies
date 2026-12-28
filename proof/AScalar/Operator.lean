module

public import AScalar.Norm

/-! MEAN-PAIR. The operator norm is taken on all 33 ordinary coefficient coordinates. -/
@[expose] public section
namespace MultiplicationBudget.AScalar
open Polynomial ABCCommon MeanPair
noncomputable section

variable {H D M Q S f g w p q F G r : ℝ[X]} {a b c d e z μ κ α t : ℝ}
  {U V W Y : Space ℝ} {m n : ℕ}


def decodeLin (n : ℕ) : Coeff n →ₗ[ℝ] ℝ[X] where
  toFun x := rebuild n ((asEuclidean n).symm x)
  map_add' x y := by
    simp only [map_add,rebuild,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [map_smul, RingHom.id_apply,rebuild,Pi.smul_apply,smul_eq_mul,
      map_mul,smul_eq_C_mul,Finset.mul_sum,mul_assoc]

def encodeLin (n : ℕ) : ℝ[X] →ₗ[ℝ] Coeff n where
  toFun := coeffs n
  map_add' := coeffs_add n
  map_smul' := coeffs_smul n

def transform (α τ : ℝ) : Coeff 32 →L[ℝ] Coeff 32 :=
  LinearMap.toContinuousLinearMap
    ((encodeLin 32).comp ((α • taylor τ).comp (decodeLin 32)))

lemma transform_spec (α τ : ℝ) (h : p.natDegree ≤ 32) :
    transform α τ (coeffs 32 p) = coeffs 32 (act α τ p) := by
  have he : decodeLin 32 (coeffs 32 p) = p := by
    change rebuild 32 ((asEuclidean 32).symm (asEuclidean 32 (vec 32 p))) = p
    rw [ContinuousLinearEquiv.symm_apply_apply,rebuild_vec h]
  change coeffs 32 (α • taylor τ (decodeLin 32 (coeffs 32 p))) = _
  rw [he]
  rfl

lemma transform_sub (α τ : ℝ) (hp : p.natDegree ≤ 32) (hq : q.natDegree ≤ 32) :
    dist (coeffs 32 (act α τ p)) (coeffs 32 (act α τ q)) ≤
      ‖transform α τ‖ * ‖coeffs 32 (p-q)‖ := by
  rw [dist_eq_norm,←transform_spec α τ hp,←transform_spec α τ hq,←map_sub,←coeffs_sub]
  exact ContinuousLinearMap.le_opNorm _ _

end
end MultiplicationBudget.AScalar
