module

public import StructureCompetition.SignedGluing.ScalarBound

/-!
# The operator norm of the actual change of output

SIGNED-GLUING.md (7). The domain is exactly the space of degree
at most forty-four, with its inherited full coefficient Euclidean norm.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def unpackLinear : Ambient →ₗ[ℝ] ℝ[X] where
  toFun := unpack
  map_add' x y := by simp only [unpack,PiLp.add_apply,map_add,add_mul,Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [unpack,PiLp.smul_apply,RingHom.id_apply,smul_eq_mul,
      smul_eq_C_mul,map_mul,Finset.mul_sum,mul_assoc]

def changeOutput (a t : ℝ) (p : ℝ[X]) := taylor t (C a*p)

def outputLinear (a t : ℝ) : Target44 →L[ℝ] Ambient :=
  LinearMap.toContinuousLinearMap (coefficients.comp ((taylor t).comp
    ((LinearMap.mulLeft ℝ (C a)).comp
      (unpackLinear.comp (image (belowRow 44)).subtype))))

def asTarget (p : ℝ[X]) (hp : p.natDegree ≤ 44) : Target44 :=
  ⟨coefficients p,Submodule.mem_map_of_mem (below_iff.mpr hp)⟩

variable {a t : ℝ} {p q : ℝ[X]}

theorem output_linear (a t : ℝ) (hp : p.natDegree ≤ 44) :
    outputLinear a t (asTarget p hp) = coefficients (changeOutput a t p) := by
  change coefficients (changeOutput a t (unpack (coefficients p))) = _
  rw [unpack_coefficients (hp.trans (by decide))]

theorem output_norm_pos (ha : a ≠ 0) (t : ℝ) : 0 < ‖outputLinear a t‖ := by
  apply lt_of_le_of_ne (ContinuousLinearMap.opNorm_nonneg _)
  intro hz
  have hu := (outputLinear a t).le_opNorm (asTarget 1 (by simp))
  rw [← hz,zero_mul,output_linear,changeOutput,mul_one,taylor_C] at hu
  have h := (norm_eq_zero.mp (le_antisymm hu (norm_nonneg _))).symm
  have h₀ := congrArg (fun x : Ambient => x (0:Fin 65)) h
  change (0:ℝ) = (C a).coeff 0 at h₀
  exact ha (by simpa using h₀.symm)

theorem output_bound (a t : ℝ) (hp : p.natDegree ≤ 44) (hq : q.natDegree ≤ 44) :
    dist (coefficients (changeOutput a t p)) (coefficients (changeOutput a t q)) ≤
      ‖outputLinear a t‖ * dist (coefficients p) (coefficients q) := by
  rw [← output_linear _ _ hp,← output_linear _ _ hq]
  exact (outputLinear a t).dist_le_opNorm _ _

end
end StructureCompetition.SignedGluing
