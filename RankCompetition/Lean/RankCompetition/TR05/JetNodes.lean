module

public import RankCompetition.TR05.JetRobust
public import Mathlib.LinearAlgebra.Vandermonde

/-!
Evaluation and recovery on a shrinking list of distinct nodes.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Matrix
variable {q : ℕ} {α : Fin q → ℝ}
variable {E : Type} [AddCommGroup E] [Module ℝ E]

def weight (α : Fin q → ℝ) (i : Fin q) := (vandermonde α)⁻¹ i

def samples (α : Fin q → ℝ) (x : Fin q → E) (s : ℝ) : Fin q → E :=
  fun j => ∑ i, (s * α j)^i.val • x i

def recover (α : Fin q → ℝ) (y : Fin q → E) (s : ℝ) : Fin q → E :=
  fun i => (s^i.val)⁻¹ • ∑ j, weight α i j • y j

theorem weight_power (h : Function.Injective α) (i k : Fin q) :
    ∑ j, weight α i j * α j ^ k.val = if i = k then 1 else 0 := by
  have hu := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr h)
  simpa only [Matrix.mul_apply,vandermonde_apply,Matrix.one_apply,weight]
    using congrArg (fun M : Matrix (Fin q) (Fin q) ℝ => M i k) (nonsing_inv_mul _ hu)

theorem sample_recover (h : Function.Injective α) (y : Fin q → E)
    {s : ℝ} (hs : s ≠ 0) : samples α (recover α y s) s = y := by
  funext j
  have hu := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr h)
  have e (k : Fin q) : ∑ i, α j ^ i.val * weight α i k = if j = k then 1 else 0 := by
    simpa only [Matrix.mul_apply,vandermonde_apply,Matrix.one_apply,weight]
      using congrArg (fun M : Matrix (Fin q) (Fin q) ℝ => M j k) (mul_nonsing_inv _ hu)
  have e' (i : Fin q) : (s * α j)^i.val * (s^i.val)⁻¹ = α j^i.val := by
    rw [mul_pow, mul_comm (s^i.val), mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs), mul_one]
  simp only [samples,recover,smul_smul,e']
  simp only [Finset.smul_sum,smul_smul]
  rw [sum_comm]
  simp only [← Finset.sum_smul,e,ite_smul,one_smul,zero_smul,sum_ite_eq,mem_univ,ite_true]

theorem recover_sample (h : Function.Injective α) (x : Fin q → E)
    {s : ℝ} (hs : s ≠ 0) : recover α (samples α x s) s = x := by
  funext i
  have hu (j k : Fin q) : (s * α j)^k.val • x k =
      α j ^ k.val • s ^ k.val • x k := by rw [mul_comm,mul_pow,mul_smul]
  have ef (k : Fin q) : weight α i k • samples α x s k =
      ∑ j, weight α i k • α k ^ j.val • s ^ j.val • x j := by
    simp only [samples,hu,Finset.smul_sum]
  simp only [recover,ef]
  rw [sum_comm]
  have e (k : Fin q) : ∑ j, weight α i j • α j ^ k.val • s ^ k.val • x k =
      (if i = k then 1 else (0:ℝ)) • s ^ k.val • x k := by
    rw [← weight_power h i k,Finset.sum_smul]
    simp only [mul_smul]
  simp only [e,ite_smul,one_smul,zero_smul,sum_ite_eq,mem_univ,ite_true]
  exact inv_smul_smul₀ (pow_ne_zero _ hs) _

end RankCompetition.TR05.Jet
