import KSFinalFormula
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

open CliffordAlgebra
namespace KSFinal
noncomputable section

variable {K M N : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {Q : QuadraticForm K M} {Q' : QuadraticForm K N}

variable {n : ℕ}

theorem letter_unit (u : M) (hu : Q u ≠ 0) : IsUnit (ι Q u) := by
  rw [isUnit_iff_exists]
  refine ⟨(Q u)⁻¹ • ι Q u, ?_, ?_⟩
  · rw [mul_smul_comm, ι_sq_scalar, Algebra.algebraMap_eq_smul_one,
      smul_smul, inv_mul_cancel₀ hu, one_smul]
  · rw [smul_mul_assoc, ι_sq_scalar, Algebra.algebraMap_eq_smul_one,
      smul_smul, inv_mul_cancel₀ hu, one_smul]

def swapParity (Q : QuadraticForm K M) (u : M) (i : ZMod 2) :
    evenOdd Q i →ₗ[K] evenOdd Q (i + 1) :=
  ((LinearMap.mulRight K (ι Q u)).comp (evenOdd Q i).subtype).codRestrict _
    (fun x => evenOdd_mul_le Q i 1 (Submodule.mul_mem_mul x.property (ι_mem_evenOdd_one Q u)))

theorem swapParity_injective (u : M) (hu : Q u ≠ 0) (i : ZMod 2) :
    Function.Injective (swapParity Q u i) := by
  intro x y h
  exact Subtype.ext ((letter_unit u hu).mul_right_cancel (congrArg Subtype.val h))

variable [Invertible (2 : K)]

theorem finite_clifford (Q : QuadraticForm K M) (b : Module.Basis (Fin (n+1)) K M) :
    FiniteDimensional K (CliffordAlgebra Q) :=
  Module.Finite.of_basis (b.ExteriorAlgebra.map (equivExterior Q).symm)

theorem finite_even (Q : QuadraticForm K M) (b : Module.Basis (Fin (n+1)) K M) :
    FiniteDimensional K (even Q) := by
  let := finite_clifford Q b
  exact FiniteDimensional.of_injective (even Q).val.toLinearMap (fun _ _ h => Subtype.ext h)

theorem rank_clifford (Q : QuadraticForm K M) (b : Module.Basis (Fin (n+1)) K M) :
    Module.finrank K (CliffordAlgebra Q) = 2^(n+1) := by
  rw [Module.finrank_eq_card_basis (b.ExteriorAlgebra.map (equivExterior Q).symm),
      Fintype.card_finset, Fintype.card_fin]

theorem rank_even (b : Module.Basis (Fin (n+1)) K M) (u : M) (hu : Q u ≠ 0) :
    Module.finrank K (even Q) = 2^n := by
  let := finite_clifford Q b
  have h₁ := LinearMap.finrank_le_finrank_of_injective (swapParity_injective u hu 0)
  have h₂ := LinearMap.finrank_le_finrank_of_injective (swapParity_injective u hu 1)
  rw [zero_add] at h₁
  rw [show (1:ZMod 2) + 1 = 0 by decide] at h₂
  have h := Submodule.finrank_add_eq_of_isCompl (evenOdd_isCompl Q)
  rw [rank_clifford Q b,pow_succ] at h
  change Module.finrank K (evenOdd Q 0) = 2^n
  omega

theorem rank_coefficients (b : Module.Basis (Fin (n+1)) K M) (u : M) (hu : Q u ≠ 0) :
    Module.finrank K (Finset (Fin n) → even Q) =
      Module.finrank K (Module.End K (even Q)) := by
  let := finite_even Q b
  change _ = Module.finrank K (even Q →ₗ[K] even Q)
  rw [Module.finrank_linearMap K K, Module.finrank_pi_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
    rank_even b u hu, smul_eq_mul]

end
end KSFinal
