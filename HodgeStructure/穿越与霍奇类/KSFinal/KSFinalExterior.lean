import Mathlib.LinearAlgebra.CliffordAlgebra.Even
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/- The Clifford-to-exterior linear equivalence is natural for every isometry, including
   non-surjective inclusions. Injectivity is proved by passing to exterior powers. -/
open CliffordAlgebra
namespace KSFinal
noncomputable section

variable {K M N : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {Q : QuadraticForm K M} {Q' : QuadraticForm K N}


theorem contract_natural (f : Q →qᵢ Q') (d : Module.Dual K N) (x : CliffordAlgebra Q) :
    CliffordAlgebra.map f (contractLeft (d.comp f.toLinearMap) x) =
    contractLeft d (CliffordAlgebra.map f x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap => simp only [contractLeft_algebraMap, AlgHom.commutes, map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul x a hx =>
    simp only [contractLeft_ι_mul, map_sub, map_mul, map_smul, map_apply_ι, hx]
    rfl

variable [Invertible (2 : K)]

theorem pullAssociated (f : Q →qᵢ Q') (m : M) :
    ((QuadraticMap.associated (-Q')) (f m)).comp f.toLinearMap =
    (QuadraticMap.associated (-Q)) m := by
  ext y
  change (QuadraticMap.associatedHom K (-Q')) (f m) (f y) =
    (QuadraticMap.associatedHom K (-Q)) m y
  simp only [QuadraticMap.associated_apply, neg_apply, ← map_add, f.map_app]

set_option maxHeartbeats 550000 in
theorem change_natural (f : Q →qᵢ Q') (x : CliffordAlgebra Q) :
    changeForm changeForm.associated_neg_proof (CliffordAlgebra.map f x) =
    ExteriorAlgebra.map f.toLinearMap (changeForm changeForm.associated_neg_proof x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap => simp only [AlgHom.commutes, changeForm_algebraMap]
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul x m hx =>
    simp only [map_mul, map_apply_ι, changeForm_ι_mul, hx, map_sub]
    let z : (0 : QuadraticForm K M) →qᵢ (0 : QuadraticForm K N) :=
      ⟨f.toLinearMap, fun _ => rfl⟩
    have u := contract_natural z (QuadraticMap.associated (-Q') (f m))
      (changeForm changeForm.associated_neg_proof x)
    change CliffordAlgebra.map z (contractLeft
        ((QuadraticMap.associated (-Q') (f m)).comp f.toLinearMap) _) = _ at u
    rw [pullAssociated] at u
    exact congrArg₂ (· - ·) (by rfl) u.symm

theorem exterior_natural (f : Q →qᵢ Q') (x : CliffordAlgebra Q) :
    equivExterior Q' (CliffordAlgebra.map f x) =
    ExteriorAlgebra.map f.toLinearMap (equivExterior Q x) :=
  change_natural f x

theorem injective_map (f : Q →qᵢ Q') (hf : Function.Injective f) :
    Function.Injective (CliffordAlgebra.map f) := by
  intro x y h
  apply (equivExterior Q).injective
  apply ExteriorAlgebra.map_injective_field (f := f.toLinearMap) (LinearMap.ker_eq_bot.mpr hf)
  rw [← exterior_natural, ← exterior_natural, h]

theorem injective_ι (Q : QuadraticForm K M) : Function.Injective (ι Q) := by
  intro x y h
  have a := congrArg (changeForm changeForm.associated_neg_proof) h
  rw [changeForm_ι, changeForm_ι] at a
  exact ExteriorAlgebra.ι_leftInverse.injective a

end
end KSFinal
