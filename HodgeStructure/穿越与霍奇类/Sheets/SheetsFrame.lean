import SheetsSpan
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Int.Basic

namespace IntegralSheets
open Matrix Finset
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {κ : Type*} [Fintype κ] {L : Submodule ℤ (ι → ℤ)}

def frame (L : Submodule ℤ (ι → ℤ)) (M : Matrix ι κ ℤ) :=
    Function.Injective M.mulVec ∧ ∀ v, v ∈ L ↔ ∃ w, M *ᵥ w = v

omit [Fintype ι] [DecidableEq ι] in
theorem using_basis [DecidableEq κ] (b : Module.Basis κ ℤ L) :
    ∃ M : Matrix ι κ ℤ, frame L M := by
  let f := L.subtype.comp b.equivFun.symm.toLinearMap
  obtain ⟨M,hm⟩ := (toLin' : Matrix ι κ ℤ ≃ₗ[ℤ] _).surjective f
  have e (x : κ → ℤ) : M *ᵥ x = (b.equivFun.symm x).val := DFunLike.congr_fun hm x
  refine ⟨M,?_, fun v => ⟨?_,?_⟩⟩
  · intro x y he
    change M *ᵥ x = M *ᵥ y at he
    rw [e,e] at he
    exact b.equivFun.symm.injective (Subtype.ext he)
  · intro hv
    exact ⟨b.equivFun ⟨v,hv⟩,by rw [e,LinearEquiv.symm_apply_apply]⟩
  · rintro ⟨w,rfl⟩
    rw [e]
    exact Subtype.property _

omit [DecidableEq ι] in
theorem make_frame (L : Submodule ℤ (ι → ℤ)) :
    ∃ M : Matrix ι (Module.Free.ChooseBasisIndex ℤ L) ℤ, frame L M :=
  using_basis (Module.Free.chooseBasis ℤ L)

omit [Fintype ι] [DecidableEq ι] in
theorem cancel_frame {M : Matrix ι κ ℤ} (hm : frame L M)
    {A B : Matrix κ ι ℤ} (he : M * A = M * B) : A = B := by
  ext i j
  have h : M *ᵥ A.col j = M *ᵥ B.col j := by
    ext k
    simpa only [Matrix.mulVec,dotProduct,Matrix.col_apply,Matrix.mul_apply] using
      (show (M*A) k j = (M*B) k j by rw [he])
  exact congrFun (hm.1 h) i

omit [Fintype ι] [DecidableEq ι] in
theorem coefficient {M : Matrix ι κ ℤ} (hm : frame L M)
    {C : Tab ι} (hc : C ∈ plane L) : ∃ W : Matrix κ ι ℤ, M * W = C := by
  choose w hw using fun j => (hm.2 _).mp (hc.2 j)
  refine ⟨Matrix.of (fun i j => w j i),Matrix.ext fun i j => ?_⟩
  simpa only [Matrix.col_apply,Matrix.mulVec,dotProduct,Matrix.mul_apply,Matrix.of_apply]
    using congrFun (hw j) i

end
end IntegralSheets
