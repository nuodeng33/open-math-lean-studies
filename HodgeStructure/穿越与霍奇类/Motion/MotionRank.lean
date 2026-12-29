import MotionLinear
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section
namespace PeriodMotion
open Matrix
variable {ι κ U F : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable [Field F] [NeZero (2:F)] [AddCommGroup U] [Module F U]
variable {J : Matrix ι ι F} {K : Matrix κ κ F} {T : Matrix κ ι F}
variable {B : U →ₗ[F] Matrix ι κ F} {g : U →ₗ[F] U →ₗ[F] F} {u : U}

open Module
variable {E : Type*} [AddCommGroup E] [Module F E] [FiniteDimensional F E]

abbrev Inputs (κ : Type*) (J : Matrix ι ι F) := κ → J.mulVecLin.range

omit [DecidableEq ι] [DecidableEq κ] [NeZero (2:F)] in
theorem inputSize (κ : Type*) [Fintype κ] (J : Matrix ι ι F) :
    finrank F (Inputs κ J) = Fintype.card κ * J.rank := by
  classical
  change finrank F (κ → J.mulVecLin.range) = _
  rw [finrank_pi_fintype]
  simp [finrank_range_mulVecLin]

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] [NeZero (2:F)] in
theorem chooseInputs (κ : Type*) (J : Matrix ι ι F) :
    ∃ m : Inputs κ J →ₗ[F] Matrix κ ι F, ∀ v i j, (J*(m v)ᵀ) i j = (v j).val i := by
  obtain ⟨s,hs⟩ := J.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective
    J.mulVecLin.range_rangeRestrict
  let m : Inputs κ J →ₗ[F] Matrix κ ι F := {
    toFun v := Matrix.of fun j i => s (v j) i
    map_add' x y := by ext; simp
    map_smul' c x := by ext; simp }
  refine ⟨m,?_⟩
  intro v i j
  exact congrArg (fun t : J.mulVecLin.range => t.val i) (LinearMap.congr_fun hs (v j))

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] [NeZero (2:F)] [FiniteDimensional F E] in
theorem embedInputs (a : Matrix κ ι F →ₗ[F] E)
    (ha : ∀ x y, a x = a y → J*xᵀ=J*yᵀ) :
    ∃ m : Inputs κ J →ₗ[F] Matrix κ ι F, Function.Injective (a.comp m) := by
  obtain ⟨m,hm⟩ := chooseInputs κ J
  refine ⟨m,?_⟩
  intro v w he
  funext j
  apply Subtype.ext
  funext i
  rw [←hm,←hm,ha _ _ he]

omit [DecidableEq ι] [DecidableEq κ] [NeZero (2:F)] in
theorem attain (a : Matrix κ ι F →ₗ[F] E) (ha : ∀ x y, a x = a y → J*xᵀ=J*yᵀ) :
    Fintype.card κ * J.rank ≤ finrank F E ∧
    (finrank F E = Fintype.card κ * J.rank → Function.Surjective a) := by
  obtain ⟨m,hm⟩ := embedInputs a ha
  rw [← inputSize κ J]
  refine ⟨LinearMap.finrank_le_finrank_of_injective hm,?_⟩
  intro he
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he.symm).mp hm
  intro e
  obtain ⟨v,hv⟩ := hs e
  exact ⟨m v,hv⟩

end PeriodMotion
