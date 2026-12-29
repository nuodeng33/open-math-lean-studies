module

public import RankCompetition.NR01.SkewSystem
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
A nonsymmetric form with a positive definite diagonal gives a unique linear solution for each right hand side.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Real
open RankCompetition.NR01.Odd.Gon
open scoped Classical
namespace RankCompetition.NR01.Skew

variable {r : ℕ}

def forcing (W : Submodule ℝ (Vec r)) : Vec r →ₗ[ℝ] (↥W →ₗ[ℝ] ℝ) where
  toFun u := {
    toFun := fun v => 2 * (u ⬝ᵥ (v : Vec r))
    map_add' x y := by simp [dotProduct_add, mul_add]
    map_smul' a x := by simp [dotProduct_smul]; ring }
  map_add' x y := by ext; simp [add_dotProduct, mul_add]
  map_smul' a x := by ext; simp [smul_dotProduct]; ring

def pencil (t : ℝ) (P : Vec r →ₗ[ℝ] ℂ) (W : Submodule ℝ (Vec r)) :
    ↥W →ₗ[ℝ] (↥W →ₗ[ℝ] ℝ) where
  toFun u := {
    toFun := fun v => (u : Vec r) ⬝ᵥ (v : Vec r) + form t (P u) (P v)
    map_add' x y := by simp [dotProduct_add,form_right_add]; ring
    map_smul' a x := by simp [-Complex.real_smul,dotProduct_smul,form_right_smul, mul_add] }
  map_add' x y := by ext; simp [add_dotProduct,form_left_add]; ring
  map_smul' a x := by ext; simp [-Complex.real_smul,smul_dotProduct,form_left_smul, mul_add]

theorem pencil_inj (t : ℝ) (P : Vec r →ₗ[ℝ] ℂ) (W : Submodule ℝ (Vec r)) :
    Function.Injective (pencil t P W) := by
  rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
  intro u hu
  have he := LinearMap.congr_fun (LinearMap.mem_ker.mp hu) u
  change (u : Vec r) ⬝ᵥ (u : Vec r) + form t (P u) (P u) = 0 at he
  rw [form_same] at he
  have hp : 0 ≤ (u : Vec r) ⬝ᵥ (u : Vec r) :=
    sum_nonneg fun _ _ => mul_self_nonneg _
  apply Subtype.ext
  exact dotProduct_self_eq_zero.mp (by nlinarith [sq_nonneg (P u).re,sq_nonneg (P u).im])

/-- Solve the bilinear equation against every vector of the chosen subspace. -/
theorem resolve (t : ℝ) (P : Vec r →ₗ[ℝ] ℂ) (W : Submodule ℝ (Vec r)) :
    ∃ R : Vec r →ₗ[ℝ] Vec r, (∀ b, R b ∈ W) ∧
      (∀ b z, z ∈ W → R b ⬝ᵥ z + form t (P (R b)) (P z) = 2 * (b ⬝ᵥ z)) ∧
      ∀ b x, x ∈ W → (∀ z, z ∈ W → x ⬝ᵥ z + form t (P x) (P z) = 2 * (b ⬝ᵥ z)) →
        R b = x := by
  have hdim : finrank ℝ ↥W = finrank ℝ (↥W →ₗ[ℝ] ℝ) := by
    rw [Module.finrank_linearMap_self]
  have hi := pencil_inj t P W
  let e := LinearEquiv.ofBijective (pencil t P W)
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi⟩
  refine ⟨W.subtype.comp (e.symm.toLinearMap.comp (forcing W)),
    fun b => (e.symm (forcing W b)).property, ?_, ?_⟩
  · intro b z hz
    exact LinearMap.congr_fun (e.apply_symm_apply (forcing W b)) ⟨z,hz⟩
  · intro b x hx he
    have hx' : e (⟨x,hx⟩ : W) = forcing W b := LinearMap.ext fun z => he z z.property
    exact congrArg Subtype.val (e.symm_apply_eq.mpr hx'.symm)

end RankCompetition.NR01.Skew
