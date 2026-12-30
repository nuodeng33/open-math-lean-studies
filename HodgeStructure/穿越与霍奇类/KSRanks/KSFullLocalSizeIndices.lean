import KSFullResidueLift

namespace KSLocalSize
open CategoryTheory KSJet KSSlot
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSLevel (Weight)
open KSKoszul (Box Both)
open KSRegular (simple)
variable {M : Type} [AddCommGroup M] [Module ℂ M] {A : Weight M}
    {X : V → M →+ M} {p : V} {i : ℤ}

abbrev oneAt (i : ℤ) := {a : Fin 4 // position a=i}
abbrev twoAt (i : ℤ) := {a : Fin 4 × Fin 4 // position a.1+position a.2=i}

def west (M : Type) [AddCommGroup M] [Module ℂ M] (i : ℤ) :
    single M i ≃ₗ[ℂ] (oneAt i → M) where
  toFun x a := x.val a.val
  invFun g := ⟨fun a => if h : position a=i then g ⟨a,h⟩ else 0,
    fun _ e => dite_eq_right e⟩
  left_inv x := by
    apply Subtype.ext
    funext a
    by_cases t : position a=i
    · exact dite_eq_left t
    exact (dite_eq_right t).trans (x.property a t).symm
  right_inv g := by funext a;exact dite_eq_left a.property
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def root (M : Type) [AddCommGroup M] [Module ℂ M] (i : ℤ) :
    paired M i ≃ₗ[ℂ] (twoAt i → M) where
  toFun x a := x.val a.val.1 a.val.2
  invFun g := ⟨fun a b => if h : position a+position b=i then g ⟨(a,b),h⟩ else 0,
    access.mpr (fun _ _ e => dite_eq_right e)⟩
  left_inv x := by
    apply Subtype.ext
    funext a b
    by_cases t : position a+position b=i
    · exact dite_eq_left t
    exact (dite_eq_right t).trans (access.mp x.property a b t).symm
  right_inv g := by funext a;exact dite_eq_left a.property
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end
end KSLocalSize