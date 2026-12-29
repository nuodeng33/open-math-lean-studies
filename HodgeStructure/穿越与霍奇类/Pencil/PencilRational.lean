import PencilRank
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Polynomial.Eval.Defs

open scoped Polynomial nonZeroDivisors
noncomputable section
namespace PencilRows
namespace RationalJet

variable (F : Type*) [Field F]

def polyMap : F[X] →+* PowerSeries (RatFunc F) :=
  Polynomial.eval₂RingHom (PowerSeries.C.comp RatFunc.C) (PowerSeries.C RatFunc.X + PowerSeries.X)

theorem poly_const (c : F) :
    polyMap F (Polynomial.C c) = PowerSeries.C (RatFunc.C c) := by
  change Polynomial.eval₂ _ _ _ = _
  rw [Polynomial.eval₂_C]
  rfl

theorem poly_var :
    polyMap F Polynomial.X = PowerSeries.C RatFunc.X + PowerSeries.X := by
  change Polynomial.eval₂ _ _ _ = _
  rw [Polynomial.eval₂_X]

theorem origin :
    PowerSeries.constantCoeff.comp (polyMap F) = algebraMap F[X] (RatFunc F) := by
  apply Polynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply,poly_const,RatFunc.algebraMap_C,PowerSeries.constantCoeff_C]
  · rw [RingHom.comp_apply,poly_var,map_add,PowerSeries.constantCoeff_C,
        PowerSeries.constantCoeff_X,add_zero,RatFunc.algebraMap_X]

theorem denominator (q : F[X]⁰) : IsUnit (polyMap F q.val) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← RingHom.comp_apply,origin,isUnit_iff_ne_zero]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    (nonZeroDivisors.ne_zero q.property)

/-- Genuine substitution T -> T + Z on the rational function field. -/
def subst : RatFunc F →+* PowerSeries (RatFunc F) :=
  IsLocalization.lift (M := F[X]⁰) (g := polyMap F) (denominator F)

theorem subst_poly (p : F[X]) :
    subst F (algebraMap F[X] (RatFunc F) p) = polyMap F p :=
  IsLocalization.lift_eq (g := polyMap F) (denominator F) p

theorem subst_const (c : F) :
    subst F (RatFunc.C c) = PowerSeries.C (RatFunc.C c) := by
  rw [← RatFunc.algebraMap_C,subst_poly,poly_const,RatFunc.algebraMap_C]

theorem subst_var :
    subst F RatFunc.X = PowerSeries.C RatFunc.X + PowerSeries.X := by
  rw [← RatFunc.algebraMap_X,subst_poly,poly_var,RatFunc.algebraMap_X]

theorem initial (f : RatFunc F) : PowerSeries.constantCoeff (subst F f) = f := by
  have h : PowerSeries.constantCoeff.comp (subst F) = RingHom.id (RatFunc F) := by
    apply IsLocalization.ringHom_ext F[X]⁰
    apply RingHom.ext
    intro p
    simp only [RingHom.comp_apply,subst_poly,RingHom.id_apply]
    exact DFunLike.congr_fun (origin F) _
  exact DFunLike.congr_fun h f

def derivOf {K : Type*} [Field K] (j : K →+* PowerSeries K)
    (h : ∀ a, PowerSeries.constantCoeff (j a) = a) : Derivation ℤ K K := by
  let first : K →+ K := {
    toFun := fun f => PowerSeries.coeff 1 (j f)
    map_zero' := by simp
    map_add' := by intros; simp }
  apply Derivation.mk' first.toIntLinearMap
  intro f g
  change PowerSeries.coeff 1 (j (f*g)) =
    f * PowerSeries.coeff 1 (j g) + g * PowerSeries.coeff 1 (j f)
  rw [map_mul,PowerSeries.coeff_one_mul,h,h]
  ring

abbrev diff := derivOf (subst F) (initial F)

theorem diff_const (c : F) : diff F (RatFunc.C c) = 0 := by
  change PowerSeries.coeff 1 (subst F (RatFunc.C c)) = 0
  rw [subst_const,PowerSeries.coeff_C]
  simp

theorem diff_var : diff F RatFunc.X = 1 := by
  change PowerSeries.coeff 1 (subst F RatFunc.X) = 1
  rw [subst_var,map_add,PowerSeries.coeff_C,PowerSeries.coeff_X]
  simp

end RationalJet
end PencilRows
end