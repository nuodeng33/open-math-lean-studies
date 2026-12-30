import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

namespace Conic
open MvPolynomial

variable {I : Type*} (p : ℕ)

noncomputable def reduce : MvPolynomial I ℤ →+* MvPolynomial I (ZMod p) :=
  MvPolynomial.map (Int.castRingHom (ZMod p))

theorem exact_lift (G : MvPolynomial I ℤ) (h : reduce p G = 0) :
    (p : MvPolynomial I ℤ) ∣ G := by
  rw [←map_natCast (C : ℤ →+* MvPolynomial I ℤ), C_dvd_iff_dvd_coeff]
  intro i
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
  have e := congrArg (fun f : MvPolynomial I (ZMod p) => f.coeff i) h
  simpa [reduce,coeff_map] using e

end Conic
