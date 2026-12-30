import IsoMukaiKernel

namespace IsoMukai

section Recovery

variable {R : Type*} [AddCommGroup R]

theorem F02 (P : Kernel R) (x z : H ℤ R) : (F P x z).right = 0 := by
  simp only [F, ch, A, qB, Jet.dual, Jet.mul]
  ring

theorem F00 (P : Kernel R) (x z : H ℤ R) : (F P x z).rank = (P pt pt)^2 := by
  simp [F, ch, A, Jet.dual, Jet.mul, pow_two]

/-- In the quotient by the square of each positive surface degree, the
first Chern class has just the two single-slot terms. -/
def Jet.first (a : Jet) : Jet := ⟨0, a.left, a.right, 0⟩

/-- Mixed coefficient of c₂ as given by the degree-two Newton identity. -/
def Jet.second (a : Jet) : ℚ := (a.first.mul a.first).mixed/2 - a.mixed

theorem F_second (P : Kernel R) (x z : H ℤ R) :
    (F P x z).second = -(F P x z).mixed := by
  simp [Jet.second, Jet.mul, Jet.first, F02]

variable [Module ℤ R] {B : R →ₗ[ℤ] R →ₗ[ℤ] ℤ} {s d : ℤ} {j : Bool} {P : Kernel R}
  (hP : Induces B s d j P)

include hP

theorem w20 (x z : H ℤ R) :
    (w s P x z).left = -((divH s d x : ℤ) : ℚ) := by
  simp only [w, ch, Jet.mul, Jet.exp, ch20 hP x z, Cross.low_read, Int.cast_neg,
    mul_one, mul_zero, add_zero]
  rfl

theorem w02 (hs : s ≠ 0) (x z : H ℤ R) : (w s P x z).right = 0 := by
  have hp : (s : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hs
  change P pt (incl z) * 1 + P pt pt * (-(z.1 : ℚ) / s) = 0
  rw [← show qB P z = P pt (incl z) from rfl, ch02 hP, ch00 hP, point_eq,
    Int.cast_mul, mul_assoc _ (s : ℚ), mul_div_cancel₀ _ hp]
  ring

theorem w22_scaled (hs : s ≠ 0) (x z : H ℤ R) :
    (s : ℚ) * (w s P x z).mixed = (phi B s x z : ℚ) := by
  have hp : (s : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hs
  simp only [w, ch, Jet.mul, Jet.exp, ch20 hP x z, ch22 hP, mul_one, mul_zero, add_zero,
    phi, ← Cross.mix_read s d j, Int.cast_sub, Int.cast_mul, star]
  rw [mul_add, mul_left_comm (s : ℚ) _ (_ / _), mul_div_cancel₀ _ hp]
  ring

theorem w22 (hs : s ≠ 0) (x z : H ℤ R) :
    (w s P x z).mixed = (phi B s x z : ℚ) / s := by
  apply (eq_div_iff (Int.cast_ne_zero.mpr hs)).mpr
  rw [mul_comm, w22_scaled hP hs]

/-- The point restriction has zero degree-two correction after untwisting.
The rank sign is the only difference between the ordinary mixed character
and the desired integral correspondence. This identity needs no division. -/
theorem F22_phi (x z : H ℤ R) :
    (F P x z).mixed = (sign ℤ j : ℚ) * phi B s x z := by
  rw [F22 hP, Cross.ordinary, point_eq, ch02 hP, phi, ← Cross.mix_read s d j]
  simp only [Int.cast_mul, Int.cast_sub, star]
  ring

theorem c2_phi (x z : H ℤ R) :
    (F P x z).second = -((sign ℤ j : ℚ) * phi B s x z) := by
  rw [F_second, F22_phi hP]

/-- Read c₂ from the integral Chow group after rational comparison and
remove the global sign inside that same group. -/
theorem phi_cycle {C : Type*} [AddCommGroup C]
    (cl : C →+ ((H ℤ R × H ℤ R) → ℤ))
    (c : C) (hc : ∀ x z, (cl c (x,z) : ℚ) = (F P x z).second) :
    ∃ a, ∀ x z, cl a (x,z) = phi B s x z := by
  cases j
  · refine ⟨c, fun x z => Int.cast_injective (α := ℚ) ?_⟩
    rw [hc, c2_phi hP]
    simp [sign]
  · refine ⟨-c, fun x z => Int.cast_injective (α := ℚ) ?_⟩
    rw [map_neg, Pi.neg_apply, Int.cast_neg, hc, c2_phi hP]
    simp [sign]

end Recovery

end IsoMukai
