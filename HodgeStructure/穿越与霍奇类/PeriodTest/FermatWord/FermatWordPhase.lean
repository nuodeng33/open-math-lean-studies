import FermatWordRamanujan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Rat.Lemmas

namespace FermatWord
noncomputable section

def phase (x : ℝ) : ℂ := Complex.exp (x * (2 * Real.pi * Complex.I))

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp [phase, add_mul, Complex.exp_add]

theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  have eqn : phase x = Complex.exp ((↑(x*(2*Real.pi)) : ℂ) * Complex.I) := by
    simp [phase, mul_assoc]
  rw [eqn,Complex.norm_exp_ofReal_mul_I]

theorem phase_int (x : ℝ) : phase x = 1 ↔ ∃ z : ℤ, x = (z : ℝ) := by
  rw [phase, Complex.exp_eq_one_iff]
  refine exists_congr fun i => ?_
  rw [mul_left_inj' Complex.two_pi_I_ne_zero]
  exact_mod_cast (Iff.rfl : x = (i:ℝ) ↔ x = (i:ℝ))

theorem den_test (x : ℚ) (k : ℕ) :
    phase ((k : ℝ) * x) = 1 ↔ x.den ∣ k := by
  rw [phase_int]
  constructor
  · rintro ⟨z,hz⟩
    by_cases hk : k = 0
    · simp [hk]
    have hz' : (k : ℚ) * x = z := by exact_mod_cast hz
    have hx : x = Rat.divInt z (k : ℤ) := by
      rw [Rat.divInt_eq_div, Int.cast_natCast, eq_div_iff (Nat.cast_ne_zero.mpr hk), mul_comm]
      exact hz'
    rw [hx]
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd z k)
  · rintro ⟨u,rfl⟩
    refine ⟨(u : ℤ) * x.num, ?_⟩
    have h : ((x.den*u : ℕ) : ℚ) * x = ((u : ℤ) * x.num : ℤ) := by
      rw [Nat.cast_mul, mul_comm _ (u:ℚ), mul_assoc, mul_comm _ x, Rat.mul_den_eq_num]
      simp
    exact_mod_cast h

theorem phase_period (x : ℚ) (n : ℕ) :
    phase (((n % x.den : ℕ) : ℝ) * x) = phase ((n : ℝ)*x) := by
  conv_rhs => rw [← Nat.mod_add_div n x.den]
  rw [Nat.cast_add, add_mul, phase_add, (den_test x _).mpr (dvd_mul_right _ _),mul_one]

theorem phase_at (x : ℚ) [NeZero x.den] :
    (∑ u : (ZMod x.den)ˣ, phase ((u.val.val : ℝ) * x)) =
          (ArithmeticFunction.moebius x.den : ℂ) := by
  apply ramanujan (fun j : ZMod x.den => phase ((j.val : ℝ) * x))
  · intro a b
    rw [ZMod.val_add, phase_period, Nat.cast_add, add_mul, phase_add]
  · intro a
    rw [den_test, ← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]

theorem unit_push (x : ℚ) {D : ℕ} [NeZero D] (h : x.den ∣ D) :
    (x.den.totient : ℂ) * (∑ u : (ZMod D)ˣ, phase ((u.val.val : ℝ) * x)) =
       (D.totient : ℂ) * (ArithmeticFunction.moebius x.den : ℂ) := by
  let _ : NeZero x.den := ⟨x.den_pos.ne'⟩
  have eqn (u : (ZMod D)ˣ) :
      phase (((ZMod.unitsMap h u).val.val : ℝ) * x) = phase ((u.val.val : ℝ) * x) := by
    have cast : (ZMod.unitsMap h u).val = (u.val.val : ZMod x.den) := by
      rw [ZMod.unitsMap_val]
      exact ZMod.cast_eq_val _
    rw [cast, ZMod.val_natCast,phase_period]
  have key := character_push (ZMod.unitsMap h) (ZMod.unitsMap_surjective h)
      (fun u => phase ((u.val.val : ℝ)*x))
  simpa only [eqn,ZMod.card_units_eq_totient,phase_at] using key

theorem phase_bound (x : ℚ) {D : ℕ} [NeZero D] (h : x.den ∣ D) :
    (x.den.totient : ℝ) * ‖∑ u : (ZMod D)ˣ, phase ((u.val.val : ℝ) * x)‖ ≤
        (D.totient : ℝ) := by
  have hs := congrArg norm (unit_push x h)
  simp only [norm_mul,Complex.norm_natCast,Complex.norm_intCast] at hs
  rw [hs]
  refine mul_le_of_le_one_right (Nat.cast_nonneg _) ?_
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := x.den))



theorem phase_small (x : ℚ) {D : ℕ} [NeZero D] (h : x.den ∣ D)
    (ε : ℝ) (he : 0 < ε) (hb : 2 < (x.den : ℝ) * ε^2) :
    ‖∑ u : (ZMod D)ˣ, phase ((u.val.val : ℝ) * x)‖ < ε * (D.totient : ℝ) := by
  have ht : 0 < (x.den.totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr x.den_pos)
  have hD : 0 < (D.totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos D))
  have hd : (x.den : ℝ) ≤ 2 * (x.den.totient : ℝ)^2 := by
    exact_mod_cast totient_bound x.den
  have hn : 1 < (x.den.totient : ℝ) * ε := by
    have hk : 1 < ((x.den.totient : ℝ) * ε)^2 := by
      rw [mul_pow]
      nlinarith [mul_le_mul_of_nonneg_right hd (sq_nonneg ε)]
    nlinarith [mul_pos ht he]
  apply lt_of_mul_lt_mul_left _ ht.le
  apply lt_of_le_of_lt (phase_bound x h)
  rw [← mul_assoc]
  exact lt_mul_of_one_lt_left hD hn

end
end FermatWord
