module

public import StructureCompetition.CubicArithmetic.Correctness
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.Algebraic.Integral

@[expose] public section

namespace StructureCompetition.CubicArithmetic

open StructureCompetition.CubicMenus
open scoped Matrix.Norms.L2Operator

variable {n j : ℕ} {b w : ℚ} {a : ℝ} {𝕜 : Type*} [RCLike 𝕜]

/-- Every rational power of a nonnegative algebraic number remains
algebraic. The nonnegative real branch is fixed throughout. -/
lemma algebraic_rational_power {x : ℝ} (hx : 0 ≤ x) (ha : IsAlgebraic ℚ x) (q : ℚ) :
    IsAlgebraic ℚ (x ^ (q:ℝ)) := by
  apply IsAlgebraic.of_pow q.den_pos
  have hd : (q.den:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
  rw [← Real.rpow_mul_natCast hx,Rat.cast_def,div_mul_cancel₀ _ hd,Real.rpow_intCast]
  exact (ha.isIntegral.zpow _).isAlgebraic

theorem algebraic_signCost {c z : ℝ} (hc : 0 ≤ c) (hz : 0 ≤ z)
    (h₁ : IsAlgebraic ℚ c) (h₂ : IsAlgebraic ℚ z) (q : ℚ) (p u : ℕ) :
    IsAlgebraic ℚ (signCost c (q:ℝ) z p u) := by
  have hh : IsAlgebraic ℚ ((u:ℝ)^(-(1 / (q:ℝ)))) := by
    simpa only [Rat.cast_neg,Rat.cast_div,Rat.cast_one] using
      algebraic_rational_power (Nat.cast_nonneg (α := ℝ) u)
        (isAlgebraic_natCast (R := ℚ) u) (-(1/q))
  unfold signCost
  exact (isAlgebraic_natCast _).mul (algebraic_rational_power (by positivity) (h₁.add (h₂.mul hh)) q)

/-- All pair and comparison operands in the integer searches are
algebraic when b,w are algebraic and t is rational. -/
theorem algebraic_pair_cost {c z : ℝ} (hc : 0 ≤ c) (hz : 0 ≤ z)
    (h₁ : IsAlgebraic ℚ c) (h₂ : IsAlgebraic ℚ z) (q : ℚ) (p r u v : ℕ) :
    IsAlgebraic ℚ (signCost c (q:ℝ) z p u + signCost c (q:ℝ) z r v) :=
  (algebraic_signCost hc hz h₁ h₂ q p u).add (algebraic_signCost hc hz h₁ h₂ q r v)

noncomputable def quadA (p u : ℕ) : ℝ := ((p+u:ℕ):ℝ) / u

noncomputable def quadB (b : ℝ) (p u : ℕ) : ℝ :=
  2 * b * ((p+u:ℕ):ℝ) / Real.sqrt (u:ℝ)

noncomputable def quadC (b : ℝ) (p u : ℕ) : ℝ := ((p+u:ℕ):ℝ) * b^2

theorem quadratic_signCost (c z : ℝ) (p : ℕ) {u : ℕ} (hu : 1 ≤ u) :
    signCost c 2 z p u = quadA p u * z^2 + quadB c p u * z + quadC c p u := by
  have hu' : 0 < (u:ℝ) := by positivity
  have hs : 0 < Real.sqrt (u:ℝ) := Real.sqrt_pos.mpr hu'
  have he : Real.sqrt (u:ℝ)^2 = (u:ℝ) := Real.sq_sqrt hu'.le
  have hr : (u:ℝ)^(-(1/(2:ℝ))) = 1/Real.sqrt (u:ℝ) := by
    rw [Real.rpow_neg hu'.le,← Real.sqrt_eq_rpow,one_div (Real.sqrt _)]
  rw [signCost,hr,Real.rpow_two,quadA,quadB,quadC]
  field_simp
  ring_nf
  simp only [he]
  ring

noncomputable def discriminant (A B C : ℝ) : ℝ := B^2 - 4*A*(C-1)

noncomputable def positiveRoot (A B C : ℝ) : ℝ :=
  (Real.sqrt (discriminant A B C) - B)/(2*A)

theorem quadratic_test_iff {A B C z : ℝ} (ha : 0 < A) (hb : 0 ≤ B) (hz : 0 ≤ z) :
    A*z^2+B*z+C = 1 ↔ 0 ≤ discriminant A B C ∧ z = positiveRoot A B C := by
  have hne : 2*A ≠ 0 := by positivity
  have hpos : 0 ≤ 2*A*z+B := by positivity
  have hid : (2*A*z+B)^2 - discriminant A B C = 4*A*(A*z^2+B*z+C-1) := by
    unfold discriminant
    ring
  constructor
  · intro h
    have hsq : discriminant A B C = (2*A*z+B)^2 := by
      rw [h] at hid
      linarith
    rw [positiveRoot,hsq,Real.sqrt_sq hpos,eq_div_iff hne]
    exact ⟨sq_nonneg _,by ring⟩
  · rintro ⟨hd,h⟩
    rw [positiveRoot,eq_div_iff hne] at h
    have he : 2*A*z+B = Real.sqrt (discriminant A B C) := by linarith
    rw [he, Real.sq_sqrt hd,sub_self] at hid
    exact sub_eq_zero.mp ((mul_eq_zero.mp hid.symm).resolve_left (by positivity))

theorem quadratic_endpoint {c z : ℝ} (hc : 0 ≤ c) (hz : 0 ≤ z)
    (p : ℕ) {u : ℕ} (hu : 1 ≤ u) :
    let A := quadA p u
    let B := quadB c p u
    let C := quadC c p u
    signCost c 2 z p u = 1 ↔ 0 ≤ discriminant A B C ∧ z = positiveRoot A B C := by
  rw [quadratic_signCost c z p hu]
  exact quadratic_test_iff (by unfold quadA; positivity) (by unfold quadB; positivity) hz

theorem quadratic_gap {c z : ℝ} (hc : 0 ≤ c) (hz : 0 ≤ z)
    (p r : ℕ) {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    let A := quadA p u + quadA r v
    let B := quadB c p u + quadB c r v
    let C := quadC c p u + quadC c r v
    signCost c 2 z p u + signCost c 2 z r v = 1 ↔
      0 ≤ discriminant A B C ∧ z = positiveRoot A B C := by
  dsimp only
  rw [quadratic_signCost c z p hu,quadratic_signCost c z r hv,
    ← quadratic_test_iff (by unfold quadA; positivity) (by unfold quadB; positivity) hz]
  ring_nf

end StructureCompetition.CubicArithmetic
