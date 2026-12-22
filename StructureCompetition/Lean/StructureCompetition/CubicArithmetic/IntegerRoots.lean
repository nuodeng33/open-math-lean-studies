module

public import StructureCompetition.CubicArithmetic.SquareClasses

/-! Distinct rational square classes of positive natural radicands, as tested by the integer square root. -/
@[expose] public section
namespace StructureCompetition.CubicArithmetic

open Filter Topology

theorem same_class_iff (r v : ℕ) (hv : 0 < v) :
    IsSquare (v*r) ↔ ∃ q : ℚ, Real.sqrt r = (q:ℝ) * Real.sqrt v := by
  constructor
  · rintro ⟨m,hm⟩
    refine ⟨(m:ℚ) / v,?_⟩
    have hp : (0:ℝ) < v := by positivity
    have hh : Real.sqrt v * Real.sqrt r = (m:ℝ) := by
      rw [← Real.sqrt_mul hp.le,← Nat.cast_mul,hm,Nat.cast_mul,Real.sqrt_mul_self (by positivity)]
    push_cast
    rw [← hh,div_mul_eq_mul_div,mul_right_comm,← sq,Real.sq_sqrt hp.le]
    field_simp
  · rintro ⟨q,hq⟩
    by_contra hn
    have h := irrational_sqrt_natCast_iff.mpr hn
    apply h
    refine ⟨q * v,?_⟩
    rw [Nat.cast_mul,Real.sqrt_mul (by positivity),hq]
    push_cast
    rw [mul_left_comm,← sq,Real.sq_sqrt (by positivity)]

theorem isqrt_test (v r : ℕ) :
    (v*r).sqrt * (v*r).sqrt = v*r ↔ IsSquare (v*r) := by
  constructor
  · exact fun h => ⟨_,h.symm⟩
  · rintro ⟨a,ha⟩
    rw [ha,Nat.sqrt_eq]

noncomputable def algebraicRoot (n : ℕ) : algebraicClosure ℚ ℂ :=
  ⟨(Real.sqrt n : ℂ),mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow (n := 2) (by decide) (by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]
    exact isAlgebraic_natCast _))⟩

theorem algebraicRoot_sq (n : ℕ) :
    algebraicRoot n ^ 2 = algebraMap ℚ (algebraicClosure ℚ ℂ) (n:ℚ) := by
  apply Subtype.ext
  change (Real.sqrt n : ℂ)^2 = (algebraMap ℚ ℂ) (n:ℚ)
  rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
  norm_num

theorem algebraicRoot_ne (n : ℕ) (hn : 0 < n) : algebraicRoot n ≠ 0 := by
  intro h
  have he := algebraicRoot_sq n
  rw [h,zero_pow (by decide),eq_comm] at he
  exact (map_ne_zero_iff _ (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective).mpr (by positivity : (n:ℚ) ≠ 0) he

theorem classes_independent {ι : Type*} [Fintype ι] (r : ι → ℕ)
    (hp : ∀ i, 0 < r i) (hd : ∀ i j, i ≠ j → ¬IsSquare (r j * r i)) :
    LinearIndependent ℚ (fun i => Real.sqrt (r i)) := by
  have hi := independent_radicals (fun i => algebraicRoot (r i)) (fun i => (r i : ℚ))
    (fun i => algebraicRoot_ne _ (hp i)) (fun i => algebraicRoot_sq _) (by
      rintro i j hn ⟨q,hq⟩
      apply hd i j hn
      refine (same_class_iff _ _ (hp j)).mpr ⟨q,?_⟩
      have he := (div_eq_iff (algebraicRoot_ne _ (hp j))).mp hq.symm
      apply Complex.ofReal_injective
      rw [Complex.ofReal_mul,Complex.ofReal_ratCast]
      exact congrArg Subtype.val he)
  have hc := hi.map' (algebraicClosure ℚ ℂ).val.toLinearMap
    (LinearMap.ker_eq_bot.mpr (algebraicClosure ℚ ℂ).val.injective)
  exact LinearIndependent.of_comp (Complex.ofRealAm.restrictScalars ℚ).toLinearMap hc

end StructureCompetition.CubicArithmetic
