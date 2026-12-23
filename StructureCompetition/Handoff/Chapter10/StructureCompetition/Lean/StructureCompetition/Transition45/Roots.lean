module

public import StructureCompetition.Transition45.Fold

/-! The two labels of a signed square, with an exact count also at the critical value. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

def radical (i : Bool) (x : ℝ) := if i then Real.sqrt x else -Real.sqrt x

theorem radical_sq (i : Bool) {x : ℝ} (hx : 0 ≤ x) : (radical i x)^2 = x := by
  cases i <;> simp [radical,Real.sq_sqrt hx]

theorem radical_zero (i : Bool) : radical i 0 = 0 := by cases i <;> simp [radical]

theorem radical_injective {x : ℝ} (hx : 0 < x) :
    Function.Injective (fun i => radical i x) := by
  have h := Real.sqrt_pos.mpr hx
  intro i j
  cases i <;> cases j <;> simp [radical] <;> linarith

theorem radical_eq {x a : ℝ} : a^2=x ↔ 0 ≤ x ∧ ∃ i, radical i x = a := by
  constructor
  · rintro rfl
    refine ⟨sq_nonneg a,?_⟩
    rcases le_total 0 a with h|h
    · exact ⟨true,by simp [radical,Real.sqrt_sq h]⟩
    exact ⟨false,by simp [radical,Real.sqrt_sq_eq_abs,abs_of_nonpos h]⟩
  rintro ⟨h,i,rfl⟩
  exact radical_sq i h

theorem radical_continuous (i : Bool) : Continuous (radical i) := by
  cases i
  · exact Real.continuous_sqrt.neg
  exact Real.continuous_sqrt

theorem radical_analytic (i : Bool) {x : ℝ} (hx : 0 < x) :
    AnalyticAt ℝ (radical i) x := by
  cases i
  · exact (sqrt_analytic hx).neg
  exact sqrt_analytic hx

end
end StructureCompetition.Transition45
