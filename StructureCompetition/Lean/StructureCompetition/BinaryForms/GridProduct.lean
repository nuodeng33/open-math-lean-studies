module

public import StructureCompetition.BinaryForms.GridCharts

/-! Evaluate the unit-grid polynomial encoding the scaled distances to every exceptional direction. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {u s t j b : ℝ}

def gridPoly (t u b : ℝ) (J : List ℝ) : ℝ[X] :=
  (J.map (fun a => X-C (b*(chart (t-π/2) a-u)))).prod

theorem grid_monic (t u b : ℝ) (J : List ℝ) :
    (gridPoly t u b J).Monic ∧ (gridPoly t u b J).natDegree=J.length := by
  induction J with
  | nil => simp [gridPoly]
  | cons a J ih =>
    simp only [gridPoly,List.map_cons,List.prod_cons,List.length_cons] at *
    refine ⟨(monic_X_sub_C _).mul ih.1,?_⟩
    rw [natDegree_mul (X_sub_C_ne_zero _) ih.1.ne_zero,natDegree_X_sub_C,ih.2,add_comm]

theorem grid_eval (J : List ℝ) (hb : 0≤b) (hs : b*(s-u)=j) (ht : |s-t|≤8/100) :
    |(gridPoly t u b J).eval j|≤(2*b)^J.length*|sineList s J| := by
  induction J with
  | nil => simp [gridPoly,sineList]
  | cons a J ih =>
    have ha : |j-b*(chart (t-π/2) a-u)|≤2*b*|sin (s-a)| := by
      rw [←hs,show b*(s-u)-b*(chart (t-π/2) a-u)=b*(s-chart (t-π/2) a) by ring,
        abs_mul,abs_of_nonneg hb]
      linarith only [mul_le_mul_of_nonneg_left (local_chord ht a) hb]
    change |((X-C (b*(chart (t-π/2) a-u)))*gridPoly t u b J).eval j|≤_
    rw [eval_mul,eval_sub,eval_X,eval_C,abs_mul,List.length_cons,pow_succ]
    have hi := mul_le_mul ha ih (abs_nonneg _) (by positivity)
    simp only [sineList,List.map_cons,List.prod_cons,abs_mul] at hi ⊢
    exact hi.trans (by apply le_of_eq;ring)

def gridPoint (u : ℝ) (m j : ℕ) := u+j/(8*m:ℝ)

theorem grid_point_bounds {m i : ℕ} (hi : i≤m)
    (hu : t-1/16≤u) (hv : u≤t-1/16+1/64) :
    |gridPoint u m i-t|≤8/100 := by
  have hh : (i:ℝ)/(8*m:ℝ)≤1/8 := by
    by_cases hm : m=0
    · simp [hm]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [Nat.cast_le (α := ℝ) |>.mpr hi]
  rw [gridPoint]
  exact abs_le.mpr ⟨by linarith only [hu,show (0:ℝ)≤ (i:ℝ)/(8*m:ℝ) by positivity],
    by linarith only [hh,hv]⟩

end
end StructureCompetition.BinaryForms
