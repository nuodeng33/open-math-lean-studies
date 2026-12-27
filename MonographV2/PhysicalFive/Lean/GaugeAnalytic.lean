import GaugeRead
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Both directions of the ordinary real coefficient chart are analytic.
Only the leading entry is restricted. -/
namespace MF25.OrdinaryGauge
open StructureCompetition Physical45 Polynomial IsolatedGaps
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

theorem coord_at (P : Ambient) (i : Fin 45) : AnalyticAt ℝ (fun v : Ambient => v i) P :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 45 => ℝ) i).analyticAt P

theorem shift_formula (u : ℝ) (p : ℝ[X]) (hp : p.natDegree ≤ 44) (n : ℕ) :
    (taylor u p).coeff n =
      ∑ i : Fin 45, p.coeff i.val * (u^(i.val-n)*(i.val.choose n : ℝ)) := by
  have eq : p = ∑ i : Fin 45, p.coeff i.val • (X:ℝ[X])^i.val := by
    simpa only [make,coordinates,smul_eq_C_mul] using
      (make_inv (n:=45) (p:=p) (Nat.lt_succ_of_le hp)).symm
  conv_lhs => rw [eq]
  rw [map_sum,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,taylor_X_pow,smul_eq_C_mul,coeff_C_mul,coeff_X_add_C_pow]

theorem analytic_shift_formula {u : Ambient → ℝ} {f : Ambient → ℝ[X]} {P : Ambient}
    (hu : AnalyticAt ℝ u P) (bd : ∀ v, (f v).natDegree ≤ 44)
    (ha : ∀ i : Fin 45, AnalyticAt ℝ (fun v => (f v).coeff i.val) P) (n : ℕ) :
    AnalyticAt ℝ (fun v => (taylor (u v) (f v)).coeff n) P := by
  simp_rw [fun v => shift_formula (u v) (f v) (bd v) n]
  apply Finset.analyticAt_fun_sum
  intro i _
  exact (ha i).mul ((hu.pow _).mul analyticAt_const)

theorem body_analytic (y : Center) (τ : ℝ) (P : Ambient) :
    AnalyticAt ℝ (fun v => readLin (body y τ v)) P := by
  apply AnalyticAt.pi (f := fun (i : Fin 45) v => (body y τ v).coeff i.val)
  intro i
  change AnalyticAt ℝ (fun v : Ambient => (y.origin +
    ∑ j : Fin 45, (if j.val < 43 then τ^(j.val % 4) * v j else 0) • row y.t j.val).coeff i.val) P
  simp_rw [coeff_add,finsetSum_coeff,smul_eq_C_mul,coeff_C_mul]
  refine analyticAt_const.add ?_
  apply Finset.analyticAt_fun_sum
  intro j _
  by_cases h : j.val < 43
  · simp only [ite_eq_left h]
    exact (analyticAt_const.mul (coord_at P j)).mul analyticAt_const
  simp only [ite_eq_right h]
  exact analyticAt_const

theorem analytic_forward (y : Center) (τ : ℝ) (P : Ambient) :
    AnalyticAt ℝ (forward y τ) P := by
  apply AnalyticAt.pi (f := fun i v => forward y τ v i)
  intro i
  have h := body_analytic y τ P
  apply analytic_shift_formula (u:=fun v => v 43)
    (f:=fun v => C (Real.exp (v 44)) * body y τ v) (n:=i.val) (coord_at P 43)
  · exact fun v => (natDegree_C_mul_le ..).trans (body_head y τ v).1
  intro j
  simp_rw [coeff_C_mul]
  exact (coord_at P 44).rexp'.mul ((coord_at _ j).comp h)

theorem translation_analytic {P : Ambient} (h : 0 < P 44) : AnalyticAt ℝ translation P :=
  (coord_at P 43).neg.div (analyticAt_const.mul (coord_at P 44)) (by
    change (44:ℝ)*P 44 ≠ 0
    positivity)

theorem reduced_analytic {P : Ambient} (h : 0 < P 44) :
    AnalyticAt ℝ (fun v => readLin (reduced v)) P := by
  apply AnalyticAt.pi (f := fun (i : Fin 45) v => (reduced v).coeff i.val)
  intro i
  simp_rw [reduced,smul_eq_C_mul,coeff_C_mul]
  apply ((coord_at P 44).inv h.ne').mul
  apply analytic_shift_formula (u:=translation) (f:=fun v => make v) (translation_analytic h)
  · exact fun v => make_height v
  intro j
  simp_rw [make_get]
  exact coord_at P j

theorem analytic_backward (y : Center) {τ : ℝ} (ht : τ ≠ 0) {P : Ambient} (h : 0 < P 44) :
    AnalyticAt ℝ (backward y τ) P := by
  have hb : AnalyticAt ℝ (fun v => readLin (reduced v - y.origin)) P := by
    simp_rw [map_sub]
    exact (reduced_analytic h).sub analyticAt_const
  have he : AnalyticAt ℝ (fun v => extract y.a y.b y.c (reduced v-y.origin)) P :=
    ((changeBasis y.a y.b y.c).symm.toContinuousLinearEquiv.analyticAt _).comp hb
  apply AnalyticAt.pi (f := fun i v => backward y τ v i)
  intro i
  unfold backward
  by_cases hi : i.val < 43
  · simp only [ite_eq_left hi,entry_fin]
    exact ((coord_at _ i).comp he).div analyticAt_const (pow_ne_zero _ ht)
  simp only [ite_eq_right hi]
  by_cases hj : i.val = 43
  · simp only [ite_eq_left hj]
    exact (translation_analytic h).neg
  simp only [ite_eq_right hj]
  exact (analyticAt_log h).comp_of_eq (coord_at P 44) rfl

#print axioms analytic_forward
#print axioms analytic_backward
end
end MF25.OrdinaryGauge
