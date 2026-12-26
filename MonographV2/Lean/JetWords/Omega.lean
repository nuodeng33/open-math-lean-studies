import JetWords.Forms
import JetWords.CaseO00.Result
import SixSourceOmegaConeConsumer

namespace JetWords.CaseO00
open ChapterSixVolume MultiplicationBudget
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000

def rawCenter (i : ℕ) := sixCone00Centers.getD i (0,1)
def rawCoeff (i j : ℕ) := (sixCone00Rows.getD i #[]).getD j (0,1)

theorem coefficients :
    ∀ i : Fin 38, Match m (xs.getD i.val default) (rawCenter i.val) (rawCoeff i.val) := by
  decide +kernel

theorem inputRange : fits 38 sixTauOps = true := by decide +kernel

theorem radiusMatch : ∀ i : Fin 12, d.r i.val = sixCone00Radius.getD i.val (0,1) := by
  decide +kernel

theorem matrixMatch : ∀ i j : Fin 12, d.weight i.val j.val =
    (sixCone00Braw.getD i.val #[]).getD j.val 0 := by decide +kernel

theorem inputAgreement (v : Fin 38 → ℝ) (i : Fin 38) :
    sixCone00InputReal v i.val = expected (m:=m) v (rawCenter i.val) (rawCoeff i.val) := by
  rw [sixCone00InputReal, dite_eq_left i.isLt]
  rfl

theorem residual (v : Fin 38 → ℝ) (hv : ∀ j, |v j| ≤ 1) :
    Residuals d (m:=m) v sixTauEnds (evalGraphReal sixTauOps (sixCone00InputReal v)) :=
  from_forms passed inputRange rawCenter rawCoeff coefficients hv
    (sixTau_realizes _) (inputAgreement v)

theorem actual_rows (v : Fin 38 → ℝ) (hv : ∀ j, |v j| ≤ 1) (i : Fin 12) :
    |((List.range 12).map (sixCone00RowTerm (evalGraphReal sixTauOps
      (sixCone00InputReal v)) i.val)).sum - sixCone00RadReal i * v (Fin.natAdd 26 i)| <
      sixCone00RadReal i := by
  obtain ⟨hi,-,row⟩ := (residual v hv).1 i
  have hr : d.radiusReal i.val = sixCone00RadReal i := by
    rw [Test.radiusReal, radiusMatch]; rfl
  have hm : ∀ j : Fin 12, d.inverseReal i.val j.val =
      ((((sixCone00Braw.getD i.val #[]).getD j.val 0):ℤ):ℝ)/sixCone00Bden := by
    intro j
    rw [Test.inverseReal, matrixMatch]
    rfl
  rw [six_list_range_sum_fin, abs_sub_comm]
  rw [hr] at row
  change |sixCone00RadReal i * v (Fin.natAdd 26 i) -
      ∑ j : Fin 12, d.inverseReal i.val j.val *
        evalGraphReal sixTauOps (sixCone00InputReal v) (sixTauEnds.getD j.val 0)| <
        sixCone00RadReal i at row
  simp_rw [hm] at row
  exact row

theorem omega_dominant (x : Fin 31 → ℝ) (hg : sixCenteredInput x 29 ≠ 0)
    (hdom : sixSourceMax x = |sixSourceOmega (sixCenteredInput x)
      (sixCenteredInput x 30/16) (sixCenteredInput x 29)|/(19/3)) :
    Computes (inputs ℝ) 6 (centeredPoly 32 x) :=
  sixSource_omega_cone_computes x hg hdom actual_rows

#print axioms coefficients
#print axioms residual
#print axioms actual_rows
#print axioms omega_dominant
end
end JetWords.CaseO00
