import RayMatricesData

/-! Transport the four by four minor through the original input columns.
The coefficient signs in the walls are immaterial for injectivity. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 7000
open MF25.Crossing44.Reconstructed MF25.RayJet Transition45 BoxCheck.Four
open scoped Matrix

theorem real_inverse_exists {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B C : Matrix (Fin n) (Fin n) K}
    (h : ∀ i j, FRed (A i j) (B i j)) (right : B * C = 1) :
    ∃ V : Matrix (Fin n) (Fin n) ℝ, V * A = 1 ∧ ∀ i j, FRed (V i j) (C i j) := by
  exact ⟨A⁻¹,(FRed.inverse_entries h right).2⟩

abbrev RealMatrices39 := Site → Matrix (Fin 39) (Fin 39) ℝ

def inverseFamily (V : RealMatrices39) (i : Site) := chartInverse (V i)

def jetRowMatrix (J : Site → Active →L[ℝ] Marks45.Chart) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toMatrix' (ContinuousLinearMap.pi (normalRow J)).toLinearMap

variable {V : RealMatrices39} {C : Matrices39}

theorem red_minor (h : ∀ i r s, FRed (V i r s) (C i r s)) (i j : Fin 4) :
    FRed (jetRowMatrix (inverseFamily V) i j) (minor421 C i j) := by
  change FRed (normalRow (inverseFamily V) i (Pi.single j 1)) _
  refine Fin.cases ?_ (fun l => ?_) i
  · change FRed (piCLM (chartInverse (V contactSite) (kick (Pi.single j 1)))) _
    rw [kick_column]
    exact (red_inverse_column (h contactSite) (cubicSlot j)).pi
  change FRed (sigmaCLM (chartInverse (V (mixed l)) (kick (Pi.single j 1)))) _
  rw [kick_column]
  exact (red_inverse_column (h (mixed l)) (cubicSlot j)).sigma

theorem jetRank_of_minor {J : Site → Active →L[ℝ] Marks45.Chart}
    (h : (jetRowMatrix J).det ≠ 0) : JetRank J := by
  intro v pi mix
  let M := jetRowMatrix J
  have e : M *ᵥ v = 0 := by
    unfold M jetRowMatrix
    rw [LinearMap.toMatrix'_mulVec]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact pi
    exact mix j
  have d := congrArg (fun y => M⁻¹ *ᵥ y) e
  rwa [Matrix.mulVec_mulVec,M.nonsing_inv_mul (isUnit_iff_ne_zero.mpr h),
    Matrix.one_mulVec,Matrix.mulVec_zero] at d

theorem rank_transfer (h : ∀ i r s, FRed (V i r s) (C i r s)) (d : (minor421 C).det ≠ 0) :
    JetRank (inverseFamily V) := jetRank_of_minor (FRed.det (red_minor h) d)

#print axioms real_inverse_exists
#print axioms red_minor
#print axioms rank_transfer
end
end StructureCompetition.Physical45.CompensationRoots.SevenPlace
