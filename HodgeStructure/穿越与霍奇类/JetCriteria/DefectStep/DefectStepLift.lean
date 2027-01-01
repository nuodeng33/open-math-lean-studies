import DefectStepBase

noncomputable section
namespace DefectStep.Model

variable {M : Model} {j : ℕ}

theorem full_to_vanish (h : M.Full j) : M.Vanish j := by
  intro y hy _
  exact h (-y) ((M.X.A (j : ℤ)).neg_mem hy) y hy 0 (M.R.A (j : ℤ)).zero_mem

theorem restriction_zero (G : M.Geometry j) (y : M.X.V) (top : M.X.L y = 0)
    (x : M.X.V) (hx : x ∈ M.X.H ((j : ℤ) - 2)) (he : M.X.L x = y) :
    M.pull x = 0 := by
  apply G.pushInj _ (G.pullDegree x hx)
  rw [G.norm, he, top, smul_zero]

theorem in_betti (G : M.Geometry j) (y : M.X.V) (hy : y ∈ M.X.A (j : ℤ))
    (top : M.X.L y = 0) : M.InBetti j (-y,y,0) := by
  obtain ⟨x,hx,he⟩ := G.onto y (M.X.inside _ hy)
  refine ⟨x,hx,0,(M.X.H _).zero_mem,0,(M.R.H _).zero_mem,?_⟩
  simp [cross,he,restriction_zero G y top x hx he]

theorem algebraic_iff (G : M.Geometry j) (y : M.X.V) (top : M.X.L y = 0) :
    M.InAlgebraic j (-y,y,0) ↔
      ∃ x ∈ M.X.A ((j : ℤ) - 2), M.X.L x = y := by
  constructor
  · rintro ⟨x,hx,z,hz,c,hc,eq⟩
    have h : M.X.L (x - z) - M.push c = y := congrArg (fun r => r.2.1) eq
    obtain ⟨a,ha,e⟩ := G.spread c hc
    have hs := M.X.shift _ a ha
    rw [show (j : ℤ) - 4 + 2 = (j : ℤ) - 2 by omega] at hs
    refine ⟨x - z - M.weight • M.X.L a, ?_, ?_⟩
    · exact (M.X.A _).sub_mem ((M.X.A _).sub_mem hx hz) ((M.X.A _).smul_mem _ hs)
    · rw [map_sub, map_smul, ← e, h]
  · rintro ⟨x,hx,he⟩
    refine ⟨x,hx,0,(M.X.A _).zero_mem,0,(M.R.A _).zero_mem,?_⟩
    simp [cross,he,restriction_zero G y top x (M.X.inside _ hx) he]

theorem from_special (G : M.Geometry j) (v : M.Vanish j) : M.X.OneStep j := by
  intro y hy top
  exact (algebraic_iff G y top).mp (v y hy top (in_betti G y hy top))

end DefectStep.Model
