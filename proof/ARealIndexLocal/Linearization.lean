module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Tactic

@[expose] public section

namespace MultiplicationBudget.ARealIndexLocal
open Set Filter Topology
noncomputable section

-- Reconstruction from the prior proof's interfaces and quantitative argument.
-- This file has not been compiled since disk loss; API spelling may need adjustment.
theorem linearization_homotopy_nonzero (W : (ℝ × ℝ) → ℝ × ℝ) (x₀ : ℝ × ℝ)
    (L M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (hM : ∀ p, M (L p)=p)
    (hW : W x₀=0) (hD : HasFDerivAt W L x₀) :
    ∃ δ : ℝ, 0<δ ∧ ∀ p : ℝ × ℝ, p≠0 → ‖p‖<δ → ∀ s ∈ Icc (0:ℝ) 1,
      L p+s • (W (x₀+p)-L p)≠0 := by
  let C := ‖M‖+1
  have hC : 0<C := by dsimp [C]; positivity
  have hε : 0<1/(2*C) := by positivity
  have hlo := hD.isLittleO
  have he := hlo.def hε
  obtain ⟨δ,hδ,H⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨δ,hδ,?_⟩
  intro p hp hpδ s hs
  have hnear : dist (x₀+p) x₀<δ := by
    rw [dist_eq_norm]
    simpa [add_sub_cancel_left] using hpδ
  have herr := H (y:=x₀+p) hnear
  -- Exact reduction of the derivative error to displacement p.
  have herr' : ‖W (x₀+p)-L p‖≤(1/(2*C))*‖p‖ := by
    simpa [hW,add_sub_cancel_left] using herr
  have hinv : ‖p‖≤ C*‖L p‖ := by
    calc
      ‖p‖=‖M (L p)‖ := congrArg norm (hM p).symm
      _ ≤ ‖M‖*‖L p‖ := M.le_opNorm _
      _ ≤ C*‖L p‖ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg _)
  have hhalf : ‖W (x₀+p)-L p‖≤‖L p‖/2 := by
    calc
      _ ≤ (1/(2*C))*‖p‖ := herr'
      _ ≤ (1/(2*C))*(C*‖L p‖) := mul_le_mul_of_nonneg_left hinv hε.le
      _ = _ := by field_simp
  have hL : L p≠0 := by intro h; have hh := hM p; rw [h,map_zero] at hh; exact hp hh.symm
  intro hz
  have hneg : L p= -(s • (W (x₀+p)-L p)) := eq_neg_of_add_eq_zero_left hz
  have hn : ‖L p‖=s*‖W (x₀+p)-L p‖ := by
    calc
      ‖L p‖ = ‖-(s • (W (x₀+p)-L p))‖ := congrArg norm hneg
      _ = _ := by rw [norm_neg,norm_smul,Real.norm_of_nonneg hs.1]
  have hs' : s*‖W (x₀+p)-L p‖≤‖W (x₀+p)-L p‖ := by
    simpa using mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
  have hpos := norm_pos_iff.mpr hL
  linarith

theorem straight_line_form (v w : ℝ × ℝ) (s : ℝ) :
    v+s • (w-v)=(1-s) • v+s • w := by
  module

end
end MultiplicationBudget.ARealIndexLocal
