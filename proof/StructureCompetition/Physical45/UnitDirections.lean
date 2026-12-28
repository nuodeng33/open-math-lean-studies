module

public import StructureCompetition.Physical45.Volume

/-! NIL-PHYSICAL-44. Free choice of real direction scale, including limits at the pure monomial. -/
@[expose] public section
namespace StructureCompetition.Physical45
open Polynomial IsolatedGaps Topology Filter Set Metric MeasureTheory
open scoped Polynomial
noncomputable section

namespace Center
variable (y : Center)

lemma put_smul (w : Cubic) (u : ℝ) : y.put (u • w) = u • y.put w := by
  simp [put,Finset.smul_sum,smul_smul]

theorem small_center (w : Cubic) :
    ∃ u : ℝ, u ≠ 0 ∧ read45.symm (y.put (u • w)) ∈ ball 0 1 := by
  let x := read45.symm (y.put w)
  let u := (‖x‖+1)⁻¹
  have hu : 0 < u := by unfold u;positivity
  refine ⟨u,hu.ne',?_⟩
  rw [y.put_smul,map_smul,mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg hu.le]
  change (‖x‖+1)⁻¹ * ‖x‖ < 1
  rw [inv_mul_lt_iff₀ (by positivity)]
  linarith

theorem unit_ball {w : Cubic} (hw : w 9 = 4)
    {s : Set (ℝ × Active)} (hs : s ∈ 𝓝 (0,nil w)) :
    ∃ d : Coefficients, ∃ δ ρ B : ℝ, 0 < δ ∧ 0 < ρ ∧ 0 < B ∧
      ball d δ ⊆ ball (0 : Coefficients) 1 ∧
      ∀ Q ∈ ball d δ, ∀ r : ℝ, 0 < |r| → |r| < ρ → y.Valid (read45 Q) r B s := by
  obtain ⟨u,hu,hu'⟩ := y.small_center w
  let d := read45.symm (y.put (u • w))
  obtain ⟨ε,ρ,B,he,hr,hb,h⟩ := y.prescribed_ball hw hu hs
  have hh : read45 ⁻¹' ball (y.put (u • w)) ε ∈ 𝓝 d :=
    read45.continuous.continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds (by simp [d,he]))
  obtain ⟨δ,hd,sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (isOpen_ball.mem_nhds hu') hh)
  exact ⟨d,δ,ρ,B,hd,hr,hb,fun _ hq => (sub hq).1,fun Q hq => h (read45 Q) (sub hq).2⟩

end Center

end
end StructureCompetition.Physical45
