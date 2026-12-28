import Chapter10SelectRaw

/-! Recovery of the line and all thirteen arm coordinates without a regularity hypothesis. -/
namespace StructureCompetition.Physical45.CompensationRoots.Chosen
open Marks45 Set Filter Topology SevenActual BoxCheck.Four
open Radial (arm degreeAt Incidence)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 2500000


theorem same_line {w : Eleven} (hp : pivot w ≠ 0) {d b : Thirteen} {v : ℝ}
    (h₄ : arm w d v 4 = arm w b v 4)
    (h₁ : arm w d v 15 = arm w b v 15)
    (h₂ : arm w d v 27 = arm w b v 27)
    (h₃ : arm w d v 38 = arm w b v 38) : d 0 = b 0 := by
  rw [Radial.arm_4,Radial.arm_4] at h₄
  rw [Radial.arm_15,Radial.arm_15] at h₁
  rw [Radial.arm_27,Radial.arm_27] at h₂
  rw [Radial.arm_38,Radial.arm_38] at h₃
  apply mul_left_cancel₀ hp
  unfold pivot shiftU shiftSq
  linear_combination h₃ - w 1*h₂ - w 4*h₁ -
    (-2*w 0*w 3+w 0*w 4+w 1*w 3+w 6-2*w 1*w 4)*h₄

private theorem two_arm {v x a b c d : ℝ} (hn : 1-4*v*x ≠ 0)
    (h : a+b*v = c+d*v) (g : 2*x*a+1/2*b = 2*x*c+1/2*d) :
    a = c ∧ b = d := by
  constructor
  · apply mul_left_cancel₀ hn
    linear_combination h - 2*v*g
  · apply mul_left_cancel₀ hn
    linear_combination 2*g - 4*x*h

def Readout (w : Eleven) (d b : Thirteen) (v : ℝ) : Prop :=
  ∀ i ∈ ([0,1,2,3,4,12,14,15,24,26,27] : List ℕ), arm w d v i = arm w b v i

theorem all_entries {w : Eleven} {d b : Thirteen} {v : ℝ} (h : Readout w d b v)
    (e₀ : d 0 = b 0) (e₂ : d 2 = b 2) (hd : 1-4*v*b 0 ≠ 0) : d = b := by
  have h0 := h 0 (by decide)
  rw [Radial.arm_0,Radial.arm_0] at h0
  have h1 := h 1 (by decide)
  rw [Radial.arm_1,Radial.arm_1] at h1
  have h2 := h 2 (by decide)
  rw [Radial.arm_2,Radial.arm_2] at h2
  have h3 := h 3 (by decide)
  rw [Radial.arm_3,Radial.arm_3] at h3
  have h4 := h 4 (by decide)
  rw [Radial.arm_4,Radial.arm_4] at h4
  have h12 := h 12 (by decide)
  rw [Radial.arm_12,Radial.arm_12] at h12
  have h14 := h 14 (by decide)
  rw [Radial.arm_14,Radial.arm_14] at h14
  have h15 := h 15 (by decide)
  rw [Radial.arm_15,Radial.arm_15] at h15
  have h24 := h 24 (by decide)
  rw [Radial.arm_24,Radial.arm_24] at h24
  have h26 := h 26 (by decide)
  rw [Radial.arm_26,Radial.arm_26] at h26
  have h27 := h 27 (by decide)
  rw [Radial.arm_27,Radial.arm_27] at h27

  rw [e₀,e₂] at h4
  have e₁ : d 1 = b 1 := by linear_combination h4
  rw [e₀,e₁,e₂] at h2 h3
  have e₇ : d 7 = b 7 := by linear_combination h3
  have e₈ : d 8 = b 8 := by linear_combination h2
  rw [e₀,e₁,e₂,e₇] at h14
  rw [e₀,e₁,e₂] at h15
  obtain ⟨e₃,e₄⟩ : d 3 = b 3 ∧ d 4 = b 4 :=
    two_arm hd (by linear_combination h15) (by linear_combination h14)
  rw [e₀,e₁,e₂,e₃,e₄,e₇] at h26
  rw [e₀,e₁,e₂] at h27
  obtain ⟨e₅,e₆⟩ : d 5 = b 5 ∧ d 6 = b 6 :=
    two_arm hd (by linear_combination h27) (by linear_combination h26)
  rw [e₀,e₃,e₄] at h24
  have e₁₂ : d 12 = b 12 := by linear_combination h24
  funext i
  fin_cases i
  · exact e₀
  · exact e₁
  · exact e₂
  · exact e₃
  · exact e₄
  · exact e₅
  · exact e₆
  · exact e₇
  · exact e₈
  · exact h1
  · exact h0
  · exact h12
  · exact e₁₂

#print axioms same_line
#print axioms all_entries
end
end StructureCompetition.Physical45.CompensationRoots.Chosen
