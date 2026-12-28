module

public import PairC.Arc

/-! PAIR-CHARTS. Continuity of the movable coordinates at zero, with both scalar denominators controlled. -/
@[expose] public section
namespace MultiplicationBudget.PairC
open Filter Topology Set ABCCommon
noncomputable section

namespace Arc
open Turn
variable (y : Data)

lemma det_zero : Δ y 0 = 2 := by norm_num [Δ,det,hi,lo]
lemma far_zero : Q y 0 = 1 := by simp [Q,hi,lo]
lemma near_zero : P y 0 = 1 := by simp [P,lo]

lemma u_ct (m k j w c A L : ℝ) : ContinuousAt (Turn.U m k j w c A L) 0 := by
  unfold Turn.U num det hi lo
  fun_prop (disch := norm_num)

lemma c_ct (m k j w c A L : ℝ) : ContinuousAt (C m k j w c A L) 0 := by
  have := u_ct m k j w c A L
  unfold C lo
  fun_prop

lemma m_ct (m k j w c A L : ℝ) : ContinuousAt (M m k j w c A L) 0 := by
  have := u_ct m k j w c A L
  unfold M lo
  fun_prop

lemma j_ct (m k j w c A L : ℝ) : ContinuousAt (J m k j w c A L) 0 := by
  unfold J numJ det hi lo
  fun_prop (disch := norm_num)

lemma P_ct : ContinuousAt (P y) 0 := by unfold P lo;fun_prop
lemma Q_ct : ContinuousAt (Q y) 0 := by unfold Q hi lo;fun_prop
lemma Δ_ct : ContinuousAt (Δ y) 0 := by unfold Δ det hi lo;fun_prop
lemma U₁_ct : ContinuousAt (U₁ y) 0 := u_ct ..
lemma U₂_ct : ContinuousAt (U₂ y) 0 := u_ct ..

lemma W_ct : ContinuousAt (W y) 0 := by
  have h₁ : ContinuousAt (J₁ y) 0 := j_ct ..
  have h₂ : ContinuousAt (J₂ y) 0 := j_ct ..
  have h₃ : ContinuousAt (M₂ y) 0 := m_ct ..
  have h₄ : ContinuousAt (C₁ y) 0 := c_ct ..
  have p := P_ct y
  have q := Q_ct y
  unfold W solved
  fun_prop (disch := norm_num [far_zero])

lemma R_ct : ContinuousAt (R y) 0 := by
  have hu := U₁_ct y
  have hw := W_ct y
  unfold R
  fun_prop

end Arc

end
end MultiplicationBudget.PairC
