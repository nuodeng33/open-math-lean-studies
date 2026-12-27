import FirstPoleWideOriginal

/-! Explicit slopes of the products with the even quadratic axis. The seventh slot vanishes identically. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

theorem axis_slots {V W : K[X]} (hw : Centered W 4) (h : K) :
    cut V 6 (axis h*W)=1 ∧ cut V 5 (axis h*W)=0 ∧
    cut V 3 (axis h*W)=W.coeff 1 ∧ cut V 7 (axis h*W)=0 := by
  have d : (axis h*W).natDegree≤6 := natDegree_mul_le.trans
    (add_le_add (show (axis h).natDegree≤2 by unfold axis;compute_degree!) hw.degree.le)
  have at_slot (i : ℕ) (hi : 2 ≤ i) (hg : 4 < i ∨ i=3) :
      cut V i (axis h*W)=W.coeff (i-2) := by
    have w : W.coeff i=0 := by
      rcases hg with q|rfl
      · exact coeff_eq_zero_above hw.degree.le q
      exact hw.prev (by decide)
    rw [cut,coeff_eq_zero_above d (by decide : 6<8),zero_mul,sub_zero,
      axis,add_mul,coeff_add,coeff_X_pow_mul',ite_eq_left hi,coeff_C_mul,w,mul_zero,add_zero]
  rw [at_slot 6 (by decide) (by decide),at_slot 5 (by decide) (by decide),
      at_slot 3 (by decide) (by decide),at_slot 7 (by decide) (by decide)]
  exact ⟨hw.top,hw.prev (by decide),rfl,coeff_eq_zero_above hw.degree.le (by decide)⟩

theorem slope_slots {V W : K[X]} (hv : Centered V 8) (hw : Centered W 4) :
    cut V 6 (W*W)=2*W.coeff 2-V.coeff 6 ∧ cut V 5 (W*W)=2*W.coeff 1-V.coeff 5 ∧
    cut V 3 (W*W)=2*W.coeff 2*W.coeff 1-V.coeff 3 ∧ cut V 7 (W*W)=0 := by
  obtain ⟨a,b,c,d,e⟩ := Peak.Wide.square_slots hw
  have x : V.coeff 7=0 := hv.prev (by decide)
  simp only [cut,a,b,c,d,e,x,one_mul,sub_self,and_self]

#print axioms axis_slots
#print axioms slope_slots
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
