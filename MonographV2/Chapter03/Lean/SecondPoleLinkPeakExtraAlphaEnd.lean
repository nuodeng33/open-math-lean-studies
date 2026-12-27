import SecondPoleLinkPeakExtraAlphaPoint
import FirstPeakOcticAxis

namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Alpha
noncomputable section
set_option maxHeartbeats 6200000
set_option maxRecDepth 40000
variable {K : Type} [Field K]

variable [CharZero K]

theorem Low.axis {a b f s r t c n P Q : K}
    (h : Low a b f 0 s r t c P Q) (top : Top a b f 0 n P Q)
    (ax : Axes a f s b 0 r n P Q) (irr : (3*t+3)^2≠30) : False := by
  by_cases hb : b=0
  · subst b
    exact h.isolated irr ((ax.odd.resolve_left (not_not.mpr rfl)).resolve_left (not_not.mpr rfl))
  have m : f=0 ∧ T b P Q=0 := by
    rcases top.2 with ⟨v,_,u,_⟩|⟨k,_,l⟩
    · exact (hb (by linear_combination -u/8)).elim
    exact ⟨k,by linear_combination (l-3*b*k)/2⟩
  obtain ⟨p,q⟩ := columns hb ax.separated m.2
  have active : a≠0 ∨ s≠0 := by
    by_contra! e
    have t := top.1
    rw [H,e.1,mul_zero,zero_mul,zero_add] at t
    have z := ax.other
    simp [e.1,m.1,e.2,t,p,q] at z
  rw [m.1,p,q] at h
  obtain ⟨h4,h5,h6,h7,h8,h9,_⟩ := h
  apply zero_axis (t:=t) (c:=c) (r:=r) hb active
  · unfold Rows.d4 at h4
    linear_combination h4
  · unfold Rows.d5 at h5
    linear_combination h5
  · unfold Rows.d6 at h6
    linear_combination h6
  · unfold Rows.d7 at h7
    linear_combination h7
  · unfold Rows.d8 at h8
    linear_combination h8
  unfold Rows.d9 at h9
  linear_combination h9

/-- Eliminate the complete reciprocal chart, including a vanishing
auxiliary column and both sparse directions. -/
theorem impossible {a b f g s r t c n P Q : K} (ax : Axes a f s b g r n P Q)
    (top : Top a b f g n P Q) (h : Low a b f g s r t c P Q)
    (irr : (3*t+3)^2≠30) : False := by
  by_cases hg : g=0
  · subst g
    exact h.axis top ax irr
  obtain ⟨a0,f0,n0,p,q⟩ := h.collapse hg top ax.separated
  have live : s≠0 := by
    intro s0
    have z := ax.other
    simp [a0,f0,s0,n0,p,q] at z
  rw [a0,f0,p,q] at h
  have u := h.h5
  have v := h.h8
  unfold Rows.d5 at u
  unfold Rows.d8 at v
  exact irr (displacement_only (t:=t) (c:=c) live
    (by linear_combination u) (by linear_combination v))

#print axioms Low.axis
#print axioms impossible
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Alpha
