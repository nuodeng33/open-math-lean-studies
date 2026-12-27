import SeamArc481

/-! A genuine downstairs reversing loop over the retained B prefix,
with the initial point joined to the fixed physical divisor. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open Set Filter Topology
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 12500

theorem seam_for_prefix481 (p : PrefixParams) (t s : ℝ)
    (hs : s ≠ 0) (hsp : 0 < s*p.D0_drop) : SeamTarget481 := by
  have hpD : p.D0_drop ≠ 0 := by
    intro he
    rw [he,mul_zero] at hsp
    exact lt_irrefl _ hsp
  let e := commonBasis481
  obtain ⟨r,hr,arc⟩ := bLoop_actual_seam_interval t p hpD
  let A := bLoopTransPack t p (-r)
  let B := bLoopTransPack t p r
  have hx := arc (-r) (by rw [abs_neg,abs_of_pos hr])
  have hy := arc r (abs_of_pos hr).le
  have hn : -r ≠ 0 := neg_ne_zero.mpr hr.ne'
  have dA : (seam24Prefix (transEarlier A)).D0_drop ≠ 0 := by
    rw [bLoopTransPack_prefix]
    exact hpD
  have dB : (seam24Prefix (transEarlier B)).D0_drop ≠ 0 := by
    rw [bLoopTransPack_prefix]
    exact hpD
  have tA : transC A 0 ≠ 0 := by rw [bLoopTransPack_tau]; exact hn
  have tB : transC B 0 ≠ 0 := by rw [bLoopTransPack_tau]; exact hr.ne'
  have ha := bLoop_actual_finite_signed t s (-r) p hsp hn
  have hb := bLoop_actual_finite_signed t s r p hsp hr.ne'
  let Q : Plane := ⟨seamTransitionPhysical A,Or.inl (Or.inr hx.2.1.1)⟩
  obtain ⟨S,hS⟩ := seam_view481 e Q A rfl hx.1 hx.2
  obtain ⟨C,hC⟩ := finite_view481 e Q (actualSeamTransition A)
    (actualSeamTransition_physical_eq A dA tA) (bActualFiniteSignedDomain_subset _ ha) hx.2
  obtain ⟨ex,px,TA,uA,vA⟩ := on_overlap481 e S hS C hC A s dA tA hx ha
  obtain ⟨ey,_,TB,uB,vB⟩ := on_overlap481 e S hS C hC B s dB tB hy hb
  have rtn := finite_track481 e C hC s hs (actualSeamTransition A)
    (actualSeamTransition B) ha hb
  rw [ex,ey] at rtn
  obtain ⟨T,tc,tv,tx,ty,toB⟩ := rtn
  obtain ⟨U,uc,uv,ux,uy,uoB⟩ := seam_track481 e S hS t p r hr arc
  refine ⟨S.P (e A),?_,S.P (e B),planeChart481 S,planeChart481 C,U,T,TA,TB,
    uc,tc,ux,tx,uy,ty,uv,tv,uoB,toB,uA,uB,?_,?_⟩
  · rw [px]
    exact bridge_from_cross481 t p (-r) hpD hn
  · rw [vA,bLoopTransPack_tau,neg_neg]
    exact hr
  rw [vB,bLoopTransPack_tau]
  exact neg_lt_zero.mpr hr

theorem actual_seam481 : SeamTarget481 := by
  refine seam_for_prefix481 seamExamplePrefix 0 1 one_ne_zero ?_
  rw [seamExample_D0,one_mul]
  exact zero_lt_one

#print axioms seam_for_prefix481
#print axioms actual_seam481
end
end MultiplicationBudget.DropUnion.Twisted481
