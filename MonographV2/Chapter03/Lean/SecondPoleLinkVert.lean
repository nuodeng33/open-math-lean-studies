import SecondPoleLinkVertRead

/-! A plane containing the constant direction cannot occur. The two pure
columns determine the readout constants before using the fourth mixed row. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.StagesB OrderedB AffineB
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

open MultiplicationBudget.BReflection.QuarterRank
open Set
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000

variable {E : Type} [Field E] [CharZero E] [Algebra ℚ E]

theorem vertical_impossible (z : QuarterRank.Source E) (hj : jointRows z)
    (hm : z 23 ≠ 0) (hi : z 15 ≠ 0)
    (hn : z 16*z 23=z 15*z 24) (hf : z 17*z 23 ≠ z 15*z 25) : False := by
  let w := oddScale (z 23)⁻¹ z
  let v := oddScale (z 15)⁻¹ (exchange z)
  have hw : ZeroRows w := zeroRows_oddScale _ z hj.2.1
  have hv : ZeroRows v := zeroRows_oddScale _ _ hj.2.2.1
  have hm' : w 23=1 := inv_mul_cancel₀ hm
  have hi' : v 23=1 := inv_mul_cancel₀ hi
  have hn' : v 24=w 24 := by
    change (z 15)⁻¹*z 16=(z 23)⁻¹*z 24
    field_simp
    linear_combination hn
  have hf' : w 25 ≠ v 25 := by
    intro he
    change (z 23)⁻¹*z 25=(z 15)⁻¹*z 17 at he
    field_simp at he
    apply hf
    linear_combination -he
  have hb : ∀ j : Fin 31, j.val < 13 → v j=w j := by
    intro j hj'
    have hj'' : j.val < 21 := by omega
    simp [v,w,oddScale,exchange,srcSwap,hj',hj'']
  obtain ⟨h5,h2,h6,h9,h8,h10⟩ := vertical_readout w v hw hv hm' hi' hb hn' hf'
  have h13 : w 13 = w 15*head21 v := by
    rw [←head_eq21 _ hv]
    exact (mul_inv_cancel_left₀ hi (z 13)).symm
  have h14 : w 14 = w 15*head22 v := by
    rw [←head_eq22 _ hv]
    exact (mul_inv_cancel_left₀ hi (z 14)).symm
  have h16 : w 16 = w 15*v 24 := (mul_inv_cancel_left₀ hi (z 16)).symm
  have h17 : w 17 = w 15*v 25 := (mul_inv_cancel_left₀ hi (z 17)).symm
  have h18 : w 18 = w 15*head26 v := by
    rw [←head_eq26 _ hv]
    exact (mul_inv_cancel_left₀ hi (z 18)).symm
  have h7 : w 7 = pairU (w 5) (w 1) (w 4) (w 24) (w 3) (w 0)/2 := by
    have h := oneSol18_eq w hw hm'
    unfold oneSol18 at h
    rw [h18,h13,h14,h16,h17] at h
    simp (disch := decide) only [head21,head22,head26,hb,hi',hn'] at h
    apply mul_left_cancel₀ (show w 15 ≠ 0 from hi)
    unfold pairU
    linear_combination -h/2

  let p : Fin 7 → E := ![w 0,w 1,w 3,w 4,w 24,w 11,w 12]
  let K := IntermediateField.adjoin ℚ (range p)
  have k0 : w 0 ∈ K := known p 0
  have k1 : w 1 ∈ K := known p 1
  have k3 : w 3 ∈ K := known p 2
  have k4 : w 4 ∈ K := known p 3
  have k24 : w 24 ∈ K := known p 4
  have k11 : w 11 ∈ K := known p 5
  have k12 : w 12 ∈ K := known p 6
  have k5 : w 5 ∈ K := h5.symm ▸ K.zero_mem
  have k7 : w 7 ∈ K := by
    rw [h7]
    exact K.div_mem (pairU_mem K k5 k1 k4 k24 k3 k0) (K.natCast_mem 2)
  have k2 : w 2 ∈ K := by
    rw [h2,verticalT]
    exact (K.add_mem (K.sub_mem (K.sub_mem (K.add_mem (K.add_mem (K.sub_mem (K.add_mem (K.sub_mem (K.add_mem (K.mul_mem (K.neg_mem (pow_mem k1 2)) k24) (K.mul_mem (pow_mem k1 2) k4)) (K.mul_mem k1 k0)) (K.mul_mem (K.mul_mem k1 k24) k4)) (K.mul_mem k1 (pow_mem k4 2))) (K.div_mem (K.mul_mem k1 k7) (K.natCast_mem 2))) (K.mul_mem k0 k24)) (K.mul_mem k24 k3)) (K.div_mem (K.mul_mem k24 k7) (K.natCast_mem 2))) (K.mul_mem k4 k3))
  have k6 : w 6 ∈ K := by rw [h6];exact threeSol6_mem K w k1 k4 k7
  have k9 : w 9 ∈ K := by rw [h9];exact threeSol9_mem K w k0 k1 k3 k4 k7
  have k10 : w 10 ∈ K := h10.symm ▸ K.zero_mem
  have k8 : w 8 ∈ K := by
    rw [h8]
    exact K.mul_mem (K.add_mem k2 (K.mul_mem (K.sub_mem k1 k4) k0)) k7
  have hy : AlgebraicIndependent ℚ (baseOut w) := by
    rw [show baseOut w=baseOut z from baseOut_scale _ _,baseOut_original]
    exact hj.1
  apply eight_impossible w hy p
  exact baseSlots (fun i => w i ∈ K) k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12

/-- Only the open plane chart, transverse to the f-axis, remains. -/
theorem joint_open_plane (z : QuarterRank.Source E) (hj : jointRows z) :
    z 16*z 23 ≠ z 15*z 24 := by
  intro h
  obtain ⟨ha,hb,hm|hi⟩ := joint_leading z hj
  · have hi : z 15 ≠ 0 := by
      intro hh
      rw [hh,zero_mul] at h
      exact (hb.resolve_left (not_not.mpr hh)) ((mul_eq_zero.mp h).resolve_right hm)
    exact vertical_impossible z hj hm hi h
      ((joint_independent z hj).resolve_left (not_not.mpr h))
  have hm : z 23 ≠ 0 := by
    intro hh
    rw [hh,mul_zero] at h
    exact (ha.resolve_left (not_not.mpr hh)) ((mul_eq_zero.mp h.symm).resolve_left hi)
  exact vertical_impossible z hj hm hi h
    ((joint_independent z hj).resolve_left (not_not.mpr h))

#print axioms vertical_impossible
#print axioms joint_open_plane
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole


