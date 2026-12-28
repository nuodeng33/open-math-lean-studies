import JointSourceProportional
namespace MultiplicationBudget.BReflection.SourceDimension
open Set QuarterRank
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

open Polynomial StagesB OrderedB AffineB Semilinear.SecondPole
set_option Elab.async false
set_option maxHeartbeats 5500000
set_option maxRecDepth 30000
variable {E : Type} [Field E] [CharZero E] [Algebra ℚ E]

-- Elimination from SecondPoleLinkProp, measuring the fixed source.
theorem pair_impossible_source (z : QuarterRank.Source E) (hj : largeJoint z)
    (hm : z 23 ≠ 0) (hi : z 15 ≠ 0)
    (hn : z 16*z 23=z 15*z 24) (hf : z 17*z 23=z 15*z 25) : False := by
  let w := oddScale (z 23)⁻¹ z
  have hw : ZeroRows w := zeroRows_oddScale _ z hj.2.1
  have hm' : w 23 = 1 := inv_mul_cancel₀ hm
  have hi' : w 15 ≠ 0 := hi
  have hy : 8 ≤ trRank (firstSlots 13 w) := by
    rw [show firstSlots 13 w=firstSlots 13 z from joint_slots_scale _ _]
    exact hj.1
  have hcol : w 13=w 15*head21 w ∧ w 14=w 15*head22 w ∧
      w 16=w 15*w 24 ∧ w 17=w 15*w 25 ∧
      w 18=w 15*head26 w ∧ w 19=w 15*head27 w :=
    pair_columns z hj.2.2.1 hm hi hn hf
  exact pair_normalized_source w hy hw hm' hi' hcol

theorem joint_independent_source (z : QuarterRank.Source E) (hj : largeJoint z) :
    z 16*z 23 ≠ z 15*z 24 ∨ z 17*z 23 ≠ z 15*z 25 := by
  by_contra h
  have hn := not_not.mp (not_or.mp h).1
  have hf := not_not.mp (not_or.mp h).2
  obtain ⟨ha,hb,hm|hi⟩ := joint_leading_source z hj
  · have hi : z 15 ≠ 0 := by
      intro hh
      rw [hh,zero_mul] at hn
      exact (hb.resolve_left (not_not.mpr hh)) ((mul_eq_zero.mp hn).resolve_right hm)
    exact pair_impossible_source z hj hm hi hn hf
  have hm : z 23 ≠ 0 := by
    intro hh
    rw [hh,mul_zero] at hn
    exact (ha.resolve_left (not_not.mpr hh)) ((mul_eq_zero.mp hn.symm).resolve_left hi)
  exact pair_impossible_source z hj hm hi hn hf

-- Elimination from SecondPoleLinkVert, measuring the fixed source.
theorem vertical_impossible_source (z : QuarterRank.Source E) (hj : largeJoint z)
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
  have hy : 8 ≤ trRank (firstSlots 13 w) := by
    rw [show firstSlots 13 w=firstSlots 13 z from joint_slots_scale _ _]
    exact hj.1
  apply few_inputs w hy p
  exact baseSlots (fun i => w i ∈ K) k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12

/-- Only the open plane chart, transverse to the f-axis, remains. -/
theorem joint_open_plane_source (z : QuarterRank.Source E) (hj : largeJoint z) :
    z 16*z 23 ≠ z 15*z 24 := by
  intro h
  obtain ⟨ha,hb,hm|hi⟩ := joint_leading_source z hj
  · have hi : z 15 ≠ 0 := by
      intro hh
      rw [hh,zero_mul] at h
      exact (hb.resolve_left (not_not.mpr hh)) ((mul_eq_zero.mp h).resolve_right hm)
    exact vertical_impossible_source z hj hm hi h
      ((joint_independent_source z hj).resolve_left (not_not.mpr h))
  have hm : z 23 ≠ 0 := by
    intro hh
    rw [hh,mul_zero] at h
    exact (ha.resolve_left (not_not.mpr hh)) ((mul_eq_zero.mp h.symm).resolve_left hi)
  exact vertical_impossible_source z hj hm hi h
    ((joint_independent_source z hj).resolve_left (not_not.mpr h))

-- Elimination from SecondPoleLinkJoint, measuring the fixed source.
omit [CharZero E] in
theorem open_rank_eight_source (z : QuarterRank.Source E) (hy : 8 ≤ trRank (firstSlots 13 z))
    (F G j : E) (hs : solved z F G)
    (ht : (j=z 2 ∧ G = -(F^2)) ∨
      (j=G ∧ z 2=planeT (z 5) (z 1) (z 4) (z 3) F (z 0) G/2)) :
    (8:ℕ∞) ≤ trRank (insert (z 0) (range (![z 5,z 1,z 4,z 3,F,j,z 11,z 12] : Fin 8 → E))) := by
  let q : Fin 8 → E := ![z 5,z 1,z 4,z 3,F,j,z 11,z 12]
  let K := IntermediateField.adjoin ℚ (insert (z 0) (range q))
  have h0 : z 0 ∈ K := IntermediateField.subset_adjoin _ _ (mem_insert _ _)
  have h (i : Fin 8) : q i ∈ K :=
    IntermediateField.subset_adjoin _ _ (mem_insert_of_mem _ ⟨i,rfl⟩)
  have h5 : z 5 ∈ K := h 0
  have h1 : z 1 ∈ K := h 1
  have h4 : z 4 ∈ K := h 2
  have h3 : z 3 ∈ K := h 3
  have hF : F ∈ K := h 4
  have hj : j ∈ K := h 5
  have h11 : z 11 ∈ K := h 6
  have h12 : z 12 ∈ K := h 7
  have htg : z 2 ∈ K ∧ G ∈ K := by
    rcases ht with ⟨rfl,hG⟩|⟨rfl,hT⟩
    · rw [hG]
      exact ⟨hj,K.neg_mem (pow_mem hF 2)⟩
    rw [hT]
    exact ⟨K.div_mem (planeT_mem K h5 h1 h4 h3 hF h0 hj) (K.natCast_mem 2),hj⟩
  obtain ⟨h2,hG⟩ := htg
  obtain ⟨hu,hv,hb,hd,hg⟩ := hs
  have h7 : z 7 ∈ K := by rw [hu];exact solveU_mem K h5 h1 h4 h3 hF h0
  have h6 : z 6 ∈ K := by rw [hv];exact solveV_mem K h5 h1 h4 h3 hF h0 h2 hG
  have h9 : z 9 ∈ K := by rw [hb];exact solveB_mem K h5 h1 h4 h3 hF h0 h2 hG
  have h8 : z 8 ∈ K := by rw [hd];exact solveD_mem K h5 h1 h4 h3 hF h0 h2 hG
  have h10 : z 10 ∈ K := by
    rw [hg]
    exact K.div_mem (solveG_mem K h5 h1 h4 h3 hF h0 h2 hG) (K.natCast_mem 2)
  apply hy.trans; apply firstSlots_le
  exact baseSlots (fun i => z i ∈ K) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12

/-- In the original residue field the common direction kernel cannot carry
two nonzero columns with all mixed coefficients zero over an independent base. -/
theorem no_large_joint (z : QuarterRank.Source E) : ¬ largeJoint z := by
  intro hj
  have hd := joint_open_plane_source z hj
  have hy : 8 ≤ trRank (firstSlots 13 z) := by exact hj.1
  have hz := hj.2.1
  have hx := hj.2.2.1
  let D := z 16*z 23-z 15*z 24
  have hD : D ≠ 0 := sub_ne_zero.mpr hd
  let F := (z 17*z 23-z 15*z 25)/D
  let G := (z 16*z 25-z 17*z 24)/D
  have hf : z 25=F*z 24+G*z 23 := by
    unfold F G
    field_simp
    unfold D
    ring
  have ho : z 17=F*z 16+G*z 15 := by
    unfold F G
    field_simp
    unfold D
    ring
  obtain ⟨hs,hcase⟩ := solve_axes z hz hx F G hf ho hd
  have H := open_response z hz hx F G hf ho hs hd
  rcases hcase with h|h
  · have h8 := open_rank_eight_source z hy F G (z 2) hs (Or.inl ⟨rfl,h⟩)
    rw [h] at H
    exact (lost_rank (z 5) (z 1) (z 4) (z 3) F (z 0) (z 2) (z 11) (z 12) H).not_ge h8
  have h8 := open_rank_eight_source z hy F G G hs (Or.inr ⟨rfl,h⟩)
  rw [h] at H
  exact (cross_rank (z 5) (z 1) (z 4) (z 3) F (z 0) G (z 11) (z 12) H).not_ge h8


theorem joint_source_with_low (z : QuarterRank.Source E)
    (hx : ZeroRows z) (hy : ZeroRows (exchange z))
    (h₁ : ¬ (z 23 = 0 ∧ z 24 = 0 ∧ z 25 = 0))
    (h₂ : ¬ (z 15 = 0 ∧ z 16 = 0 ∧ z 17 = 0)) :
    trRank (firstSlots 13 z) ≤ 7 := by
  apply at_most (n:=7)
  intro h
  exact no_large_joint z ⟨h,hx,hy,h₁,h₂⟩

#print axioms joint_source_with_low
end
end MultiplicationBudget.BReflection.SourceDimension
