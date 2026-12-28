import SecondSourceDimension
import SecondPoleLinkJoint

/-! All simultaneous incidences, without any condition on the eight
base outputs. For now the two low readouts are included in the rank. -/
namespace MultiplicationBudget.BReflection.SourceDimension
open Set QuarterRank
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

open Polynomial StagesB OrderedB AffineB Semilinear.SecondPole
set_option maxHeartbeats 5500000
set_option maxRecDepth 30000
variable {E : Type} [Field E] [CharZero E] [Algebra ℚ E]

def largeJoint (z : QuarterRank.Source E) : Prop :=
  8 ≤ trRank (firstSlots 13 z) ∧ ZeroRows z ∧ ZeroRows (exchange z) ∧
    ¬ (z 23 = 0 ∧ z 24 = 0 ∧ z 25 = 0) ∧
    ¬ (z 15 = 0 ∧ z 16 = 0 ∧ z 17 = 0)

omit [CharZero E] [Algebra ℚ E] in
theorem joint_slots_scale (z : QuarterRank.Source E) (a : E) :
    firstSlots 13 (oddScale a z) = firstSlots 13 z := scale_slots a z 13 (by decide)

omit [Field E] [CharZero E] [Algebra ℚ E] in
theorem joint_slots_exchange (z : QuarterRank.Source E) :
    firstSlots 13 (exchange z) = firstSlots 13 z := by
  have he : ∀ i : Fin 31, i.val < 13 → srcSwap i = i := by decide +kernel
  ext x
  constructor
  · rintro ⟨i,hi,e⟩
    refine ⟨i,hi,?_⟩
    change z (srcSwap i) = x at e
    rwa [he i hi] at e
  rintro ⟨i,hi,e⟩
  refine ⟨i,hi,?_⟩
  change z (srcSwap i) = x
  rwa [he i hi]

omit [CharZero E] in
theorem few_inputs (z : QuarterRank.Source E) (hy : 8 ≤ trRank (firstSlots 13 z))
    (p : Fin 7 → E) (hk : ∀ i : Fin 31, i.val < 13 → z i ∈ IntermediateField.adjoin ℚ (range p)) :
    False := by
  exact (by decide : ¬ (8:ℕ∞) ≤ 7) (hy.trans ((firstSlots_le hk).trans (rank_range_le p)))

omit [CharZero E] in
theorem full_inputs (z : QuarterRank.Source E) (hy : 8 ≤ trRank (firstSlots 13 z))
    (p : Fin 8 → E) (hk : ∀ i : Fin 31, i.val < 13 → z i ∈ IntermediateField.adjoin ℚ (range p)) :
    AlgebraicIndependent ℚ p := by
  by_contra hn
  exact (rank_range_dep p hn).not_ge (hy.trans (firstSlots_le hk))

-- Elimination from SecondPoleLinkTriples, measuring the fixed source.
theorem pure_one_source (w : QuarterRank.Source E) (hy : 8 ≤ trRank (firstSlots 13 w))
    (hw : ZeroRows w) (hm : w 23 = 1) (ha : w 5 = 0)
    (hv : w 6 = threeSol6 w) (hb : w 9 = threeSol9 w)
    (hU : w 26 = 3*w 7) (hr : (w 1 - w 24)*w 7 = 0) : False := by
  classical
  let p : Fin 7 → E := ![w 0,w 1,w 3,w 4,if w 7=0 then w 24 else w 7,w 11,w 12]
  let K := IntermediateField.adjoin ℚ (range p)
  have h0 : w 0 ∈ K := known p 0
  have h1 : w 1 ∈ K := known p 1
  have h3 : w 3 ∈ K := known p 2
  have h4 : w 4 ∈ K := known p 3
  have h5 : w 5 ∈ K := ha.symm ▸ K.zero_mem
  have h11 : w 11 ∈ K := known p 5
  have h12 : w 12 ∈ K := known p 6
  have hp : (if w 7=0 then w 24 else w 7) ∈ K := known p 4
  have hboth : w 7 ∈ K ∧ w 24 ∈ K := by
    by_cases h : w 7=0
    · rw [ite_eq_left h] at hp
      exact ⟨h.symm ▸ K.zero_mem,hp⟩
    rw [ite_eq_right h] at hp
    have he := sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_right h)
    exact ⟨hp,he ▸ h1⟩
  obtain ⟨h7,h24⟩ := hboth
  have ht : w 2 = -(w 0)*w 1+w 0*w 24-(w 1)^2*w 24+(w 1)^2*w 4+
      w 1*w 24*w 4-w 1*(w 4)^2-w 24*w 3+w 3*w 4 := by
    have h := oneSol6_eq w hw hm
    unfold oneSol6 at h
    rw [ha] at h
    unfold threeSol6 at hv
    linear_combination (h-hv+hr)/2
  have ho : w 25 = -w 0+w 1*w 4-w 1*w 24+w 3-(w 4)^2+w 24*w 4-w 7 := by
    have h := head_eq26 w hw
    unfold head26 at h
    rw [hm,ha] at h
    linear_combination (h-hU)/2
  have h2 : w 2 ∈ K := by
    rw [ht]
    exact (K.add_mem (K.sub_mem (K.sub_mem (K.add_mem (K.add_mem (K.sub_mem (K.add_mem (K.mul_mem (K.neg_mem h0) h1) (K.mul_mem h0 h24)) (K.mul_mem (pow_mem h1 2) h24)) (K.mul_mem (pow_mem h1 2) h4)) (K.mul_mem (K.mul_mem h1 h24) h4)) (K.mul_mem h1 (pow_mem h4 2))) (K.mul_mem h24 h3)) (K.mul_mem h3 h4))
  have h25 : w 25 ∈ K := by
    rw [ho]
    exact (K.sub_mem (K.add_mem (K.sub_mem (K.add_mem (K.sub_mem (K.add_mem (K.neg_mem h0) (K.mul_mem h1 h4)) (K.mul_mem h1 h24)) h3) (pow_mem h4 2)) (K.mul_mem h24 h4)) h7)
  have h6 : w 6 ∈ K := by rw [hv]; exact threeSol6_mem K w h1 h4 h7
  have h9 : w 9 ∈ K := by rw [hb]; exact threeSol9_mem K w h0 h1 h3 h4 h7
  have h8 : w 8 ∈ K := by
    rw [oneSol8_eq w hw hm]
    exact oneSol8_mem K w h0 h1 h2 h3 h4 h5 h7 h9 h24 h25
  have h10 : w 10 ∈ K := by
    rw [oneSol10_eq w hw hm]
    exact oneSol10_mem K w h0 h1 h2 h3 h4 h5 h7 h9 h24 h25
  apply few_inputs w hy p
  exact baseSlots (fun i => w i ∈ K) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12

/-- The top entry vanishes. The middle entry can be set to 1. Then the
mixed residual kills u and a pure direction equation recovers r. -/
theorem pure_two_source (w : QuarterRank.Source E) (hy : 8 ≤ trRank (firstSlots 13 w))
    (hw : ZeroRows w) (hm : w 23 = 0) (hn : w 24 = 1) (ha : w 5 = 0)
    (hv : w 6 = threeSol6 w) (hb : w 9 = threeSol9 w)
    (hU : w 26 = 0) (hr : w 7 = 0) : False := by
  let p : Fin 7 → E := ![w 0,w 1,w 2,w 4,w 10,w 11,w 12]
  let K := IntermediateField.adjoin ℚ (range p)
  have h0 : w 0 ∈ K := known p 0
  have h1 : w 1 ∈ K := known p 1
  have h2 : w 2 ∈ K := known p 2
  have h4 : w 4 ∈ K := known p 3
  have h5 : w 5 ∈ K := ha.symm ▸ K.zero_mem
  have h7 : w 7 ∈ K := hr.symm ▸ K.zero_mem
  have h10 : w 10 ∈ K := known p 4
  have h11 : w 11 ∈ K := known p 5
  have h12 : w 12 ∈ K := known p 6
  have ht : w 3 = w 0-(w 1)^2+w 1*w 4 := by
    have h := twoSol7_eq w hw hm hn
    unfold twoSol7 at h
    rw [ha,hr] at h
    linear_combination h/2
  have ho : w 25 = -w 1+w 4 := by
    have h := head_eq26 w hw
    unfold head26 at h
    rw [hm,hn,ha,hU] at h
    linear_combination h/2
  have h3 : w 3 ∈ K := by
    rw [ht]
    exact K.add_mem (K.sub_mem h0 (pow_mem h1 2)) (K.mul_mem h1 h4)
  have h25 : w 25 ∈ K := by rw [ho]; exact K.add_mem (K.neg_mem h1) h4
  have h6 : w 6 ∈ K := by rw [hv]; exact threeSol6_mem K w h1 h4 h7
  have h9 : w 9 ∈ K := by rw [hb]; exact threeSol9_mem K w h0 h1 h3 h4 h7
  have h8 : w 8 ∈ K := by
    rw [twoSol8_eq w hw hm hn]
    exact twoSol8_mem K w h0 h1 h2 h3 h4 h5 h6 h25
  apply few_inputs w hy p
  exact baseSlots (fun i => w i ∈ K) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12

-- Elimination from SecondPoleLinkAxes, measuring the fixed source.
theorem pure_last_impossible_source (z : QuarterRank.Source E) (hj : largeJoint z)
    (hm : z 23 = 0) (hn : z 24 = 0) : False := by
  obtain ⟨hy,hz,hx,ht,hs⟩ := hj

  have hf : z 25 ≠ 0 := fun h => ht ⟨hm,hn,h⟩
  let a := oddScale ((z 25)⁻¹) z
  have ha : ZeroRows a := zeroRows_oddScale _ z hz
  have h23 : a 23 = 0 := by simp [a,oddScale,hm]
  have h24 : a 24 = 0 := by simp [a,oddScale,hn]
  have h25 : a 25 = 1 := inv_mul_cancel₀ hf
  let y := exchange z
  have h5 : y 5 = 0 := threeSol5_eq a ha h23 h24 h25
  have h6 : y 6 = threeSol6 y := threeSol6_eq a ha h23 h24 h25
  have h9 : y 9 = threeSol9 y := threeSol9_eq a ha h23 h24 h25
  have h21 : y 21 = -2*y 23 := head_eq21 y hx
  have h22 := head_eq22 y hx
  unfold head22 at h22
  rw [h5] at h22
  have h26 : y 26 = 3*y 23*y 7 := by
    have h : y 26 = -(y 21)*y 7+y 23*y 7 := threeSol18_eq a ha h23 h24 h25
    rw [h,h21]
    ring
  have hr : (y 1*y 23-y 24)*y 7 = 0 := by
    have h : -2*y 1*y 21*y 7+y 1*y 23*y 7+y 21*y 4*y 7+y 22*y 7-y 24*y 7=0 :=
      threeResidual1_zero a ha h23 h24 h25
    rw [h21,h22] at h
    linear_combination h/3
  by_cases hu : y 23 = 0
  · have h26' : y 26 = 0 := by rw [h26,hu];ring
    have hv : y 24 ≠ 0 := by
      intro h
      have h₀ := head_eq26 y hx
      unfold head26 at h₀
      rw [hu,h,h26'] at h₀
      have h25' : y 25 = 0 := by linear_combination h₀/2
      exact hs ⟨hu,h,h25'⟩
    have h7 : y 7 = 0 := (mul_eq_zero.mp hr).resolve_left (by rw [hu,mul_zero,zero_sub];exact neg_ne_zero.mpr hv)
    let w := oddScale ((y 24)⁻¹) y
    have hw : ZeroRows w := zeroRows_oddScale _ y hx
    have h23' : w 23 = 0 := by change (y 24)⁻¹*y 23=0;rw [hu,mul_zero]
    have h24' : w 24 = 1 := inv_mul_cancel₀ hv
    have h26'' : w 26 = 0 := by change (y 24)⁻¹*y 26=0;rw [h26',mul_zero]
    have hh : firstSlots 13 w=firstSlots 13 z := (joint_slots_scale y _).trans (joint_slots_exchange z)
    exact pure_two_source w (by rw [hh];exact hy) hw h23' h24' h5 h6 h9 h26'' h7
  let w := oddScale ((y 23)⁻¹) y
  have hw : ZeroRows w := zeroRows_oddScale _ y hx
  have h23' : w 23 = 1 := inv_mul_cancel₀ hu
  have h26' : w 26 = 3*w 7 := by
    change (y 23)⁻¹*y 26=3*y 7
    rw [h26]
    field_simp
  have hr' : (w 1-w 24)*w 7=0 := by
    change (y 1-(y 23)⁻¹*y 24)*y 7=0
    field_simp
    linear_combination hr
  have hh : firstSlots 13 w=firstSlots 13 z := (joint_slots_scale y _).trans (joint_slots_exchange z)
  exact pure_one_source w (by rw [hh];exact hy) hw h23' h5 h6 h9 h26' hr'

omit [CharZero E] in
theorem joint_exchange_source (z : QuarterRank.Source E) (h : largeJoint z) : largeJoint (exchange z) := by
  obtain ⟨hi,hz,hx,ha,hb⟩ := h
  have he : exchange (exchange z) = z := by
    funext j
    rw [exchange,exchange,Function.comp_apply,Function.comp_apply,src_twice]
  refine ⟨?_,hx,by rw [he];exact hz,hb,ha⟩
  rw [joint_slots_exchange]
  exact hi

/-- Each surviving direction has a nonzero high or middle entry, and
at least one high entry survives. This removes the whole m=0 plane. -/
theorem joint_leading_source (z : QuarterRank.Source E) (h : largeJoint z) :
    (z 23 ≠ 0 ∨ z 24 ≠ 0) ∧ (z 15 ≠ 0 ∨ z 16 ≠ 0) ∧ (z 23 ≠ 0 ∨ z 15 ≠ 0) := by
  have hx := joint_exchange_source z h
  refine ⟨or_iff_not_imp_left.mpr (fun e => pure_last_impossible_source z h (not_not.mp e)),
    or_iff_not_imp_left.mpr (fun e => pure_last_impossible_source (exchange z) hx (not_not.mp e)),?_⟩
  by_contra hn
  have hm := not_not.mp (not_or.mp hn).1
  have hi := not_not.mp (not_or.mp hn).2
  have hz := h.2.1
  have he := hx.2.1
  have h21 : z 21 = 0 := by rw [head_eq21 z hz,head21,hm];ring
  have h13 : z 13 = 0 := by
    change exchange z 21 = 0
    rw [head_eq21 _ he,head21,show exchange z 23 = 0 from hi]
    ring
  have h22 : z 22 = -2*z 24 := by rw [head_eq22 z hz,head22,hm];ring
  have h14 : z 14 = -2*z 16 := by
    change exchange z 22 = -2*exchange z 24
    rw [head_eq22 _ he,head22,show exchange z 23 = 0 from hi]
    ring
  have h29 : z 29 = 0 := by rw [head_eq29 z hz,head29,hm];ring
  have h30 : z 30 = 0 := by rw [head_eq30 z hz,head30,hm,hi,h13];ring
  have h4 : hRow z 4 = 0 := hz.2 (4:Fin 7)
  simp only [hRow,hm,hi,h13,h21,h14,h22,h29,h30] at h4
  have hmul : z 16*z 24 = 0 := by linear_combination -h4/6
  rcases mul_eq_zero.mp hmul with h16 | h24
  · exact pure_last_impossible_source (exchange z) hx hi h16
  exact pure_last_impossible_source z h hm h24

-- Elimination from SecondPoleLinkPropData, measuring the fixed source.
theorem pair_support_source (w : QuarterRank.Source E) (hy : 8 ≤ trRank (firstSlots 13 w))
    (hw : ZeroRows w) (hm : w 23=1)
    (hu : w 7 = pairU (w 5) (w 1) (w 4) (w 24) (w 3) (w 0)/2)
    (hb : w 9 = pairB (w 5) (w 1) (w 4) (w 24) (w 3) (w 0) (w 25) (w 2)/8) :
    fullSupport (w 5) (w 1) (w 4) (w 24) (w 3) (w 0) (w 25) (w 2) (w 11) (w 12) := by
  intro p K h5 h1 h4 h24 h3 h0 h25 h2 h11 h12
  have h7 : w 7 ∈ K := by
    rw [hu]
    exact K.div_mem (pairU_mem K h5 h1 h4 h24 h3 h0) (K.natCast_mem 2)
  have h9 : w 9 ∈ K := by
    rw [hb]
    exact K.div_mem (pairB_mem K h5 h1 h4 h24 h3 h0 h25 h2) (K.natCast_mem 8)
  have h6 : w 6 ∈ K := by
    rw [oneSol6_eq w hw hm]
    exact oneSol6_mem K w h0 h1 h2 h3 h4 h5 h7 h24 h25
  have h8 : w 8 ∈ K := by
    rw [oneSol8_eq w hw hm]
    exact oneSol8_mem K w h0 h1 h2 h3 h4 h5 h7 h9 h24 h25
  have h10 : w 10 ∈ K := by
    rw [oneSol10_eq w hw hm]
    exact oneSol10_mem K w h0 h1 h2 h3 h4 h5 h7 h9 h24 h25
  apply full_inputs w hy p
  exact baseSlots (fun i => w i ∈ K) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
#print axioms joint_leading_source
#print axioms pair_support_source
end
end MultiplicationBudget.BReflection.SourceDimension
