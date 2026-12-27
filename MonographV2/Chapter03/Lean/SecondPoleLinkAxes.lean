import SecondPoleLinkTriples

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.StagesB OrderedB AffineB
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

open MultiplicationBudget.BReflection.QuarterRank
open Set
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000

variable {E : Type} [Field E] [CharZero E] [Algebra ℚ E]


theorem pure_last_impossible (z : QuarterRank.Source E) (hj : jointRows z)
    (hm : z 23 = 0) (hn : z 24 = 0) : False := by
  obtain ⟨hy,hz,hx,ht,hs⟩ := hj
  rw [←baseOut_original] at hy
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
    have hh : baseOut w=baseOut z := (baseOut_scale y _).trans (baseOut_exchange z)
    exact pure_two w (by rw [hh];exact hy) hw h23' h24' h5 h6 h9 h26'' h7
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
  have hh : baseOut w=baseOut z := (baseOut_scale y _).trans (baseOut_exchange z)
  exact pure_one w (by rw [hh];exact hy) hw h23' h5 h6 h9 h26' hr'

omit [CharZero E] in
theorem joint_exchange (z : QuarterRank.Source E) (h : jointRows z) : jointRows (exchange z) := by
  obtain ⟨hi,hz,hx,ha,hb⟩ := h
  have he : exchange (exchange z) = z := by
    funext j
    rw [exchange,exchange,Function.comp_apply,Function.comp_apply,src_twice]
  refine ⟨?_,hx,by rw [he];exact hz,hb,ha⟩
  rw [←baseOut_original,baseOut_exchange,baseOut_original]
  exact hi

/-- Each surviving direction has a nonzero high or middle entry, and
at least one high entry survives. This removes the whole m=0 plane. -/
theorem joint_leading (z : QuarterRank.Source E) (h : jointRows z) :
    (z 23 ≠ 0 ∨ z 24 ≠ 0) ∧ (z 15 ≠ 0 ∨ z 16 ≠ 0) ∧ (z 23 ≠ 0 ∨ z 15 ≠ 0) := by
  have hx := joint_exchange z h
  refine ⟨or_iff_not_imp_left.mpr (fun e => pure_last_impossible z h (not_not.mp e)),
    or_iff_not_imp_left.mpr (fun e => pure_last_impossible (exchange z) hx (not_not.mp e)),?_⟩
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
  · exact pure_last_impossible (exchange z) hx hi h16
  exact pure_last_impossible z h hm h24

#print axioms pure_last_impossible
#print axioms joint_exchange
#print axioms joint_leading
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
