import SecondFiniteChartLost10
import SecondFiniteSwapConsumer
import SecondFiniteNeitherPureRow

namespace MultiplicationBudget.BReflection.Semilinear
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.QuarterRank
noncomputable section
variable {E:Type} [Field E] [Algebra ℚ E]
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000

theorem secondFiniteLost_H_neither (z:ℕ→E):
    evalR 41 (secondChartMask false false z) biProjectedRow2=120*z 0*z 1:=by
  rw [chartLost9Input2]
  rw [show chart22Val204=scaleRat 120 (mulRat (secondChartVar 0) (secondChartVar 1)) from by decide +kernel]
  rw [evalR_scale,evalR_mul 41 z (d1:=10) (d2:=10) (by decide) _ _ (by decide +kernel) (by decide +kernel)]
  rw [secondChartVar_eval 41 0 (by decide),secondChartVar_eval 41 1 (by decide),map_ofNat]
  ring

theorem secondFinite_neither_pureA_rank_excluded (z:ℕ→E)
    (hAI:AlgebraicIndependent ℚ (biScalarLabels z))
    (ha:z 0=0) (hf:z 2=0) (hs:z 8=1)
    (hp:secondFiniteLostPriority (secondFiniteSwap z)) (hpolar:secondFinitePolarRows false false z)
    (h3:evalR 41 (secondChartMask false false z) biProjectedRow3=0)
    (h4:evalR 41 (secondChartMask false false z) biProjectedRow4=0)
    (h5:evalR 41 (secondChartMask false false z) biProjectedRow5=0)
    (h6:evalR 41 (secondChartMask false false z) biProjectedRow6=0)
    (h7:evalR 41 (secondChartMask false false z) biProjectedRow7=0)
    (h8:evalR 41 (secondChartMask false false z) biProjectedRow8=0)
    (_h9:evalR 41 (secondChartMask false false z) biProjectedRow9=0):False:=by
  have ⟨hh1,hhH⟩:=secondFiniteLostPureHigh_neither z ha
  have he:z 20=0:=by
    unfold secondFinitePolarRows at hpolar
    rcases hpolar with ⟨_,_,_,heta⟩|⟨_,_,_,heta,_⟩|⟨_,_,heta,_,_⟩
    · rw [heta,hh1,mul_zero]
    · rw [heta,hh1,mul_zero]
    · rw [heta,hhH,mul_zero]
  have h2:(2:E)≠0:=by
    rw [←map_ofNat (algebraMap ℚ E) 2]
    exact (_root_.map_ne_zero (algebraMap ℚ E)).2 (by norm_num)
  have hr:z 9=0:=(mul_eq_zero.mp ((secondFiniteNeitherPureRow z ha hf hs he).symm.trans h3)).resolve_left h2
  change z 1=1 ∨ (z 1=0∧z 3=1) ∨ (z 1=0∧z 3=0∧z 9=1) at hp
  rcases hp with hb|⟨hb,hg⟩|⟨_,_,hr1⟩
  · exact chartLost9_rank_excluded z ha hb hf hs he
      ((chartLost9Input3 z).symm.trans h3)
      ((chartLost9Input4 z).symm.trans h4)
      ((chartLost9Input7 z).symm.trans h7)
      ((chartLost9Input5 z).symm.trans h5)
      ((chartLost9Input8 z).symm.trans h8)
      ((chartLost9Input6 z).symm.trans h6) hAI
  · exact chartLost10_rank_excluded z ha hb hf hg hs he
      ((chartLost9Input3 z).symm.trans h3)
      ((chartLost9Input4 z).symm.trans h4)
      ((chartLost9Input7 z).symm.trans h7)
      ((chartLost9Input8 z).symm.trans h8)
      ((chartLost9Input6 z).symm.trans h6) hAI
  · exact one_ne_zero (hr1.symm.trans hr)

/-- Actual original both-lost algebraic chart classification consumes all four
original chart ranks including the two product-split diagonal branches. -/
theorem secondFinite_neither_lost_rank_excluded (z:ℕ→E)
    (hAI:AlgebraicIndependent ℚ (biScalarLabels z))
    (hpA:secondFiniteLostPriority z) (hpB:secondFiniteLostPriority (secondFiniteSwap z))
    (hpolar:secondFinitePolarRows false false z)
    (h3:evalR 41 (secondChartMask false false z) biProjectedRow3=0)
    (h4:evalR 41 (secondChartMask false false z) biProjectedRow4=0)
    (h5:evalR 41 (secondChartMask false false z) biProjectedRow5=0)
    (h6:evalR 41 (secondChartMask false false z) biProjectedRow6=0)
    (h7:evalR 41 (secondChartMask false false z) biProjectedRow7=0)
    (h8:evalR 41 (secondChartMask false false z) biProjectedRow8=0)
    (h9:evalR 41 (secondChartMask false false z) biProjectedRow9=0):False:=by
  by_cases hpureA:z 0=0∧z 2=0∧z 8=1
  · exact secondFinite_neither_pureA_rank_excluded z hAI hpureA.1 hpureA.2.1 hpureA.2.2 hpB hpolar h3 h4 h5 h6 h7 h8 h9
  by_cases hpureB:z 1=0∧z 3=0∧z 9=1
  · have hswap:secondFiniteLostPriority (secondFiniteSwap (secondFiniteSwap z)):=by
      exact hpA
    exact secondFinite_neither_pureA_rank_excluded (secondFiniteSwap z)
      (secondFiniteSwap_independent z hAI) hpureB.1 hpureB.2.1 hpureB.2.2 hswap
      (secondFinitePolarRows_swap false false z hpolar)
      ((secondFiniteSwap_mask_row3 false false z).trans h3)
      ((secondFiniteSwap_mask_row4 false false z).trans h5)
      ((secondFiniteSwap_mask_row5 false false z).trans h4)
      ((secondFiniteSwap_mask_row6 false false z).trans h6)
      ((secondFiniteSwap_mask_row7 false false z).trans h8)
      ((secondFiniteSwap_mask_row8 false false z).trans h7)
      ((secondFiniteSwap_mask_row9 false false z).trans h9)
  have hA:z 0=1∨(z 0=0∧z 2=1):=by
    rcases hpA with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (hpureA h)
  change z 1=1 ∨ (z 1=0∧z 3=1) ∨ (z 1=0∧z 3=0∧z 9=1) at hpB
  have hB:z 1=1∨(z 1=0∧z 3=1):=by
    rcases hpB with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (hpureB h)
  let h0:=evalR 41 (secondChartMask false false z) biProjectedRow0
  let h1:=evalR 41 (secondChartMask false false z) biProjectedRow1
  let H:=evalR 41 (secondChartMask false false z) biProjectedRow2
  have hH:H=120*z 0*z 1:=secondFiniteLost_H_neither z
  have h120:(120:E)≠0:=by
    rw [←map_ofNat (algebraMap ℚ E) 120]
    exact (_root_.map_ne_zero (algebraMap ℚ E)).2 (by norm_num)
  have hthree:(3:E)≠0:=by
    rw [←map_ofNat (algebraMap ℚ E) 3]
    exact (_root_.map_ne_zero (algebraMap ℚ E)).2 (by norm_num)
  have htwo:(2:E)≠0:=by
    rw [←map_ofNat (algebraMap ℚ E) 2]
    exact (_root_.map_ne_zero (algebraMap ℚ E)).2 (by norm_num)
  change (z 0=0 ∧ z 1=0 ∧ H=0 ∧ z 20=6*h1) ∨
    (z 2=8*z 0*z 6 ∧ z 3=8*z 1*z 6 ∧ H=0 ∧ z 20=6*h1 ∧
      -2*h1+3*(z 0*z 3+z 1*z 2)+80*z 0*z 1*z 6=0) ∨
    (z 2=0 ∧ z 3=0 ∧ z 20=z 4*H ∧ 2*h1=z 4*H ∧ 3*h0+z 4^2*H=0) at hpolar
  rcases hpolar with ⟨ha,hb,_,he⟩|⟨hf,hg,hH0,_,_⟩|⟨hf,hg,he,hh1,hh0⟩
  · have hf:z 2=1:=(hA.resolve_left (by rw [ha];exact zero_ne_one)).2
    have hg:z 3=1:=(hB.resolve_left (by rw [hb];exact zero_ne_one)).2
    have hh1:h1=0:=(secondFiniteLostPureHigh_neither z ha).1
    have he0:z 20=0:=by rw [he,hh1,mul_zero]
    exact chartNeitherBase11_rank_excluded z ha hb hf hg he0
      ((chartLostExtra11Input3 z).symm.trans h3)
      ((chartLostExtra11Input6 z).symm.trans h6)
      ((chartLostExtra11Input4 z).symm.trans h4)
      ((chartLostExtra11Input7 z).symm.trans h7)
      ((chartLostExtra11Input5 z).symm.trans h5)
      ((chartLostExtra11Input9 z).symm.trans h9) hAI
  · have ha:z 0=1:=hA.resolve_right (by intro h;rw [h.1,mul_zero,zero_mul] at hf;exact one_ne_zero (h.2.symm.trans hf))
    have hb:z 1=1:=hB.resolve_right (by intro h;rw [h.1,mul_zero,zero_mul] at hg;exact one_ne_zero (h.2.symm.trans hg))
    rw [ha,hb,mul_one,mul_one] at hH
    exact h120 (hH.symm.trans hH0)
  · have ha:z 0=1:=hA.resolve_right (by intro h;exact one_ne_zero (h.2.symm.trans hf))
    have hb:z 1=1:=hB.resolve_right (by intro h;exact one_ne_zero (h.2.symm.trans hg))
    rw [ha,hb,mul_one,mul_one] at hH
    have heta:z 20=2*evalR 41 z chart22Val470:=by
      rw [←chartLost9Input1 z]
      exact he.trans hh1.symm
    have hh1':h1=60*z 4:=by rw [hH] at hh1;apply mul_left_cancel₀ htwo;linear_combination hh1
    have hh0':h0= -40*(z 4)^2:=by rw [hH] at hh0;apply mul_left_cancel₀ hthree;linear_combination hh0
    have h10:evalR 41 z chartPacked043Value602=0:=by
      rw [chartLostExtra12Row10,←chartLost9Input0 z,←chartLost9Input1 z]
      change 360*h0+4*h1^2=0
      rw [hh0',hh1'];ring
    exact chartNeitherBase12_rank_excluded z ha hb hf hg h10
      ((chartLostExtra12Input3 z heta).symm.trans h3)
      ((chartLostExtra12Input4 z).symm.trans h4)
      ((chartLostExtra12Input7 z).symm.trans h7)
      ((chartLostExtra12Input5 z).symm.trans h5)
      ((chartLostExtra12Input6 z heta).symm.trans h6) hAI

#print axioms secondFinite_neither_pureA_rank_excluded
#print axioms secondFinite_neither_lost_rank_excluded
end
end MultiplicationBudget.BReflection.Semilinear
