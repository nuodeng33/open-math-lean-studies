import SecondFiniteChartLost6
import SecondFiniteLostInputExtra
import SecondFiniteLostPureHigh

namespace MultiplicationBudget.BReflection.Semilinear
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.QuarterRank
noncomputable section
variable {E:Type} [Field E] [Algebra ℚ E]
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000

/-- The original projected high H after loss of at least the first label
column: all mixed labels disappear and H is exactly 120ab. -/
theorem secondFiniteLost_H_one (z:ℕ→E):
    evalR 41 (secondChartMask false true z) biProjectedRow2=120*z 0*z 1:=by
  rw [chartLost5Input2]
  rw [show chart22Val204=scaleRat 120 (mulRat (secondChartVar 0) (secondChartVar 1)) from by decide +kernel]
  rw [evalR_scale,evalR_mul 41 z (d1:=10) (d2:=10) (by decide) _ _ (by decide +kernel) (by decide +kernel)]
  rw [secondChartVar_eval 41 0 (by decide),secondChartVar_eval 41 1 (by decide),map_ofNat]
  ring

/-- Literal original two polar alternatives, split into the zero and
inverse projective x-pole cases and the finite-x u-pole case. -/
def secondFinitePolarRows (A B:Bool) (z:ℕ→E):Prop:=
  let h0:=evalR 41 (secondChartMask A B z) biProjectedRow0
  let h1:=evalR 41 (secondChartMask A B z) biProjectedRow1
  let H:=evalR 41 (secondChartMask A B z) biProjectedRow2
  (z 0=0 ∧ z 1=0 ∧ H=0 ∧ z 20=6*h1) ∨
  (z 2=8*z 0*z 6 ∧ z 3=8*z 1*z 6 ∧ H=0 ∧ z 20=6*h1 ∧
    -2*h1+3*(z 0*z 3+z 1*z 2)+80*z 0*z 1*z 6=0) ∨
  (z 2=0 ∧ z 3=0 ∧ z 20=z 4*H ∧ 2*h1=z 4*H ∧ 3*h0+z 4^2*H=0)

def secondFiniteLostPriority (z:ℕ→E):Prop:=
  z 0=1 ∨ (z 0=0∧z 2=1) ∨ (z 0=0∧z 2=0∧z 8=1)

/-- Complete original one-lost-column chart rank consumer. No chart
number or nonzero residual premise is supplied by the caller. -/
theorem secondFinite_one_lost_rank_excluded (z:ℕ→E)
    (hAI:AlgebraicIndependent ℚ (biScalarLabels z))
    (hp:secondFiniteLostPriority z) (hpolar:secondFinitePolarRows false true z)
    (h3:evalR 41 (secondChartMask false true z) biProjectedRow3=0)
    (h4:evalR 41 (secondChartMask false true z) biProjectedRow4=0)
    (h5:evalR 41 (secondChartMask false true z) biProjectedRow5=0)
    (h6:evalR 41 (secondChartMask false true z) biProjectedRow6=0)
    (h7:evalR 41 (secondChartMask false true z) biProjectedRow7=0)
    (h8:evalR 41 (secondChartMask false true z) biProjectedRow8=0)
    (h9:evalR 41 (secondChartMask false true z) biProjectedRow9=0):False:=by
  unfold secondFiniteLostPriority at hp
  let h0:=evalR 41 (secondChartMask false true z) biProjectedRow0
  let h1:=evalR 41 (secondChartMask false true z) biProjectedRow1
  let H:=evalR 41 (secondChartMask false true z) biProjectedRow2
  change (z 0=0 ∧ z 1=0 ∧ H=0 ∧ z 20=6*h1) ∨
    (z 2=8*z 0*z 6 ∧ z 3=8*z 1*z 6 ∧ H=0 ∧ z 20=6*h1 ∧
      -2*h1+3*(z 0*z 3+z 1*z 2)+80*z 0*z 1*z 6=0) ∨
    (z 2=0 ∧ z 3=0 ∧ z 20=z 4*H ∧ 2*h1=z 4*H ∧ 3*h0+z 4^2*H=0) at hpolar
  have hhH:H=120*z 0*z 1:=secondFiniteLost_H_one z
  have h120:(120:E)≠0:=by
    rw [←map_ofNat (algebraMap ℚ E) 120]
    exact (_root_.map_ne_zero (algebraMap ℚ E)).2 (by norm_num)
  have h2:(2:E)≠0:=by
    rw [←map_ofNat (algebraMap ℚ E) 2]
    exact (_root_.map_ne_zero (algebraMap ℚ E)).2 (by norm_num)
  have hthree:(3:E)≠0:=by
    rw [←map_ofNat (algebraMap ℚ E) 3]
    exact (_root_.map_ne_zero (algebraMap ℚ E)).2 (by norm_num)
  have l3:evalR 41 z chartPacked031Value205=0:=(chartLost5Input3 z).symm.trans h3
  have l4:evalR 41 z chartPacked031Value206=0:=(chartLost5Input4 z).symm.trans h4
  have l5:evalR 41 z chartBatch000Value5=0:=(chartLost5Input5 z).symm.trans h5
  have l6:evalR 41 z chartPacked031Value207=0:=(chartLost5Input6 z).symm.trans h6
  have l7:evalR 41 z chartPacked031Value208=0:=(chartLost5Input7 z).symm.trans h7
  have l8:evalR 41 z chartBatch000Value8=0:=(chartLost5Input8 z).symm.trans h8
  have l9:evalR 41 z chartPacked032Value209=0:=(chartLost5Input9 z).symm.trans h9
  rcases hp with ha|⟨ha,hf⟩|⟨ha,hf,hs⟩
  · rcases hpolar with ⟨ha0,_,_,_⟩ | ⟨hf',hg',hH0,heta,hm⟩ | ⟨hf',hg',heta,hh1,hh0⟩
    · exact one_ne_zero (ha.symm.trans ha0)
    · have hb:z 1=0:=by
        rw [ha,mul_one] at hhH
        exact (mul_eq_zero.mp (hhH.symm.trans hH0)).resolve_left h120
      have hg0:z 3=0:=by rw [hg',hb,mul_zero,zero_mul]
      have hh1:h1=0:=by
        simp only [hb,hg0,mul_zero,zero_mul,add_zero] at hm
        exact (mul_eq_zero.mp hm).resolve_left (neg_ne_zero.mpr h2)
      have he:z 20=0:=by rw [heta,hh1,mul_zero]
      exact chartLost7_rank_excluded z ha hb hg0
        ((chartLostExtra7Input4 z).symm.trans h4)
        ((chartLostExtra7Input7 z).symm.trans h7)
        ((chartLostExtra7Input1 z).symm.trans hh1)
        ((chartLostExtra7Input3 z he).symm.trans h3)
        ((chartLostExtra7Input5 z).symm.trans h5)
        ((chartLostExtra7Input8 z).symm.trans h8)
        ((chartLostExtra7Input6 z he).symm.trans h6) hAI
    · have he:z 20=2*evalR 41 z chartPacked031Value203:=by
        rw [←chartLost5Input1 z]
        exact heta.trans hh1.symm
      have hH':H=120*z 1:=by rw [hhH,ha,mul_one]
      have h10:evalR 41 z chartPacked038Value395=0:=by
        rw [chartLostExtra8Row10,←chartLost5Input1 z]
        change h1-60*z 1*z 4=0
        rw [hH'] at hh1
        apply mul_left_cancel₀ h2
        linear_combination hh1
      have h11:evalR 41 z chartPacked038Value396=0:=by
        rw [chartLostExtra8Row11,←chartLost5Input0 z]
        change h0+40*z 1*z 4^2=0
        rw [hH'] at hh0
        apply mul_left_cancel₀ hthree
        linear_combination hh0
      exact chartLost8_rank_excluded z ha hf' hg'
        ((chartLostExtra8Input4 z).symm.trans h4)
        ((chartLostExtra8Input7 z).symm.trans h7) h10 h11
        ((chartLostExtra8Input3 z he).symm.trans h3)
        ((chartLostExtra8Input5 z).symm.trans h5)
        ((chartLostExtra8Input8 z).symm.trans h8)
        ((chartLostExtra8Input6 z he).symm.trans h6) hAI
  · rcases hpolar with ⟨_,hb,_,heta⟩ | ⟨hf',_,_,_,_⟩ | ⟨hf',_,_,_,_⟩
    · have hh1:h1=0:=(secondFiniteLostPureHigh_one z ha).1
      have he:z 20=0:=by rw [heta,hh1,mul_zero]
      exact chartLost6_rank_excluded z ha hb hf he l4 l7 l3 l6 l5 l8 l9 hAI
    · rw [ha,mul_zero,zero_mul] at hf'
      exact one_ne_zero (hf.symm.trans hf')
    · exact one_ne_zero (hf.symm.trans hf')
  · have hh1 : h1=0 := (secondFiniteLostPureHigh_one z ha).1
    have hhH : H=0 := (secondFiniteLostPureHigh_one z ha).2
    have he:z 20=0:=by
      rcases hpolar with ⟨_,_,_,heta⟩|⟨_,_,_,heta,_⟩|⟨_,_,heta,_,_⟩
      · rw [heta,hh1,mul_zero]
      · rw [heta,hh1,mul_zero]
      · rw [heta,hhH,mul_zero]
    exact chartLost5_rank_excluded z ha hf hs he l4 l7 l3 l6 l9 l5 l8 hAI

#print axioms secondFiniteLost_H_one
#print axioms secondFinite_one_lost_rank_excluded
end
end MultiplicationBudget.BReflection.Semilinear
