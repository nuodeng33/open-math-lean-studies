import SecondPoleLinkPeakDirectionRRatios
import SecondPoleLinkPeakDirectionPins

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 2400

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)


open MultiplicationBudget.BReflection.Balanced (ground_one ground_iff hasPole)

theorem rat_units {K : Type} [Field K] [CharP K 31] (z : Fin 11→K)
    (d : z 0=0) (x : z 1=1) (f : z 2=0) (s : z 5=0)
    (w : z 7=0) (b : z 8=0) (g : z 9=0) (r : z 10=1) :
    detOne 1 0 z≠0 ∧ denomR 0 z≠0 ∧ numW 0 z≠0 := by
  have h : detOne 1 0 z= -20736 := by norm_num [detOne,d,x,f,s]
  have i : detTwo 1 0 z= -2592 := by norm_num [detTwo,d,x,f,w,b,g,r]
  have j : detThree 1 0 z=12960 := by norm_num [detThree,d,x,f,s,w,b,g,r]
  have p : (31:K)=0 := by simpa using CharP.cast_eq_zero K 31
  have h0 : detOne 1 0 z=3 := by linear_combination h-669*p
  have h1 : detTwo 1 0 z=12 := by linear_combination i-84*p
  have h2 : detThree 1 0 z=2 := by linear_combination j+418*p
  have l0 : (6480:K)=1 := by linear_combination 209*p
  have l1 : (2592:K)=19 := by linear_combination 83*p
  have l2 : (7776:K)=26 := by linear_combination 250*p
  have a : leadW 0 z=1 := by
    rw [leadW,d,x]
    linear_combination 209*p
  have q : leadB 0 z=23 := by
    rw [leadB,d,x]
    linear_combination -1673*p
  have t : slopeB 0 z=7 := by
    rw [slopeB,d,x,f]
    linear_combination -5017*p
  have e : denomR 0 z=14 := by
    rw [denomR,a,t,q,h0,l0]
    linear_combination -2*p
  have m : numW 0 z=9 := by
    rw [numW,restR,g,h2,h1,q,l1,l2]
    linear_combination 203*p
  rw [h0,e,m]
  exact ⟨fun u=>(by decide : ¬(31:ℕ)∣3) ((CharP.cast_eq_zero_iff K 31 3).mp u),
    fun u=>(by decide : ¬(31:ℕ)∣14) ((CharP.cast_eq_zero_iff K 31 14).mp u),
    fun u=>(by decide : ¬(31:ℕ)∣9) ((CharP.cast_eq_zero_iff K 31 9).mp u)⟩

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {A L : K} {z : Fin 11→K}

structure ComparableR (V : Valuation K Γ) (z : Fin 11→K) : Prop where
  nz : z 2≠0
  w : V (z 7)=V (z 2)
  b : V (z 8)≤V (z 2)
  g : V (z 9)≤V (z 2)

theorem comparison (V : Valuation K Γ) (L : K) (z : Fin 11→K)
    (p : ∀ j,liftRow 1 L z j=0) (x : V (detOne 1 L z)=1) (y : V (denomR L z)=1)
    (u : V (numW L z)=1) (v : V (numB L z)≤1) (t : V (detTwo 1 L z)≤1) :
    ComparableR V z := by
  obtain ⟨a,b,c⟩ := rat_equations L z p
  have h := congrArg V a
  have j := congrArg V b
  have k := congrArg V c
  rw [map_mul,x,one_mul,map_mul] at h
  rw [map_mul,y,one_mul,map_mul,u,mul_one] at j
  rw [map_mul,y,one_mul,map_mul] at k
  refine ⟨?_,j,k.trans_le (mul_le_of_le_one_right zero_le v),
    h.trans_le (mul_le_of_le_one_right zero_le t)⟩
  intro f
  have e := (lead_relations L z p).2.1
  rw [f,mul_zero,zero_mul,add_zero] at e
  rw [e,map_zero] at x
  exact zero_ne_one x

#print axioms rat_units
#print axioms comparison

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
