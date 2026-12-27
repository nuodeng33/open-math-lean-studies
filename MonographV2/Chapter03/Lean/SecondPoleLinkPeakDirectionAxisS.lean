import SecondPoleLinkPeakDirectionWeights
import FirstResidueAxes

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)

def weightS : Fin 13→ℕ := ![0,4,1,0,0,2,0,0,3,4,0,0,2]
#print axioms weightS

section
variable {K : Type} [Field K] [CharP K 31]
theorem axisS_raw (x : Fin 13→K)
    (h4 : -266112*x 2^2-266112*x 5+25920*x 12=0)
    (h5 : 51840*x 2^3+25920*x 8=0)
    (h6 : -8100*x 9-1524960*x 1+66528*x 2^4-57024*x 2^2*x 5-28512*x 5^2=0)
    (h7 : -285120*x 2^2-285120*x 5=0)
    (h8 : -12960*x 2^4-77760*x 2^2*x 5-38880*x 5^2-907200*x 1-51840*x 2*x 8=0)
    (h9 : -712800*x 1=0)
    (h10 : 665280*x 2^3-855360*x 2*x 5-190080*x 8=0)
    : ∀ i,0<weightS i → x i=0 := by
  have h31 : (31:K)=0 := by simpa using CharP.cast_eq_zero K 31
  have a : x 1=0 := by linear_combination (-11)*(h9)+(-252929*x 1)*h31
  rw [a] at h6 h8
  have sol := TenthAxes.s_axis (x 2) (x 5) (x 8) (x 9) (x 12)
    (by linear_combination (-13)*(h4)+(-111595*x 2^2-111595*x 5+10870*x 12)*h31)
    (by linear_combination (-13)*(h5)+(21740*x 2^3+10870*x 8)*h31)
    (by linear_combination (-13)*(h6)+(27899*x 2^4-23913*x 2^2*x 5-11956*x 5^2-3396*x 9)*h31)
    (by linear_combination (-13)*(h7)+(-119566*x 2^2-119566*x 5)*h31)
    (by linear_combination (-13)*(h8)+(-5434*x 2^4-32609*x 2^2*x 5-21739*x 2*x 8-16304*x 5^2)*h31)
    (by linear_combination (-13)*(h10)+(278989*x 2^3-358699*x 2*x 5-79710*x 8)*h31)
  obtain ⟨d,t,c,u,r⟩ := sol
  intro i hi
  fin_cases i
  · exact absurd hi (by decide)
  · exact a
  · exact d
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact t
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact c
  · exact u
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact r

#print axioms axisS_raw

theorem axisS_slice (x : Fin 13→K)
    (p0 : x 0=1) (p3 : x 3=1) (p4 : x 4=14) (p7 : x 7=5) (p10 : x 10=1) (p11 : x 11=11)
    (e4 : readPoly x (slice (powers 4) weightS 2)=0)
    (e5 : readPoly x (slice (powers 5) weightS 3)=0)
    (e6 : readPoly x (slice (powers 6) weightS 4)=0)
    (e7 : readPoly x (slice (powers 7) weightS 2)=0)
    (e8 : readPoly x (slice (powers 8) weightS 4)=0)
    (e9 : readPoly x (slice (powers 9) weightS 4)=0)
    (e10 : readPoly x (slice (powers 10) weightS 3)=0)
    : ∀ i,0<weightS i → x i=0 := by
  apply axisS_raw
  · have h : slice (powers 4) weightS 2=[
      ⟨-1728,0,0,2,0,1,0,0,0,0,0,0,1,0⟩,
      ⟨-1728,0,0,0,0,1,1,0,0,0,0,0,1,0⟩,
      ⟨5184,0,0,0,0,0,0,0,1,0,0,0,0,1⟩] := by decide +kernel
    rw [h] at e4
    norm_num [readPoly,upto,p0,p3,p4,p7,p10,p11] at e4
    linear_combination e4
  · have h : slice (powers 5) weightS 3=[
      ⟨10368,0,0,3,0,0,0,0,1,0,0,0,0,0⟩,
      ⟨5184,0,0,0,0,0,0,0,1,1,0,0,0,0⟩] := by decide +kernel
    rw [h] at e5
    norm_num [readPoly,upto,p0,p3,p4,p7,p10,p11] at e5
    linear_combination e5
  · have h : slice (powers 6) weightS 4=[
      ⟨-324,0,0,0,0,0,0,0,2,0,1,0,0,0⟩,
      ⟨-7776,0,1,0,0,0,0,0,2,0,0,1,0,0⟩,
      ⟨6048,0,0,4,0,0,0,0,0,0,0,0,1,0⟩,
      ⟨-5184,0,0,2,0,0,1,0,0,0,0,0,1,0⟩,
      ⟨-2592,0,0,0,0,0,2,0,0,0,0,0,1,0⟩,
      ⟨-1728,0,1,0,0,1,0,0,1,0,0,0,1,0⟩] := by decide +kernel
    rw [h] at e6
    norm_num [readPoly,upto,p0,p3,p4,p7,p10,p11] at e6
    linear_combination e6
  · have h : slice (powers 7) weightS 2=[
      ⟨-5184,0,0,2,0,0,0,0,1,0,0,0,1,0⟩,
      ⟨-5184,0,0,0,0,0,1,0,1,0,0,0,1,0⟩] := by decide +kernel
    rw [h] at e7
    norm_num [readPoly,upto,p0,p3,p4,p7,p10,p11] at e7
    linear_combination e7
  · have h : slice (powers 8) weightS 4=[
      ⟨-2592,0,0,4,0,0,0,0,1,0,0,0,0,0⟩,
      ⟨-15552,0,0,2,0,0,1,0,1,0,0,0,0,0⟩,
      ⟨-7776,0,0,0,0,0,2,0,1,0,0,0,0,0⟩,
      ⟨-2592,0,1,0,0,1,0,0,2,0,0,0,0,0⟩,
      ⟨-10368,0,0,1,0,0,0,0,1,1,0,0,0,0⟩] := by decide +kernel
    rw [h] at e8
    norm_num [readPoly,upto,p0,p3,p4,p7,p10,p11] at e8
    linear_combination e8
  · have h : slice (powers 9) weightS 4=[
      ⟨-2592,0,1,0,0,0,0,0,2,0,0,0,1,0⟩] := by decide +kernel
    rw [h] at e9
    simp only [readPoly,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,upto] at e9
    rw [p7,p11] at e9
    linear_combination e9
  · have h : slice (powers 10) weightS 3=[
      ⟨12096,0,0,3,0,0,0,0,1,0,0,0,1,0⟩,
      ⟨-15552,0,0,1,0,0,1,0,1,0,0,0,1,0⟩,
      ⟨-3456,0,0,0,0,0,0,0,1,1,0,0,1,0⟩] := by decide +kernel
    rw [h] at e10
    norm_num [readPoly,upto,p0,p3,p4,p7,p10,p11] at e10
    linear_combination e10

#print axioms axisS_slice
end

theorem closeS {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} [CharP (ResidueField V.valuationSubring) 31]
    {x : Fin 13→K} (t : Scaling V weightS x)
    (p0 : ground V (x 0)=1) (p3 : ground V (x 3)=1) (p4 : ground V (x 4)=14) (p7 : ground V (x 7)=5) (p10 : ground V (x 10)=1) (p11 : ground V (x 11)=11)
    (rows : ∀ j : Fin 11,4 ≤ j.val → readPoly x (powers j)=0) : False := by
  apply t.null
  refine axisS_slice t.head
    ((t.zero_weight 0 rfl).trans p0)
    ((t.zero_weight 3 rfl).trans p3)
    ((t.zero_weight 4 rfl).trans p4)
    ((t.zero_weight 7 rfl).trans p7)
    ((t.zero_weight 10 rfl).trans p10)
    ((t.zero_weight 11 rfl).trans p11)
    (t.read (powers 4) 2 (by decide +kernel) (rows _ (by decide)))
    (t.read (powers 5) 3 (by decide +kernel) (rows _ (by decide)))
    (t.read (powers 6) 4 (by decide +kernel) (rows _ (by decide)))
    (t.read (powers 7) 2 (by decide +kernel) (rows _ (by decide)))
    (t.read (powers 8) 4 (by decide +kernel) (rows _ (by decide)))
    (t.read (powers 9) 4 (by decide +kernel) (rows _ (by decide)))
    (t.read (powers 10) 3 (by decide +kernel) (rows _ (by decide)))

#print axioms closeS

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
