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

def weightR : Fin 13→ℕ := ![0,3,1,0,0,2,0,1,3,1,0,0,0]
#print axioms weightR

section
variable {K : Type} [Field K] [CharP K 31]
theorem axisR_raw (x : Fin 13→K)
    (h4 : 15972*x 9+25920*x 7=0)
    (h5 : 66528*x 2^4-638880*x 1*x 2-57024*x 2^2*x 5-28512*x 5^2+10368*x 2^3*x 7-104544*x 1*x 7+5184*x 7*x 8=0)
    (h6 : 13068*x 2^2*x 9+13068*x 5*x 9-324*x 7^2*x 9+51840*x 2^3-522720*x 1+25920*x 8=0)
    (h7 : 95832*x 2*x 9+13068*x 7*x 9-285120*x 2^2-285120*x 5-51840*x 2*x 7=0)
    (h8 : -19008*x 2^5-766656*x 1*x 2^2-76032*x 2^3*x 5+511104*x 1*x 5-171072*x 2*x 5^2-2592*x 2^4*x 7-313632*x 1*x 2*x 7-15552*x 2^2*x 5*x 7-7776*x 5^2*x 7-28512*x 1*x 7^2-57024*x 2^2*x 8-57024*x 5*x 8-10368*x 2*x 7*x 8=0)
    (h9 : 17424*x 2^3*x 9-58564*x 1*x 9+78408*x 2*x 5*x 9+7128*x 2^2*x 7*x 9+7128*x 5*x 7*x 9+648*x 2*x 7^2*x 9+13068*x 8*x 9-12960*x 2^4-1568160*x 1*x 2-77760*x 2^2*x 5-38880*x 5^2-190080*x 1*x 7-51840*x 2*x 8=0)
    (h10 : 143748*x 2^2*x 9+39204*x 2*x 7*x 9+2376*x 7^2*x 9+665280*x 2^3+638880*x 1-855360*x 2*x 5+77760*x 2^2*x 7-51840*x 5*x 7-190080*x 8=0)
    : ∀ i,0<weightR i → x i=0 := by
  have h31 : (31:K)=0 := by simpa using CharP.cast_eq_zero K 31
  have sol := TenthAxes.shared_axis (28*x 1) (x 2) (x 5) (x 8) (17*x 7) (18*x 9)
    (by linear_combination (-7)*(h4)+(5854*x 7+3624*x 9)*h31)
    (by linear_combination (-4)*(h5)+(-82428*x 1*x 2-13336*x 1*x 7+8585*x 2^4+1340*x 2^3*x 7-7357*x 2^2*x 5-3678*x 5^2+670*x 7*x 8)*h31)
    (by linear_combination (-15)*(h6)+(-252920*x 1+25084*x 2^3+6336*x 2^2*x 9+6336*x 5*x 9+12542*x 8+4374*x 7^2*x 9)*h31)
    (by linear_combination (-7)*(h7+2*x 2*h4)+(-64381*x 2^2+28866*x 2*x 9-64381*x 5+3168*x 7*x 9)*h31)
    (by linear_combination (-4)*(h8)+(-98908*x 1*x 2^2-40008*x 1*x 2*x 7+65976*x 1*x 5+4152*x 1*x 7^2-2452*x 2^5-318*x 2^4*x 7-9810*x 2^3*x 5-1993*x 2^2*x 5*x 7-7357*x 2^2*x 8-22073*x 2*x 5^2-1323*x 2*x 7*x 8-988*x 5^2*x 7-7357*x 5*x 8)*h31)
    (by linear_combination (-15)*(h9)+(-758760*x 1*x 2-91836*x 1*x 7-27996*x 1*x 9-6270*x 2^4+8442*x 2^3*x 9-37625*x 2^2*x 5+3528*x 2^2*x 7*x 9+37944*x 2*x 5*x 9-25083*x 2*x 8+1656*x 2*x 7^2*x 9-18812*x 5^2+3528*x 5*x 7*x 9+6336*x 8*x 9)*h31)
    (by linear_combination (-7)*(h10)+(144284*x 1+150225*x 2^3+17562*x 2^2*x 7+32472*x 2^2*x 9-193145*x 2*x 5+8892*x 2*x 7*x 9-11691*x 5*x 7-42921*x 8+2718*x 7^2*x 9)*h31)
  obtain ⟨a,d,t,c,s,u⟩ := sol
  have n28 : (28:K)≠0 := fun e=>(by decide : ¬(31:ℕ)∣28) ((CharP.cast_eq_zero_iff K 31 28).mp e)
  have v1 := (mul_eq_zero.mp a).resolve_left n28
  have n17 : (17:K)≠0 := fun e=>(by decide : ¬(31:ℕ)∣17) ((CharP.cast_eq_zero_iff K 31 17).mp e)
  have v7 := (mul_eq_zero.mp s).resolve_left n17
  have n18 : (18:K)≠0 := fun e=>(by decide : ¬(31:ℕ)∣18) ((CharP.cast_eq_zero_iff K 31 18).mp e)
  have v9 := (mul_eq_zero.mp u).resolve_left n18
  intro i hi
  fin_cases i
  · exact absurd hi (by decide)
  · exact v1
  · exact d
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact t
  · exact absurd hi (by decide)
  · exact v7
  · exact c
  · exact v9
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)

#print axioms axisR_raw

theorem axisR_slice (x : Fin 13→K)
    (p0 : x 0=1) (p3 : x 3=1) (p4 : x 4=11) (p10 : x 10=1) (p11 : x 11=14) (p12 : x 12=5)
    (e4 : readPoly x (slice (powers 4) weightR 1)=0)
    (e5 : readPoly x (slice (powers 5) weightR 4)=0)
    (e6 : readPoly x (slice (powers 6) weightR 3)=0)
    (e7 : readPoly x (slice (powers 7) weightR 2)=0)
    (e8 : readPoly x (slice (powers 8) weightR 5)=0)
    (e9 : readPoly x (slice (powers 9) weightR 4)=0)
    (e10 : readPoly x (slice (powers 10) weightR 3)=0)
    : ∀ i,0<weightR i → x i=0 := by
  apply axisR_raw
  · have h : slice (powers 4) weightR 1=[
      ⟨12,0,0,0,0,3,0,0,0,0,1,0,0,0⟩,
      ⟨5184,0,0,0,0,0,0,0,1,0,0,0,0,1⟩] := by decide +kernel
    rw [h] at e4
    norm_num [readPoly,upto,p0,p3,p4,p10,p11,p12] at e4
    linear_combination e4
  · have h : slice (powers 5) weightR 4=[
      ⟨6048,0,0,4,0,1,0,0,0,0,0,0,0,0⟩,
      ⟨-480,0,1,1,0,3,0,0,0,0,0,0,0,0⟩,
      ⟨-5184,0,0,2,0,1,1,0,0,0,0,0,0,0⟩,
      ⟨-2592,0,0,0,0,1,2,0,0,0,0,0,0,0⟩,
      ⟨10368,0,0,3,0,0,0,0,1,0,0,0,0,0⟩,
      ⟨-864,0,1,0,0,2,0,0,1,0,0,0,0,0⟩,
      ⟨5184,0,0,0,0,0,0,0,1,1,0,0,0,0⟩] := by decide +kernel
    rw [h] at e5
    norm_num [readPoly,upto,p0,p3,p4,p10,p11,p12] at e5
    linear_combination e5
  · have h : slice (powers 6) weightR 3=[
      ⟨108,0,0,2,0,2,0,0,0,0,1,0,0,0⟩,
      ⟨108,0,0,0,0,2,1,0,0,0,1,0,0,0⟩,
      ⟨-324,0,0,0,0,0,0,0,2,0,1,0,0,0⟩,
      ⟨10368,0,0,3,0,0,0,0,0,0,0,0,0,1⟩,
      ⟨-864,0,1,0,0,2,0,0,0,0,0,0,0,1⟩,
      ⟨5184,0,0,0,0,0,0,0,0,1,0,0,0,1⟩] := by decide +kernel
    rw [h] at e6
    norm_num [readPoly,upto,p0,p3,p4,p10,p11,p12] at e6
    linear_combination e6
  · have h : slice (powers 7) weightR 2=[
      ⟨72,0,0,1,0,3,0,0,0,0,1,0,0,0⟩,
      ⟨108,0,0,0,0,2,0,0,1,0,1,0,0,0⟩,
      ⟨-5184,0,0,2,0,1,0,0,0,0,0,0,0,1⟩,
      ⟨-5184,0,0,0,0,1,1,0,0,0,0,0,0,1⟩,
      ⟨-10368,0,0,1,0,0,0,0,1,0,0,0,0,1⟩] := by decide +kernel
    rw [h] at e7
    norm_num [readPoly,upto,p0,p3,p4,p10,p11,p12] at e7
    linear_combination e7
  · have h : slice (powers 8) weightR 5=[
      ⟨-1728,0,0,5,0,1,0,0,0,0,0,0,0,0⟩,
      ⟨-576,0,1,2,0,3,0,0,0,0,0,0,0,0⟩,
      ⟨-6912,0,0,3,0,1,1,0,0,0,0,0,0,0⟩,
      ⟨384,0,1,0,0,3,1,0,0,0,0,0,0,0⟩,
      ⟨-15552,0,0,1,0,1,2,0,0,0,0,0,0,0⟩,
      ⟨-2592,0,0,4,0,0,0,0,1,0,0,0,0,0⟩,
      ⟨-2592,0,1,1,0,2,0,0,1,0,0,0,0,0⟩,
      ⟨-15552,0,0,2,0,0,1,0,1,0,0,0,0,0⟩,
      ⟨-7776,0,0,0,0,0,2,0,1,0,0,0,0,0⟩,
      ⟨-2592,0,1,0,0,1,0,0,2,0,0,0,0,0⟩,
      ⟨-5184,0,0,2,0,1,0,0,0,1,0,0,0,0⟩,
      ⟨-5184,0,0,0,0,1,1,0,0,1,0,0,0,0⟩,
      ⟨-10368,0,0,1,0,0,0,0,1,1,0,0,0,0⟩] := by decide +kernel
    rw [h] at e8
    norm_num [readPoly,upto,p0,p3,p4,p10,p11,p12] at e8
    linear_combination e8
  · have h : slice (powers 9) weightR 4=[
      ⟨144,0,0,3,0,2,0,0,0,0,1,0,0,0⟩,
      ⟨-4,0,1,0,0,4,0,0,0,0,1,0,0,0⟩,
      ⟨648,0,0,1,0,2,1,0,0,0,1,0,0,0⟩,
      ⟨648,0,0,2,0,1,0,0,1,0,1,0,0,0⟩,
      ⟨648,0,0,0,0,1,1,0,1,0,1,0,0,0⟩,
      ⟨648,0,0,1,0,0,0,0,2,0,1,0,0,0⟩,
      ⟨108,0,0,0,0,2,0,0,0,1,1,0,0,0⟩,
      ⟨-2592,0,0,4,0,0,0,0,0,0,0,0,0,1⟩,
      ⟨-2592,0,1,1,0,2,0,0,0,0,0,0,0,1⟩,
      ⟨-15552,0,0,2,0,0,1,0,0,0,0,0,0,1⟩,
      ⟨-7776,0,0,0,0,0,2,0,0,0,0,0,0,1⟩,
      ⟨-3456,0,1,0,0,1,0,0,1,0,0,0,0,1⟩,
      ⟨-10368,0,0,1,0,0,0,0,0,1,0,0,0,1⟩] := by decide +kernel
    rw [h] at e9
    norm_num [readPoly,upto,p0,p3,p4,p10,p11,p12] at e9
    linear_combination e9
  · have h : slice (powers 10) weightR 3=[
      ⟨108,0,0,2,0,3,0,0,0,0,1,0,0,0⟩,
      ⟨324,0,0,1,0,2,0,0,1,0,1,0,0,0⟩,
      ⟨216,0,0,0,0,1,0,0,2,0,1,0,0,0⟩,
      ⟨12096,0,0,3,0,1,0,0,0,0,0,0,0,1⟩,
      ⟨96,0,1,0,0,3,0,0,0,0,0,0,0,1⟩,
      ⟨-15552,0,0,1,0,1,1,0,0,0,0,0,0,1⟩,
      ⟨15552,0,0,2,0,0,0,0,1,0,0,0,0,1⟩,
      ⟨-10368,0,0,0,0,0,1,0,1,0,0,0,0,1⟩,
      ⟨-3456,0,0,0,0,1,0,0,0,1,0,0,0,1⟩] := by decide +kernel
    rw [h] at e10
    norm_num [readPoly,upto,p0,p3,p4,p10,p11,p12] at e10
    linear_combination e10

#print axioms axisR_slice
end

theorem closeR {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} [CharP (ResidueField V.valuationSubring) 31]
    {x : Fin 13→K} (t : Scaling V weightR x)
    (p0 : ground V (x 0)=1) (p3 : ground V (x 3)=1) (p4 : ground V (x 4)=11) (p10 : ground V (x 10)=1) (p11 : ground V (x 11)=14) (p12 : ground V (x 12)=5)
    (rows : ∀ j : Fin 11,4 ≤ j.val → readPoly x (powers j)=0) : False := by
  apply t.null
  refine axisR_slice t.head
    ((t.zero_weight 0 rfl).trans p0)
    ((t.zero_weight 3 rfl).trans p3)
    ((t.zero_weight 4 rfl).trans p4)
    ((t.zero_weight 10 rfl).trans p10)
    ((t.zero_weight 11 rfl).trans p11)
    ((t.zero_weight 12 rfl).trans p12)
    (t.read (powers 4) 1 (by decide +kernel) (rows _ (by decide)))
    (t.read (powers 5) 4 (by decide +kernel) (rows _ (by decide)))
    (t.read (powers 6) 3 (by decide +kernel) (rows _ (by decide)))
    (t.read (powers 7) 2 (by decide +kernel) (rows _ (by decide)))
    (t.read (powers 8) 5 (by decide +kernel) (rows _ (by decide)))
    (t.read (powers 9) 4 (by decide +kernel) (rows _ (by decide)))
    (t.read (powers 10) 3 (by decide +kernel) (rows _ (by decide)))

#print axioms closeR

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
