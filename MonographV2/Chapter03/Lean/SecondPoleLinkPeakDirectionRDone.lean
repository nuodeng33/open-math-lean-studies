import SecondPoleLinkPeakDirectionRPrior
import FirstResidueAxes
import SecondPoleLinkPeakDirectionRUnits

/- The residual power after the first scaling is the exponent in the f slot,
since the normalized f equals 1. At the final weight the w column occurs
through f²w alone. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)


def deepWt : Fin 13→ℕ := ![0,6,2,0,1,4,0,2,6,0,0,0,0]

def secondaryTerm (d : ℕ) (m : PowerTerm) :=
  {m with f := mass roughWt m-d}

def secondary (i : Fin 7) :=
  (powers (tailRow i)).map (secondaryTerm (roughDegree i))

section
variable {K : Type} [Field K]

def replaceF (q : K) (x : Fin 13→K) : Fin 13→K :=
  ![x 0,x 1,x 2,x 3,q,x 5,x 6,x 7,x 8,x 9,x 10,x 11,x 12]

theorem replace_term (q : K) (x : Fin 13→K) (h : x 4=1) (d : ℕ) (m : PowerTerm) :
    upto (replaceF q x) (secondaryTerm d m)=q^(mass roughWt m-d)*upto x m := by
  unfold upto
  change x 0^m.a*x 1^m.l*((m.coeff:K)*x 2^m.d*x 3^m.x*q^(mass roughWt m-d)*
    x 5^m.t*x 6^m.u*x 7^m.s*x 8^m.c*x 9^m.w*x 10^m.b*x 11^m.g*x 12^m.r)=_
  rw [h,one_pow]
  ring

theorem replace_zero {q : K} (nz : q≠0) (x y : Fin 13→K)
    (h : y 4=1) (e : ∀ i,x i=q^(roughWt i)*y i)
    (rows : ∀ j : Fin 11,4 ≤ j.val → readPoly x (powers j)=0) (i : Fin 7) :
    readPoly (replaceF q y) (secondary i)=0 := by
  have a := reduced_scale q x y _ _ _ e (roughData_ok i).2
  have b := rows (tailRow i) (by unfold tailRow;simp)
  have c := (mul_eq_zero.mp (a.symm.trans b)).resolve_left (pow_ne_zero _ nz)
  rw [readPoly,secondary,List.map_map]
  simp only [Function.comp_def,replace_term q y h]
  exact c
end

#print axioms deepWt
#print axioms secondaryTerm
#print axioms secondary
#print axioms replaceF
#print axioms replace_term
#print axioms replace_zero

section
variable {K : Type} [Field K] [CharP K 31]
theorem bottom_raw (x : Fin 13→K) (z : x 9≠0)
    (h4 : 12*x 4^2*x 9+5184*x 7=0)
    (h5 : 6048*x 2^4-480*x 1*x 2-5184*x 2^2*x 5-2592*x 5^2+10368*x 2^3*x 7-864*x 1*x 7+5184*x 7*x 8=0)
    (h6 : 108*x 2^2*x 4^2*x 9+108*x 4^2*x 5*x 9-324*x 4^2*x 7^2*x 9+10368*x 2^3-864*x 1+5184*x 8=0)
    (h7 : 72*x 2*x 4^2*x 9+108*x 4^2*x 7*x 9-5184*x 2^2-5184*x 5-10368*x 2*x 7=0)
    (h8 : -1728*x 2^5-576*x 1*x 2^2-6912*x 2^3*x 5+384*x 1*x 5-15552*x 2*x 5^2-2592*x 2^4*x 7-2592*x 1*x 2*x 7-15552*x 2^2*x 5*x 7-7776*x 5^2*x 7-2592*x 1*x 7^2-5184*x 2^2*x 8-5184*x 5*x 8-10368*x 2*x 7*x 8=0)
    (h9 : 144*x 2^3*x 4^2*x 9-4*x 1*x 4^2*x 9+648*x 2*x 4^2*x 5*x 9+648*x 2^2*x 4^2*x 7*x 9+648*x 4^2*x 5*x 7*x 9+648*x 2*x 4^2*x 7^2*x 9+108*x 4^2*x 8*x 9-2592*x 2^4-2592*x 1*x 2-15552*x 2^2*x 5-7776*x 5^2-3456*x 1*x 7-10368*x 2*x 8=0)
    (h10 : 108*x 2^2*x 4^2*x 9+324*x 2*x 4^2*x 7*x 9+216*x 4^2*x 7^2*x 9+12096*x 2^3+96*x 1-15552*x 2*x 5+15552*x 2^2*x 7-10368*x 5*x 7-3456*x 8=0)
    : ∀ i,0<deepWt i → x i=0 := by
  have h31 : (31:K)=0 := by simpa using CharP.cast_eq_zero K 31
  have sol := TenthAxes.shared_axis (x 1) (x 2) (x 5) (x 8) (x 7) (x 4^2*x 9)
    (by linear_combination (-13)*(h4)+(2174*x 7+6*x 4^2*x 9)*h31)
    (by linear_combination (-13)*(h5)+(-201*x 1*x 2-362*x 1*x 7+2537*x 2^4+4348*x 2^3*x 7-2173*x 2^2*x 5-1086*x 5^2+2174*x 7*x 8)*h31)
    (by linear_combination (-13)*(h6)+(-362*x 1+4348*x 2^3+46*x 2^2*x 4^2*x 9+46*x 4^2*x 5*x 9+2174*x 8-135*x 4^2*x 7^2*x 9)*h31)
    (by linear_combination (-13)*(h7+2*x 2*h4)+(-2173*x 2^2+41*x 2*x 4^2*x 9-2173*x 5+46*x 4^2*x 7*x 9)*h31)
    (by linear_combination (-13)*(h8)+(-241*x 1*x 2^2-1086*x 1*x 2*x 7+162*x 1*x 5-1086*x 1*x 7^2-724*x 2^5-1086*x 2^4*x 7-2898*x 2^3*x 5-6521*x 2^2*x 5*x 7-2173*x 2^2*x 8-6521*x 2*x 5^2-4347*x 2*x 7*x 8-3260*x 5^2*x 7-2173*x 5*x 8)*h31)
    (by linear_combination (-13)*(h9)+(-1086*x 1*x 2-1449*x 1*x 7-1*x 1*x 4^2*x 9-1086*x 2^4+61*x 2^3*x 4^2*x 9-6521*x 2^2*x 5+272*x 2^2*x 4^2*x 7*x 9+272*x 2*x 4^2*x 5*x 9-4347*x 2*x 8+272*x 2*x 4^2*x 7^2*x 9-3260*x 5^2+272*x 4^2*x 5*x 7*x 9+46*x 4^2*x 8*x 9)*h31)
    (by linear_combination (-13)*(h10)+(41*x 1+5073*x 2^3+6522*x 2^2*x 7+46*x 2^2*x 4^2*x 9-6521*x 2*x 5+136*x 2*x 4^2*x 7*x 9-4347*x 5*x 7-1449*x 8+91*x 4^2*x 7^2*x 9)*h31)
  obtain ⟨a,d,t,c,s,u⟩ := sol
  have f : x 4=0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp u).resolve_right z)
  intro i hi
  fin_cases i
  · exact absurd hi (by decide)
  · exact a
  · exact d
  · exact absurd hi (by decide)
  · exact f
  · exact t
  · exact absurd hi (by decide)
  · exact s
  · exact c
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)

#print axioms bottom_raw

theorem bottom_slice (x : Fin 13→K) (z : x 9≠0) (r : x 12=1)
    (e4 : readPoly x (slice (secondary 0) deepWt 2)=0)
    (e5 : readPoly x (slice (secondary 1) deepWt 8)=0)
    (e6 : readPoly x (slice (secondary 2) deepWt 6)=0)
    (e7 : readPoly x (slice (secondary 3) deepWt 4)=0)
    (e8 : readPoly x (slice (secondary 4) deepWt 10)=0)
    (e9 : readPoly x (slice (secondary 5) deepWt 8)=0)
    (e10 : readPoly x (slice (secondary 6) deepWt 6)=0)
    : ∀ i,0<deepWt i → x i=0 := by
  apply bottom_raw x z
  · have h : slice (secondary 0) deepWt 2=[
      ⟨12,0,0,0,0,2,0,0,0,0,1,0,0,0⟩,
      ⟨5184,0,0,0,0,0,0,0,1,0,0,0,0,1⟩] := by decide +kernel
    rw [h] at e4
    norm_num [readPoly,upto,r] at e4
    linear_combination e4
  · have h : slice (secondary 1) deepWt 8=[
      ⟨6048,0,0,4,0,0,0,0,0,0,0,0,0,0⟩,
      ⟨-480,0,1,1,0,0,0,0,0,0,0,0,0,0⟩,
      ⟨-5184,0,0,2,0,0,1,0,0,0,0,0,0,0⟩,
      ⟨-2592,0,0,0,0,0,2,0,0,0,0,0,0,0⟩,
      ⟨10368,0,0,3,0,0,0,0,1,0,0,0,0,0⟩,
      ⟨-864,0,1,0,0,0,0,0,1,0,0,0,0,0⟩,
      ⟨5184,0,0,0,0,0,0,0,1,1,0,0,0,0⟩] := by decide +kernel
    rw [h] at e5
    norm_num [readPoly,upto,r] at e5
    linear_combination e5
  · have h : slice (secondary 2) deepWt 6=[
      ⟨108,0,0,2,0,2,0,0,0,0,1,0,0,0⟩,
      ⟨108,0,0,0,0,2,1,0,0,0,1,0,0,0⟩,
      ⟨-324,0,0,0,0,2,0,0,2,0,1,0,0,0⟩,
      ⟨10368,0,0,3,0,0,0,0,0,0,0,0,0,1⟩,
      ⟨-864,0,1,0,0,0,0,0,0,0,0,0,0,1⟩,
      ⟨5184,0,0,0,0,0,0,0,0,1,0,0,0,1⟩] := by decide +kernel
    rw [h] at e6
    norm_num [readPoly,upto,r] at e6
    linear_combination e6
  · have h : slice (secondary 3) deepWt 4=[
      ⟨72,0,0,1,0,2,0,0,0,0,1,0,0,0⟩,
      ⟨108,0,0,0,0,2,0,0,1,0,1,0,0,0⟩,
      ⟨-5184,0,0,2,0,0,0,0,0,0,0,0,0,1⟩,
      ⟨-5184,0,0,0,0,0,1,0,0,0,0,0,0,1⟩,
      ⟨-10368,0,0,1,0,0,0,0,1,0,0,0,0,1⟩] := by decide +kernel
    rw [h] at e7
    norm_num [readPoly,upto,r] at e7
    linear_combination e7
  · have h : slice (secondary 4) deepWt 10=[
      ⟨-1728,0,0,5,0,0,0,0,0,0,0,0,0,0⟩,
      ⟨-576,0,1,2,0,0,0,0,0,0,0,0,0,0⟩,
      ⟨-6912,0,0,3,0,0,1,0,0,0,0,0,0,0⟩,
      ⟨384,0,1,0,0,0,1,0,0,0,0,0,0,0⟩,
      ⟨-15552,0,0,1,0,0,2,0,0,0,0,0,0,0⟩,
      ⟨-2592,0,0,4,0,0,0,0,1,0,0,0,0,0⟩,
      ⟨-2592,0,1,1,0,0,0,0,1,0,0,0,0,0⟩,
      ⟨-15552,0,0,2,0,0,1,0,1,0,0,0,0,0⟩,
      ⟨-7776,0,0,0,0,0,2,0,1,0,0,0,0,0⟩,
      ⟨-2592,0,1,0,0,0,0,0,2,0,0,0,0,0⟩,
      ⟨-5184,0,0,2,0,0,0,0,0,1,0,0,0,0⟩,
      ⟨-5184,0,0,0,0,0,1,0,0,1,0,0,0,0⟩,
      ⟨-10368,0,0,1,0,0,0,0,1,1,0,0,0,0⟩] := by decide +kernel
    rw [h] at e8
    norm_num [readPoly,upto,r] at e8
    linear_combination e8
  · have h : slice (secondary 5) deepWt 8=[
      ⟨144,0,0,3,0,2,0,0,0,0,1,0,0,0⟩,
      ⟨-4,0,1,0,0,2,0,0,0,0,1,0,0,0⟩,
      ⟨648,0,0,1,0,2,1,0,0,0,1,0,0,0⟩,
      ⟨648,0,0,2,0,2,0,0,1,0,1,0,0,0⟩,
      ⟨648,0,0,0,0,2,1,0,1,0,1,0,0,0⟩,
      ⟨648,0,0,1,0,2,0,0,2,0,1,0,0,0⟩,
      ⟨108,0,0,0,0,2,0,0,0,1,1,0,0,0⟩,
      ⟨-2592,0,0,4,0,0,0,0,0,0,0,0,0,1⟩,
      ⟨-2592,0,1,1,0,0,0,0,0,0,0,0,0,1⟩,
      ⟨-15552,0,0,2,0,0,1,0,0,0,0,0,0,1⟩,
      ⟨-7776,0,0,0,0,0,2,0,0,0,0,0,0,1⟩,
      ⟨-3456,0,1,0,0,0,0,0,1,0,0,0,0,1⟩,
      ⟨-10368,0,0,1,0,0,0,0,0,1,0,0,0,1⟩] := by decide +kernel
    rw [h] at e9
    norm_num [readPoly,upto,r] at e9
    linear_combination e9
  · have h : slice (secondary 6) deepWt 6=[
      ⟨108,0,0,2,0,2,0,0,0,0,1,0,0,0⟩,
      ⟨324,0,0,1,0,2,0,0,1,0,1,0,0,0⟩,
      ⟨216,0,0,0,0,2,0,0,2,0,1,0,0,0⟩,
      ⟨12096,0,0,3,0,0,0,0,0,0,0,0,0,1⟩,
      ⟨96,0,1,0,0,0,0,0,0,0,0,0,0,1⟩,
      ⟨-15552,0,0,1,0,0,1,0,0,0,0,0,0,1⟩,
      ⟨15552,0,0,2,0,0,0,0,1,0,0,0,0,1⟩,
      ⟨-10368,0,0,0,0,0,1,0,1,0,0,0,0,1⟩,
      ⟨-3456,0,0,0,0,0,0,0,0,1,0,0,0,1⟩] := by decide +kernel
    rw [h] at e10
    norm_num [readPoly,upto,r] at e10
    linear_combination e10

#print axioms bottom_slice
end

theorem bottom_stop {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} [CharP (ResidueField V.valuationSubring) 31]
    {x : Fin 13→K} (t : Scaling V deepWt x)
    (z : ground V (x 9)≠0) (r : ground V (x 12)=1)
    (rows : ∀ i,readPoly x (secondary i)=0) : False := by
  apply t.null
  refine bottom_slice t.head (by rw [t.zero_weight 9 rfl];exact z)
    ((t.zero_weight 12 rfl).trans r)
    (t.read (secondary 0) 2 (by decide +kernel) (rows _))
    (t.read (secondary 1) 8 (by decide +kernel) (rows _))
    (t.read (secondary 2) 6 (by decide +kernel) (rows _))
    (t.read (secondary 3) 4 (by decide +kernel) (rows _))
    (t.read (secondary 4) 10 (by decide +kernel) (rows _))
    (t.read (secondary 5) 8 (by decide +kernel) (rows _))
    (t.read (secondary 6) 6 (by decide +kernel) (rows _))

#print axioms bottom_stop


end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


/- The two consecutive scales in the r=1 corner, with the small f scale
chosen by the first priority test. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)


open MultiplicationBudget.BReflection.Balanced (ground_one ground_iff ground_ne hasPole)

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {A L : K} {z : Fin 11→K}

theorem tail_erase (A L : K) (z : Fin 11→K) (j : Fin 11) (hj : 4 ≤ j.val) :
    liftRow A L (clearVec 0 1 z) j=liftRow A L z j := by
  have h : uDeg j=0 := by simp [uDeg,useU,show ¬ j.val≤3 by omega]
  unfold liftRow
  congr 1
  apply List.map_congr_left
  intro m hm
  have u : m.e 4=0 := Nat.eq_zero_of_le_zero
    ((show m.e 4≤uDeg j from (degrees j m hm).2.2.1).trans_eq h)
  rw [liftTerm,liftTerm,clear_value,u,pow_zero,one_pow,one_mul,one_mul]

theorem Chart.early [CharP (ResidueField V.valuationSubring) 31]
    (p : Chart V A L z 0 (some 1) 3) (hc : hasPole V (z 6)=false)
    (hd : picture V z 0=0) (ht : picture V z 3=0) (hz : picture V z 6=0)
    (hf : picture V z 2=0) (hs : picture V z 5=0) :
    Early V (packed A L (clearVec 0 1 z)) := by
  have cp := p.comparable hd hf hs
  rw [picture_c,hc] at hz
  have bc : V (z 6)≤1 := by simpa [hasPole] using hc
  have c := (ground_iff V bc).mp hz
  refine ⟨?_,cp.nz,p.md.one,p.tp.2.one,p.od.one,zero_mul _,cp.w,cp.b,cp.g,?_⟩
  · intro i
    fin_cases i
    · exact p.tp.1
    · exact (ground_iff V (p.bound 0 (by decide) (by decide))).mp hd
    · exact (ground_iff V (p.bound 3 (by decide) (by decide))).mp ht
    · change V (1*z 6)<1
      rw [one_mul];exact c
    · exact (ground_iff V (p.bound 5 (by decide) (by decide))).mp hs
    exact (ground_iff V (p.bound 2 (by decide) (by decide))).mp hf
  intro j hj
  rw [packed_eq,tail_erase _ _ _ _ hj,p.eq]

theorem Early.impossible [IsAlgClosed K] [CharP (ResidueField V.valuationSubring) 31]
    {x : Fin 13→K} (p : Early V x) : False := by
  obtain ⟨s,f,w,sm⟩ := p.forced
  let F := V.valuationSubring.subtype ∘ s.y
  let y := replaceF s.q F
  have bound (i : Fin 13) : V (y i)≤1 := by
    fin_cases i
    · exact (s.y 0).property
    · exact (s.y 1).property
    · exact (s.y 2).property
    · exact (s.y 3).property
    · exact s.small.le
    · exact (s.y 5).property
    · exact (s.y 6).property
    · exact (s.y 7).property
    · exact (s.y 8).property
    · exact (s.y 9).property
    · exact (s.y 10).property
    · exact (s.y 11).property
    · exact (s.y 12).property
  have small (i : Fin 13) (e : 0<deepWt i) : V (y i)<1 := by
    fin_cases i
    · exact absurd e (by decide)
    · exact sm 0 (by decide)
    · exact sm 1 (by decide)
    · exact absurd e (by decide)
    · exact s.small
    · exact sm 2 (by decide)
    · exact absurd e (by decide)
    · exact sm 4 (by decide)
    · exact sm 3 (by decide)
    · exact absurd e (by decide)
    · exact absurd e (by decide)
    · exact absurd e (by decide)
    · exact absurd e (by decide)
  obtain ⟨t⟩ := scale_positive V deepWt y bound small ⟨4,by decide,s.nz⟩
  have uy : F 4=1 := congrArg V.valuationSubring.subtype f
  have ry : y 12=1 := by
    have e := s.eq 12
    rw [p.r,show roughWt 12=0 by rfl,pow_zero,one_mul] at e
    exact e.symm
  exact bottom_stop t (ground_ne V w) (by rw [ry,ground_one])
    (replace_zero s.nz x F uy s.eq p.eq)

theorem Chart.no_0310r [IsAlgClosed K] [CharP (ResidueField V.valuationSubring) 31]
    (p : Chart V A L z 0 (some 1) 3) (hc : hasPole V (z 6)=false)
    (hd : picture V z 0=0) (ht : picture V z 3=0) (hz : picture V z 6=0)
    (hf : picture V z 2=0) (hs : picture V z 5=0) : False :=
  (p.early hc hd ht hz hf hs).impossible

#print axioms tail_erase
#print axioms Chart.early
#print axioms Early.impossible
#print axioms Chart.no_0310r

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
