import SecondPoleLinkPeakDirectionTRows
import SecondPoleLinkPeakDirectionPins

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 65000

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)

namespace TCorner

open MultiplicationBudget.BReflection.Balanced (ground_one)
section
variable {K : Type} [Field K] [CharP K 31]

theorem final_raw (x : Fin 13→K) (bad : x 2≠0 → (2*x 1+7*x 2)^2≠3*x 2^2)
    (h0 : -1296*x 1*x 9+12960*x 2*x 9+31104*x 1^2+518400*x 1*x 2-311040*x 2^2=0)
    (h4 : 1296*x 1*x 9-12960*x 2*x 9-31104*x 1^2-518400*x 1*x 2+311040*x 2^2-103680*x 3=0)
    (h5 : 8640*x 1^3*x 8-31104*x 1^2*x 2*x 8-259200*x 1*x 2^2*x 8+103680*x 2^3*x 8-2592*x 4*x 8+5184*x 7=0)
    (h6 : 3240*x 1^2*x 8*x 9+19440*x 1*x 2*x 8*x 9-19440*x 2^2*x 8*x 9+91584*x 1^3*x 8+362880*x 1^2*x 2*x 8-1088640*x 1*x 2^2*x 8+103680*x 2^3*x 8-2592*x 8*x 11+207360*x 1*x 3*x 8+5184*x 12=0)
    (h7 : -6480*x 9-259200*x 1+311040*x 2=0)
    (h8 : -20736*x 8+8640*x 1^3-31104*x 1^2*x 2-259200*x 1*x 2^2+103680*x 2^3-5184*x 4=0)
    (h9 : -20736*x 8-648*x 1^2*x 9+58320*x 1*x 2*x 9-19440*x 2^2*x 9+184896*x 1^3+1918080*x 1^2*x 2-2021760*x 1*x 2^2+103680*x 2^3-5184*x 11=0)
    (h10 : -20736*x 8-20952*x 1^2*x 9-212544*x 1*x 2*x 9+200880*x 2^2*x 9-1036800*x 1^3-5111424*x 1^2*x 2+14307840*x 1*x 2^2-3628800*x 2^3+25920*x 4+25920*x 11-12960*x 3*x 9+622080*x 2*x 3-518400*x 1*x 3=0)
    : ∀ i,0<weights i → x i=0 := by
  have h31 : (31:K)=0 := by simpa using CharP.cast_eq_zero K 31
  have n6 : (6480:K)≠0 := cast31 (n:=6480) (by decide)
  have nx : (103680:K)≠0 := cast31 (n:=103680) (by decide)
  have nf : (5184:K)≠0 := cast31 (n:=5184) (by decide)
  have q : 6480*20736*(4*x 1^2-3*x 1*x 2+15*x 2^2)=0 := by
    linear_combination 6480*h0+(-1296*x 1+12960*x 2)*h7
  have r := (mul_eq_zero.mp q).resolve_left (mul_ne_zero n6 (cast31 (n:=20736) (by decide)))
  have d : x 2=0 := by
    by_contra e
    apply bad e
    linear_combination r+(x 1*x 2+x 2^2)*h31
  have a : x 1=0 := by
    have m : 4*x 1^2=0 := by rw [d] at r;simpa using r
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp m).resolve_left (cast31 (n:=4) (by decide)))
  have w : x 9=0 := by
    rw [d,a] at h7
    exact (mul_eq_zero.mp (show 6480*x 9=0 by linear_combination -h7)).resolve_left n6
  have e : x 3=0 :=
    (mul_eq_zero.mp (show 103680*x 3=0 by linear_combination -h0-h4)).resolve_left nx
  rw [a,d] at h8
  rw [a,d,w] at h9
  rw [a,d,w] at h10
  have c : x 8=0 := by
    have b : 228096*x 8=0 := by linear_combination -5*h8-5*h9-h10
    exact (mul_eq_zero.mp b).resolve_left (cast31 (n:=228096) (by decide))
  rw [c] at h8 h9
  have f : x 4=0 := (mul_eq_zero.mp (show 5184*x 4=0 by linear_combination -h8)).resolve_left nf
  have g : x 11=0 := (mul_eq_zero.mp (show 5184*x 11=0 by linear_combination -h9)).resolve_left nf
  rw [c] at h5 h6
  have s : x 7=0 := (mul_eq_zero.mp (show 5184*x 7=0 by linear_combination h5)).resolve_left nf
  have v : x 12=0 := (mul_eq_zero.mp (show 5184*x 12=0 by linear_combination h6)).resolve_left nf
  intro i hi
  fin_cases i
  · exact absurd hi (by decide)
  · exact a
  · exact d
  · exact e
  · exact f
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact s
  · exact c
  · exact w
  · exact absurd hi (by decide)
  · exact g
  · exact v

#print axioms final_raw

theorem final_slice (x : Fin 13→K) (bad : x 2≠0 → (2*x 1+7*x 2)^2≠3*x 2^2)
    (a : x 0=1) (t : x 5=1) (b : x 10=1)
    (e0 : readPoly x (slice (base 0) weights 2)=0)
    (e4 : readPoly x (slice (base 4++minusX) weights 2)=0)
    (e5 : readPoly x (slice (full 5) weights 6)=0)
    (e6 : readPoly x (slice (full 6) weights 6)=0)
    (e7 : readPoly x (slice adj weights 1)=0)
    (e8 : readPoly x (slice (full 8) weights 3)=0)
    (e9 : readPoly x (slice (full 9) weights 3)=0)
    (e10 : readPoly x (slice (high mixed weights 3) weights 3)=0)
    : ∀ i,0<weights i → x i=0 := by
  apply final_raw x bad
  · have r : slice (base 0) weights 2=[⟨-1296,5,1,0,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨12960,3,0,1,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨31104,5,2,0,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨518400,3,1,1,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-311040,1,0,2,0,0,0,0,0,0,0,1,0,0⟩] := by decide +kernel
    rw [r] at e0
    norm_num [readPoly,upto,a,t,b] at e0
    linear_combination e0
  · have r : slice (base 4++minusX) weights 2=[⟨1296,5,1,0,0,0,1,0,0,0,1,0,0,0⟩,
    ⟨-12960,3,0,1,0,0,1,0,0,0,1,0,0,0⟩,
    ⟨-31104,5,2,0,0,0,1,0,0,0,0,1,0,0⟩,
    ⟨-518400,3,1,1,0,0,1,0,0,0,0,1,0,0⟩,
    ⟨311040,1,0,2,0,0,1,0,0,0,0,1,0,0⟩,
    ⟨-103680,0,0,0,1,0,0,0,0,0,0,0,0,0⟩] := by decide +kernel
    rw [r] at e4
    norm_num [readPoly,upto,a,t,b] at e4
    linear_combination e4
  · have r : slice (full 5) weights 6=[⟨8640,7,3,0,0,0,1,0,0,1,0,0,0,0⟩,
    ⟨-31104,5,2,1,0,0,1,0,0,1,0,0,0,0⟩,
    ⟨-259200,3,1,2,0,0,1,0,0,1,0,0,0,0⟩,
    ⟨103680,1,0,3,0,0,1,0,0,1,0,0,0,0⟩,
    ⟨-2592,0,0,0,0,1,2,0,0,1,0,0,0,0⟩,
    ⟨5184,0,0,0,0,0,0,0,1,0,0,0,0,0⟩] := by decide +kernel
    rw [r] at e5
    norm_num [readPoly,upto,a,t,b] at e5
    linear_combination e5
  · have r : slice (full 6) weights 6=[⟨3240,6,2,0,0,0,1,0,0,1,1,0,0,0⟩,
    ⟨19440,4,1,1,0,0,1,0,0,1,1,0,0,0⟩,
    ⟨-19440,2,0,2,0,0,1,0,0,1,1,0,0,0⟩,
    ⟨91584,6,3,0,0,0,1,0,0,1,0,1,0,0⟩,
    ⟨362880,4,2,1,0,0,1,0,0,1,0,1,0,0⟩,
    ⟨-1088640,2,1,2,0,0,1,0,0,1,0,1,0,0⟩,
    ⟨103680,0,0,3,0,0,1,0,0,1,0,1,0,0⟩,
    ⟨-2592,0,0,0,0,0,2,0,0,1,0,0,1,0⟩,
    ⟨207360,2,1,0,1,0,0,0,0,1,0,1,0,0⟩,
    ⟨5184,0,0,0,0,0,0,0,0,0,0,0,0,1⟩] := by decide +kernel
    rw [r] at e6
    norm_num [readPoly,upto,a,t,b] at e6
    linear_combination e6
  · have r : slice adj weights 1=[⟨-6480,3,0,0,0,0,2,0,0,0,1,0,0,0⟩,
    ⟨-259200,3,1,0,0,0,2,0,0,0,0,1,0,0⟩,
    ⟨311040,1,0,1,0,0,2,0,0,0,0,1,0,0⟩] := by decide +kernel
    rw [r] at e7
    norm_num [readPoly,upto,a,t,b] at e7
    linear_combination e7
  · have r : slice (full 8) weights 3=[⟨-20736,1,0,0,0,0,3,0,0,1,0,0,0,0⟩,
    ⟨8640,7,3,0,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨-31104,5,2,1,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨-259200,3,1,2,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨103680,1,0,3,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨-5184,0,0,0,0,1,1,0,0,0,0,0,0,0⟩] := by decide +kernel
    rw [r] at e8
    norm_num [readPoly,upto,a,t,b] at e8
    linear_combination e8
  · have r : slice (full 9) weights 3=[⟨-20736,0,0,0,0,0,3,0,0,1,0,1,0,0⟩,
    ⟨-648,6,2,0,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨58320,4,1,1,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨-19440,2,0,2,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨184896,6,3,0,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨1918080,4,2,1,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-2021760,2,1,2,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨103680,0,0,3,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-5184,0,0,0,0,0,1,0,0,0,0,0,1,0⟩] := by decide +kernel
    rw [r] at e9
    norm_num [readPoly,upto,a,t,b] at e9
    linear_combination e9
  · have r : slice (high mixed weights 3) weights 3=[⟨-20736,1,0,0,0,0,3,0,0,1,0,1,0,0⟩,
    ⟨1512,7,2,0,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨-124416,5,1,1,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨123120,3,0,2,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨-276480,7,3,0,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-3079296,5,2,1,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨7464960,3,1,2,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-1555200,1,0,3,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-15552,0,0,0,0,1,1,0,0,0,0,1,0,0⟩,
    ⟨-15552,1,0,0,0,0,1,0,0,0,0,0,1,0⟩,
    ⟨-6912,7,2,0,0,0,1,0,0,0,1,0,0,0⟩,
    ⟨-31104,5,1,1,0,0,1,0,0,0,1,0,0,0⟩,
    ⟨-51840,3,0,2,0,0,1,0,0,0,1,0,0,0⟩,
    ⟨-421632,7,3,0,0,0,1,0,0,0,0,1,0,0⟩,
    ⟨-1866240,5,2,1,0,0,1,0,0,0,0,1,0,0⟩,
    ⟨31104,0,0,0,0,1,2,0,0,0,0,1,0,0⟩,
    ⟨31104,1,0,0,0,0,2,0,0,0,0,0,1,0⟩,
    ⟨-12960,6,2,0,0,0,1,0,0,0,1,0,0,0⟩,
    ⟨-77760,4,1,1,0,0,1,0,0,0,1,0,0,0⟩,
    ⟨77760,2,0,2,0,0,1,0,0,0,1,0,0,0⟩,
    ⟨-366336,6,3,0,0,0,1,0,0,0,0,1,0,0⟩,
    ⟨-1451520,4,2,1,0,0,1,0,0,0,0,1,0,0⟩,
    ⟨4354560,2,1,2,0,0,1,0,0,0,0,1,0,0⟩,
    ⟨-414720,0,0,3,0,0,1,0,0,0,0,1,0,0⟩,
    ⟨10368,0,0,0,0,0,2,0,0,0,0,0,1,0⟩,
    ⟨-34560,7,3,0,0,0,1,0,0,0,0,0,0,0⟩,
    ⟨124416,5,2,1,0,0,1,0,0,0,0,0,0,0⟩,
    ⟨1036800,3,1,2,0,0,1,0,0,0,0,0,0,0⟩,
    ⟨-414720,1,0,3,0,0,1,0,0,0,0,0,0,0⟩,
    ⟨10368,0,0,0,0,1,2,0,0,0,0,0,0,0⟩,
    ⟨-2592,5,2,0,0,0,1,0,0,0,1,0,0,0⟩,
    ⟨25920,3,1,1,0,0,1,0,0,0,1,0,0,0⟩,
    ⟨62208,5,3,0,0,0,1,0,0,0,0,1,0,0⟩,
    ⟨1036800,3,2,1,0,0,1,0,0,0,0,1,0,0⟩,
    ⟨-622080,1,1,2,0,0,1,0,0,0,0,1,0,0⟩,
    ⟨-5184,5,1,1,0,0,1,0,0,0,1,0,0,0⟩,
    ⟨51840,3,0,2,0,0,1,0,0,0,1,0,0,0⟩,
    ⟨124416,5,2,1,0,0,1,0,0,0,0,1,0,0⟩,
    ⟨2073600,3,1,2,0,0,1,0,0,0,0,1,0,0⟩,
    ⟨-1244160,1,0,3,0,0,1,0,0,0,0,1,0,0⟩,
    ⟨-12960,0,0,0,1,0,0,0,0,0,1,0,0,0⟩,
    ⟨622080,0,0,1,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨-518400,0,1,0,1,0,0,0,0,0,0,0,0,0⟩] := by decide +kernel
    rw [r] at e10
    norm_num [readPoly,upto,a,t,b] at e10
    linear_combination e10

#print axioms final_slice
end
theorem System.stop {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} [CharP (ResidueField V.valuationSubring) 31]
    {x : Fin 13→K} (u : System x) (p : Scaling V weights x)
    (bad : p.head 2≠0 → (2*p.head 1+7*p.head 2)^2≠3*p.head 2^2) : False := by
  apply p.null
  refine final_slice p.head bad
    ((p.zero_weight 0 rfl).trans (by rw [u.one,ground_one]))
    ((p.zero_weight 5 rfl).trans (by rw [u.t,ground_one]))
    ((p.zero_weight 10 rfl).trans (by rw [u.b,ground_one]))
    (p.read (base 0) 2 (by decide +kernel) u.origin)
    (p.read (base 4++minusX) 2 (by decide +kernel) u.fourth)
    (p.read (full 5) 6 (by decide +kernel) (u.rows 5 (by decide)))
    (p.read (full 6) 6 (by decide +kernel) (u.rows 6 (by decide)))
    (p.read adj 1 (by decide +kernel) u.mid)
    (p.read (full 8) 3 (by decide +kernel) (u.rows 8 (by decide)))
    (p.read (full 9) 3 (by decide +kernel) (u.rows 9 (by decide)))
    (p.read (high mixed weights 3) 3 (by decide +kernel) u.high10)

#print axioms System.stop

end TCorner
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
