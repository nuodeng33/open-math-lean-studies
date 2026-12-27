import SecondPoleLinkPeakDirectionTLimit

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 380000
set_option maxRecDepth 65000

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)

namespace TCorner

open MultiplicationBudget.BReflection.Balanced (ground_one ground_zero ground_iff)

section
variable {K : Type} [Field K] {v l β : K} {z : Fin 11→K}

def strip (z : Fin 11→K) := clearVec 1 0 (clearVec 0 1 z)

theorem zero_u (l : K) (z : Fin 11→K) (j : Fin 11) (hj : uDeg j=0) :
    liftRow 1 l (clearVec 0 1 z) j=liftRow 1 l z j := by
  unfold liftRow
  congr 1
  apply List.map_congr_left
  intro m hm
  have u : m.e 4=0 := Nat.eq_zero_of_le_zero
    ((show m.e 4≤uDeg j from (degrees j m hm).2.2.1).trans_eq hj)
  rw [liftTerm,liftTerm,clear_value,u,pow_zero,one_pow,one_mul,one_mul,one_pow,one_mul]

theorem exact_t (l : K) (z : Fin 11→K) (eq : ∀ j,liftRow 1 l z j=0)
    (t : z 3=1) (b : z 8=1) (ne : z 6≠0) :
    Input l (z 6)⁻¹ (z 6*z 1) (strip z) := by
  let y := strip z
  have e (j : Fin 11) (hj : uDeg j=0) :
      constantPart 1 l y j+z 6*coefficient 1 l y j=0 := by
    have q := eq j
    rw [←zero_u l z j hj,separated] at q
    change constantPart 1 l y j+1*z 6*coefficient 1 l y j=0 at q
    rwa [one_mul] at q
  have h0 := e 0 rfl
  rw [plainC 1 l y 0 (by decide),mul_zero,add_zero] at h0
  have h (j : Fin 11) (hj : 4 ≤ j.val) := e j (by simp [uDeg,useU,show ¬ j.val≤3 by omega])
  refine ⟨b,t,zero_mul _,(inv_mul_cancel_left₀ ne (z 1)).symm,?_,h0,?_,?_⟩
  · intro i hi
    apply mul_left_cancel₀ ne
    rw [mul_add,←mul_assoc,mul_inv_cancel₀ ne,one_mul,mul_zero]
    exact h i hi
  · have q := h 4 (by decide)
    rw [coeff4,show y 8=1 from b,show y 1=z 1 from rfl] at q
    change constantPart 1 l y 4-103680*(z 6*z 1)=0
    linear_combination q
  have d := coeff7 l y
  rw [show y 8=1 from b,show y 1=z 1 from rfl] at d
  change constantPart 1 l y 7+2*constantPart 1 l y 6+2*constantPart 1 l y 5+
      (l+2*y 0)*constantPart 1 l y 4+z 6*z 1*J l y=0
  linear_combination h 7 (by decide)+2*h 6 (by decide)+2*h 5 (by decide)+
    (l+2*y 0)*h 4 (by decide)+z 6*(h0-d)
end

theorem base4_zero {K : Type} [CommRing K] (z : Fin 11→K)
    (d : z 0=0) (f : z 2=0) (s : z 5=0) (w : z 7=0) (g : z 9=0) (r : z 10=0) :
    constantPart 1 0 z 4=0 := by
  have q : fixedC (powers 4)=[⟨1680,9,3,0,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨7344,7,2,1,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨-169776,5,1,2,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨64800,3,0,3,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨-648,6,2,0,0,1,0,0,0,0,1,0,0,0⟩,
    ⟨23760,4,1,1,0,1,0,0,0,0,1,0,0,0⟩,
    ⟨-6480,2,0,2,0,1,0,0,0,0,1,0,0,0⟩,
    ⟨-720,3,1,0,0,2,0,0,0,0,1,0,0,0⟩,
    ⟨12,0,0,0,0,3,0,0,0,0,1,0,0,0⟩,
    ⟨1296,5,1,0,0,0,1,0,0,0,1,0,0,0⟩,
    ⟨-12960,3,0,1,0,0,1,0,0,0,1,0,0,0⟩,
    ⟨151680,9,4,0,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-950400,7,3,1,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-5132160,5,2,2,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨5253120,3,1,3,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-622080,1,0,4,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-276480,7,3,0,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨3525120,5,2,1,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨933120,3,1,2,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨-207360,1,0,3,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨72000,6,3,0,0,1,0,0,0,0,0,1,0,0⟩,
    ⟨812160,4,2,1,0,1,0,0,0,0,0,1,0,0⟩,
    ⟨-777600,2,1,2,0,1,0,0,0,0,0,1,0,0⟩,
    ⟨34560,0,0,3,0,1,0,0,0,0,0,1,0,0⟩,
    ⟨-311040,4,2,0,1,1,0,0,0,0,0,1,0,0⟩,
    ⟨-311040,2,1,1,1,1,0,0,0,0,0,1,0,0⟩,
    ⟨-28800,3,2,0,0,2,0,0,0,0,0,1,0,0⟩,
    ⟨34560,1,1,1,0,2,0,0,0,0,0,1,0,0⟩,
    ⟨17280,1,1,0,1,2,0,0,0,0,0,1,0,0⟩,
    ⟨-480,0,1,0,0,3,0,0,0,0,0,1,0,0⟩,
    ⟨-31104,5,2,0,0,0,1,0,0,0,0,1,0,0⟩,
    ⟨-518400,3,1,1,0,0,1,0,0,0,0,1,0,0⟩,
    ⟨311040,1,0,2,0,0,1,0,0,0,0,1,0,0⟩,
    ⟨311040,2,1,0,1,0,0,0,1,0,0,1,0,0⟩,
    ⟨2880,7,3,0,0,0,0,0,0,0,0,0,1,0⟩,
    ⟨-10368,5,2,1,0,0,0,0,0,0,0,0,1,0⟩,
    ⟨-86400,3,1,2,0,0,0,0,0,0,0,0,1,0⟩,
    ⟨34560,1,0,3,0,0,0,0,0,0,0,0,1,0⟩,
    ⟨1152,4,2,0,0,1,0,0,0,0,0,0,1,0⟩,
    ⟨5184,2,1,1,0,1,0,0,0,0,0,0,1,0⟩,
    ⟨-1728,0,0,2,0,1,0,0,0,0,0,0,1,0⟩,
    ⟨288,1,1,0,0,2,0,0,0,0,0,0,1,0⟩,
    ⟨-1728,0,0,0,0,1,1,0,0,0,0,0,1,0⟩,
    ⟨5184,0,0,0,0,0,0,0,1,0,0,0,0,1⟩] := by decide +kernel
  rw [constantPart,q]
  norm_num [readPoly,upto,packed,d,f,s,w,g,r]

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {v l β : K} {z : Fin 11→K}

theorem beta_small [CharP (ResidueField V.valuationSubring) 31]
    (h : Input l v β z) (b : ∀ i,V (z i)≤1) (hl : V l<1)
    (d : V (z 0)<1) (f : V (z 2)<1) (s : V (z 5)<1)
    (w : V (z 7)<1) (g : V (z 9)<1) (r : V (z 10)<1) : V β<1 := by
  let R := V.valuationSubring
  let y : Fin 11→R := fun i=>⟨z i,b i⟩
  let a : R := ⟨l,hl.le⟩
  let p := constantPart 1 a y 4
  have val : (p:K)=103680*β := by
    change R.subtype p=_
    rw [show p=constantPart 1 a y 4 from rfl,constant_map,map_one]
    exact sub_eq_zero.mp h.first
  have low (i : Fin 11) (q : V (z i)<1) : residue R (y i)=0 :=
    (ground_lift V (y i)).symm.trans (ground_small V q)
  have pa : residue R a=0 := (ground_lift V a).symm.trans (ground_small V hl)
  have pk : residue R p=0 := by
    unfold p
    rw [constant_map,map_one,pa]
    exact base4_zero _ (low 0 d) (low 2 f) (low 5 s) (low 7 w) (low 9 g) (low 10 r)
  have sm := (Valuation.mem_maximalIdeal_iff K V).mp ((residue_eq_zero_iff p).mp pk)
  have unit : V (103680:K)=1 := by
    have n : residue R 103680≠0 := by rw [map_ofNat];exact cast31 (n:=103680) (by decide)
    have bq : V ((103680:R):K)≤1 := (103680:R).property
    have q : V ((103680:R):K)=1 := le_antisymm bq (le_of_not_gt fun he=>
      n ((ground_lift V (103680:R)).symm.trans (ground_small V he)))
    simpa only [←ValuationSubring.subtype_apply,map_ofNat] using q
  rwa [val,map_mul,unit,one_mul] at sm

theorem protected_ratio {x : Fin 13→K} (p : Scaling V weights x)
    (m : avoids V (x 1/x 2) 3)
    (d : p.head 2≠0) : (2*p.head 1+7*p.head 2)^2≠3*p.head 2^2 := by
  let R := V.valuationSubring
  have u : V (p.y 2:K)=1 := by
    refine le_antisymm (p.y 2).property (le_of_not_gt fun sm=>d ?_)
    exact (ground_lift V (p.y 2)).symm.trans (ground_small V sm)
  have nz : (p.y 2:K)≠0 := (map_ne_zero V).mp (by rw [u];exact one_ne_zero)
  let y : R := ⟨(p.y 1:K)/(p.y 2:K),by
    change V ((p.y 1:K)/(p.y 2:K))≤1
    rw [map_div₀,u,div_one]
    exact (p.y 1).property⟩
  have ey : (y:K)=x 1/x 2 := by
    rw [p.eq 1,p.eq 2,show weights 1=1 by rfl,show weights 2=1 by rfl,pow_one,
      mul_div_mul_left _ _ p.nz]
  have k : (2*residue R y+7)^2≠3 := by simpa only [Int.cast_ofNat] using m y ey 2 7
  have h : y*p.y 2=p.y 1 := Subtype.ext (div_mul_cancel₀ _ nz)
  have e : residue R y*p.head 2=p.head 1 := (map_mul (residue R) y (p.y 2)).symm.trans
    (congrArg (residue R) h)
  intro bad
  apply k
  apply mul_right_cancel₀ (pow_ne_zero 2 d)
  rw [←mul_pow,add_mul,mul_assoc,e,bad]

#print axioms strip
#print axioms zero_u
#print axioms exact_t
#print axioms base4_zero
#print axioms beta_small
#print axioms protected_ratio

end TCorner
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
