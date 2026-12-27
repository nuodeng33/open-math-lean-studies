module
public import Ch4Geom.M038
public import Ch4Geom.M049
public import Ch4Geom.M024
public import Ch4Geom.M052
public import Ch4Geom.M050
public import Ch4Geom.M021

-- Source ActualAPositiveFiberPath
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

/-- For generic A zeros use the genuine positive-q terminal chart only.
The path need not traverse the q=0 seam, which has its own local inverse. -/
def aActualPositiveFiber (u:Fin 25→ℝ) (v:Fin 5→ℝ) : Set Mat33 :=
  aEdgeProj u v '' aEdgeRetainedPositive (u 10) (u 9) (centeredAomega u)
    (centeredT4 u+u 13) (centeredT2 u+u 12) (u 11)

theorem aActualPositiveFiber_connected (u:Fin 25→ℝ) (v:Fin 5→ℝ) :
    IsPathConnected (aActualPositiveFiber u v) :=
  (aEdgeRetainedPositive_pathConnected _ _ _ _ _ _).image (aEdgeProj_continuous u v)

theorem aPositiveEdge_joined (u:Fin 25→ℝ) (v:Fin 5→ℝ)
    {P:Mat33} (hP:P∈aActualPositiveFiber u v) {τ:ℝ} (ht:0<τ) :
    JoinedIn (aActualPositiveFiber u v) P (aHalfProj u v (aEdgeK u) τ) := by
  apply (aActualPositiveFiber_connected u v).joinedIn _ hP
  rw [aHalfProj_eq_actual_norm u v _ ht,←aEdgeNorm_Xend u v τ]
  refine ⟨aEdgeXEnd u τ,?_,rfl⟩
  refine ⟨Real.sqrt_pos.2 ht,Or.inl ?_⟩
  change Real.sqrt τ*(centeredAomega u+1)-Real.sqrt τ*centeredAomega u≠0
  have hs:=Real.sqrt_pos.2 ht
  intro h
  nlinarith

theorem aPositivePathToFreeEdge (u : Fin 25→ℝ) (v : Fin 5→ℝ)
    {P:Mat33} (hP:P∈aActualPositiveFiber u v) :
    let e:=aHalfProj u v (aEdgeK u) 0
    JoinedIn (aActualPositiveFiber u v ∪ {e}) P e := by
  intro e
  have hs:=aPositiveEdge_joined u v hP (show 0<(1:ℝ) by norm_num)
  have hf : JoinedIn (aActualPositiveFiber u v ∪ {e}) P (aHalfProj u v (aEdgeK u) 1):=
    hs.mono subset_union_left
  let f:ℝ→Mat33:=fun t=>aHalfProj u v (aEdgeK u) (1-t)
  have hc:Continuous f:=(continuous_aHalfProj u v (aEdgeK u)).comp (continuous_const.sub continuous_id)
  have hf0:f 0=aHalfProj u v (aEdgeK u) 1:=by simp [f]
  have hf1:f 1=e:=by simp [f,e]
  have hm:f '' Set.Icc (0:ℝ) 1⊆aActualPositiveFiber u v∪{e}:=by
    rintro R ⟨t,ht,rfl⟩
    rcases eq_or_lt_of_le ht.2 with he|he
    · subst t
      exact Or.inr (mem_singleton_iff.mpr hf1)
    · exact Or.inl (aPositiveEdge_joined u v hP (sub_pos.mpr he)).target_mem
  exact hf.trans (JoinedIn.ofLine hc.continuousOn hf0 hf1 hm)

/-- All algebraically generic normalized A target spaces enter this positive
fiber, by the same exact operand sign and polynomial j-qω guard. -/
theorem aGenericActualInPositiveFiber (u : Fin 25→ℝ) (hi:AlgebraicIndependent ℚ u) :
    normProj25 .square16 u∈aActualPositiveFiber u (aRawMean u) := by
  obtain ⟨hne,hres⟩:=aRawGuard_generic u hi
  let sgn:ℝ:=if u 24<u 19 then 1 else -1
  have hs:sgn=1∨sgn= -1 := by unfold sgn; split_ifs <;> simp
  let z:=aRawDiffCoords u sgn
  have hq:0<z.1 := by
    change 0<sgn*((u 19-u 24)/2)
    unfold sgn
    split_ifs with h
    · linarith only [h]
    · have hh:u 19<u 24:=lt_of_le_of_ne (le_of_not_gt h) hne
      linarith only [hh]
  have hj:z.2.2.1-z.1*centeredAomega u≠0 := by
    change sgn*((u 18-u 23)/2)+sgn*((u 19-u 24)/2)*centeredT8 u-
      sgn*((u 19-u 24)/2)*centeredAomega u≠0
    unfold centeredAomega
    have h : sgn*((u 18-u 23)/2)+sgn*((u 19-u 24)/2)*centeredT8 u-
      sgn*((u 19-u 24)/2)*(centeredT8 u+u 14)=
      sgn*(u 18-u 23-(u 19-u 24)*u 14)/2:=by ring
    rw [h]
    have hsn:sgn≠0:=by rcases hs with h|h <;> rw [h] <;> norm_num
    exact div_ne_zero (mul_ne_zero hsn hres) (by norm_num)
  exact ⟨z,⟨hq,Or.inl hj⟩,aRawDiffProj u sgn hs⟩

#print axioms aPositivePathToFreeEdge
#print axioms aGenericActualInPositiveFiber
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source ActualARawDifferenceIdentity
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial
noncomputable section
set_option maxHeartbeats 900000

theorem aActualDifference_raw_identity (u:Fin 25→ℝ):
    let L:=(aLowShift u ![u 15,u 16,u 17,u 18,u 19]).comp (X+C (bCenter u))
    let R:=(aLowShift u ![u 20,u 21,u 22,u 23,u 24]).comp (X+C (bCenter u))
    aActualDifference u=C (1/2:ℝ)*((L-R)-C ((L-R).coeff 0)) := by
  intro L R
  unfold aActualDifference
  dsimp only
  congr 1
  simp only [coeff_add,coeff_sub,map_sub,map_add]
  ring
#print axioms aActualDifference_raw_identity
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source ActualACenteredLowShift
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial
noncomputable section
set_option maxHeartbeats 900000

/-- Exact affine change of coefficients for a raw original V-plus vector.
The discarded term is only its constant, which already lies in V. -/
def aCenteredLowCoords (u:Fin 25→ℝ) (d:Fin 5→ℝ) : Fin 5→ℝ :=
  ![d 4,d 3+d 4*bCenterT8 u,
    d 2+d 3*bCenteredH4 u+d 4*bCenterT4 u,
    d 1-6*d 2*bCenter u^2+d 3*bCenteredH2 u+d 4*bCenterT2 u,
    d 0+2*d 1*bCenter u-8*d 2*bCenter u^3+d 3*bCenteredH1 u+d 4*bCenterT1 u]

theorem aLowShift_centered_exact (u:Fin 25→ℝ) (d:Fin 5→ℝ) :
    let N:=(aLowShift u d).comp (X+C (bCenter u))
    let x:=aCenteredLowCoords u d
    N-C (N.coeff 0)=aN (bCenteredPrefix u) (x 0) (x 1) (eplusPoly (x 2) (x 3) (x 4)) := by
  intro N x
  let t:=bCenter u
  let r:=d 0*t+d 1*t^2-3*d 2*t^4+d 3*bCenteredH0 u+d 4*bCenterT0 u
  let A:=aN (bCenteredPrefix u) (x 0) (x 1) (eplusPoly (x 2) (x 3) (x 4))
  have h:N=A+C r:=by
    unfold N A aLowShift aN eplusPoly x aCenteredLowCoords r t
    rw [normX_eq,normS_eq]
    rw [show normQ .square16 u=nb u 3 from bNorm_common_poly .square16 u 3 (by decide),
        show normH .square16 u=nb u 4 from bNorm_common_poly .square16 u 4 (by decide),
        show normT .square16 u=nb u 5 from bNorm_common_poly .square16 u 5 (by decide)]
    simp only [add_comp,mul_comp,C_comp,X_comp]
    rw [bCenter_quartic,bCenter_octic,bCenter_dodecic]
    unfold S_poly
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,
      map_add,map_sub,map_mul,map_pow,map_ofNat]
    ring
  have hA:A.coeff 0=0:=by
    unfold A aN eplusPoly H_drop T_drop Q_poly S_poly
    simp [coeff_X_pow]
  rw [h,coeff_add,coeff_C_zero,hA,zero_add]
  ring

/-- Transport each *already certified* half-space prefix register instead of
definitional reduction of two expanded real-polynomial gates. -/
theorem aEdgeNorm_lowShift_same (u:Fin 25→ℝ) (v:Fin 5→ℝ) (z:AEdgeCoords) (w:Fin 5→ℝ):
    aLowShift (aEdgeNorm u v z) w=aLowShift u w := by
  let d:=aEdgeNormCoeffs u z
  let k:Fin 5→ℝ:=fun i=>d i-(if i=0 then 1 else 0)
  have hd:aNcoeff k 1=d:=by
    funext i
    simp [aNcoeff,k]
  have hn:aHalfNorm u v k 1=aEdgeNorm u v z:=by
    unfold aHalfNorm aEdgeNorm
    rw [hd]
  rw [←hn]
  unfold aLowShift
  rw [show normX .square16 (aHalfNorm u v k 1)=normX .square16 u from aHalfNorm_first7 u v k 1 1 (by decide),
      show normS .square16 (aHalfNorm u v k 1)=normS .square16 u from aHalfNorm_first7 u v k 1 2 (by decide),
      show normQ .square16 (aHalfNorm u v k 1)=normQ .square16 u from aHalfNorm_first7 u v k 1 3 (by decide),
      show normH .square16 (aHalfNorm u v k 1)=normH .square16 u from aHalfNorm_first7 u v k 1 4 (by decide),
      show normT .square16 (aHalfNorm u v k 1)=normT .square16 u from aHalfNorm_first7 u v k 1 5 (by decide)]


#print axioms aLowShift_centered_exact
#print axioms aEdgeNorm_lowShift_same

end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source ActualAEdgeDifference
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial
noncomputable section
set_option maxHeartbeats 900000

theorem aEdgeNorm_actual_difference (u:Fin 25→ℝ) (v:Fin 5→ℝ) (z:AEdgeCoords) :
    let n:=aEdgeNorm u v z
    let d:=aEdgeNormCoeffs u z
    let N:=(aLowShift u d).comp (X+C (bCenter u))
    aActualDifference n=N-C (N.coeff 0) := by
  intro n d N
  have hvl:(![n 15,n 16,n 17,n 18,n 19]:Fin 5→ℝ)=v+d:=by funext i;fin_cases i<;>rfl
  have hvr:(![n 20,n 21,n 22,n 23,n 24]:Fin 5→ℝ)=v-d:=by funext i;fin_cases i<;>rfl
  have hc:bCenter n=bCenter u:=rfl
  have hl:aLowShift n (v+d)=aLowShift u (v+d):=aEdgeNorm_lowShift_same u v z (v+d)
  have hr:aLowShift n (v-d)=aLowShift u (v-d):=aEdgeNorm_lowShift_same u v z (v-d)
  have hdiff:(aLowShift u (v+d)).comp (X+C (bCenter u))-
      (aLowShift u (v-d)).comp (X+C (bCenter u))=C 2*N:=by
    unfold N
    rw [aLowShift_add,aLowShift_sub,add_comp,sub_comp,map_ofNat]
    ring
  rw [aActualDifference_raw_identity]
  rw [hvl,hvr,hc,hl,hr,hdiff,coeff_C_mul,map_mul]
  have hc':C (1/2:ℝ)*C 2=(1:ℝ[X]):=by rw [←map_mul];norm_num
  calc
    _=(C (1/2:ℝ)*C 2)*(N-C (N.coeff 0)):=by ring
    _=_:=by rw [hc',one_mul]


#print axioms aEdgeNorm_actual_difference

end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

-- Source ActualARetainedGuardTransport
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial
noncomputable section
set_option maxHeartbeats 900000

theorem aEdgeNorm_actual_coords (u:Fin 25→ℝ) (v:Fin 5→ℝ) (z:AEdgeCoords) :
    aActualNCoords (aEdgeNorm u v z)=aCenteredLowCoords u (aEdgeNormCoeffs u z) := by
  let n:=aEdgeNorm u v z
  let p:=bCenteredPrefix u
  let x:=aActualNCoords n
  let y:=aCenteredLowCoords u (aEdgeNormCoeffs u z)
  have e1:=aActualNCoords_exact n
  dsimp only at e1
  change aN p (x 0) (x 1) (eplusPoly (x 2) (x 3) (x 4))=aActualDifference n at e1
  have e2:=aEdgeNorm_actual_difference u v z
  have e3:=aLowShift_centered_exact u (aEdgeNormCoeffs u z)
  dsimp only at e2 e3
  have he:aN p ((x-y) 0) ((x-y) 1) (eplusPoly ((x-y) 2) ((x-y) 3) ((x-y) 4))=
      aN p (x 0) (x 1) (eplusPoly (x 2) (x 3) (x 4))-
       aN p (y 0) (y 1) (eplusPoly (y 2) (y 3) (y 4)) := by
    unfold aN eplusPoly
    simp only [Pi.sub_apply,map_sub]
    ring
  have hxy:=e1.trans (e2.trans e3)
  rw [hxy,sub_self] at he
  exact sub_eq_zero.mp (aN_zero_coordinates p _ he)

/-- The actual centered collision guard is the very same retained guard
seen in the original fixed raw fiber. This is essential when u₀≠0. -/
theorem aPositiveFiber_actual_guard (u:Fin 25→ℝ) (v:Fin 5→ℝ) (z:AEdgeCoords)
    (hz:z∈aEdgeRetainedPositive (u 10) (u 9) (centeredAomega u)
      (centeredT4 u+u 13) (centeredT2 u+u 12) (u 11)) :
    let n:=aEdgeNorm u v z
    let x:=aActualNCoords n
    0<x 0 ∧ ¬(x 1=x 0*aShiftOmega n ∧
      ∃ r:ℝ,eplusPoly (x 2) (x 3) (x 4)=C (x 0)*aShiftP n+
        C r*monicQuartic (aShiftA n) (aShiftB n)) := by
  intro n x
  have hx:x=aCenteredLowCoords u (aEdgeNormCoeffs u z):=aEdgeNorm_actual_coords u v z
  have hq:x 0=z.1:=(congrFun hx 0)
  refine ⟨by rw [hq]; exact hz.1,?_⟩
  rintro ⟨hj,r,he⟩
  have hA:aShiftA n=aShiftA u:=rfl
  have hB:aShiftB n=aShiftB u:=rfl
  have hP:aShiftP n=aShiftP u:=rfl
  have hΩ:aShiftOmega n=aShiftOmega u:=rfl
  rw [hA,hB,hP] at he
  rw [hΩ] at hj
  have hX1:=congrArg (fun a:ℝ[X]=>a.coeff 1) he
  have hX2:=congrArg (fun a:ℝ[X]=>a.coeff 2) he
  have hX4:=congrArg (fun a:ℝ[X]=>a.coeff 4) he
  have h1:z.2.2.1=z.1*centeredAomega u:=by
    rw [hx] at hj
    simp [aCenteredLowCoords,aEdgeNormCoeffs,aShiftOmega,centeredAomega] at hj ⊢
    linarith only [hj]
  have h2:z.2.2.2.1-z.1*(centeredT2 u+u 12)-
      (z.2.1-z.1*(centeredT4 u+u 13))*u 10=0:=by
    rw [hx] at hX4 hX2
    simp [aCenteredLowCoords,aEdgeNormCoeffs,aShiftP,aShiftPQ,aShiftPS,aShiftA,
      monicQuartic,eplusPoly,Q_poly,S_poly,coeff_C_mul,coeff_X_pow] at hX4 hX2
    norm_num [Polynomial.coeff_mul_X_pow',Polynomial.coeff_mul_C,←map_pow] at hX4 hX2
    rw [h1] at hX4 hX2
    unfold centeredAomega at hX4 hX2
    linear_combination hX2 - (u 10-6*bCenter u^2)*hX4
  have h3:z.2.2.2.2-z.1*u 11-
      (z.2.1-z.1*(centeredT4 u+u 13))*u 9=0:=by
    rw [hx] at hX4 hX1
    simp [aCenteredLowCoords,aEdgeNormCoeffs,aShiftP,aShiftPQ,aShiftPX,aShiftB,
      monicQuartic,eplusPoly,Q_poly,S_poly,coeff_C_mul,coeff_X_pow,coeff_C] at hX4 hX1
    norm_num [Polynomial.coeff_mul_X_pow',Polynomial.coeff_mul_C,←map_pow] at hX4 hX1
    rw [h1] at hX4 hX1
    unfold centeredAomega at hX4 hX1
    linear_combination hX1 - (u 9+2*u 10*bCenter u-8*bCenter u^3)*hX4 - 2*bCenter u*h2
  rcases hz.2 with hj'|hS|hX
  · exact hj' (sub_eq_zero.mpr h1)
  · exact hS h2
  · exact hX h3

/-- Genuine original A positive regular terminal locus in actual projectors. -/
def aPhysicalPositiveRetained : Set Mat33 :=
  {P | ∃ n:Fin 25→ℝ, P=normProj25 .square16 n ∧
    let x:=aActualNCoords n
    0<x 0 ∧ ¬(x 1=x 0*aShiftOmega n ∧
    ∃ r:ℝ,eplusPoly (x 2) (x 3) (x 4)=C (x 0)*aShiftP n+
      C r*monicQuartic (aShiftA n) (aShiftB n))}

theorem aPositiveFiber_subset_physical (u:Fin 25→ℝ) (v:Fin 5→ℝ) :
    aActualPositiveFiber u v⊆aPhysicalPositiveRetained := by
  rintro P ⟨z,hz,rfl⟩
  exact ⟨aEdgeNorm u v z,rfl,aPositiveFiber_actual_guard u v z hz⟩

#print axioms aPositiveFiber_subset_physical
#print axioms aLowShift_centered_exact
#print axioms aEdgeNorm_actual_coords
#print axioms aPositiveFiber_actual_guard
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5

-- Source DropUnion.ACCommonCenteredFrame
section PhysicalPart6
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
open scoped Matrix
noncomputable section

/-- Both ordinary A and C histories have the same first six centered physical
vectors. The remaining monic pivot vectors are supplied by the true half-chart. -/
def acCenteredFrame (p:PrefixParams) (M Y:ℝ[X]) : Fin 8→E32 :=
  ![polyToE32 1,polyToE32 X,polyToE32 S_poly,polyToE32 Q_poly,
    polyToE32 (H_drop p),polyToE32 (T_drop p),polyToE32 M,polyToE32 Y]

def acCenteredSpan (p:PrefixParams) (M Y:ℝ[X]) : Submodule ℝ ℝ[X] :=
  (V_sub p⊔Submodule.span ℝ ({M}:Set ℝ[X]))⊔Submodule.span ℝ ({Y}:Set ℝ[X])

lemma acCenteredFrame_span (p:PrefixParams) (M Y:ℝ[X]) :
    Submodule.span ℝ (range (acCenteredFrame p M Y))=Submodule.map polyToE32 (acCenteredSpan p M Y) := by
  rw [acCenteredSpan,Submodule.map_sup,Submodule.map_sup,Submodule.map_span,Submodule.map_span,
    Set.image_singleton,Set.image_singleton,←cVFrame_span]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span ⟨0,rfl⟩))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span ⟨1,rfl⟩))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span ⟨2,rfl⟩))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span ⟨3,rfl⟩))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span ⟨4,rfl⟩))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span ⟨5,rfl⟩))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
    · exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  · apply sup_le
    · apply sup_le
      · apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        exact Submodule.subset_span ⟨Fin.castLE (by decide) i,by fin_cases i <;> rfl⟩
      · apply Submodule.span_le.mpr
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst x
        exact Submodule.subset_span ⟨6,rfl⟩
    · apply Submodule.span_le.mpr
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst x
      exact Submodule.subset_span ⟨7,rfl⟩

lemma acCenteredFrame_independent (p:PrefixParams) (M Y:ℝ[X])
    (hD:p.D0_drop≠0) {d:ℕ} (hd:12<d) (hd32:d<32)
    (hM:HasCap d M) (hm:M.coeff d=1) (hy:Y.coeff 32=1) :
    LinearIndependent ℝ (acCenteredFrame p M Y) := by
  rw [Fintype.linearIndependent_iff]
  intro x hx
  have h32:=congrFun hx (32:Fin 33)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h32
  have h7:x 7=0 := by
    rw [Finset.sum_eq_single (7:Fin 8)] at h32
    · change x 7*Y.coeff 32=0 at h32
      rwa [hy,mul_one] at h32
    · intro i _ hi
      have hlow: acCenteredFrame p M Y i 32=0 := by
        fin_cases i
        · exact hasCap_one 32 (by decide)
        · change (X:ℝ[X]).coeff 32=0; simp [coeff_X]
        · exact hasCap_S 32 (by decide)
        · exact hasCap_Q 32 (by decide)
        · exact hasCap_H p 32 (by decide)
        · exact hasCap_T p 32 (by decide)
        · exact hM 32 hd32
        · exact (hi rfl).elim
      rw [hlow,mul_zero]
    · simp
  let D:Fin 33:=⟨d,by omega⟩
  have hdm:=congrFun hx D
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hdm
  have h6:x 6=0 := by
    rw [Finset.sum_eq_single (6:Fin 8)] at hdm
    · change x 6*M.coeff d=0 at hdm
      rwa [hm,mul_one] at hdm
    · intro i _ hi
      fin_cases i
      · change x 0*(1:ℝ[X]).coeff d=0; rw [hasCap_one d (by omega),mul_zero]
      · change x 1*(X:ℝ[X]).coeff d=0; rw [hasCap_X d (by omega),mul_zero]
      · change x 2*S_poly.coeff d=0; rw [hasCap_S d (by omega),mul_zero]
      · change x 3*Q_poly.coeff d=0; rw [hasCap_Q d (by omega),mul_zero]
      · change x 4*(H_drop p).coeff d=0; rw [hasCap_H p d (by omega),mul_zero]
      · change x 5*(T_drop p).coeff d=0; rw [hasCap_T p d hd,mul_zero]
      · exact (hi rfl).elim
      · change x 7*Y.coeff d=0; rw [h7,zero_mul]
    · simp
  let v:Fin 6→ℝ:=fun i=>x (Fin.castLE (by decide) i)
  have hv:∑ i:Fin 6,v i • cVFrame p i=0:=by
    rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc] at hx
    have h7':x (Fin.last 7)=0:=h7
    have h6':x (Fin.last 6).castSucc=0:=h6
    rw [h7',h6',zero_smul,zero_smul,add_zero,add_zero] at hx
    convert hx using 1
    apply Finset.sum_congr rfl
    intro i _
    fin_cases i <;> rfl
  have hzero:=Fintype.linearIndependent_iff.mp (cVFrame_independent p hD) v hv
  intro i
  fin_cases i
  · exact hzero 0
  · exact hzero 1
  · exact hzero 2
  · exact hzero 3
  · exact hzero 4
  · exact hzero 5
  · exact h6
  · exact h7

def acCenteredProj (p:PrefixParams) (M Y:ℝ[X]) : Mat33 :=
  projOfFrame (gramSchmidt8 (acCenteredFrame p M Y))

lemma acCenteredProj_of_subspace (p:PrefixParams) (M Y:ℝ[X])
    (hG:LinearIndependent ℝ (acCenteredFrame p M Y)) {P:Mat33} (hP:P∈Gr8)
    (hS:subspaceOfProj P=Submodule.map polyToE32 (acCenteredSpan p M Y)) :
    P=acCenteredProj p M Y := by
  apply (eq_projOfFrame_gramSchmidt8_of_fixes hP hG _).2
  intro i
  rw [←mem_subspaceOfProj_iff,hS,←acCenteredFrame_span]
  exact Submodule.subset_span ⟨i,rfl⟩

lemma affine_normProj_span (s:Rank32.Shape) (u:Fin 25→ℝ) (t:ℝ) :
    subspaceOfProj (affineSpaceProj t (normProj25 s u))=
      Submodule.map polyToE32 (Submodule.map (bShiftLin t) (Submodule.span ℝ (range (normPolyBasis25 s u)))) := by
  rw [affineSpaceProj_subspace t (normProj25_frame_fixes s u).1,←normProj25_span_basis,
    Submodule.map_span,Submodule.map_span,Submodule.map_span,←Set.range_comp,←Set.range_comp,←Set.range_comp]
  congr 2
  funext i
  change shiftVec32 t (polyToE32 (normPolyBasis25 s u i))=polyToE32 ((normPolyBasis25 s u i).comp (X+C t))
  exact shiftVec32_poly t (hasCap_mono ((wirePolyBasis35_triangular s 0).2.1 i) ((normPolyBasis25_triangular s u i).1))

#print axioms acCenteredFrame_independent
#print axioms affine_normProj_span
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart6

-- Source DropUnion.AActualMeanRepresentation
section PhysicalPart7
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

/-- Exact original mean readback and actual physical N, not merely an existential
terminal representation. -/
theorem aActualMean_repr (u:Fin 25→ℝ)
    (hω:(bCenteredPrefix u).h+aShiftA u-(bCenteredPrefix u).d0≠0)
    (hD:(bCenteredPrefix u).D_guard (aShiftA u) (aShiftB u)≠0) (hD0:(bCenteredPrefix u).D0_drop≠0) :
    let P:=normProj25 .square16 u
    let p:=bCenteredPrefix u
    let M:=M_A_poly p (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u)
    let Y:=(vecPoly32 (acCanonicalBasis .square16 P 7)).comp (X+C (bCenter u))
    let v:=aProjectorMeanRead P
    Y-aTerminal M (aN p (v 0) (v 1) (eplusPoly (v 2) (v 3) (v 4))) (aActualDifference u)∈
      aOld p (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u) := by
  intro P p M Y v
  have hP:aShiftP u∈EPlus_sub := (mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  have hMc:=aM_cap16 p (aShiftA u) (aShiftB u) (aShiftOmega u) hP
  have hd:=actual_norm_pivot_det .square16 u
  have hc:=acProjectorCenter_cross .square16 _ u (acCanonical_cross_lower_diff .square16 .square16 u hd)
  have hp:=acCanonicalPrefix_actual .square16 u
  have hM:aProjectorMVec P=polyToE32 M := by
    unfold aProjectorMVec
    rw [aProjectorFifth_actual _ hω hD,aFifthParamsVec_poly]
    unfold aFifthParamsPoly
    rw [hp];rfl
  have hY:aProjectorYVec P=polyToE32 Y := by unfold aProjectorYVec;rw [hc];rfl
  obtain ⟨mean,hmean,hN,hEq⟩ := aActualTerminal_repr_explicit u
  obtain ⟨q,j,k,l,m,hmeanEq⟩ := (mem_VPlus_iff p mean).mp hmean
  let x:Fin 5→ℝ := ![q,j,k,l,m]
  have hx:aN p (x 0) (x 1) (eplusPoly (x 2) (x 3) (x 4))=mean := by rw [hmeanEq];simp [x,aN,eplusPoly]
  have hRead : v=x := by
    unfold v aProjectorMeanRead aProjectorTermInput
    rw [hM,hY,aTermReadVec_poly _ _ _ (hasCap_mono (by decide) hMc),hp]
    exact aTerminalMeanRead_exact p _ _ _ hP hω hD hD0 x hN (by rw [hx];exact hEq)
  rw [hRead,hx]
  exact hEq

lemma actual_shifted_V_subset (s:Rank32.Shape) (u:Fin 25→ℝ) :
    V_sub (bCenteredPrefix u)≤Submodule.map (bShiftLin (bCenter u))
      (Submodule.span ℝ (range (normPolyBasis25 s u))) := by
  rw [←bCenter_prefix_span,←actual_prefixSpan_common6 s]
  apply Submodule.map_mono
  rw [normPrefixSpan,Submodule.span_le]
  rintro _ ⟨i,_,rfl⟩
  exact Submodule.subset_span ⟨i,rfl⟩

lemma actual_shifted_canonical_member (s:Rank32.Shape) (u:Fin 25→ℝ) (i:Fin 8) :
    polyToE32 ((vecPoly32 (acCanonicalBasis s (normProj25 s u) i)).comp (X+C (bCenter u)))∈
      subspaceOfProj (affineSpaceProj (bCenter u) (normProj25 s u)) := by
  rw [←shiftVec32_poly _ (vecPoly32_cap _),polyToE32_vecPoly32,affineSpaceProj_subspace _ (normProj25_frame_fixes s u).1]
  exact Submodule.mem_map_of_mem (show acCanonicalBasis s (normProj25 s u) i∈subspaceOfProj (normProj25 s u) by
    rw [mem_subspaceOfProj_iff]
    exact pivotReadBasis8_fixes _ (normProj25_frame_fixes s u).1 _)

lemma actual_shifted_M_memA (u:Fin 25→ℝ) :
    M_A_poly (bCenteredPrefix u) (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u)∈
      Submodule.map (bShiftLin (bCenter u)) (Submodule.span ℝ (range (normPolyBasis25 .square16 u))) := by
  let W:=Submodule.map (bShiftLin (bCenter u)) (Submodule.span ℝ (range (normPolyBasis25 .square16 u)))
  have hV:=actual_shifted_V_subset .square16 u
  have hraw:bShiftLin (bCenter u) (normPolyBasis25 .square16 u 6)∈W := Submodule.mem_map_of_mem (Submodule.subset_span ⟨6,rfl⟩)
  have hv:=hV (aShiftFifth_mod_V u)
  have hsub:=Submodule.sub_mem W hraw hv
  change (normPolyBasis25 .square16 u 6).comp (X+C (bCenter u))-
    ((normPolyBasis25 .square16 u 6).comp (X+C (bCenter u))-_)∈W at hsub
  rwa [sub_sub_cancel] at hsub

#print axioms aActualMean_repr
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart7

-- Source DropUnion.XEndExactChart
section PhysicalPart8
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
/-- Original positive closed-half chart, expressed for any nonzero signed X coefficient.
The sign quotient is exact: c²X² is already an old-space term. -/
theorem xEnd_exact_square (c:ℝ) (R:ℝ[X]) (hc:c≠0) :
    (C c*X+R)^2 =
      C (c^2)*S_poly+C 2*(X*(C c*R))+C ((c⁻¹)^2)*(C c*R)^2 := by
  have hinv : (c⁻¹)^2*c^2=1 := by rw [←mul_pow,inv_mul_cancel₀ hc,one_pow]
  have hC : C ((c⁻¹)^2)*C c^2=(1:ℝ[X]) := by rw [←map_pow,←map_mul,hinv,map_one]
  rw [mul_pow]
  unfold S_poly
  calc
    _=C (c^2)*X^2+C 2*(X*(C c*R))+(C ((c⁻¹)^2)*C c^2)*R^2 := by
      rw [hC,map_pow]
      simp only [map_ofNat]; ring
    _=_ := by ring

lemma aXend_nonzero (p:PrefixParams) (hD:p.D0_drop≠0) (a b ω:ℝ) {P:ℝ[X]} (hP:P∈EPlus_sub)
    {G:Fin 7→E32} (hG:LinearIndependent ℝ G)
    (hU:Submodule.span ℝ (Set.range G)=Submodule.map polyToE32 (aOld p a b ω P))
    {q j:ℝ} (hq:q≠0) {F:ℝ[X]} (hF:F∈EPlus_sub) :
    gramAnn G (polyToE32 (X*aN p q j F))≠0 := by
  intro hh
  have h := (polyAnn_eq_iff_mem hG hU (fun R hR=>hasCap_mono (by decide) (aOld_cap16 p a b ω hP hR))
    (hasCap_mono (by decide) (hasCap_mul hasCap_X (aN_cap p q j hF))) (hasCap_zero 32)).mp (by simpa using hh)
  have hn:=aEdge_Xend_no_finite p hD a b ω hP (Submodule.zero_mem EPlus_sub) hF (q:=0) (j:=0) (kH:=j) hq
  apply hn
  have hneg := Submodule.neg_mem _ h
  simpa [aN] using hneg

lemma cXend_nonzero (p:PrefixParams)
    {G:Fin 6→E32} (hG:LinearIndependent ℝ G)
    (hU:Submodule.span ℝ (Set.range G)=Submodule.map polyToE32 (V_sub p))
    {j:ℝ} (hj:j≠0) {F:ℝ[X]} (hF:F∈EPlus_sub) :
    gramAnn G (polyToE32 (X*lowN p j F))≠0 := by
  intro hh
  have h := (polyAnn_eq_iff_mem hG hU (fun R hR=>hasCap_mono (by decide) (mem_V_sub_props p hR).1)
    (hasCap_mono (by decide) (hasCap_mul hasCap_X (lowN_cap8 p j hF))) (hasCap_zero 32)).mp (by simpa using hh)
  have hn:=cEdge_Xend_no_finite p (Submodule.zero_mem EPlus_sub) hF (j:=0) hj
  apply hn
  have hneg := Submodule.neg_mem _ h
  simpa [lowN] using hneg

theorem scale_nonzero_eventually {r:ℕ} {c:ℕ→ℝ} {R:ℕ→Fin r→ℝ} {K:Fin r→ℝ}
    (hK:Tendsto (fun n=>c n • R n) atTop (𝓝 K)) (hne:K≠0) :
    ∀ᶠ n in atTop,c n≠0 := by
  filter_upwards [hK.eventually_ne hne] with n hn
  intro hz
  exact hn (by simp [hz])
theorem positive_tau_tendsto {c:ℕ→ℝ} (hc:∀ᶠ n in atTop,c n≠0)
    (h:Tendsto (fun n=>(c n)⁻¹) atTop (𝓝 0)) :
    (∀ᶠ n in atTop,0<(c n)⁻¹^2) ∧ Tendsto (fun n=>(c n)⁻¹^2) atTop (𝓝 0) := by
  refine ⟨hc.mono fun n hn=>sq_pos_of_ne_zero (inv_ne_zero hn),?_⟩
  simpa using h.pow 2

#print axioms xEnd_exact_square
#print axioms aXend_nonzero
#print axioms cXend_nonzero
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart8

-- Source DropUnion.AForwardHalfFrame
section PhysicalPart9
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

def aChartFifth (z:Fin 8→ℝ) (f:Fin 6→ℝ) := aFifthParamsPoly z f
def aChartMean (p:PrefixParams) (m:Fin 5→ℝ) := aN p (m 0) (m 1) (eplusPoly (m 2) (m 3) (m 4))
def aChartK (p:PrefixParams) (k:Fin 4→ℝ) := aN p (k 0) (k 1) (eplusPoly (k 2) (k 3) 0)
def aChartY (z:Fin 8→ℝ) (f:Fin 6→ℝ) (m:Fin 5→ℝ) (τ:ℝ) (k:Fin 4→ℝ) : ℝ[X] :=
  let p:=prefixCoords z
  (aChartFifth z f+aChartMean p m)^2-C 2*(X*aChartK p k)-C τ*(aChartK p k)^2

/-- Forward chart in the actual original polynomial coordinates, followed by
the true subspace translation which restores the centering coordinate. -/
def aHalfForward (w:ACompleteCoordComponents) : Mat33 :=
  affineSpaceProj (-w.1)
    (acCenteredProj (prefixCoords w.2.1) (aChartFifth w.2.1 w.2.2.1)
      (aChartY w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2))

lemma aChartFifth_top (z:Fin 8→ℝ) (f:Fin 6→ℝ) :
    HasCap 16 (aChartFifth z f) ∧ (aChartFifth z f).coeff 16=1 :=
  ⟨aM_cap16 _ _ _ _ ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩),
    aM16 _ _ _ _ ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩)⟩

lemma aChartY_top (z:Fin 8→ℝ) (f:Fin 6→ℝ) (m:Fin 5→ℝ) (τ:ℝ) (k:Fin 4→ℝ) :
    HasCap 32 (aChartY z f m τ k) ∧ (aChartY z f m τ k).coeff 32=1 := by
  let p:=prefixCoords z
  let M:=aChartFifth z f
  let U:=aChartMean p m
  let K:=aChartK p k
  obtain ⟨hM,hm⟩:=aChartFifth_top z f
  have hU:HasCap 12 U:=aN_cap _ _ _ ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩)
  have hK:HasCap 12 K:=aN_cap _ _ _ ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩)
  have hcap:HasCap 16 (M+U):=hasCap_add hM (hasCap_mono (by decide) hU)
  have h16:(M+U).coeff 16=1:=by rw [coeff_add,hm,hU 16 (by decide),add_zero]
  have hX:HasCap 13 (X*K):=hasCap_mul hasCap_X hK
  have hsq:HasCap 24 (K^2):=by rw [pow_two];exact hasCap_mul hK hK
  change HasCap 32 ((M+U)^2-C 2*(X*K)-C τ*K^2) ∧
    ((M+U)^2-C 2*(X*K)-C τ*K^2).coeff 32=1
  refine ⟨?_,?_⟩
  · rw [pow_two]
    exact hasCap_sub (hasCap_sub (hasCap_mul hcap hcap) (hasCap_mono (by decide) (hasCap_C_mul _ hX)))
      (hasCap_mono (by decide) (hasCap_C_mul _ hsq))
  · rw [coeff_sub,coeff_sub,coeff_C_mul,coeff_C_mul,hX 32 (by decide),hsq 32 (by decide),
      mul_zero,mul_zero,sub_zero,sub_zero,pow_two,show (32:ℕ)=16+16 by decide,coeff_top_mul hcap hcap,h16,mul_one]

lemma aActualN_equals_Xcomp (u:Fin 25→ℝ) :
    let p:=bCenteredPrefix u
    let x:=aActualNCoords u
    let c:=x 4
    aActualDifference u=C c*X+aChartK p (fun i=>x (aAxisOther false i)) := by
  intro p x c
  rw [←aActualNCoords_exact u]
  unfold aChartK aN eplusPoly aAxisOther
  simp
  ring

lemma aChart_actual_Y_diff (u:Fin 25→ℝ)
    (hω:(bCenteredPrefix u).h+aShiftA u-(bCenteredPrefix u).d0≠0)
    (hD:(bCenteredPrefix u).D_guard (aShiftA u) (aShiftB u)≠0) (hD0:(bCenteredPrefix u).D0_drop≠0)
    (hc:aActualNCoords u 4≠0) :
    let P:=normProj25 .square16 u
    let p:=bCenteredPrefix u
    let z:=acProjectorPrefixCoords .square16 P
    let f:=aProjectorFifthRead P
    let v:=aProjectorMeanRead P
    let x:=aActualNCoords u
    let k:=x 4 • (fun i=>x (aAxisOther false i))
    (vecPoly32 (acCanonicalBasis .square16 P 7)).comp (X+C (bCenter u))-
      aChartY z f v ((x 4)⁻¹^2) k ∈aOld p (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u) := by
  intro P p z f v x k
  let M:=M_A_poly p (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u)
  let R:=aChartK p (fun i=>x (aAxisOther false i))
  let c:=x 4
  have hp:=acCanonicalPrefix_actual .square16 u
  have hf:=aProjectorFifth_actual u hω hD
  have hM:aChartFifth z f=M := by unfold z f aChartFifth aFifthParamsPoly M;rw [hf,hp];rfl
  have hK:aChartK p k=C c*R := by
    dsimp only [k,R,c]
    unfold aChartK aN eplusPoly
    simp only [Pi.smul_apply,smul_eq_mul,map_mul,map_zero,zero_mul,add_zero]
    ring
  have hsq:aActualDifference u^2=C (c^2)*S_poly+C 2*(X*aChartK p k)+C ((c⁻¹)^2)*(aChartK p k)^2 := by
    rw [aActualN_equals_Xcomp,hK]
    exact xEnd_exact_square c R hc
  have hY:=aActualMean_repr u hω hD hD0
  dsimp only at hY
  have he:aChartY z f v ((x 4)⁻¹^2) k =
      aTerminal M (aChartMean p v) (aActualDifference u)+C (c^2)*S_poly := by
    unfold aChartY
    rw [hM]
    change (M+aChartMean (prefixCoords z) v)^2-C 2*(X*aChartK (prefixCoords z) k)-
      C ((c⁻¹)^2)*(aChartK (prefixCoords z) k)^2=_
    have hp':prefixCoords z=p:=hp
    rw [hp',aTerminal,hsq]
    ring
  rw [he]
  have hs:C (c^2)*S_poly∈aOld p (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u) := by
    rw [←poly_smul]
    exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2,rfl⟩))
  convert Submodule.sub_mem _ hY hs using 1
  unfold aChartMean M v P p;ring

#print axioms aChartY_top
#print axioms aChart_actual_Y_diff
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart9
