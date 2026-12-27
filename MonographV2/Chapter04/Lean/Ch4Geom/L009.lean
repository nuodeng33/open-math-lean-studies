import Ch4Geom.L008
import Ch4Geom.M017
import Ch4Geom.M049
import Ch4Geom.M046
import Ch4Geom.M038

-- Source ActualAFiniteQuarticReadout
section PhysicalPart1
namespace MultiplicationBudget.DropUnion
open Set Polynomial
open scoped Matrix
noncomputable section

def aFiniteQuarticBasis (p:PrefixParams) : Fin 4→ℝ[X] :=
  ![H_drop p,Q_poly,S_poly,X]

def aFiniteQuarticColumns (p:PrefixParams) (a b:ℝ) : Fin 4→E32 :=
  fun i=>gramAnn (cVFrame p) (polyToE32 (monicQuartic a b * aFiniteQuarticBasis p i))

lemma aFiniteQuarticBasis_sum (p:PrefixParams) (x:Fin 4→ℝ) :
    (∑ i:Fin 4,x i • aFiniteQuarticBasis p i)=
      C (x 0)*H_drop p+eplusPoly (x 1) (x 2) (x 3) := by
  simp [aFiniteQuarticBasis,Fin.sum_univ_succ,poly_smul,eplusPoly]
  ring

lemma aFiniteQuarticColumns_sum (p:PrefixParams) (a b:ℝ) (x:Fin 4→ℝ) :
    edgeCompVec (aFiniteQuarticColumns p a b) x=
      gramAnn (cVFrame p) (polyToE32 (monicQuartic a b*
        (C (x 0)*H_drop p+eplusPoly (x 1) (x 2) (x 3)))) := by
  rw [←aFiniteQuarticBasis_sum]
  unfold edgeCompVec aFiniteQuarticColumns
  rw [Finset.mul_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show monicQuartic a b*(x i • aFiniteQuarticBasis p i)=
    x i • (monicQuartic a b*aFiniteQuarticBasis p i) by rw [poly_smul,poly_smul];ring,map_smul,map_smul]

/-- Actual quartic directions modulo the original degree-12 prefix are
linearly independent. The only guard is the original A finite guard. -/
theorem aFiniteQuarticColumns_independent (p:PrefixParams) (a b:ℝ)
    (hω:p.h+a-p.d0≠0) (hD:p.D_guard a b≠0) (hD0:p.D0_drop≠0) :
    LinearIndependent ℝ (aFiniteQuarticColumns p a b) := by
  rw [Fintype.linearIndependent_iff]
  intro x hx
  change edgeCompVec (aFiniteQuarticColumns p a b) x=0 at hx
  rw [aFiniteQuarticColumns_sum] at hx
  have h:= (gramAnn_ker_iff (cVFrame_independent p hD0) _).mp hx
  rw [cVFrame_span] at h
  obtain ⟨Y,hY,hy⟩:=Submodule.mem_map.mp h
  have hcap:HasCap 12 (monicQuartic a b*
      (C (x 0)*H_drop p+eplusPoly (x 1) (x 2) (x 3))) :=
    hasCap_mul (hasCap_monicQuartic a b)
      (hasCap_add (hasCap_C_mul _ (hasCap_H p))
        (hasCap_mono (by decide) (hasCap_eplus _ _ _)))
  have heq:Y=monicQuartic a b*(C (x 0)*H_drop p+eplusPoly (x 1) (x 2) (x 3)) := by
    have h' := congrArg vecPoly32 hy
    rw [vecPoly32_polyToE32 (hasCap_mono (by decide) ((mem_V_sub_props p hY).1)),
      vecPoly32_polyToE32 (hasCap_mono (by decide) hcap)] at h'
    exact h'
  rw [heq] at hY
  have hE:eplusPoly (x 1) (x 2) (x 3)∈EPlus_sub:=(mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  obtain ⟨hx0,hE0⟩:=aQuartic_factor_unique p hω hD hE hY
  have hx1:=congrArg (fun Z:ℝ[X]=>Z.coeff 4) hE0
  have hx2:=congrArg (fun Z:ℝ[X]=>Z.coeff 2) hE0
  have hx3:=congrArg (fun Z:ℝ[X]=>Z.coeff 1) hE0
  norm_num [eplusPoly,Q_poly,S_poly,coeff_C_mul] at hx1 hx2 hx3
  intro i
  fin_cases i
  · exact hx0
  · exact hx1
  · exact hx2
  · exact hx3

/-- Read the four coefficients of the actual residual in the quartic
columns, after the explicit raw high/low reconstruction. -/
theorem aFiniteQuartic_readout
    (p:PrefixParams) (a b ω q j k l m pQ pS pX:ℝ) {R:ℝ[X]}
    (hω:p.h+a-p.d0≠0) (hD:p.D_guard a b≠0) (hD0:p.D0_drop≠0)
    (hR:(aN p q j (eplusPoly k l m))^2-R∈aOld p a b ω (eplusPoly pQ pS pX)) :
    let L:=C q*T_drop p+C j*H_drop p
    let E₀:=eplusPoly 0 (l-k*a) (m-k*b)
    let M:=M_A_poly p a b ω (eplusPoly pQ pS pX)
    let Z:=R-L^2-C ((R-L^2).coeff 16)*M
    let Y:=Z-2*L*E₀-E₀^2
    let F:=aFiniteQuarticColumns p a b
    edgeLeftInverse F *ᵥ (gramAnn (cVFrame p) (polyToE32 Y))=
      ![2*k*(j-q*ω),k^2-2*k*q*pQ,2*k*(l-k*a-q*pS)+k^2*a,
        2*k*(m-k*b-q*pX)+k^2*b] := by
  intro L E₀ M Z Y F
  let c:Fin 4→ℝ:=![2*k*(j-q*ω),k^2-2*k*q*pQ,2*k*(l-k*a-q*pS)+k^2*a,
        2*k*(m-k*b-q*pX)+k^2*b]
  have hP:eplusPoly pQ pS pX∈EPlus_sub:=(mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  have hS:=aFinite_square_quotient_split p a b ω q j k l m hP hR
  have hEq:Y-monicQuartic a b*(C (c 0)*H_drop p+eplusPoly (c 1) (c 2) (c 3))∈V_sub p:=by
    have hAlg:C (2*k*(j-q*ω))*H_drop p+C (2*k)*(E₀-C q*eplusPoly pQ pS pX)+
      C (k^2)*monicQuartic a b=C (c 0)*H_drop p+eplusPoly (c 1) (c 2) (c 3):=by
      unfold c E₀ eplusPoly monicQuartic
      simp
      ring
    change Z-(2*L*E₀+E₀^2+monicQuartic a b*(C (2*k*(j-q*ω))*H_drop p+
      C (2*k)*(E₀-C q*eplusPoly pQ pS pX)+C (k^2)*monicQuartic a b))∈V_sub p at hS
    rw [hAlg] at hS
    convert hS using 1
    unfold Y
    ring
  have hm:polyToE32 (Y-monicQuartic a b*(C (c 0)*H_drop p+
      eplusPoly (c 1) (c 2) (c 3)))∈Submodule.span ℝ (Set.range (cVFrame p)):=by
    rw [cVFrame_span]
    exact Submodule.mem_map.mpr ⟨_,hEq,rfl⟩
  have h0:gramAnn (cVFrame p) (polyToE32 (Y-monicQuartic a b*
      (C (c 0)*H_drop p+eplusPoly (c 1) (c 2) (c 3))))=0:=
    (gramAnn_ker_iff (cVFrame_independent p hD0) _).mpr hm
  rw [map_sub,map_sub,sub_eq_zero] at h0
  rw [h0,←aFiniteQuarticColumns_sum]
  exact edgeLeftInverse_exact (aFiniteQuarticColumns_independent p a b hω hD hD0) c

/-- No singular division at retained points: a single sum-of-squares
denominator reads the last raw quartic coefficient, including points with
j=qω but outside the exact original collision locus. -/
theorem aFinite_k_readout (a b ω q j k l m pQ pS pX:ℝ)
    (hRet:¬(j=q*ω ∧ ∃ t:ℝ,eplusPoly k l m=C q*eplusPoly pQ pS pX+C t*monicQuartic a b)) :
    let α:=j-q*ω
    let β:=l-k*a-q*pS+a*q*pQ
    let γ:=m-k*b-q*pX+b*q*pQ
    let c:Fin 4→ℝ:=![2*k*(j-q*ω),k^2-2*k*q*pQ,2*k*(l-k*a-q*pS)+k^2*a,
        2*k*(m-k*b-q*pX)+k^2*b]
    0<α^2+β^2+γ^2 ∧
      (α*c 0+β*(c 2-a*c 1)+γ*(c 3-b*c 1))/(2*(α^2+β^2+γ^2))=k := by
  intro α β γ c
  have hpos:0<α^2+β^2+γ^2:=by
    by_contra! h
    have ha:α=0:=by nlinarith [sq_nonneg β,sq_nonneg γ]
    have hb:β=0:=by nlinarith [sq_nonneg α,sq_nonneg γ]
    have hc:γ=0:=by nlinarith [sq_nonneg α,sq_nonneg β]
    apply hRet
    refine ⟨sub_eq_zero.mp ha,k-q*pQ,?_⟩
    have hl:l=q*pS+(k-q*pQ)*a:=by dsimp [β] at hb; nlinarith
    have hm:m=q*pX+(k-q*pQ)*b:=by dsimp [γ] at hc; nlinarith
    rw [hl,hm]
    unfold eplusPoly monicQuartic
    simp only [map_mul,map_add,map_sub]
    ring
  refine ⟨hpos,?_⟩
  rw [div_eq_iff (by positivity : 2*(α^2+β^2+γ^2)≠0)]
  dsimp [α,β,γ,c]
  ring

#print axioms aFiniteQuartic_readout
#print axioms aFinite_k_readout
end
end MultiplicationBudget.DropUnion

end PhysicalPart1

-- Source ActualAFiniteNRead
section PhysicalPart2
namespace MultiplicationBudget.DropUnion
open Set Polynomial
open scoped Matrix
noncomputable section

/-- Explicit inverse of the finite retained original A terminal square
quotient, with q positive. No chart-dependent choice function. -/
def aFiniteNRead (p:PrefixParams) (a b ω pQ pS pX:ℝ) (R:ℝ[X]) : Fin 5→ℝ :=
  let q:=Real.sqrt (R.coeff 24)
  let j:=(R-(C q*T_drop p)^2).coeff 20/(2*q)
  let L:=C q*T_drop p+C j*H_drop p
  let M:=M_A_poly p a b ω (eplusPoly pQ pS pX)
  let Z:=R-L^2-C ((R-L^2).coeff 16)*M
  let s:=Z.coeff 14/(2*q)
  let x:=(Z.coeff 13/2-s*L.coeff 11)/q
  let E₀:=eplusPoly 0 s x
  let c:=edgeLeftInverse (aFiniteQuarticColumns p a b) *ᵥ
    (gramAnn (cVFrame p) (polyToE32 (Z-2*L*E₀-E₀^2)))
  let α:=j-q*ω
  let β:=s-q*pS+a*q*pQ
  let γ:=x-q*pX+b*q*pQ
  let k:=(α*c 0+β*(c 2-a*c 1)+γ*(c 3-b*c 1))/(2*(α^2+β^2+γ^2))
  ![q,j,k,s+k*a,x+k*b]

theorem aFiniteNRead_exact
    (p:PrefixParams) (a b ω q j k l m pQ pS pX:ℝ) {R:ℝ[X]}
    (hω:p.h+a-p.d0≠0) (hD:p.D_guard a b≠0) (hD0:p.D0_drop≠0)
    (hq:0<q)
    (hRet:¬(j=q*ω ∧ ∃ t:ℝ,eplusPoly k l m=C q*eplusPoly pQ pS pX+C t*monicQuartic a b))
    (hR:(aN p q j (eplusPoly k l m))^2-R∈aOld p a b ω (eplusPoly pQ pS pX)) :
    aFiniteNRead p a b ω pQ pS pX R=![q,j,k,l,m] := by
  have hP:eplusPoly pQ pS pX∈EPlus_sub:=(mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  obtain ⟨hqread,hjread⟩:=aFinite_high_readout p a b ω q j k l m hP hR hq
  let L:=C q*T_drop p+C j*H_drop p
  let M:=M_A_poly p a b ω (eplusPoly pQ pS pX)
  let Z:=R-L^2-C ((R-L^2).coeff 16)*M
  obtain ⟨hs,hx⟩:=aFinite_transverse_low_readout p a b ω q j k l m hP hR
  have hsread:Z.coeff 14/(2*q)=l-k*a:=by
    rw [hs,div_eq_iff (by positivity)]
    ring
  have hxread:(Z.coeff 13/2-(l-k*a)*L.coeff 11)/q=m-k*b:=by
    rw [hx,div_eq_iff hq.ne']
    ring
  have hcread:=aFiniteQuartic_readout p a b ω q j k l m pQ pS pX hω hD hD0 hR
  have hkread:=(aFinite_k_readout a b ω q j k l m pQ pS pX hRet).2
  unfold aFiniteNRead
  dsimp only
  rw [hqread,hjread]
  rw [show (R-L^2-C ((R-L^2).coeff 16)*M)=Z from rfl,hsread,hxread]
  rw [hcread,hkread]
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · simp
  · simp

/-- The square quotient representative computed from the actual projector
differs from the original raw D² by exactly an element of aOld. -/
theorem aFiniteActual_representative (u:Fin 25→ℝ)
    (hω:(bCenteredPrefix u).h+aShiftA u-(bCenteredPrefix u).d0≠0)
    (hD:(bCenteredPrefix u).D_guard (aShiftA u) (aShiftB u)≠0)
    (hD0:(bCenteredPrefix u).D0_drop≠0) :
    (aActualDifference u)^2-vecPoly32 (aProjectorSquareQuotient (normProj25 .square16 u))
      ∈aOld (bCenteredPrefix u) (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u) := by
  let p:=bCenteredPrefix u
  let G:=aUFrame p (M_A_poly p (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u))
  let D:ℝ[X]:=(aActualDifference u)^2
  let x:=polyToE32 D
  have hcap:HasCap 32 D:=by
    unfold D
    rw [←aActualNCoords_exact u,pow_two]
    apply hasCap_mono (by decide : 24≤32)
    exact hasCap_mul
      (aN_cap _ _ _ ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩))
      (aN_cap _ _ _ ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩))
  have hform : gramAnn G x=x-coeffColumns G *ᵥ ((coeffGram G)⁻¹ *ᵥ ((coeffColumns G)ᵀ *ᵥ x)) := by
    change ((1-coeffColumns G*(coeffGram G)⁻¹*(coeffColumns G)ᵀ : Matrix _ _ ℝ) *ᵥ x)=_
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec]
  have hsub:x-gramAnn G x∈Submodule.span ℝ (Set.range G):=by
    rw [hform,sub_sub_cancel,coeffColumns_mulVec]
    exact Submodule.sum_mem _ fun j _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  have hP:aShiftP u∈EPlus_sub:=(mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  rw [show Submodule.span ℝ (Set.range G)=Submodule.map polyToE32
      (aOld p (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u)) from
      aUFrame_span _ _ _ _ _] at hsub
  obtain ⟨W,hW,hw⟩:=Submodule.mem_map.mp hsub
  have he:=congrArg vecPoly32 hw
  rw [vecPoly32_polyToE32 (hasCap_mono (by decide) (aOld_cap16 _ _ _ _ hP hW)),
    vecPoly32_sub] at he
  change W=vecPoly32 (polyToE32 D)-vecPoly32 (gramAnn G x) at he
  rw [vecPoly32_polyToE32 hcap] at he
  have hread:=aProjectorSquareQuotient_explicit u hω hD hD0
  change aProjectorSquareQuotient (normProj25 .square16 u)=gramAnn G x at hread
  rw [hread,←he]
  exact hW

/-- Actual finite projector N readout on the original positive retained
locus. The hypothesis is exactly the original q-positive noncollision
guard from ActualARetainedGuardTransport. -/
theorem aFiniteActual_N_read (u:Fin 25→ℝ)
    (hω:(bCenteredPrefix u).h+aShiftA u-(bCenteredPrefix u).d0≠0)
    (hD:(bCenteredPrefix u).D_guard (aShiftA u) (aShiftB u)≠0)
    (hD0:(bCenteredPrefix u).D0_drop≠0)
    (hq:0<aActualNCoords u 0)
    (hRet:¬(aActualNCoords u 1=aActualNCoords u 0*aShiftOmega u ∧
      ∃ r:ℝ,eplusPoly (aActualNCoords u 2) (aActualNCoords u 3) (aActualNCoords u 4)=
      C (aActualNCoords u 0)*aShiftP u+C r*monicQuartic (aShiftA u) (aShiftB u))) :
    aFiniteNRead (bCenteredPrefix u) (aShiftA u) (aShiftB u) (aShiftOmega u)
      (aShiftPQ u) (aShiftPS u) (aShiftPX u)
      (vecPoly32 (aProjectorSquareQuotient (normProj25 .square16 u)))=aActualNCoords u := by
  let x:=aActualNCoords u
  have hR:=aFiniteActual_representative u hω hD hD0
  rw [←aActualNCoords_exact u] at hR
  change (aN (bCenteredPrefix u) (x 0) (x 1) (eplusPoly (x 2) (x 3) (x 4)))^2-
    vecPoly32 (aProjectorSquareQuotient (normProj25 .square16 u))∈
      aOld (bCenteredPrefix u) (aShiftA u) (aShiftB u) (aShiftOmega u)
        (eplusPoly (aShiftPQ u) (aShiftPS u) (aShiftPX u)) at hR
  rw [aFiniteNRead_exact _ _ _ _ _ _ _ _ _ _ _ _ hω hD hD0 hq hRet hR]
  funext i;fin_cases i <;> rfl

#print axioms aFiniteNRead_exact
#print axioms aFiniteActual_representative
#print axioms aFiniteActual_N_read
end
end MultiplicationBudget.DropUnion

end PhysicalPart2

-- Source ActualAFiniteNVec
section PhysicalPart3
namespace MultiplicationBudget.DropUnion
open Set Polynomial
open scoped Matrix
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 2000000

abbrev AFiniteVecInput := (Fin 8→ℝ)×(Fin 6→ℝ)×E32

/-- Actual finite inverse in fixed finite vector coordinates, so the
continuity proof can use the genuine real topology instead of a topology
on formal polynomials. Each stage is the already verified raw readout. -/
def aFiniteVq (w:AFiniteVecInput) : ℝ:=Real.sqrt (w.2.2 24)
def aFiniteVj (w:AFiniteVecInput) : ℝ:=
  let X:=aFiniteVq w • centeredTVec w.1
  (w.2.2-vecProd32 X X) 20/(2*aFiniteVq w)
def aFiniteVL (w:AFiniteVecInput) : E32:=
  aFiniteVq w • centeredTVec w.1+aFiniteVj w • centeredHVec w.1
def aFiniteVZ₀ (w:AFiniteVecInput) : E32:=
  w.2.2-vecProd32 (aFiniteVL w) (aFiniteVL w)
def aFiniteVZ (w:AFiniteVecInput) : E32:=
  aFiniteVZ₀ w-(aFiniteVZ₀ w 16) • aFifthParamsVec w.1 w.2.1
def aFiniteVs (w:AFiniteVecInput) : ℝ:=aFiniteVZ w 14/(2*aFiniteVq w)
def aFiniteVx (w:AFiniteVecInput) : ℝ:=
  (aFiniteVZ w 13/2-aFiniteVs w*aFiniteVL w 11)/aFiniteVq w
def aFiniteVE₀ (w:AFiniteVecInput) : E32:=
  aFiniteVs w • polyToE32 S_poly+aFiniteVx w • polyToE32 X
def aFiniteVY (w:AFiniteVecInput) : E32:=
  aFiniteVZ w-(2:ℝ) • vecProd32 (aFiniteVL w) (aFiniteVE₀ w)-
    vecProd32 (aFiniteVE₀ w) (aFiniteVE₀ w)
def aFiniteVc (w:AFiniteVecInput) : Fin 4→ℝ:=
  edgeLeftInverse (aFiniteQuarticColumns (prefixCoords w.1) (w.2.1 0) (w.2.1 1)) *ᵥ
    gramAnn (cVFrame (prefixCoords w.1)) (aFiniteVY w)
def aFiniteVα (w:AFiniteVecInput) : ℝ:=aFiniteVj w-aFiniteVq w*w.2.1 2
def aFiniteVβ (w:AFiniteVecInput) : ℝ:=aFiniteVs w-aFiniteVq w*w.2.1 4+
    w.2.1 0*aFiniteVq w*w.2.1 3
def aFiniteVγ (w:AFiniteVecInput) : ℝ:=aFiniteVx w-aFiniteVq w*w.2.1 5+
    w.2.1 1*aFiniteVq w*w.2.1 3
def aFiniteVden (w:AFiniteVecInput) : ℝ:=
  (aFiniteVα w)^2+(aFiniteVβ w)^2+(aFiniteVγ w)^2
def aFiniteVk (w:AFiniteVecInput) : ℝ:=
  (aFiniteVα w*aFiniteVc w 0+
    aFiniteVβ w*(aFiniteVc w 2-w.2.1 0*aFiniteVc w 1)+
    aFiniteVγ w*(aFiniteVc w 3-w.2.1 1*aFiniteVc w 1))/(2*aFiniteVden w)
def aFiniteVRead (w:AFiniteVecInput) : Fin 5→ℝ:=
  ![aFiniteVq w,aFiniteVj w,aFiniteVk w,
    aFiniteVs w+aFiniteVk w*w.2.1 0,aFiniteVx w+aFiniteVk w*w.2.1 1]

/-- All finite-vector stages equal the exact polynomial readout; no
numerical or truncation approximation is made. -/
theorem aFiniteVRead_poly (w:AFiniteVecInput) :
    let p:=prefixCoords w.1
    let f:=w.2.1
    let R:=vecPoly32 w.2.2
    let q:=Real.sqrt (R.coeff 24)
    let j:=(R-(C q*T_drop p)^2).coeff 20/(2*q)
    let L:=C q*T_drop p+C j*H_drop p
    let M:=M_A_poly p (f 0) (f 1) (f 2) (eplusPoly (f 3) (f 4) (f 5))
    let Z:=R-L^2-C ((R-L^2).coeff 16)*M
    aFiniteVq w=q ∧ aFiniteVj w=j ∧
    aFiniteVs w=Z.coeff 14/(2*q) ∧
    aFiniteVx w=(Z.coeff 13/2-(Z.coeff 14/(2*q))*L.coeff 11)/q ∧
    aFiniteVRead w=aFiniteNRead p (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) R := by
  intro p f R q j L M Z
  let s:=Z.coeff 14/(2*q)
  let x:=(Z.coeff 13/2-s*L.coeff 11)/q
  let E₀:=eplusPoly 0 s x
  have hq:aFiniteVq w=q:=by
    unfold aFiniteVq q R
    exact congrArg Real.sqrt (vecPoly32_coeff w.2.2 (24:Fin 33)).symm
  have hLq:aFiniteVq w • centeredTVec w.1=polyToE32 (C q*T_drop p):=by
    rw [hq,←Polynomial.smul_eq_C_mul,map_smul]
    rfl
  have hLqcap:HasCap 32 (C q*T_drop p):=
    hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_T p))
  have hj:aFiniteVj w=j:=by
    unfold aFiniteVj j
    dsimp only
    rw [hLq,vecProd32_poly _ _ hLqcap hLqcap,hq,←pow_two]
    rw [←polyToE32_vecPoly32 w.2.2,←map_sub]
    rfl
  have hL:aFiniteVL w=polyToE32 L:=by
    unfold aFiniteVL L
    rw [hLq,hj,map_add]
    congr 1
    rw [←Polynomial.smul_eq_C_mul,map_smul]
    rfl
  have hLcap:HasCap 32 L:=hasCap_mono (by decide)
    (hasCap_add (hasCap_C_mul q (hasCap_T p))
      (hasCap_mono (by decide) (hasCap_C_mul j (hasCap_H p))))
  have hZ₀:aFiniteVZ₀ w=polyToE32 (R-L^2):=by
    unfold aFiniteVZ₀
    rw [hL,vecProd32_poly _ _ hLcap hLcap,←pow_two,←polyToE32_vecPoly32 w.2.2,←map_sub]
  have hM:aFifthParamsVec w.1 f=polyToE32 M:=by rw [aFifthParamsVec_poly];rfl
  have hZ:aFiniteVZ w=polyToE32 Z:=by
    unfold aFiniteVZ
    rw [hZ₀,hM]
    change polyToE32 (R-L^2)-(R-L^2).coeff 16 • polyToE32 M=polyToE32 Z
    rw [←map_smul,←map_sub,Polynomial.smul_eq_C_mul]
  have hs:aFiniteVs w=s:=by unfold aFiniteVs s;rw [hZ,hq];rfl
  have hx:aFiniteVx w=x:=by unfold aFiniteVx x;rw [hZ,hs,hL,hq];rfl
  have hE:aFiniteVE₀ w=polyToE32 E₀:=by
    unfold aFiniteVE₀ E₀ eplusPoly
    rw [hs,hx,map_zero,zero_mul,zero_add,map_add,←Polynomial.smul_eq_C_mul,←Polynomial.smul_eq_C_mul,
      map_smul,map_smul]
  have hEcap:HasCap 32 E₀:=hasCap_mono (by decide) (hasCap_eplus 0 s x)
  have hY:aFiniteVY w=polyToE32 (Z-2*L*E₀-E₀^2):=by
    unfold aFiniteVY
    rw [hZ,hL,hE,vecProd32_poly _ _ hLcap hEcap,vecProd32_poly _ _ hEcap hEcap,
      ←pow_two,←map_smul,←map_sub,←map_sub]
    congr 1
    rw [Polynomial.smul_eq_C_mul,map_ofNat]
    ring
  have hc:aFiniteVc w=edgeLeftInverse (aFiniteQuarticColumns p (f 0) (f 1)) *ᵥ
      gramAnn (cVFrame p) (polyToE32 (Z-2*L*E₀-E₀^2)):=by
    unfold aFiniteVc
    rw [hY]
  refine ⟨hq,hj,hs,hx,?_⟩
  unfold aFiniteVRead aFiniteVk aFiniteVden aFiniteVα aFiniteVβ aFiniteVγ
  rw [hq,hj,hs,hx,hc]
  rfl

def aFiniteProjectorInput (P:Mat33) : AFiniteVecInput :=
  (acProjectorPrefixCoords .square16 P,aProjectorFifthRead P,aProjectorSquareQuotient P)

def aFiniteProjectorNRead (P:Mat33) : Fin 5→ℝ :=
  aFiniteVRead (aFiniteProjectorInput P)

/-- The finite vector inverse consumes the *actual* original projector
at a real positive retained normalized A point. -/
theorem aFiniteProjectorNRead_exact (u:Fin 25→ℝ)
    (hω:(bCenteredPrefix u).h+aShiftA u-(bCenteredPrefix u).d0≠0)
    (hD:(bCenteredPrefix u).D_guard (aShiftA u) (aShiftB u)≠0)
    (hD0:(bCenteredPrefix u).D0_drop≠0) (hq:0<aActualNCoords u 0)
    (hRet:¬(aActualNCoords u 1=aActualNCoords u 0*aShiftOmega u ∧
      ∃ r:ℝ,eplusPoly (aActualNCoords u 2) (aActualNCoords u 3) (aActualNCoords u 4)=
      C (aActualNCoords u 0)*aShiftP u+C r*monicQuartic (aShiftA u) (aShiftB u))) :
    aFiniteProjectorNRead (normProj25 .square16 u)=aActualNCoords u := by
  unfold aFiniteProjectorNRead
  rw [(aFiniteVRead_poly (aFiniteProjectorInput (normProj25 .square16 u))).2.2.2.2]
  unfold aFiniteProjectorInput
  dsimp only
  rw [acCanonicalPrefix_actual .square16 u,aProjectorFifth_actual u hω hD]
  exact aFiniteActual_N_read u hω hD hD0 hq hRet

#print axioms aFiniteVRead_poly
#print axioms aFiniteProjectorNRead_exact
end
end MultiplicationBudget.DropUnion

end PhysicalPart3

-- Source ActualAFiniteVPrelimContinuous
section PhysicalPart4
namespace MultiplicationBudget.DropUnion
open Set Polynomial Filter Topology
open scoped Matrix
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 700000

private theorem aFiniteVecProd_contAt {w:AFiniteVecInput} {U V:AFiniteVecInput→E32}
    (hU:ContinuousAt U w) (hV:ContinuousAt V w) : ContinuousAt (fun t=>vecProd32 (U t) (V t)) w:=by
  change ContinuousAt ((fun z:E32×E32=>vecProd32 z.1 z.2) ∘ (fun t:AFiniteVecInput=>(U t,V t))) w
  exact ContinuousAt.comp (f:=fun t:AFiniteVecInput=>(U t,V t))
    (g:=fun z:E32×E32=>vecProd32 z.1 z.2) continuous_vecProd32.continuousAt (hU.prodMk hV)

private theorem aFiniteCoeff_contAt {w:AFiniteVecInput} (i:Fin 33) {F:AFiniteVecInput→E32}
    (hF:ContinuousAt F w) : ContinuousAt (fun t=>F t i) w:=
  ContinuousAt.comp (f:=F) (g:=fun z:E32=>z i) (continuous_apply i).continuousAt hF

private theorem aFiniteFifthCoeff_contAt (w:AFiniteVecInput) (i:Fin 6):
    ContinuousAt (fun t:AFiniteVecInput=>t.2.1 i) w:=
  ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).continuousAt

theorem aFiniteVq_continuous : Continuous aFiniteVq:=by
  unfold aFiniteVq
  exact Real.continuous_sqrt.comp ((continuous_apply 24).comp (continuous_snd.comp continuous_snd))

private theorem aFiniteVq2_contAt (w:AFiniteVecInput):
    ContinuousAt (fun t:AFiniteVecInput=>(2:ℝ)*aFiniteVq t) w:=
  continuousAt_const.mul aFiniteVq_continuous.continuousAt

theorem aFiniteVj_contAt (w:AFiniteVecInput) (hq:0<aFiniteVq w):
    ContinuousAt aFiniteVj w:=by
  have cT:ContinuousAt (fun t:AFiniteVecInput=>centeredTVec t.1) w:=
    (continuous_centeredTVec.comp continuous_fst).continuousAt
  have cq:ContinuousAt aFiniteVq w:=aFiniteVq_continuous.continuousAt
  have cLq:ContinuousAt (fun t:AFiniteVecInput=>aFiniteVq t • centeredTVec t.1) w:=cq.smul cT
  have cQsq:=aFiniteVecProd_contAt cLq cLq
  have cr:ContinuousAt (fun t:AFiniteVecInput=>t.2.2) w:=(continuous_snd.comp continuous_snd).continuousAt
  have hQ:(2:ℝ)*aFiniteVq w≠0:=by positivity
  unfold aFiniteVj
  dsimp only
  exact (aFiniteCoeff_contAt 20 (cr.sub cQsq)).div (aFiniteVq2_contAt w) hQ

theorem aFiniteVL_contAt (w:AFiniteVecInput) (hq:0<aFiniteVq w):
    ContinuousAt aFiniteVL w:=by
  unfold aFiniteVL
  have cT:ContinuousAt (fun t:AFiniteVecInput=>centeredTVec t.1) w:=
    (continuous_centeredTVec.comp continuous_fst).continuousAt
  have cH:ContinuousAt (fun t:AFiniteVecInput=>centeredHVec t.1) w:=
    (continuous_centeredHVec.comp continuous_fst).continuousAt
  exact (aFiniteVq_continuous.continuousAt.smul cT).add ((aFiniteVj_contAt w hq).smul cH)

theorem aFiniteVZ0_contAt (w:AFiniteVecInput) (hq:0<aFiniteVq w):
    ContinuousAt aFiniteVZ₀ w:=by
  unfold aFiniteVZ₀
  exact (continuous_snd.comp continuous_snd).continuousAt.sub
    (aFiniteVecProd_contAt (aFiniteVL_contAt w hq) (aFiniteVL_contAt w hq))

theorem aFiniteVZ_contAt (w:AFiniteVecInput) (hq:0<aFiniteVq w):
    ContinuousAt aFiniteVZ w:=by
  have cM:ContinuousAt (fun t:AFiniteVecInput=>aFifthParamsVec t.1 t.2.1) w:=by
    change ContinuousAt ((fun z:(Fin 8→ℝ)×(Fin 6→ℝ)=>aFifthParamsVec z.1 z.2) ∘ (fun t:AFiniteVecInput=>(t.1,t.2.1))) w
    exact ContinuousAt.comp (f:=fun t:AFiniteVecInput=>(t.1,t.2.1)) (g:=fun z:(Fin 8→ℝ)×(Fin 6→ℝ)=>aFifthParamsVec z.1 z.2)
      continuous_aFifthParamsVec.continuousAt
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt
  have hZ:=aFiniteVZ0_contAt w hq
  unfold aFiniteVZ
  exact hZ.sub ((aFiniteCoeff_contAt 16 hZ).smul cM)

theorem aFiniteVs_contAt (w:AFiniteVecInput) (hq:0<aFiniteVq w):
    ContinuousAt aFiniteVs w:=by
  have hQ:(2:ℝ)*aFiniteVq w≠0:=by positivity
  unfold aFiniteVs
  exact (aFiniteCoeff_contAt 14 (aFiniteVZ_contAt w hq)).div (aFiniteVq2_contAt w) hQ

theorem aFiniteVx_contAt (w:AFiniteVecInput) (hq:0<aFiniteVq w):
    ContinuousAt aFiniteVx w:=by
  have hz:=aFiniteCoeff_contAt 13 (aFiniteVZ_contAt w hq)
  have hl:=aFiniteCoeff_contAt 11 (aFiniteVL_contAt w hq)
  have hs:=aFiniteVs_contAt w hq
  unfold aFiniteVx
  exact ((hz.div_const 2).sub (hs.mul hl)).div aFiniteVq_continuous.continuousAt hq.ne'

theorem aFiniteVE0_contAt (w:AFiniteVecInput) (hq:0<aFiniteVq w):
    ContinuousAt aFiniteVE₀ w:=by
  unfold aFiniteVE₀
  exact ((aFiniteVs_contAt w hq).smul continuousAt_const).add
    ((aFiniteVx_contAt w hq).smul continuousAt_const)

theorem aFiniteVY_contAt (w:AFiniteVecInput) (hq:0<aFiniteVq w):
    ContinuousAt aFiniteVY w:=by
  have cL:ContinuousAt aFiniteVL w:=aFiniteVL_contAt w hq
  have cE:ContinuousAt aFiniteVE₀ w:=aFiniteVE0_contAt w hq
  have cLE:ContinuousAt (fun t:AFiniteVecInput=>vecProd32 (aFiniteVL t) (aFiniteVE₀ t)) w:=
    aFiniteVecProd_contAt (U:=aFiniteVL) (V:=aFiniteVE₀) cL cE
  have cEsq:ContinuousAt (fun t:AFiniteVecInput=>vecProd32 (aFiniteVE₀ t) (aFiniteVE₀ t)) w:=
    aFiniteVecProd_contAt (U:=aFiniteVE₀) (V:=aFiniteVE₀) cE cE
  have cTwo:ContinuousAt (fun _ : AFiniteVecInput=>(2:ℝ)) w:=continuousAt_const
  have cTwice:ContinuousAt (fun t:AFiniteVecInput=>(2:ℝ) • vecProd32 (aFiniteVL t) (aFiniteVE₀ t)) w:=
    cTwo.smul cLE
  have cZcut:ContinuousAt (fun t:AFiniteVecInput=>aFiniteVZ t-(2:ℝ) • vecProd32 (aFiniteVL t) (aFiniteVE₀ t)) w:=
    (aFiniteVZ_contAt w hq).sub cTwice
  unfold aFiniteVY
  exact cZcut.sub cEsq

theorem aFiniteVAlpha_contAt (w:AFiniteVecInput) (hq:0<aFiniteVq w):
    ContinuousAt aFiniteVα w:=by
  unfold aFiniteVα
  exact (aFiniteVj_contAt w hq).sub (aFiniteVq_continuous.continuousAt.mul (aFiniteFifthCoeff_contAt w 2))

theorem aFiniteVBeta_contAt (w:AFiniteVecInput) (hq:0<aFiniteVq w):
    ContinuousAt aFiniteVβ w:=by
  unfold aFiniteVβ
  have cq:ContinuousAt aFiniteVq w:=aFiniteVq_continuous.continuousAt
  exact ((aFiniteVs_contAt w hq).sub (cq.mul (aFiniteFifthCoeff_contAt w 4))).add
    (((aFiniteFifthCoeff_contAt w 0).mul cq).mul (aFiniteFifthCoeff_contAt w 3))

theorem aFiniteVGamma_contAt (w:AFiniteVecInput) (hq:0<aFiniteVq w):
    ContinuousAt aFiniteVγ w:=by
  unfold aFiniteVγ
  have cq:ContinuousAt aFiniteVq w:=aFiniteVq_continuous.continuousAt
  exact ((aFiniteVx_contAt w hq).sub (cq.mul (aFiniteFifthCoeff_contAt w 5))).add
    (((aFiniteFifthCoeff_contAt w 1).mul cq).mul (aFiniteFifthCoeff_contAt w 3))

theorem aFiniteVden_contAt (w:AFiniteVecInput) (hq:0<aFiniteVq w):
    ContinuousAt aFiniteVden w:=by
  unfold aFiniteVden
  exact (((aFiniteVAlpha_contAt w hq).pow 2).add ((aFiniteVBeta_contAt w hq).pow 2)).add
    ((aFiniteVGamma_contAt w hq).pow 2)

theorem aFiniteVPrelim_contAt (w:AFiniteVecInput) (hq:0<aFiniteVq w):
    ContinuousAt aFiniteVq w ∧ ContinuousAt aFiniteVj w ∧
    ContinuousAt aFiniteVs w ∧ ContinuousAt aFiniteVx w ∧ ContinuousAt aFiniteVY w ∧
    ContinuousAt aFiniteVα w ∧ ContinuousAt aFiniteVβ w ∧ ContinuousAt aFiniteVγ w ∧
    ContinuousAt aFiniteVden w:=
  ⟨aFiniteVq_continuous.continuousAt,aFiniteVj_contAt w hq,aFiniteVs_contAt w hq,
    aFiniteVx_contAt w hq,aFiniteVY_contAt w hq,aFiniteVAlpha_contAt w hq,
    aFiniteVBeta_contAt w hq,aFiniteVGamma_contAt w hq,aFiniteVden_contAt w hq⟩
#print axioms aFiniteVPrelim_contAt
end
end MultiplicationBudget.DropUnion

end PhysicalPart4

-- Source ActualAFiniteObservedInput
section PhysicalPart5
namespace MultiplicationBudget.DropUnion
open Set Polynomial Filter Topology
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 700000

/-- The actual observable finite A guards depend only on the original
readable vector input, not on a choice of raw operands. -/
def aFiniteInputGuard (w:AFiniteVecInput):Prop:=
  (prefixCoords w.1).D0_drop≠0 ∧
  (prefixCoords w.1).h+w.2.1 0-(prefixCoords w.1).d0≠0 ∧
  (prefixCoords w.1).D_guard (w.2.1 0) (w.2.1 1)≠0 ∧
    0<aFiniteVq w ∧ 0<aFiniteVden w

theorem aFiniteInputGuard_eventually (w:AFiniteVecInput) (hw:aFiniteInputGuard w):
    ∀ᶠ t in 𝓝 w,aFiniteInputGuard t:=by
  obtain ⟨hD0,hω,hD,hq,hden⟩:=hw
  obtain ⟨cq,_,_,_,_,_,_,_,cden⟩:=aFiniteVPrelim_contAt w hq
  have cD0:Continuous (fun t:AFiniteVecInput=>(prefixCoords t.1).D0_drop):=by
    unfold PrefixParams.D0_drop PrefixParams.D_guard PrefixParams.delta PrefixParams.eps prefixCoords
    dsimp only
    fun_prop
  have cω:Continuous (fun t:AFiniteVecInput=>(prefixCoords t.1).h+t.2.1 0-(prefixCoords t.1).d0):=by
    unfold prefixCoords;dsimp only;fun_prop
  have cD:Continuous (fun t:AFiniteVecInput=>(prefixCoords t.1).D_guard (t.2.1 0) (t.2.1 1)):=by
    unfold PrefixParams.D_guard prefixCoords;dsimp only;fun_prop
  filter_upwards [cD0.continuousAt.eventually_ne hD0,cω.continuousAt.eventually_ne hω,
    cD.continuousAt.eventually_ne hD,continuousAt_const.eventually_lt cq hq,
      continuousAt_const.eventually_lt cden hden] with t htD0 htω htD htq htden
  exact ⟨htD0,htω,htD,htq,htden⟩

#print axioms aFiniteInputGuard_eventually
end
end MultiplicationBudget.DropUnion

end PhysicalPart5

-- Source ActualAFinitePartialData
section PhysicalPart6
namespace MultiplicationBudget.DropUnion
open Set Polynomial
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 1100000

/-- Finite partial read on independent original vector data, including
the collision locus, with the exact old-space representative. -/
theorem aFinitePartial_of_data (w:AFiniteVecInput) (x:Fin 5→ℝ) (p:PrefixParams)
    (f:Fin 6→ℝ) (R:ℝ[X]) (hp:prefixCoords w.1=p) (hf:w.2.1=f)
    (hRinput:vecPoly32 w.2.2=R) (hqpos:0<x 0)
    (hR:(aN p (x 0) (x 1) (eplusPoly (x 2) (x 3) (x 4)))^2-R∈
      aOld p (f 0) (f 1) (f 2) (eplusPoly (f 3) (f 4) (f 5))):
    aFiniteVq w=x 0 ∧ aFiniteVj w=x 1 ∧
    aFiniteVs w=x 3-x 2*f 0 ∧ aFiniteVx w=x 4-x 2*f 1:=by
  let a:=f 0
  let b:=f 1
  let ω:=f 2
  let q:=x 0
  let j:=x 1
  let k:=x 2
  let l:=x 3
  let m:=x 4
  let P:=eplusPoly (f 3) (f 4) (f 5)
  let L:=C q*T_drop p+C j*H_drop p
  let M:=M_A_poly p a b ω P
  let Z:=R-L^2-C ((R-L^2).coeff 16)*M
  have hP:P∈EPlus_sub:=(mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  obtain ⟨hqread,hjread⟩:=aFinite_high_readout p a b ω q j k l m hP hR hqpos
  obtain ⟨hs,hx⟩:=aFinite_transverse_low_readout p a b ω q j k l m hP hR
  have hsread:Z.coeff 14/(2*q)=l-k*a:=by
    rw [hs,div_eq_iff (by positivity)]
    ring
  have hxread:(Z.coeff 13/2-(l-k*a)*L.coeff 11)/q=m-k*b:=by
    rw [hx,div_eq_iff hqpos.ne']
    ring
  have hStage:=aFiniteVRead_poly w
  dsimp only at hStage
  rw [hp,hf,hRinput] at hStage
  have hqv:aFiniteVq w=Real.sqrt (R.coeff 24):=hStage.1
  have hjv:aFiniteVj w=(R-(C (Real.sqrt (R.coeff 24))*T_drop p)^2).coeff 20/(2*Real.sqrt (R.coeff 24)):=hStage.2.1
  have hzco := hStage.2.2.1
  have hxco := hStage.2.2.2.1
  rw [hqread,hjread] at hzco hxco
  have hsv:aFiniteVs w=Z.coeff 14/(2*q):=hzco
  have hxv:aFiniteVx w=(Z.coeff 13/2-(Z.coeff 14/(2*q))*L.coeff 11)/q:=hxco
  rw [hqread] at hqv hjv
  rw [hjread] at hjv
  rw [hsread] at hsv hxv
  rw [hxread] at hxv
  exact ⟨hqv,hjv,hsv,hxv⟩

/-- A strictly positive observed denominator excludes the original
collision in independent data coordinates. -/
theorem aFinitePartialRetained_of_data (w:AFiniteVecInput) (x:Fin 5→ℝ) (f:Fin 6→ℝ)
    (hf:w.2.1=f) (hq:0<x 0) (hden:0<aFiniteVden w)
    (hqread:aFiniteVq w=x 0) (hjread:aFiniteVj w=x 1)
    (hsread:aFiniteVs w=x 3-x 2*f 0) (hxread:aFiniteVx w=x 4-x 2*f 1):
    ¬(x 1=x 0*f 2 ∧ ∃ r:ℝ,eplusPoly (x 2) (x 3) (x 4)=
      C (x 0)*eplusPoly (f 3) (f 4) (f 5)+C r*monicQuartic (f 0) (f 1)):=by
  unfold aFiniteVden aFiniteVα aFiniteVβ aFiniteVγ at hden
  rw [hqread,hjread,hsread,hxread,hf] at hden
  have hg:(x 1-x 0*f 2)≠0 ∨
      x 3-x 0*f 4-(x 2-x 0*f 3)*f 0≠0 ∨
      x 4-x 0*f 5-(x 2-x 0*f 3)*f 1≠0:=by
    by_contra! h
    have h1:x 3-x 2*f 0-x 0*f 4+f 0*x 0*f 3=0:=by linarith [h.2.1]
    have h2:x 4-x 2*f 1-x 0*f 5+f 1*x 0*f 3=0:=by linarith [h.2.2]
    rw [h.1,h1,h2] at hden
    norm_num at hden
  exact ((aEdgePositive_guard_exact (f 0) (f 1) (f 2)
    (f 3) (f 4) (f 5) (x 0) (x 2) (x 1) (x 3) (x 4)).mp ⟨hq,hg⟩).2

#print axioms aFinitePartial_of_data
#print axioms aFinitePartialRetained_of_data
end
end MultiplicationBudget.DropUnion

end PhysicalPart6
