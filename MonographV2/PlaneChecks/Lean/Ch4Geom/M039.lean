module
public import Ch4Geom.M015
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Ch4Geom.M035
public import Ch4Geom.M024
public import Ch4Geom.M017
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Ch4Geom.M022

-- Source BFiniteSignConnectivity
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set
noncomputable section

/-- EXACT original prefix ordering (h,B,χ,d₀,f,t₆,t₅,t₃).
The original determinant coordinate is D₀=χ−h ε−B δ+2 δ ε,
δ=d₀−h, ε=f−B. No finite-return coefficient c is restricted. -/
def bRawPrefixD0 (p:Fin 8→ℝ) : ℝ :=
  p 2-p 0*(p 4-p 1)-p 1*(p 3-p 0)+2*(p 3-p 0)*(p 4-p 1)

def bPrefixFromD0 (p:Fin 8→ℝ) : Fin 8→ℝ :=
  fun i=>if i=2 then p 2+p 0*(p 4-p 1)+p 1*(p 3-p 0)-2*(p 3-p 0)*(p 4-p 1) else p i

def bPrefixToD0 (p:Fin 8→ℝ) : Fin 8→ℝ :=
  fun i=>if i=2 then bRawPrefixD0 p else p i

lemma bPrefixFromD0_left (p:Fin 8→ℝ) : bPrefixFromD0 (bPrefixToD0 p)=p := by
  funext i
  fin_cases i <;> simp [bPrefixFromD0,bPrefixToD0,bRawPrefixD0]
  ring

lemma bRawPrefixD0_from (p:Fin 8→ℝ) : bRawPrefixD0 (bPrefixFromD0 p)=p 2 := by
  simp [bRawPrefixD0,bPrefixFromD0]
  ring

lemma continuous_bPrefixFromD0 : Continuous bPrefixFromD0 := by
  apply continuous_pi
  intro i
  by_cases hi:i=2
  · subst i
    simp [bPrefixFromD0]
    fun_prop
  · simp [bPrefixFromD0,hi]
    fun_prop

abbrev BActualFiniteSignCoords := (Fin 8→ℝ) × BFixedPrefixReturn

def bActualFiniteSignedDomain (s:ℝ) : Set BActualFiniteSignCoords :=
  {z|0<s*bRawPrefixD0 z.1 ∧
    z.2∈bFixedPrefixRetained (z.1 4-z.1 1) (z.1 3-z.1 0)}

/-- Each entire sign domain of the original finite parameter chart is path
connected, INCLUDING c=0, with the full moving W−Y guard. This does not assert
a regular physical bridge at D₀=0; that is a separate proof obligation. -/
theorem bActualFiniteSignedDomain_pathConnected (s:ℝ) (hs:s≠0) :
    IsPathConnected (bActualFiniteSignedDomain s) := by
  let S : Set (Fin 8→ℝ) := {p|0<s*p 2}
  let D : Set BFixedPrefixReturn := Set.univ ×ˢ (({0}ᶜ:Set (Fin 3→ℝ)) ×ˢ
      (Set.univ ×ˢ ({0}ᶜ:Set (Fin 4→ℝ))))
  let F : BActualFiniteSignCoords→BActualFiniteSignCoords := fun z=>
    (bPrefixFromD0 z.1,z.2.1,z.2.2.1,z.2.2.2.1,
      bReturnYCoords (z.1 4-z.1 1) (z.1 3-z.1 0) z.2.1+z.2.2.2.2)
  have hconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    change 0<s*x 2 at hx
    change 0<s*y 2 at hy
    change 0<s*(a*x 2+b*y 2)
    have he:s*(a*x 2+b*y 2)=a*(s*x 2)+b*(s*y 2):=by ring
    rw [he]
    rcases ha.eq_or_lt with rfl|ha
    · have hb':b=1:=by linarith
      simpa [hb'] using hy
    · exact add_pos_of_pos_of_nonneg (mul_pos ha hx) (mul_nonneg hb hy.le)
  have hS:IsPathConnected S:=hconv.isPathConnected ⟨fun _=>s,by
    change 0<s*s
    exact mul_self_pos.mpr hs⟩
  have h3 : 1 < Module.rank ℝ (Fin 3→ℝ) := by rw [←Module.finrank_eq_rank]; simp
  have h4 : 1 < Module.rank ℝ (Fin 4→ℝ) := by rw [←Module.finrank_eq_rank]; simp
  have hD : IsPathConnected D :=
    isPathConnected_univ.prod ((isPathConnected_compl_singleton_of_one_lt_rank h3 0).prod
      (isPathConnected_univ.prod (isPathConnected_compl_singleton_of_one_lt_rank h4 0)))
  have hF:Continuous F:=by
    unfold F bReturnYCoords
    exact (continuous_bPrefixFromD0.comp continuous_fst).prodMk (by fun_prop)
  have hEq:bActualFiniteSignedDomain s=F '' (S ×ˢ D):=by
    ext z
    rcases z with ⟨p,a,k,u,w⟩
    constructor
    · rintro ⟨hsg,hk,hw⟩
      refine ⟨(bPrefixToD0 p,a,k,u,w-bReturnYCoords (p 4-p 1) (p 3-p 0) a),?_,?_⟩
      · exact ⟨by simpa [S,bPrefixToD0] using hsg,
          mem_univ _,hk,mem_univ _,sub_ne_zero.mpr hw⟩
      · simp [F,bPrefixFromD0_left,bPrefixToD0]
    · rintro ⟨⟨p',a',k',u',w'⟩,⟨hp',_,hk,_,hw⟩,heq⟩
      rw [←heq]
      refine ⟨?_,hk,?_⟩
      · change 0<s*bRawPrefixD0 (bPrefixFromD0 p')
        rw [bRawPrefixD0_from]
        exact hp'
      · intro he
        have hh:bReturnYCoords (p' 4-p' 1) (p' 3-p' 0) a'+w'=
            bReturnYCoords (p' 4-p' 1) (p' 3-p' 0) a':=by
          simpa [F,bPrefixFromD0] using he
        exact hw (add_left_cancel (hh.trans (add_zero _).symm))
  rw [hEq]
  exact (hS.prod hD).image hF

#print axioms bActualFiniteSignedDomain_pathConnected
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source BDivisorBridgeSample
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial
noncomputable section

/-- Actual raw normalized B program. All unused original 25 slots are zero.
The fourth gate determinant crosses zero through raw slot 3, unchanged
original gate topology. -/
def bDivisorBridgeRaw (t:ℝ) : Fin 25→ℝ :=
  ![0,1,0,t,0,0,0,0,0,1,0,0,0,1,0,0,1,1,0,0,0,0,0,0,0]

def bDivisorSampleH (t:ℝ) : ℝ[X] := X^8+X^6+C t*X^3
def bDivisorSampleT (t:ℝ) : ℝ[X] := X^12+X^10+C t*X^7

lemma continuous_bDivisorBridgeRaw : Continuous bDivisorBridgeRaw := by
  unfold bDivisorBridgeRaw
  fun_prop

/-- Exact original prefix and upper residual for ALL t, including t=0. -/
theorem bDivisorBridge_sample_rows (t:ℝ) :
    bRawPrefixD0 (![1,0,t,1,0,0,0,0]:Fin 8→ℝ)=t ∧
    (bDivisorSampleH t+X)*X^4-bDivisorSampleT t=X^5 := by
  constructor
  · simp [bRawPrefixD0]
  · unfold bDivisorSampleH bDivisorSampleT
    ring

def bDivisorK0Sample : ℝ[X] := X^4+X^2
def bDivisorLsample (r:ℝ) : ℝ[X] := X-C r*bDivisorK0Sample
def bDivisorPsiSample (r c:ℝ) : ℝ[X] :=
  X^2-C r*X+C (r^2)*bDivisorK0Sample+C c*X^4

/-- Original DROP-B divisor cubic reduction at L'=X, W₀=S, H=X⁸+X⁶,
T=X¹²+X¹⁰, D₀=0. These are exactly the raw sample at r=c=0.
The removed high terms agree with the original divisor identity. -/
def bDivisorSampleResidual (r c:ℝ) : ℝ[X] :=
  (bDivisorSampleT 0+C r*bDivisorSampleH 0+bDivisorPsiSample r c)*
    (bDivisorSampleH 0+bDivisorLsample r)-
    (bDivisorSampleT 0*bDivisorSampleH 0+bDivisorSampleT 0*X+
      C c*bDivisorSampleT 0+bDivisorSampleH 0*X^2+X^3)

lemma bDivisorSampleResidual_explicit (r c:ℝ) :
    bDivisorSampleResidual r c=
      C (-r)*X^2+C (2*r^2)*X^3+C (-r-r^3)*X^4+
      C (c+2*r^2)*X^5+C (-r-c*r-2*r^3)*X^6+C (-c*r-r^3)*X^8 := by
  unfold bDivisorSampleResidual bDivisorSampleT bDivisorSampleH
    bDivisorPsiSample bDivisorLsample bDivisorK0Sample
  simp only [map_zero,zero_mul,add_zero,map_add,map_sub,map_neg,map_mul,map_pow,map_ofNat]
  ring

/-- The three actual π8653 rows, with H's row6=1, row5=row3=0. -/
theorem bDivisorSampleResidual_coords (r c:ℝ) :
    let R:=bDivisorSampleResidual r c
    ![R.coeff 6-R.coeff 8,R.coeff 5,R.coeff 3]=![-r^3-r,c+2*r^2,2*r^2] := by
  rw [bDivisorSampleResidual_explicit]
  funext i
  fin_cases i <;>
    simp only [coeff_add,coeff_C_mul,coeff_X_pow] <;>
    norm_num
  ring

/-- Global uniqueness in the actual sample cubic, not merely local
non-vanishing of one derivative: the first row determines r over all ℝ,
then the second determines c. -/
theorem bDivisorSampleResidual_injective :
    Function.Injective (fun z:ℝ×ℝ=>(![-z.1^3-z.1,z.2+2*z.1^2,2*z.1^2]:Fin 3→ℝ)) := by
  intro a b h
  have h0:=congrFun h 0
  change -a.1^3-a.1= -b.1^3-b.1 at h0
  have hh:(a.1-b.1)*(a.1^2+a.1*b.1+b.1^2+1)=0:=by nlinarith [h0]
  have hpos:0<a.1^2+a.1*b.1+b.1^2+1:=by nlinarith [sq_nonneg (a.1+b.1),sq_nonneg a.1,sq_nonneg b.1]
  have ha: a.1=b.1:=sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hpos.ne')
  have h1:=congrFun h 1
  change a.2+2*a.1^2=b.2+2*b.1^2 at h1
  rw [ha] at h1
  exact Prod.ext ha (by linarith)

lemma bDivisorSampleDerivative_ne (r:ℝ) : -3*r^2-1≠0:=by
  have h:=sq_nonneg r
  nlinarith

#print axioms bDivisorBridge_sample_rows
#print axioms bDivisorSampleResidual_coords
#print axioms bDivisorSampleResidual_injective
#print axioms bDivisorSampleDerivative_ne
end
end MultiplicationBudget.DropUnion

namespace MultiplicationBudget.DropUnion
open Filter Topology
noncomputable section

/-- A uniform quantitative inverse at the actual divisor sample. These
strict bounds are automatic in an open neighborhood of (-1,0,-1);
the proof applies to every input pair, so no escaping inverse branches. -/
theorem bDivisorCubic_inverse_bound (a b c r s:ℝ)
    (ha:a≤-(1/2)) (hb:|b|≤1/2) (hc:c≤-(1/2)) :
    |r-s|≤4*|(a*r^3+b*r^2+c*r)-(a*s^3+b*s^2+c*s)| := by
  let q:=r^2+r*s+s^2
  have hq:0≤q:=by dsimp [q];nlinarith [sq_nonneg (r+s),sq_nonneg r,sq_nonneg s]
  have hq2:(r+s)^2/2≤q:=by dsimp [q];nlinarith [sq_nonneg r,sq_nonneg s]
  have hqa:=mul_le_mul_of_nonneg_right ha hq
  have hba:b*(r+s)≤(1/2)*|r+s|:=by
    calc
      b*(r+s)≤|b*(r+s)|:=le_abs_self _
      _=|b| * |r+s|:=abs_mul _ _
      _≤(1/2)*|r+s|:=mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  have habsq:|r+s|^2=(r+s)^2:=sq_abs _
  have hcoef: a*q+b*(r+s)+c≤-(1/4):=by
    nlinarith [hqa,hq2,hba,habsq,sq_nonneg (|r+s|-1)]
  have hcoefabs:(1/4:ℝ)≤|a*q+b*(r+s)+c|:=by
    exact le_trans (by linarith) (neg_le_abs _)
  have hfactor:(a*r^3+b*r^2+c*r)-(a*s^3+b*s^2+c*s)=
      (r-s)*(a*q+b*(r+s)+c):=by dsimp [q];ring
  rw [hfactor,abs_mul]
  nlinarith [mul_le_mul_of_nonneg_left hcoefabs (abs_nonneg (r-s))]

/-- Real local inverse continuity: with the exact same polynomial coefficients
at each index, bounded observed differences force convergence of the latent ρ,
even if an approaching sequence originally had unbounded raw coefficients. -/
theorem bDivisorCubic_inverse_tendsto
    (a b c r : ℕ→ℝ) (s:ℝ)
    (hg:∀ᶠ n in atTop,a n≤-(1/2) ∧ |b n|≤1/2 ∧ c n≤-(1/2))
    (hobs:Tendsto (fun n=>(a n*(r n)^3+b n*(r n)^2+c n*r n)-
      (a n*s^3+b n*s^2+c n*s)) atTop (𝓝 0)) :
    Tendsto r atTop (𝓝 s) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h:=Metric.tendsto_nhds.mp hobs (ε/4) (by positivity)
  filter_upwards [h,hg] with n hh hguard
  rw [Real.dist_eq,sub_zero] at hh
  rw [Real.dist_eq]
  have hb:=bDivisorCubic_inverse_bound (a n) (b n) (c n) (r n) s hguard.1 hguard.2.1 hguard.2.2
  linarith

#print axioms bDivisorCubic_inverse_bound
#print axioms bDivisorCubic_inverse_tendsto
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source BFiniteSignPhysicalBridge
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Topology
noncomputable section

/-- Exact alignment with the old physical finite24 chart. -/
theorem bRawPrefixD0_exact (p:Fin 8→ℝ) :
    bRawPrefixD0 p=(prefixCoords p).D0_drop := by
  unfold bRawPrefixD0 prefixCoords PrefixParams.D0_drop PrefixParams.D_guard PrefixParams.delta PrefixParams.eps
  rfl

def bPhysicalFiniteSigned (s:ℝ) : Set Mat33 :=
  finite24Forward '' bActualFiniteSignedDomain s

theorem bPhysicalFiniteSigned_pathConnected (s:ℝ) (hs:s≠0) :
    IsPathConnected (bPhysicalFiniteSigned s) := by
  have hc:ContinuousOn finite24Forward (bActualFiniteSignedDomain s) := by
    intro z hz
    exact (finite24Forward_continuousAt z (by
      rw [←bRawPrefixD0_exact]
      intro h
      have hh:=hz.1
      rw [h,mul_zero] at hh
      exact (lt_irrefl _ hh))).continuousWithinAt
  exact (bActualFiniteSignedDomain_pathConnected s hs).image' hc

/-- The exact integer program used to cross the fourth determinant. -/
theorem bDivisorBridgeRaw_exact (t:ℝ) :
    let n:=bDivisorBridgeRaw t
    let p:=centeredPrefixOfNorm n
    n 0=0 ∧ p=prefixCoords ![1,0,t,1,0,0,0,0] ∧
    p.D0_drop=t ∧ centeredBL n=X ∧ centeredBRho n=0 ∧
    centeredBPsi n=S_poly ∧ centeredB_Wcoeff n=![1,1,0,0] ∧
    K_drop p (centeredBL n)=![0,1,0] := by
  intro n p
  have hp:p=prefixCoords ![1,0,t,1,0,0,0,0]:=by
    dsimp [p,n,bDivisorBridgeRaw,centeredPrefixOfNorm,centeredT8,prefixCoords]
    norm_num
  have hD:p.D0_drop=t:=by
    rw [hp,←bRawPrefixD0_exact]
    exact (bDivisorBridge_sample_rows t).1
  have hL:centeredBL n=X:=by
    simp [centeredBL,n,bDivisorBridgeRaw,eplusPoly,Q_poly,S_poly]
  have hH:H_drop p=bDivisorSampleH t:=by
    simp [hp,H_drop,prefixCoords,bDivisorSampleH]
  have hT:T_drop p=bDivisorSampleT t:=by
    simp [hp,T_drop,prefixCoords,PrefixParams.g,PrefixParams.delta,PrefixParams.eps,bDivisorSampleT]
  have hL0:L0_drop p=X^4:=by
    simp [hp,L0_drop,Q_poly,prefixCoords,PrefixParams.delta,PrefixParams.eps]
  have hK:K_drop p (centeredBL n)=![0,1,0]:=by
    unfold K_drop
    rw [hL,hH,hT,hL0,(bDivisorBridge_sample_rows t).2]
    funext i
    fin_cases i <;> simp [pi8653,coeff_X_pow]
  refine ⟨by rfl,hp,hD,hL,?_,?_,?_,hK⟩
  · simp [centeredBRho,centeredT8,n,bDivisorBridgeRaw]
  · simp [centeredBPsi,centeredT4,centeredT2,n,bDivisorBridgeRaw,eplusPoly,Q_poly]
  · funext i
    fin_cases i <;> simp [centeredB_Wcoeff,centeredT2,centeredT4,centeredT8,n,bDivisorBridgeRaw]

def bDivisorPhysicalArc (t:ℝ):Mat33 := normProj25 .product20 (bDivisorBridgeRaw t)

theorem continuous_bDivisorPhysicalArc : Continuous bDivisorPhysicalArc :=
  (continuous_normProj25 .product20).comp continuous_bDivisorBridgeRaw

/-- An actual compactified B arc across D0=0, with original last-multiplication
K guard on every point and no competing A/C approaches. This is not yet
a proof of a regular smooth neighborhood of the central point. -/
theorem bDivisorPhysicalArc_exclusive (t:ℝ) :
    bDivisorPhysicalArc t∈bPhysicalExclusiveOrdinary := by
  obtain ⟨h0,_,_,_,_,_,_,hK⟩:=bDivisorBridgeRaw_exact t
  have hk:K_drop (centeredPrefixOfNorm (bDivisorBridgeRaw t))
      (centeredBL (bDivisorBridgeRaw t))≠0:=by
    rw [hK]
    intro h
    have hh:=congrFun h 1
    norm_num at hh
  obtain ⟨hb,ha,hc⟩:=centered_B_finite_exclusive _ h0 hk
  exact ⟨⟨subset_closure hb,actual_norm_pivot_det .product20 _⟩,ha,hc⟩

theorem bDivisorPhysicalArc_signed (s t:ℝ) (hst:0<s*t) :
    bDivisorPhysicalArc t∈bPhysicalFiniteSigned s := by
  let n:=bDivisorBridgeRaw t
  let p:Fin 8→ℝ:=![1,0,t,1,0,0,0,0]
  obtain ⟨h0,hp,hD,hL,hρ,hψ,hW,hK⟩:=bDivisorBridgeRaw_exact t
  have hDne:(centeredPrefixOfNorm n).D0_drop≠0:=by
    rw [hD]
    intro ht
    rw [ht,mul_zero] at hst
    exact lt_irrefl _ hst
  have hKne:K_drop (centeredPrefixOfNorm n) (centeredBL n)≠0:=by
    rw [hK]
    intro h
    have hh:=congrFun h 1
    norm_num at hh
  have hWY:genSeamW (centeredPrefixOfNorm n) (centeredB_Wcoeff n)≠
      C (centeredBRho n)*H_drop (centeredPrefixOfNorm n)+centeredBPsi n:=by
    rw [hρ,hψ,hW]
    simp [genSeamW,S_poly]
    intro he
    have hh:=congrArg (fun f:ℝ[X]=>f.coeff 1) he
    norm_num [eplusPoly,Q_poly,S_poly,coeff_X_pow] at hh
  have hRet:=bFixedPrefixPhysicalRetained_contains_raw n h0 hDne hKne hWY
  obtain ⟨z,hz,hzEquality⟩:=hRet
  refine ⟨(p,z),⟨?_,?_⟩,?_⟩
  · change 0<s*bRawPrefixD0 ![1,0,t,1,0,0,0,0]
    rw [(bDivisorBridge_sample_rows t).1]
    exact hst
  · rw [hp] at hz
    simpa [p,prefixCoords,PrefixParams.eps,PrefixParams.delta] using hz
  · change bFixedPrefixProj (prefixCoords p) z=bDivisorPhysicalArc t
    rw [←hp]
    exact hzEquality

#print axioms bPhysicalFiniteSigned_pathConnected
#print axioms bDivisorBridgeRaw_exact
#print axioms bDivisorPhysicalArc_exclusive
#print axioms bDivisorPhysicalArc_signed
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source BGeneralSeamUShiftOrientation
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Set Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 400000

def genSeamUReadCoeffs (P : ℝ[X]) : Fin 5→ℝ :=
  ![P.coeff 1,P.coeff 2,P.coeff 4,P.coeff 8,P.coeff 12]

theorem genSeamUReadCoeffs_exact (p:PrefixParams) (u:Fin 5→ℝ) :
    genSeamUReadCoeffs (genSeamU p u)=u := by
  ext i; fin_cases i <;> norm_num [genSeamUReadCoeffs,genSeamU,T_drop,H_drop,eplusPoly,Q_poly,S_poly,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X]

theorem genSeamUReadCoeffs_right (p:PrefixParams) (P:ℝ[X]) (hP:P∈VPlus_sub p) :
    genSeamU p (genSeamUReadCoeffs P)=P := by
  obtain ⟨u,hu⟩:=genSeamU_surj p hP
  rw [←hu,genSeamUReadCoeffs_exact]

def seamLiteralM (p:PrefixParams) (ρ s x τ:ℝ) (v:Fin 3→ℝ) : ℝ[X] :=
  M_B_poly p ρ (C (1/τ)*L0_drop p+eplusPoly 0 s x) (genSeamL p τ v)
def seamLiteralShift (p:PrefixParams) (ρ s x τ:ℝ) (v:Fin 3→ℝ) : Fin 5→ℝ :=
  genSeamUReadCoeffs (seamLiteralM p ρ s x τ v-genSeamM p ρ s x τ v)
def seamLiteralU (p:PrefixParams) (ρ s x τ:ℝ) (v:Fin 3→ℝ) (u:Fin 5→ℝ) : Fin 5→ℝ :=
  u-seamLiteralShift p ρ s x τ v

theorem seamLiteralShift_exact (p:PrefixParams) (hD:p.D0_drop≠0)
    (ρ s x τ:ℝ) (hτ:τ≠0) (v:Fin 3→ℝ) :
    genSeamU p (seamLiteralShift p ρ s x τ v)=seamLiteralM p ρ s x τ v-genSeamM p ρ s x τ v := by
  have h := genSeamM_literal_diff p hD ρ s x τ hτ v
  have h0 : (seamLiteralM p ρ s x τ v-genSeamM p ρ s x τ v).coeff 0=0 := by
    rw [coeff_sub,genSeamM_coeff0,sub_zero]
    simp [seamLiteralM,M_B_poly,L0_drop,genSeamL,eplusPoly,T_drop,H_drop,Q_poly,S_poly,coeff_zero_eq_eval_zero]
  exact genSeamUReadCoeffs_right p _ (centered_V_const0_memPlus p h h0)

/-- Exact true original last factor correction at finite points. The
translation depends only on earlier coordinates, not on U. -/
theorem seamLiteralU_exact (p:PrefixParams) (hD:p.D0_drop≠0)
    (ρ s x τ:ℝ) (hτ:τ≠0) (v:Fin 3→ℝ) (u:Fin 5→ℝ) :
    seamLiteralM p ρ s x τ v+genSeamU p (seamLiteralU p ρ s x τ v u)=genSeamM p ρ s x τ v+genSeamU p u := by
  unfold seamLiteralU
  rw [genSeamU_sub,seamLiteralShift_exact p hD ρ s x τ hτ v]
  ring

theorem seamLiteralU_derivative (p:PrefixParams) (ρ s x τ:ℝ) (v:Fin 3→ℝ) (u:Fin 5→ℝ) :
    HasFDerivAt (seamLiteralU p ρ s x τ v) (ContinuousLinearMap.id ℝ (Fin 5→ℝ)) u := by
  unfold seamLiteralU
  have hh := (hasFDerivAt_id (𝕜:=ℝ) u).sub (hasFDerivAt_const (seamLiteralShift p ρ s x τ v) u)
  change HasFDerivAt ((id:(Fin 5→ℝ)→(Fin 5→ℝ))-(fun _ : Fin 5→ℝ=>seamLiteralShift p ρ s x τ v)) (ContinuousLinearMap.id ℝ (Fin 5→ℝ)) u
  simpa only [sub_zero] using hh

#print axioms seamLiteralU_exact
#print axioms seamLiteralU_derivative
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

-- Source BGeneralSeamFiniteTransitionActual
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Set Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 1000000

/-- Exact variant of the original verified finite-to-seam span identity,
retaining the concrete U-coordinates instead of existentially selecting them. -/
theorem centered_B_finite_to_seam_exact_U (a:Fin 25→ℝ) (ha:a 0=0) (p:PrefixParams) (hp:centeredPrefixOfNorm a=p)
    (ρ s x τ:ℝ) (v:Fin 3→ℝ) (hM:nb a 6-genSeamM p ρ s x τ v∈V_sub p)
    (u:Fin 5→ℝ) (hu:genSeamU p u=genSeamU p (centeredB_Ucoeff a)+(nb a 6-genSeamM p ρ s x τ v)) :
    normProj25 .product20 a=genSeamProj p ρ s x τ v u (centeredB_Wcoeff a) := by
  let w := centeredB_Wcoeff a
  let G := genSeamBasis p ρ s x τ v u w
  let N := normBasis25 .product20 a
  let W := Submodule.span ℝ (Set.range G)
  let V := Submodule.span ℝ (Set.range N)
  have hspan : firstBasisSpan8 N 6=firstBasisSpan8 G 6 := by
    rw [←normVecPrefix6_eq,genSeam_prefixSpan]
    unfold normVecPrefix6
    rw [centered_normPrefix_eq _ _ ha,hp]
  have hGprefix : firstBasisSpan8 G 6≤W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩; exact Submodule.subset_span ⟨i,rfl⟩
  have hNprefix : firstBasisSpan8 N 6≤V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩; exact Submodule.subset_span ⟨i,rfl⟩
  let q := nb a 6-genSeamM p ρ s x τ v
  have hqW : polyToE32 q∈W := hGprefix (by rw [genSeam_prefixSpan]; exact ⟨q,hM,rfl⟩)
  have hqV : polyToE32 q∈V := hNprefix (by rw [hspan,genSeam_prefixSpan]; exact ⟨q,hM,rfl⟩)
  have h6 : N 6=G 6+polyToE32 q := by
    change polyToE32 (nb a 6)=polyToE32 (genSeamM p ρ s x τ v)+polyToE32 q
    rw [←map_add]
    congr 1
    dsimp only [q]
    abel
  have h7 : N 7=G 7 := by
    change polyToE32 (nb a 7)=polyToE32 (genSeamZ p ρ s x τ v u w)
    congr 1
    rw [centered_B_literal_Z a ha,hp,genSeamZ,hu]
    dsimp only [w]
    ring
  have he : V=W := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      by_cases hi:i.val<6
      · exact hGprefix (hspan ▸ (show N i∈firstBasisSpan8 N 6 from Submodule.subset_span ⟨i,hi,rfl⟩))
      by_cases h:i=6
      · subst i; rw [h6]; exact Submodule.add_mem _ (Submodule.subset_span ⟨6,rfl⟩) hqW
      have h':i=7 := Fin.ext (by omega)
      subst i; rw [h7]; exact Submodule.subset_span ⟨7,rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      by_cases hi:i.val<6
      · exact hNprefix (hspan.symm ▸ (show G i∈firstBasisSpan8 G 6 from Submodule.subset_span ⟨i,hi,rfl⟩))
      by_cases h:i=6
      · subst i
        have hEq : G 6=N 6-polyToE32 q := by rw [h6]; abel
        rw [hEq]; exact Submodule.sub_mem _ (Submodule.subset_span ⟨6,rfl⟩) hqV
      have h':i=7 := Fin.ext (by omega)
      subst i; rw [←h7]; exact Submodule.subset_span ⟨7,rfl⟩
  change projOfFrame (gramSchmidt8 N)=projOfFrame (gramSchmidt8 G)
  rw [←projOfSubspace8_eq_of_basis (linearIndependent_normBasis25 .product20 a) rfl,
    ←projOfSubspace8_eq_of_basis (genSeamBasis_independent p ρ s x τ v u w) rfl]
  exact congrArg projOfSubspace8 he

/-- The literal finite chart's actual coordinate transition at nonzero τ:
c=1/τ, K=τv, final U corrected by its exact old-space coefficient shift.
This is equality of genuine physical projectors. -/
theorem genSeamProj_eq_finiteReturn (p:PrefixParams) (hD:p.D0_drop≠0)
    (ρ s x τ:ℝ) (hτ:τ≠0) (v:Fin 3→ℝ) (u:Fin 5→ℝ) (w:Fin 4→ℝ) :
    bFixedPrefixProj p (![ρ,1/τ,s,x],τ • v,seamLiteralU p ρ s x τ v u,w)=
      genSeamProj p ρ s x τ v u w := by
  let U:=seamLiteralU p ρ s x τ v u
  let a:=finiteNormParams p ρ (1/τ) s x (τ • v) U w
  obtain ⟨h0,hp,hρ,hL,hψ,hU,hW⟩:=finiteNormParams_exact p hD ρ (1/τ) s x (τ • v) U w
  change a 0=0 at h0
  change centeredPrefixOfNorm a=p at hp
  change centeredBRho a=ρ at hρ
  change centeredBL a=genSeamL p 1 (τ • v) at hL
  change centeredBPsi a=C (1/τ)*L0_drop p+eplusPoly 0 s x at hψ
  change centeredB_Ucoeff a=U at hU
  change centeredB_Wcoeff a=w at hW
  have hl:genSeamL p 1 (τ • v)=genSeamL p τ v:=by
    have hk:K_drop p (genSeamL p 1 (τ • v))=K_drop p (genSeamL p τ v):=by
      rw [genSeamK p hD,genSeamK p hD,one_smul]
    have he:genSeamLcoords p 1 (τ • v)=genSeamLcoords p τ v :=
      genSeamK_injective p hD hk
    unfold genSeamL
    rw [he]
  have hm:nb a 6=seamLiteralM p ρ s x τ v:=by
    rw [centered_B_fifth_identity a h0,hp,hρ,hψ,hL,hl]
    rfl
  have hM:nb a 6-genSeamM p ρ s x τ v∈V_sub p:=by
    rw [hm]
    exact genSeamM_literal_diff p hD ρ s x τ hτ v
  have hu:genSeamU p u=genSeamU p (centeredB_Ucoeff a)+(nb a 6-genSeamM p ρ s x τ v):=by
    rw [hU,hm]
    have he:=seamLiteralU_exact p hD ρ s x τ hτ v u
    change seamLiteralM p ρ s x τ v+genSeamU p U=genSeamM p ρ s x τ v+genSeamU p u at he
    calc
      genSeamU p u=(seamLiteralM p ρ s x τ v+genSeamU p U)-genSeamM p ρ s x τ v:=by rw [he]; abel
      _=genSeamU p U+(seamLiteralM p ρ s x τ v-genSeamM p ρ s x τ v):=by abel
  change normProj25 .product20 a=genSeamProj p ρ s x τ v u w
  have hh:=centered_B_finite_to_seam_exact_U a h0 p hp ρ s x τ v hM u hu
  rw [hW] at hh
  exact hh

#print axioms centered_B_finite_to_seam_exact_U
#print axioms genSeamProj_eq_finiteReturn
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5

-- Source BGeneralSeamInverseExact
section PhysicalPart6
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 3000

theorem seam24_pack_eta (z : Seam24) :
    seamPack ![z 0,z 1,z 2,z 3,z 4,z 5,z 6,z 7] (z 8) (z 9) (z 10) (z 11) (seam24V z) (seam24U z) (seam24W z)=z := by
  ext i; fin_cases i <;> rfl

theorem seam24Inverse_exact_guard (z : Seam24) (hD : (seam24Prefix z).D0_drop≠0)
    (hv : seam24V z≠0) (hg : seamInverseGuard (seam24Proj z)) :
    seam24Inverse (seam24Proj z)=z := by
  let p:=seam24Prefix z
  let v:=seam24V z
  let u:=seam24U z
  let w:=seam24W z
  let ρ:=z 8
  let s:=z 9
  let x:=z 10
  let τ:=z 11
  let P:=seam24Proj z
  let M:=genSeamM p ρ s x τ v
  let T:=T_drop p+genSeamW p w
  have hp := (genSeam_prefix_readout p hD ρ s x τ v u w).2
  change bProjectorPrefixCoords P=![p.h,p.B,p.chi,p.d0,p.f,p.t6,p.t5,p.t3] at hp
  have hp' : prefixCoords (bProjectorPrefixCoords P)=p := by rw [hp]; cases p; rfl
  have hM:=seamInverseM_exact p hD ρ s x τ v hv u w
  change seamInverseMVec P=polyToE32 M at hM
  have hWF := hg.2.2.2.2.1
  change LinearIndependent ℝ (movingEdgeColumns (aV2Frame (prefixCoords (bProjectorPrefixCoords P))) (genSeamWFrame (prefixCoords (bProjectorPrefixCoords P))) (seamInverseMVec P)) at hWF
  rw [hp',hM] at hWF
  have hW:=seamInverseW_exact_rank p hD ρ s x τ v hv u w hWF
  change seamInverseW P=w at hW
  have hT : seamInverseTplusW P=polyToE32 T := by
    unfold seamInverseTplusW
    change centeredTVec (bProjectorPrefixCoords P)+edgeCompVec (genSeamWFrame (prefixCoords (bProjectorPrefixCoords P))) (seamInverseW P)=_
    rw [hp',hW,genSeamWFrame_eq,show centeredTVec (bProjectorPrefixCoords P)=polyToE32 (T_drop p) from congrArg (fun a=>polyToE32 (T_drop a)) hp',←map_add]
  have hUF:=hg.2.2.2.2.2.2
  change LinearIndependent ℝ (movingEdgeColumns (genSeamOldFrame (prefixCoords (bProjectorPrefixCoords P)) (vecPoly32 (seamInverseMVec P)))
    (genSeamUFrame (prefixCoords (bProjectorPrefixCoords P))) (seamInverseTplusW P)) at hUF
  have hMcap : HasCap 32 M:=hasCap_mono (by decide) (genSeamM_cap p ρ s x τ v).1
  rw [hp',hM,hT,vecPoly32_polyToE32 hMcap] at hUF
  have hU:=seamInverseU_exact_rank p hD ρ s x τ v hv u w hWF hUF
  change seamInverseU P=u at hU
  have hF:=seamFifthData_exact p hD ρ s x τ v hv u w
  change seamFifthPack P=seamPack ![p.h,p.B,p.chi,p.d0,p.f,p.t6,p.t5,p.t3] ρ s x τ v 0 0 at hF
  have hρ : seamFifthRho (seamFifthData P)=ρ := congrFun hF 8
  have hs : seamFifthS (seamFifthData P)=s := congrFun hF 9
  have hx : seamFifthX (seamFifthData P)=x := congrFun hF 10
  have hτ : seamFifthTau (seamFifthData P)=τ := congrFun hF 11
  have hV : seamFifthV (seamFifthData P)=v := by
    have h:=congrArg seam24V hF
    unfold seamFifthPack at h
    rw [seamPack_v,seamPack_v] at h
    exact h
  unfold seam24Inverse
  change seamPack (bProjectorPrefixCoords P) (seamFifthRho (seamFifthData P)) (seamFifthS (seamFifthData P))
    (seamFifthX (seamFifthData P)) (seamFifthTau (seamFifthData P)) (seamFifthV (seamFifthData P)) (seamInverseU P) (seamInverseW P)=z
  rw [hp,hρ,hs,hx,hτ,hV,hU,hW]
  exact seam24_pack_eta z

theorem seam24Inverse_prefix (P : Mat33) :
    seam24Prefix (seam24Inverse P)=prefixCoords (bProjectorPrefixCoords P) := by unfold seam24Inverse; rw [seamPack_prefix]; rfl
theorem seam24Inverse_v (P : Mat33) : seam24V (seam24Inverse P)=seamFifthV (seamFifthData P) := by unfold seam24Inverse; rw [seamPack_v]

theorem seamActual_inverse (a : Fin 25→ℝ) (ha : a 0=0) (h : seamInverseGuard (normProj25 .product20 a)) :
    seam24Proj (seam24Inverse (normProj25 .product20 a))=normProj25 .product20 a := by
  obtain ⟨z,hz,hD,hv⟩:=seamActualEntry a ha h.2.1 h.2.2.1
  rw [hz] at h ⊢
  rw [seam24Inverse_exact_guard z hD hv h]

#print axioms seam24Inverse_exact_guard
#print axioms seamActual_inverse
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart6
