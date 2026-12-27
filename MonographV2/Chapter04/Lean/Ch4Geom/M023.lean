module
public import Ch4Geom.M022
public import Ch4Geom.M016
public import Ch4Geom.M015
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Ch4Geom.M012

-- Source BGeneralSeamLowGeneral
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Set Matrix
noncomputable section
set_option maxHeartbeats 500000
theorem genSeamFullFifthGeneral (p : PrefixParams) (hD : p.D0_drop≠0)
    (ρ s x : ℝ) (l v : Fin 3→ℝ) (q : ℝ[X]) (hq : q∈V_sub p) :
    let P := M_B_seam_poly p ρ (eplusPoly 0 s x) (eplusPoly (l 0) (l 1) (l 2)) (polyOf3 v)+q
    genSeamRhoRead p P=ρ ∧ genSeamLRead p P=l ∧
      genSeamSRead p P=s ∧ genSeamXRead p P=x ∧ genSeamVRead p P=v := by
  intro P
  obtain ⟨hLP,hρ⟩ := genSeamHigh_general p hD ρ 0 s x l v q hq
  have hL : genSeamLRead p P=l := by unfold genSeamLRead; rw [hLP,hρ,add_sub_cancel_right]
  have hLpoly : genSeamLpolyRead p P=eplusPoly (l 0) (l 1) (l 2) := by unfold genSeamLpolyRead; rw [hL]
  let F := eplusPoly 0 s x*(H_drop p+eplusPoly (l 0) (l 1) (l 2))
  let R := P-(T_drop p+C ρ*H_drop p)*(H_drop p+eplusPoly (l 0) (l 1) (l 2))
  let q' := q-C (q.coeff 12)*T_drop p
  have hR : R=F+polyOf3 v+q := by
    unfold R P M_B_seam_poly F; ring
  have hTmem : T_drop p∈V_sub p := Submodule.subset_span ⟨5,rfl⟩
  have hq'mem : q'∈V_sub p := by
    unfold q'
    rw [←smul_eq_C_mul]
    exact Submodule.sub_mem _ hq (Submodule.smul_mem _ _ hTmem)
  have hq'12 : q'.coeff 12=0 := by unfold q'; rw [coeff_sub,coeff_C_mul,coeff_T_12,mul_one,sub_self]
  have hq'prop := (mem_V_sub_props p hq'mem).2.2 hq'12
  have hFcap : HasCap 10 F := by
    have hψ : HasCap 2 (eplusPoly 0 s x) := by
      unfold eplusPoly
      simp only [map_zero,zero_mul,zero_add]
      exact hasCap_add (hasCap_C_mul _ hasCap_S) (hasCap_mono (by decide) (hasCap_C_mul _ hasCap_X))
    exact hasCap_mul hψ (hasCap_add (hasCap_H p) (hasCap_mono (by decide) (hasCap_eplus _ _ _)))
  have hR12 : R.coeff 12=q.coeff 12 := by rw [hR,coeff_add,coeff_add,hFcap 12 (by decide),hasCap_polyOf3 v 12 (by decide),zero_add,zero_add]
  have htail : genSeamTailRead p P=F+polyOf3 v+q' := by
    unfold genSeamTailRead
    rw [hρ,hLpoly]
    change R-C (R.coeff 12)*T_drop p=_
    rw [hR12,hR]
    unfold q'; ring
  have hF10 : F.coeff 10=s := by
    have he : F=C s*(H_drop p*X^2)+C x*(H_drop p*X)+eplusPoly 0 s x*eplusPoly (l 0) (l 1) (l 2) := by unfold F eplusPoly Q_poly S_poly; simp only [map_zero,zero_mul,zero_add]; ring
    rw [he,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_mul_X_pow',coeff_mul_X,
      show (eplusPoly 0 s x*eplusPoly (l 0) (l 1) (l 2)).coeff 10=0 from hasCap_mul (hasCap_eplus _ _ _) (hasCap_eplus _ _ _) 10 (by decide),
      coeff_H_8,hasCap_H p 9 (by decide)]
    norm_num
  have hF9 : F.coeff 9=x := by
    have he : F=C s*(H_drop p*X^2)+C x*(H_drop p*X)+eplusPoly 0 s x*eplusPoly (l 0) (l 1) (l 2) := by unfold F eplusPoly Q_poly S_poly; simp only [map_zero,zero_mul,zero_add]; ring
    rw [he,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_mul_X_pow',coeff_mul_X,
      show (eplusPoly 0 s x*eplusPoly (l 0) (l 1) (l 2)).coeff 9=0 from hasCap_mul (hasCap_eplus _ _ _) (hasCap_eplus _ _ _) 9 (by decide),
      coeff_H_7,coeff_H_8]
    norm_num
  have hs : genSeamSRead p P=s := by unfold genSeamSRead; rw [htail,coeff_add,coeff_add,hF10,hasCap_polyOf3 v 10 (by decide),hq'prop.1]; ring
  have hx : genSeamXRead p P=x := by unfold genSeamXRead; rw [htail,coeff_add,coeff_add,hF9,hasCap_polyOf3 v 9 (by decide),hq'prop.2.1]; ring
  refine ⟨hρ,hL,hs,hx,?_⟩
  unfold genSeamVRead
  rw [htail,hs,hx,hLpoly]
  change pi8653 p (F+polyOf3 v+q'-F)=v
  have he : F+polyOf3 v+q'-F=polyOf3 v+q' := by abel
  rw [he,map_add,pi8653_polyOf3,hq'prop.2.2.2,add_zero]

#print axioms genSeamFullFifthGeneral
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source BGeneralSeamFiniteRecovery
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Set Matrix
noncomputable section
set_option maxHeartbeats 500000

theorem genSeamK_injective (p : PrefixParams) (hD : p.D0_drop≠0) :
    Function.Injective (fun l : Fin 3→ℝ=>K_drop p (eplusPoly (l 0) (l 1) (l 2))) := by
  intro l l' h
  change K_drop p (eplusPoly (l 0) (l 1) (l 2))=K_drop p (eplusPoly (l' 0) (l' 1) (l' 2)) at h
  rw [K_affine_exact,K_affine_exact] at h
  let J:=J_mat p p.delta p.eps
  have hJ : J.det≠0 := by rw [show J.det=(-p.D0_drop) from det_J_L0 p]; exact neg_ne_zero.mpr hD
  have hu : J⁻¹*J=1 := Matrix.nonsing_inv_mul J (isUnit_iff_ne_zero.mpr hJ)
  have he : J*ᵥl=J*ᵥl' := add_left_cancel h
  have hh:=congrArg (fun a=>J⁻¹*ᵥa) he
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hu,Matrix.one_mulVec,Matrix.one_mulVec] at hh
  exact hh

/-- The actual ordinary fifth, including its possibly-zero coefficient c:
as a finite space it has precisely the recovered regular residual cK. -/
theorem genSeam_finite_residual (p : PrefixParams) (hD : p.D0_drop≠0)
    (ρ c s x : ℝ) (l : Fin 3→ℝ) (q : ℝ[X]) (hq : q∈V_sub p) :
    let L:=eplusPoly (l 0) (l 1) (l 2)
    let v:=c • K_drop p L
    let P:=M_B_poly p ρ (C c*L0_drop p+eplusPoly 0 s x) L+q
    genSeamRhoRead p P=ρ ∧ genSeamLRead p P=l ∧
      genSeamSRead p P=s ∧ genSeamXRead p P=x ∧ genSeamVRead p P=v := by
  intro L v P
  let M:=M_B_poly p ρ (C c*L0_drop p+eplusPoly 0 s x) L
  let Mc:=M_B_seam_poly p ρ (eplusPoly 0 s x) L (polyOf3 v)
  have hdiff : M-Mc∈V_sub p := by
    by_cases hc:c=0
    · have hv : v=0 := by unfold v; rw [hc,zero_smul]
      rw [show M-Mc=0 by unfold M Mc M_B_poly M_B_seam_poly; rw [hc,hv]; simp [polyOf3]]
      exact Submodule.zero_mem _
    · let τ:=1/c
      have hτ : τ≠0 := one_div_ne_zero hc
      have hcv : 1/τ=c := by unfold τ; rw [one_div_one_div]
      have hK : K_drop p L=τ • v := by
        unfold τ v
        rw [smul_smul,one_div_mul_cancel hc,one_smul]
      have hh := seam_M_mod_V_congruence p hτ ρ (eplusPoly 0 s x) v hK
      dsimp only at hh
      rw [hcv] at hh
      exact hh
  let q' := M-Mc+q
  have hq' : q'∈V_sub p := Submodule.add_mem _ hdiff hq
  have hP : P=Mc+q' := by change M+q=Mc+(M-Mc+q); ring
  rw [hP]
  exact genSeamFullFifthGeneral p hD ρ s x l v q' hq'

/-- If the recovered residual is nonzero, the ordinary finite point
is genuinely in the seam coordinates, with no missing branch. -/
theorem genSeam_from_finite_nonzero (p : PrefixParams) (hD : p.D0_drop≠0)
    (ρ c s x : ℝ) (l : Fin 3→ℝ) (q : ℝ[X]) (hq : q∈V_sub p)
    (hv : genSeamVRead p (M_B_poly p ρ (C c*L0_drop p+eplusPoly 0 s x) (eplusPoly (l 0) (l 1) (l 2))+q)≠0) :
    let L:=eplusPoly (l 0) (l 1) (l 2)
    let v:=c • K_drop p L
    let P:=M_B_poly p ρ (C c*L0_drop p+eplusPoly 0 s x) L+q
    c≠0 ∧ genSeamTauRead p P=1/c ∧ genSeamL p (1/c) v=L ∧
      ∃ q'∈V_sub p, P=genSeamM p ρ s x (1/c) v+q' := by
  intro L v P
  obtain ⟨_,_,_,_,hV⟩:=genSeam_finite_residual p hD ρ c s x l q hq
  have hv0 : v≠0 := by intro h; exact hv (hV.trans h)
  have hc : c≠0 := by intro h; apply hv0; unfold v; rw [h,zero_smul]
  let τ:=1/c
  have hτ : τ≠0 := one_div_ne_zero hc
  have hK : K_drop p L=τ • v := by unfold τ v; rw [smul_smul,one_div_mul_cancel hc,one_smul]
  have hLcoords : genSeamLcoords p τ v=l := genSeamK_injective p hD ((genSeamK p hD τ v).trans hK.symm)
  have hL : genSeamL p τ v=L := by unfold genSeamL L; rw [hLcoords]
  have hDq : M_B_poly p ρ (C c*L0_drop p+eplusPoly 0 s x) L-genSeamM p ρ s x τ v∈V_sub p := by
    have hh:=genSeamM_literal_diff p hD ρ s x τ hτ v
    rw [hL,show 1/τ=c by unfold τ; rw [one_div_one_div]] at hh
    exact hh
  let q':=M_B_poly p ρ (C c*L0_drop p+eplusPoly 0 s x) L-genSeamM p ρ s x τ v+q
  have hq' : q'∈V_sub p := Submodule.add_mem _ hDq hq
  have hP : P=genSeamM p ρ s x τ v+q' := by unfold P q'; ring
  refine ⟨hc,?_,hL,q',hq',hP⟩
  rw [hP,genSeamTau_readout p hD ρ s x τ v hv0 q' hq']

#print axioms genSeam_finite_residual
#print axioms genSeam_from_finite_nonzero
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source BFiniteReturnPhysicalConnectivity
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Topology
noncomputable section
set_option maxHeartbeats 900000

/-- The actual normalized B finite model at the original arbitrary fixed prefix.
Every parameter, including c=0, is represented by the original six products. -/
def bFixedPrefixParams (p:PrefixParams) (z:BFixedPrefixReturn) : Fin 25→ℝ :=
  finiteNormParams p (z.1 0) (z.1 1) (z.1 2) (z.1 3) z.2.1 z.2.2.1 z.2.2.2

def bFixedPrefixProj (p:PrefixParams) (z:BFixedPrefixReturn) : Mat33 :=
  normProj25 .product20 (bFixedPrefixParams p z)

def bFixedPrefixPhysicalRetained (p:PrefixParams) : Set Mat33 :=
  bFixedPrefixProj p '' bFixedPrefixRetained p.eps p.delta

theorem bFixedPrefixParams_continuous (p:PrefixParams) : Continuous (bFixedPrefixParams p) := by
  have hL (i : Fin 3) : Continuous (fun z:BFixedPrefixReturn=>genSeamLcoords p 1 z.2.1 i) := by
    unfold genSeamLcoords Matrix.mulVec dotProduct
    simp only [one_smul,Pi.add_apply,Fin.sum_univ_three]
    fun_prop
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [bFixedPrefixParams,finiteNormParams] <;> first | exact hL _ | fun_prop

theorem bFixedPrefixProj_continuous (p:PrefixParams) : Continuous (bFixedPrefixProj p) :=
  (continuous_normProj25 .product20).comp (bFixedPrefixParams_continuous p)

theorem bFixedPrefixPhysicalRetained_pathConnected (p:PrefixParams) :
    IsPathConnected (bFixedPrefixPhysicalRetained p) :=
  (bFixedPrefixRetained_pathConnected p.eps p.delta).image (bFixedPrefixProj_continuous p)

theorem bFixedPrefixPhysicalRetained_actual (p:PrefixParams) :
    bFixedPrefixPhysicalRetained p⊆ActualSpacesB := by
  rintro P ⟨z,hz,rfl⟩
  unfold bFixedPrefixProj
  rw [←orderedBOfNorm25_reparam (bFixedPrefixParams p z) 0,←orderedBProj_norm]
  exact orderedBProj_mem_ActualSpacesB _

/-- Exact moving Y coordinates in the original polynomial model. -/
theorem bReturnYCoords_poly (p:PrefixParams) (a:Fin 4→ℝ):
    genSeamW p (bReturnYCoords p.eps p.delta a)=
      C (a 0)*H_drop p+(C (a 1)*L0_drop p+eplusPoly 0 (a 2) (a 3)) := by
  change C (a 0)*H_drop p+eplusPoly (a 1) (a 2+a 1*p.delta) (a 3+a 1*p.eps)=_
  unfold eplusPoly L0_drop
  simp only [map_add,map_mul,map_zero,zero_mul,zero_add]
  ring

/-- Exact recovery of the two guards in original polynomial variables,
not just arbitrary coordinates presumed to model the finite chart. -/
theorem bFixedPrefix_guards (p:PrefixParams) (hD:p.D0_drop≠0)
    (z:BFixedPrefixReturn) (hz:z∈bFixedPrefixRetained p.eps p.delta) :
    let n:=bFixedPrefixParams p z
    n 0=0 ∧ centeredPrefixOfNorm n=p ∧
    K_drop p (centeredBL n)≠0 ∧ genSeamW p (centeredB_Wcoeff n)≠
       C (centeredBRho n)*H_drop p+centeredBPsi n := by
  intro n
  obtain ⟨h0,hp,hρ,hL,hψ,hU,hW⟩:=finiteNormParams_exact p hD
    (z.1 0) (z.1 1) (z.1 2) (z.1 3) z.2.1 z.2.2.1 z.2.2.2
  refine ⟨h0,hp,?_,?_⟩
  · rw [show centeredBL n=genSeamL p 1 z.2.1 from hL,genSeamK p hD,one_smul]
    exact hz.1
  · rw [show centeredB_Wcoeff n=z.2.2.2 from hW,
      show centeredBRho n=z.1 0 from hρ,
      show centeredBPsi n=C (z.1 1)*L0_drop p+eplusPoly 0 (z.1 2) (z.1 3) from hψ]
    rw [←bReturnYCoords_poly p z.1]
    exact fun h=>hz.2 (genSeamW_injective p h)

/-- Actual normalized coordinate inverse at every centered finite B point with
D0≠0. Thus the guarded component does not merely contain some finite programs. -/
def bReturnReadRaw (n:Fin 25→ℝ) : BFixedPrefixReturn :=
  let p:=centeredPrefixOfNorm n
  let c:=centeredT4 n+n 14
  (![centeredBRho n,c,centeredT2 n+n 13-c*p.delta,n 12-c*p.eps],
    K_drop p (centeredBL n),centeredB_Ucoeff n,centeredB_Wcoeff n)

theorem bFixedPrefixParams_inverse (n:Fin 25→ℝ) (h0:n 0=0)
    (hD:(centeredPrefixOfNorm n).D0_drop≠0) :
    bFixedPrefixParams (centeredPrefixOfNorm n) (bReturnReadRaw n)=n := by
  let p:=centeredPrefixOfNorm n
  have h8eq:genBConst p-p.t3=p.D0_drop*n 8 := by
    dsimp [p,genBConst,centeredPrefixOfNorm,centeredT8,
      PrefixParams.D0_drop,PrefixParams.D_guard,PrefixParams.delta,PrefixParams.eps]
    ring
  have h8:genB8 p=n 8:=by unfold genB8;exact (div_eq_iff hD).mpr (by rw [mul_comm];exact h8eq)
  have h6:genB6 p=n 6 := by
    unfold genB6
    rw [h8]
    dsimp [p,centeredPrefixOfNorm,centeredT8,PrefixParams.delta,PrefixParams.eps]
    ring
  have h7:genB7 p=n 7 := by
    unfold genB7
    rw [h8]
    dsimp [p,centeredPrefixOfNorm,centeredT8,PrefixParams.delta,PrefixParams.eps]
    ring
  have hT2:centeredT2 (genBPrefix p)=centeredT2 n := by
    change p.eps*genB6 p=n 4*n 6
    rw [h6]
    dsimp [p,centeredPrefixOfNorm,PrefixParams.eps]; ring
  have hT4:centeredT4 (genBPrefix p)=centeredT4 n := by
    change p.delta*genB7 p+p.eps*p.chi=n 5*n 7+n 4*n 3
    rw [h7]
    dsimp [p,centeredPrefixOfNorm,PrefixParams.delta,PrefixParams.eps]; ring
  have hT8:centeredT8 (genBPrefix p)=centeredT8 n := by
    change p.delta*p.h+genB8 p=n 5*n 1+n 8
    rw [h8]
    dsimp [p,centeredPrefixOfNorm,PrefixParams.delta]; ring
  have hL:genSeamLcoords p 1 (K_drop p (centeredBL n))= ![n 11,n 10,n 9] := by
    apply genSeamK_injective p hD
    change K_drop p (genSeamL p 1 (K_drop p (centeredBL n)))=K_drop p (centeredBL n)
    rw [genSeamK p hD,one_smul]
  change bFixedPrefixParams p (bReturnReadRaw n)=n
  funext i
  fin_cases i
  · change 0=n 0;exact h0.symm
  · change p.h=n 1;rfl
  · change p.B=n 2;rfl
  · change p.chi=n 3;rfl
  · change p.eps=n 4;dsimp [p,PrefixParams.eps,centeredPrefixOfNorm];ring
  · change p.delta=n 5;dsimp [p,PrefixParams.delta,centeredPrefixOfNorm];ring
  · change genB6 p=n 6;exact h6
  · change genB7 p=n 7;exact h7
  · change genB8 p=n 8;exact h8
  · change genSeamLcoords p 1 (K_drop p (centeredBL n)) 2=n 9
    rw [hL];rfl
  · change genSeamLcoords p 1 (K_drop p (centeredBL n)) 1=n 10
    rw [hL];rfl
  · change genSeamLcoords p 1 (K_drop p (centeredBL n)) 0=n 11
    rw [hL];rfl
  · change n 12-(centeredT4 n+n 14)*p.eps+(centeredT4 n+n 14)*p.eps=n 12
    ring
  · change centeredT2 n+n 13-(centeredT4 n+n 14)*p.delta+(centeredT4 n+n 14)*p.delta-centeredT2 (genBPrefix p)=n 13
    rw [hT2];ring
  · change centeredT4 n+n 14-centeredT4 (genBPrefix p)=n 14
    rw [hT4];ring
  · change centeredT8 n+n 15-centeredT8 (genBPrefix p)=n 15
    rw [hT8];ring
  · rfl
  · change n 17+centeredT2 n-centeredT2 (genBPrefix p)=n 17
    rw [hT2];ring
  · change n 18+centeredT4 n-centeredT4 (genBPrefix p)=n 18
    rw [hT4];ring
  · change n 19+centeredT8 n-centeredT8 (genBPrefix p)=n 19
    rw [hT8];ring
  · rfl
  · change n 21+n 24*centeredT2 n-n 24*centeredT2 (genBPrefix p)=n 21
    rw [hT2];ring
  · change n 22+n 24*centeredT4 n-n 24*centeredT4 (genBPrefix p)=n 22
    rw [hT4];ring
  · change n 23+n 24*centeredT8 n-n 24*centeredT8 (genBPrefix p)=n 23
    rw [hT8];ring
  · rfl

theorem bFixedPrefixPhysicalRetained_contains_raw (n:Fin 25→ℝ) (h0:n 0=0)
    (hD:(centeredPrefixOfNorm n).D0_drop≠0)
    (hK:K_drop (centeredPrefixOfNorm n) (centeredBL n)≠0)
    (hWY:genSeamW (centeredPrefixOfNorm n) (centeredB_Wcoeff n)≠
      C (centeredBRho n)*H_drop (centeredPrefixOfNorm n)+centeredBPsi n) :
    normProj25 .product20 n∈bFixedPrefixPhysicalRetained (centeredPrefixOfNorm n) := by
  let p:=centeredPrefixOfNorm n
  let z:=bReturnReadRaw n
  refine ⟨z,?_,?_⟩
  · refine ⟨hK,?_⟩
    intro he
    apply hWY
    change genSeamW p (centeredB_Wcoeff n)=C (centeredBRho n)*H_drop p+centeredBPsi n
    rw [show centeredB_Wcoeff n=bReturnYCoords p.eps p.delta z.1 from he]
    rw [bReturnYCoords_poly]
    change C (centeredBRho n)*H_drop p+
      (C (centeredT4 n+n 14)*L0_drop p+
        eplusPoly 0 (centeredT2 n+n 13-(centeredT4 n+n 14)*p.delta)
          (n 12-(centeredT4 n+n 14)*p.eps))=
      C (centeredBRho n)*H_drop p+centeredBPsi n
    unfold L0_drop centeredBPsi eplusPoly
    simp only [map_add,map_sub,map_mul,map_zero,zero_mul,zero_add]
    ring
  · change normProj25 .product20 (bFixedPrefixParams (centeredPrefixOfNorm n) (bReturnReadRaw n))=normProj25 .product20 n
    rw [bFixedPrefixParams_inverse n h0 hD]

#print axioms bFixedPrefixParams_inverse
#print axioms bFixedPrefixPhysicalRetained_contains_raw
#print axioms bFixedPrefixPhysicalRetained_pathConnected
#print axioms bFixedPrefixPhysicalRetained_actual
#print axioms bFixedPrefix_guards
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source BFiniteReturnSmallRadius
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion

/-- Both sides of an arbitrarily small real seam avoid the finite W=Y
equation because the original c=1/τ coefficient can dominate W's
quartic coefficient. -/
theorem bFiniteSeamRadius (w δ : ℝ) (hδ:0<δ) :
    ∃ t>0, t<δ ∧ w≠1/t ∧ w≠1/(-t) := by
  let t:ℝ:=min (δ/2) (|w|+1)⁻¹
  have hq : 0 < |w| + 1:=by positivity
  have ht:0<t:=lt_min (by linarith) (inv_pos.mpr hq)
  have htδ:t<δ:=(min_le_left _ _).trans_lt (by linarith)
  have htle:t≤(|w|+1)⁻¹:=min_le_right _ _
  have htprod:t*(|w|+1)≤1 :=
    (le_div_iff₀ hq).mp (by simpa [one_div] using htle)
  have hp : |w| + 1 ≤ 1/t :=
    (le_div_iff₀ ht).mpr (by simpa [mul_comm] using htprod)
  have hpos:w≠1/t:=by
    intro he
    rw [←he] at hp
    linarith [le_abs_self w]
  have hneg:w≠1/(-t):=by
    intro he
    rw [div_neg] at he
    linarith [neg_abs_le w]
  exact ⟨t,ht,htδ,hpos,hneg⟩

#print axioms bFiniteSeamRadius
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

-- Source DropUnion.BGeneralSeamActualExclusive
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

/-- Original actual arbitrary centered prefix 25D seam limit with D0≠0 and the original residual product guard;
all chart-realization assumptions discharged by the exact six-gate physical construction. -/
theorem genSeam_boundary_exclusive (p:PrefixParams) (hD:p.D0_drop≠0) (ρ s x:ℝ) (v:Fin 3→ℝ) (u:Fin 5→ℝ) (w:Fin 4→ℝ)
    (hguard:polyOf3 v*L0_drop p∉V2_sub p) :
    genSeamProj p ρ s x 0 v u w∈OmegaB ∧ genSeamProj p ρ s x 0 v u w∉OmegaA ∧ genSeamProj p ρ s x 0 v u w∉OmegaC :=
  genSeam_actual_boundary_exclusive p hD ρ s x v u w hguard (genSeamProj_closure p hD ρ s x 0 v u w)

#print axioms genSeam_boundary_exclusive
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5

-- Source DropUnion.AWireTranslation
section PhysicalPart6
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Set Filter Topology
noncomputable section
set_option maxHeartbeats 1000000

def aF6L (t:ℝ) (p:Fin 35→ℝ) : WRow := bRow3 t p+(p 11) • (bRow1 t)+(p 12) • (bRow2 t)
lemma aF6L_monic (t:ℝ) (p:Fin 35→ℝ) : RowMonic 3 (aF6L t p) := rowMonic_add_low (rowMonic_add_low (bRow3_monic t p) (rowCap_smul (bRow1_monic t).1 _) (by decide)) (rowCap_smul (bRow2_monic t).1 _) (by decide)

def aF6R (t:ℝ) (p:Fin 35→ℝ) : WRow := bRow5 t p+(p 13) • (bRow1 t)+(p 14) • (bRow2 t)+(p 15) • (bRow3 t p)+(p 16) • (bRow4 t p)
lemma aF6R_monic (t:ℝ) (p:Fin 35→ℝ) : RowMonic 5 (aF6R t p) := rowMonic_add_low (rowMonic_add_low (rowMonic_add_low (rowMonic_add_low (bRow5_monic t p) (rowCap_smul (bRow1_monic t).1 _) (by decide)) (rowCap_smul (bRow2_monic t).1 _) (by decide)) (rowCap_smul (bRow3_monic t p).1 _) (by decide)) (rowCap_smul (bRow4_monic t p).1 _) (by decide)
def aRow6 (t:ℝ) (p:Fin 35→ℝ) : WRow := wCorr 6 (aF6L t p) (aF6R t p)
lemma aRow6_monic (t:ℝ) (p:Fin 35→ℝ) : RowMonic 6 (aRow6 t p) := rowMonic_corr (aF6L_monic t p).1 (aF6R_monic t p).1 (by decide) (by decide)

def aF7L (t:ℝ) (p:Fin 35→ℝ) : WRow := aRow6 t p+(p 17) • (bRow1 t)+(p 18) • (bRow2 t)+(p 19) • (bRow3 t p)+(p 20) • (bRow4 t p)+(p 21) • (bRow5 t p)
lemma aF7L_monic (t:ℝ) (p:Fin 35→ℝ) : RowMonic 6 (aF7L t p) := rowMonic_add_low (rowMonic_add_low (rowMonic_add_low (rowMonic_add_low (rowMonic_add_low (aRow6_monic t p) (rowCap_smul (bRow1_monic t).1 _) (by decide)) (rowCap_smul (bRow2_monic t).1 _) (by decide)) (rowCap_smul (bRow3_monic t p).1 _) (by decide)) (rowCap_smul (bRow4_monic t p).1 _) (by decide)) (rowCap_smul (bRow5_monic t p).1 _) (by decide)

def aF7R (t:ℝ) (p:Fin 35→ℝ) : WRow := aRow6 t p+(p 22) • (bRow1 t)+(p 23) • (bRow2 t)+(p 24) • (bRow3 t p)+(p 25) • (bRow4 t p)+(p 26) • (bRow5 t p)
lemma aF7R_monic (t:ℝ) (p:Fin 35→ℝ) : RowMonic 6 (aF7R t p) := rowMonic_add_low (rowMonic_add_low (rowMonic_add_low (rowMonic_add_low (rowMonic_add_low (aRow6_monic t p) (rowCap_smul (bRow1_monic t).1 _) (by decide)) (rowCap_smul (bRow2_monic t).1 _) (by decide)) (rowCap_smul (bRow3_monic t p).1 _) (by decide)) (rowCap_smul (bRow4_monic t p).1 _) (by decide)) (rowCap_smul (bRow5_monic t p).1 _) (by decide)
def aRow7 (t:ℝ) (p:Fin 35→ℝ) : WRow := wCorr 7 (aF7L t p) (aF7R t p)
lemma aRow7_monic (t:ℝ) (p:Fin 35→ℝ) : RowMonic 7 (aRow7 t p) := rowMonic_corr (aF7L_monic t p).1 (aF7R_monic t p).1 (by decide) (by decide)

def aTranslatedParams (t:ℝ) (p:Fin 35→ℝ) : Fin 35→ℝ := fun i=>match i.val with
  | 11=>aF6L t p 1
  | 12=>aF6L t p 2
  | 13=>aF6R t p 1
  | 14=>aF6R t p 2
  | 15=>aF6R t p 3
  | 16=>aF6R t p 4
  | 17=>aF7L t p 1
  | 18=>aF7L t p 2
  | 19=>aF7L t p 3
  | 20=>aF7L t p 4
  | 21=>aF7L t p 5
  | 22=>aF7R t p 1
  | 23=>aF7R t p 2
  | 24=>aF7R t p 3
  | 25=>aF7R t p 4
  | 26=>aF7R t p 5
  | _=>bTranslatedParams t p i

def aTranslatedRows (t:ℝ) (p:Fin 35→ℝ) : Fin 8→WRow := ![bRow0 t,bRow1 t,bRow2 t,bRow3 t p,bRow4 t p,bRow5 t p,aRow6 t p,aRow7 t p]

lemma aTranslatedRows_monic (t:ℝ) (p:Fin 35→ℝ) (i:Fin 8) : RowMonic i (aTranslatedRows t p i) := by
  fin_cases i
  · exact bRow0_monic t
  · exact bRow1_monic t
  · exact bRow2_monic t
  · exact bRow3_monic t p
  · exact bRow4_monic t p
  · exact bRow5_monic t p
  · exact aRow6_monic t p
  · exact aRow7_monic t p

def aOldBasis (p:Fin 35→ℝ) : Fin 8→ℝ[X] := wirePolyBasis35 .square16 p
def aNewBasis (t:ℝ) (p:Fin 35→ℝ) : Fin 8→ℝ[X] := aOldBasis (aTranslatedParams t p)

lemma aShiftRow0 (t:ℝ) (p:Fin 35→ℝ) : (aOldBasis p 0).comp (X+C t)=wEval (aNewBasis t p) (bRow0 t) := by
  rw [bRow0,wEval_unit]; change (1:ℝ[X]).comp (X+C t)=1; exact one_comp
lemma aShiftRow1 (t:ℝ) (p:Fin 35→ℝ) : (aOldBasis p 1).comp (X+C t)=wEval (aNewBasis t p) (bRow1 t) := by
  rw [bRow1,wEval_add,wEval_smul,wEval_unit,wEval_unit]
  change (X:ℝ[X]).comp (X+C t)=X+C t*1
  rw [X_comp,mul_one]
lemma aShiftRow2 (t:ℝ) (p:Fin 35→ℝ) : (aOldBasis p 2).comp (X+C t)=wEval (aNewBasis t p) (bRow2 t) := by
  rw [bRow2,wEval_add,wEval_add,wEval_smul,wEval_smul,wEval_unit,wEval_unit,wEval_unit]
  change ((X:ℝ[X])*X).comp (X+C t)=X*X+C (2*t)*X+C (t^2)*1
  rw [mul_comp,X_comp]
  simp only [map_mul,map_pow,map_ofNat]; ring

lemma aNewGate3 (t:ℝ) (p:Fin 35→ℝ) :
    aNewBasis t p 3=wEval (aNewBasis t p) (wTrim (bF3L t p))*wEval (aNewBasis t p) (wTrim (bF3R t p)) := by
  rw [wEval_top2 _ rfl _ (bF3L_monic t p),wEval_top2 _ rfl _ (bF3R_monic t p)]
  rfl

lemma aShiftRow3 (t:ℝ) (p:Fin 35→ℝ) : (aOldBasis p 3).comp (X+C t)=wEval (aNewBasis t p) (bRow3 t p) := by
  have hOld : aOldBasis p 3=(aOldBasis p 2+C (p 0)*aOldBasis p 1)*(aOldBasis p 2+C (p 1)*aOldBasis p 1) := rfl
  rw [hOld,bRow3,wEval_corr _ rfl _ _ _ (aNewGate3 t p)]
  simp only [mul_comp,add_comp,C_comp,bF3L,bF3R,wEval_add,wEval_smul,←aShiftRow1 t p,←aShiftRow2 t p]

lemma aNewGate4 (t:ℝ) (p:Fin 35→ℝ) :
    aNewBasis t p 4=wEval (aNewBasis t p) (wTrim (bF4L t p))*wEval (aNewBasis t p) (wTrim (bF4R t p)) := by
  rw [wEval_top3 _ rfl _ (bF4L_monic t p),wEval_top3 _ rfl _ (bF4R_monic t p)]
  rfl

lemma aShiftRow4 (t:ℝ) (p:Fin 35→ℝ) : (aOldBasis p 4).comp (X+C t)=wEval (aNewBasis t p) (bRow4 t p) := by
  have hOld : aOldBasis p 4=(aOldBasis p 3+C (p 2)*aOldBasis p 1+C (p 3)*aOldBasis p 2)*(aOldBasis p 3+C (p 4)*aOldBasis p 1+C (p 5)*aOldBasis p 2) := rfl
  rw [hOld,bRow4,wEval_corr _ rfl _ _ _ (aNewGate4 t p)]
  simp only [mul_comp,add_comp,C_comp,bF4L,bF4R,wEval_add,wEval_smul,←aShiftRow1 t p,←aShiftRow2 t p,←aShiftRow3 t p]

lemma aNewGate5 (t:ℝ) (p:Fin 35→ℝ) :
    aNewBasis t p 5=wEval (aNewBasis t p) (wTrim (bF5L t p))*wEval (aNewBasis t p) (wTrim (bF5R t p)) := by
  rw [wEval_top3 _ rfl _ (bF5L_monic t p),wEval_top4 _ rfl _ (bF5R_monic t p)]
  rfl

lemma aShiftRow5 (t:ℝ) (p:Fin 35→ℝ) : (aOldBasis p 5).comp (X+C t)=wEval (aNewBasis t p) (bRow5 t p) := by
  have hOld : aOldBasis p 5=(aOldBasis p 3+C (p 6)*aOldBasis p 1+C (p 7)*aOldBasis p 2)*(aOldBasis p 4+C (p 8)*aOldBasis p 1+C (p 9)*aOldBasis p 2+C (p 10)*aOldBasis p 3) := rfl
  rw [hOld,bRow5,wEval_corr _ rfl _ _ _ (aNewGate5 t p)]
  simp only [mul_comp,add_comp,C_comp,bF5L,bF5R,wEval_add,wEval_smul,←aShiftRow1 t p,←aShiftRow2 t p,←aShiftRow3 t p,←aShiftRow4 t p]

lemma aNewGate6 (t:ℝ) (p:Fin 35→ℝ) :
    aNewBasis t p 6=wEval (aNewBasis t p) (wTrim (aF6L t p))*wEval (aNewBasis t p) (wTrim (aF6R t p)) := by
  rw [wEval_top3 _ rfl _ (aF6L_monic t p),wEval_top5 _ rfl _ (aF6R_monic t p)]
  rfl
lemma aShiftRow6 (t:ℝ) (p:Fin 35→ℝ) : (aOldBasis p 6).comp (X+C t)=wEval (aNewBasis t p) (aRow6 t p) := by
  have hOld : aOldBasis p 6=(aOldBasis p 3+C (p 11)*aOldBasis p 1+C (p 12)*aOldBasis p 2)*(aOldBasis p 5+C (p 13)*aOldBasis p 1+C (p 14)*aOldBasis p 2+C (p 15)*aOldBasis p 3+C (p 16)*aOldBasis p 4) := rfl
  rw [hOld,aRow6,wEval_corr _ rfl _ _ _ (aNewGate6 t p)]
  simp only [mul_comp,add_comp,C_comp,aF6L,aF6R,wEval_add,wEval_smul,←aShiftRow1 t p,←aShiftRow2 t p,←aShiftRow3 t p,←aShiftRow4 t p,←aShiftRow5 t p]

lemma aNewGate7 (t:ℝ) (p:Fin 35→ℝ) :
    aNewBasis t p 7=wEval (aNewBasis t p) (wTrim (aF7L t p))*wEval (aNewBasis t p) (wTrim (aF7R t p)) := by
  rw [wEval_top6 _ rfl _ (aF7L_monic t p),wEval_top6 _ rfl _ (aF7R_monic t p)]
  rfl
lemma aShiftRow7 (t:ℝ) (p:Fin 35→ℝ) : (aOldBasis p 7).comp (X+C t)=wEval (aNewBasis t p) (aRow7 t p) := by
  have hOld : aOldBasis p 7=(aOldBasis p 6+C (p 17)*aOldBasis p 1+C (p 18)*aOldBasis p 2+C (p 19)*aOldBasis p 3+C (p 20)*aOldBasis p 4+C (p 21)*aOldBasis p 5)*(aOldBasis p 6+C (p 22)*aOldBasis p 1+C (p 23)*aOldBasis p 2+C (p 24)*aOldBasis p 3+C (p 25)*aOldBasis p 4+C (p 26)*aOldBasis p 5) := rfl
  rw [hOld,aRow7,wEval_corr _ rfl _ _ _ (aNewGate7 t p)]
  simp only [mul_comp,add_comp,C_comp,aF7L,aF7R,wEval_add,wEval_smul,←aShiftRow1 t p,←aShiftRow2 t p,←aShiftRow3 t p,←aShiftRow4 t p,←aShiftRow5 t p,←aShiftRow6 t p]

 theorem aShift_wireRows (t:ℝ) (p:Fin 35→ℝ) (i:Fin 8) :
    (aOldBasis p i).comp (X+C t)=wEval (aNewBasis t p) (aTranslatedRows t p i) := by
  fin_cases i
  · exact aShiftRow0 t p
  · exact aShiftRow1 t p
  · exact aShiftRow2 t p
  · exact aShiftRow3 t p
  · exact aShiftRow4 t p
  · exact aShiftRow5 t p
  · exact aShiftRow6 t p
  · exact aShiftRow7 t p

theorem aWire_translation_span (t:ℝ) (p:Fin 35→ℝ) :
    Submodule.map (bShiftLin t) (Submodule.span ℝ (Set.range (wirePolyBasis35 .square16 p)))=
    Submodule.span ℝ (Set.range (wirePolyBasis35 .square16 (aTranslatedParams t p))) := by
  rw [Submodule.map_span,←Set.range_comp]
  have he : (bShiftLin t) ∘ wirePolyBasis35 .square16 p=fun i=>wEval (aNewBasis t p) (aTranslatedRows t p i) := by
    funext i; exact aShift_wireRows t p i
  rw [he]
  exact wEval_monic_span (aNewBasis t p) (aTranslatedRows t p) (aTranslatedRows_monic t p)

#print axioms aWire_translation_span
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart6

-- Source DropUnion.CWireTranslation
section PhysicalPart7
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Set Filter Topology
noncomputable section
set_option maxHeartbeats 1000000

def cF6L (t:ℝ) (p:Fin 35→ℝ) : WRow := bRow5 t p+(p 11) • (bRow1 t)+(p 12) • (bRow2 t)+(p 13) • (bRow3 t p)+(p 14) • (bRow4 t p)
lemma cF6L_monic (t:ℝ) (p:Fin 35→ℝ) : RowMonic 5 (cF6L t p) := rowMonic_add_low (rowMonic_add_low (rowMonic_add_low (rowMonic_add_low (bRow5_monic t p) (rowCap_smul (bRow1_monic t).1 _) (by decide)) (rowCap_smul (bRow2_monic t).1 _) (by decide)) (rowCap_smul (bRow3_monic t p).1 _) (by decide)) (rowCap_smul (bRow4_monic t p).1 _) (by decide)

def cF6R (t:ℝ) (p:Fin 35→ℝ) : WRow := bRow5 t p+(p 15) • (bRow1 t)+(p 16) • (bRow2 t)+(p 17) • (bRow3 t p)+(p 18) • (bRow4 t p)
lemma cF6R_monic (t:ℝ) (p:Fin 35→ℝ) : RowMonic 5 (cF6R t p) := rowMonic_add_low (rowMonic_add_low (rowMonic_add_low (rowMonic_add_low (bRow5_monic t p) (rowCap_smul (bRow1_monic t).1 _) (by decide)) (rowCap_smul (bRow2_monic t).1 _) (by decide)) (rowCap_smul (bRow3_monic t p).1 _) (by decide)) (rowCap_smul (bRow4_monic t p).1 _) (by decide)
def cRow6 (t:ℝ) (p:Fin 35→ℝ) : WRow := wCorr 6 (cF6L t p) (cF6R t p)
lemma cRow6_monic (t:ℝ) (p:Fin 35→ℝ) : RowMonic 6 (cRow6 t p) := rowMonic_corr (cF6L_monic t p).1 (cF6R_monic t p).1 (by decide) (by decide)

def cF7L (t:ℝ) (p:Fin 35→ℝ) : WRow := bRow4 t p+(p 19) • (bRow1 t)+(p 20) • (bRow2 t)+(p 21) • (bRow3 t p)
lemma cF7L_monic (t:ℝ) (p:Fin 35→ℝ) : RowMonic 4 (cF7L t p) := rowMonic_add_low (rowMonic_add_low (rowMonic_add_low (bRow4_monic t p) (rowCap_smul (bRow1_monic t).1 _) (by decide)) (rowCap_smul (bRow2_monic t).1 _) (by decide)) (rowCap_smul (bRow3_monic t p).1 _) (by decide)

def cF7R (t:ℝ) (p:Fin 35→ℝ) : WRow := cRow6 t p+(p 22) • (bRow1 t)+(p 23) • (bRow2 t)+(p 24) • (bRow3 t p)+(p 25) • (bRow4 t p)+(p 26) • (bRow5 t p)
lemma cF7R_monic (t:ℝ) (p:Fin 35→ℝ) : RowMonic 6 (cF7R t p) := rowMonic_add_low (rowMonic_add_low (rowMonic_add_low (rowMonic_add_low (rowMonic_add_low (cRow6_monic t p) (rowCap_smul (bRow1_monic t).1 _) (by decide)) (rowCap_smul (bRow2_monic t).1 _) (by decide)) (rowCap_smul (bRow3_monic t p).1 _) (by decide)) (rowCap_smul (bRow4_monic t p).1 _) (by decide)) (rowCap_smul (bRow5_monic t p).1 _) (by decide)
def cRow7 (t:ℝ) (p:Fin 35→ℝ) : WRow := wCorr 7 (cF7L t p) (cF7R t p)
lemma cRow7_monic (t:ℝ) (p:Fin 35→ℝ) : RowMonic 7 (cRow7 t p) := rowMonic_corr (cF7L_monic t p).1 (cF7R_monic t p).1 (by decide) (by decide)

def cTranslatedParams (t:ℝ) (p:Fin 35→ℝ) : Fin 35→ℝ := fun i=>match i.val with
  | 11=>cF6L t p 1
  | 12=>cF6L t p 2
  | 13=>cF6L t p 3
  | 14=>cF6L t p 4
  | 15=>cF6R t p 1
  | 16=>cF6R t p 2
  | 17=>cF6R t p 3
  | 18=>cF6R t p 4
  | 19=>cF7L t p 1
  | 20=>cF7L t p 2
  | 21=>cF7L t p 3
  | 22=>cF7R t p 1
  | 23=>cF7R t p 2
  | 24=>cF7R t p 3
  | 25=>cF7R t p 4
  | 26=>cF7R t p 5
  | _=>bTranslatedParams t p i

def cTranslatedRows (t:ℝ) (p:Fin 35→ℝ) : Fin 8→WRow := ![bRow0 t,bRow1 t,bRow2 t,bRow3 t p,bRow4 t p,bRow5 t p,cRow6 t p,cRow7 t p]

lemma cTranslatedRows_monic (t:ℝ) (p:Fin 35→ℝ) (i:Fin 8) : RowMonic i (cTranslatedRows t p i) := by
  fin_cases i
  · exact bRow0_monic t
  · exact bRow1_monic t
  · exact bRow2_monic t
  · exact bRow3_monic t p
  · exact bRow4_monic t p
  · exact bRow5_monic t p
  · exact cRow6_monic t p
  · exact cRow7_monic t p

def cOldBasis (p:Fin 35→ℝ) : Fin 8→ℝ[X] := wirePolyBasis35 .product24 p
def cNewBasis (t:ℝ) (p:Fin 35→ℝ) : Fin 8→ℝ[X] := cOldBasis (cTranslatedParams t p)

lemma cShiftRow0 (t:ℝ) (p:Fin 35→ℝ) : (cOldBasis p 0).comp (X+C t)=wEval (cNewBasis t p) (bRow0 t) := by
  rw [bRow0,wEval_unit]; change (1:ℝ[X]).comp (X+C t)=1; exact one_comp
lemma cShiftRow1 (t:ℝ) (p:Fin 35→ℝ) : (cOldBasis p 1).comp (X+C t)=wEval (cNewBasis t p) (bRow1 t) := by
  rw [bRow1,wEval_add,wEval_smul,wEval_unit,wEval_unit]
  change (X:ℝ[X]).comp (X+C t)=X+C t*1
  rw [X_comp,mul_one]
lemma cShiftRow2 (t:ℝ) (p:Fin 35→ℝ) : (cOldBasis p 2).comp (X+C t)=wEval (cNewBasis t p) (bRow2 t) := by
  rw [bRow2,wEval_add,wEval_add,wEval_smul,wEval_smul,wEval_unit,wEval_unit,wEval_unit]
  change ((X:ℝ[X])*X).comp (X+C t)=X*X+C (2*t)*X+C (t^2)*1
  rw [mul_comp,X_comp]
  simp only [map_mul,map_pow,map_ofNat]; ring

lemma cNewGate3 (t:ℝ) (p:Fin 35→ℝ) :
    cNewBasis t p 3=wEval (cNewBasis t p) (wTrim (bF3L t p))*wEval (cNewBasis t p) (wTrim (bF3R t p)) := by
  rw [wEval_top2 _ rfl _ (bF3L_monic t p),wEval_top2 _ rfl _ (bF3R_monic t p)]
  rfl

lemma cShiftRow3 (t:ℝ) (p:Fin 35→ℝ) : (cOldBasis p 3).comp (X+C t)=wEval (cNewBasis t p) (bRow3 t p) := by
  have hOld : cOldBasis p 3=(cOldBasis p 2+C (p 0)*cOldBasis p 1)*(cOldBasis p 2+C (p 1)*cOldBasis p 1) := rfl
  rw [hOld,bRow3,wEval_corr _ rfl _ _ _ (cNewGate3 t p)]
  simp only [mul_comp,add_comp,C_comp,bF3L,bF3R,wEval_add,wEval_smul,←cShiftRow1 t p,←cShiftRow2 t p]

lemma cNewGate4 (t:ℝ) (p:Fin 35→ℝ) :
    cNewBasis t p 4=wEval (cNewBasis t p) (wTrim (bF4L t p))*wEval (cNewBasis t p) (wTrim (bF4R t p)) := by
  rw [wEval_top3 _ rfl _ (bF4L_monic t p),wEval_top3 _ rfl _ (bF4R_monic t p)]
  rfl

lemma cShiftRow4 (t:ℝ) (p:Fin 35→ℝ) : (cOldBasis p 4).comp (X+C t)=wEval (cNewBasis t p) (bRow4 t p) := by
  have hOld : cOldBasis p 4=(cOldBasis p 3+C (p 2)*cOldBasis p 1+C (p 3)*cOldBasis p 2)*(cOldBasis p 3+C (p 4)*cOldBasis p 1+C (p 5)*cOldBasis p 2) := rfl
  rw [hOld,bRow4,wEval_corr _ rfl _ _ _ (cNewGate4 t p)]
  simp only [mul_comp,add_comp,C_comp,bF4L,bF4R,wEval_add,wEval_smul,←cShiftRow1 t p,←cShiftRow2 t p,←cShiftRow3 t p]

lemma cNewGate5 (t:ℝ) (p:Fin 35→ℝ) :
    cNewBasis t p 5=wEval (cNewBasis t p) (wTrim (bF5L t p))*wEval (cNewBasis t p) (wTrim (bF5R t p)) := by
  rw [wEval_top3 _ rfl _ (bF5L_monic t p),wEval_top4 _ rfl _ (bF5R_monic t p)]
  rfl

lemma cShiftRow5 (t:ℝ) (p:Fin 35→ℝ) : (cOldBasis p 5).comp (X+C t)=wEval (cNewBasis t p) (bRow5 t p) := by
  have hOld : cOldBasis p 5=(cOldBasis p 3+C (p 6)*cOldBasis p 1+C (p 7)*cOldBasis p 2)*(cOldBasis p 4+C (p 8)*cOldBasis p 1+C (p 9)*cOldBasis p 2+C (p 10)*cOldBasis p 3) := rfl
  rw [hOld,bRow5,wEval_corr _ rfl _ _ _ (cNewGate5 t p)]
  simp only [mul_comp,add_comp,C_comp,bF5L,bF5R,wEval_add,wEval_smul,←cShiftRow1 t p,←cShiftRow2 t p,←cShiftRow3 t p,←cShiftRow4 t p]

lemma cNewGate6 (t:ℝ) (p:Fin 35→ℝ) :
    cNewBasis t p 6=wEval (cNewBasis t p) (wTrim (cF6L t p))*wEval (cNewBasis t p) (wTrim (cF6R t p)) := by
  rw [wEval_top5 _ rfl _ (cF6L_monic t p),wEval_top5 _ rfl _ (cF6R_monic t p)]
  rfl
lemma cShiftRow6 (t:ℝ) (p:Fin 35→ℝ) : (cOldBasis p 6).comp (X+C t)=wEval (cNewBasis t p) (cRow6 t p) := by
  have hOld : cOldBasis p 6=(cOldBasis p 5+C (p 11)*cOldBasis p 1+C (p 12)*cOldBasis p 2+C (p 13)*cOldBasis p 3+C (p 14)*cOldBasis p 4)*(cOldBasis p 5+C (p 15)*cOldBasis p 1+C (p 16)*cOldBasis p 2+C (p 17)*cOldBasis p 3+C (p 18)*cOldBasis p 4) := rfl
  rw [hOld,cRow6,wEval_corr _ rfl _ _ _ (cNewGate6 t p)]
  simp only [mul_comp,add_comp,C_comp,cF6L,cF6R,wEval_add,wEval_smul,←cShiftRow1 t p,←cShiftRow2 t p,←cShiftRow3 t p,←cShiftRow4 t p,←cShiftRow5 t p]

lemma cNewGate7 (t:ℝ) (p:Fin 35→ℝ) :
    cNewBasis t p 7=wEval (cNewBasis t p) (wTrim (cF7L t p))*wEval (cNewBasis t p) (wTrim (cF7R t p)) := by
  rw [wEval_top4 _ rfl _ (cF7L_monic t p),wEval_top6 _ rfl _ (cF7R_monic t p)]
  rfl
lemma cShiftRow7 (t:ℝ) (p:Fin 35→ℝ) : (cOldBasis p 7).comp (X+C t)=wEval (cNewBasis t p) (cRow7 t p) := by
  have hOld : cOldBasis p 7=(cOldBasis p 4+C (p 19)*cOldBasis p 1+C (p 20)*cOldBasis p 2+C (p 21)*cOldBasis p 3)*(cOldBasis p 6+C (p 22)*cOldBasis p 1+C (p 23)*cOldBasis p 2+C (p 24)*cOldBasis p 3+C (p 25)*cOldBasis p 4+C (p 26)*cOldBasis p 5) := rfl
  rw [hOld,cRow7,wEval_corr _ rfl _ _ _ (cNewGate7 t p)]
  simp only [mul_comp,add_comp,C_comp,cF7L,cF7R,wEval_add,wEval_smul,←cShiftRow1 t p,←cShiftRow2 t p,←cShiftRow3 t p,←cShiftRow4 t p,←cShiftRow5 t p,←cShiftRow6 t p]

 theorem cShift_wireRows (t:ℝ) (p:Fin 35→ℝ) (i:Fin 8) :
    (cOldBasis p i).comp (X+C t)=wEval (cNewBasis t p) (cTranslatedRows t p i) := by
  fin_cases i
  · exact cShiftRow0 t p
  · exact cShiftRow1 t p
  · exact cShiftRow2 t p
  · exact cShiftRow3 t p
  · exact cShiftRow4 t p
  · exact cShiftRow5 t p
  · exact cShiftRow6 t p
  · exact cShiftRow7 t p

theorem cWire_translation_span (t:ℝ) (p:Fin 35→ℝ) :
    Submodule.map (bShiftLin t) (Submodule.span ℝ (Set.range (wirePolyBasis35 .product24 p)))=
    Submodule.span ℝ (Set.range (wirePolyBasis35 .product24 (cTranslatedParams t p))) := by
  rw [Submodule.map_span,←Set.range_comp]
  have he : (bShiftLin t) ∘ wirePolyBasis35 .product24 p=fun i=>wEval (cNewBasis t p) (cTranslatedRows t p i) := by
    funext i; exact cShift_wireRows t p i
  rw [he]
  exact wEval_monic_span (cNewBasis t p) (cTranslatedRows t p) (cTranslatedRows_monic t p)

#print axioms cWire_translation_span
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart7
