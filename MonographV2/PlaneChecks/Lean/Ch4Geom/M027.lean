module
public import Ch4Geom.M022
public import Ch4Geom.M015
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Ch4Geom.M026
public import Ch4Geom.M024

-- Source BDivisorClosedFrame
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 1000000

/-- Literal finite B chart from DROP-B (1), not its K-coordinate
substitution involving D0. All p including D0=0 are allowed. -/
def divisorFiniteZ (p:PrefixParams) (ρ a s x:ℝ) (l:Fin 3→ℝ)
    (u:Fin 5→ℝ) (w:Fin 4→ℝ) :=
  (genFiniteM p ρ a s x l+genSeamU p u)*(T_drop p+genSeamW p w)

def divisorFinitePolyBasis (p:PrefixParams) (ρ a s x:ℝ) (l:Fin 3→ℝ)
    (u:Fin 5→ℝ) (w:Fin 4→ℝ) : Fin 8→ℝ[X] :=
  ![1,X,S_poly,Q_poly,H_drop p,T_drop p,genFiniteM p ρ a s x l,divisorFiniteZ p ρ a s x l u w]

def divisorFiniteBasis (p:PrefixParams) (ρ a s x:ℝ) (l:Fin 3→ℝ)
    (u:Fin 5→ℝ) (w:Fin 4→ℝ) (i:Fin 8) : E32 :=
  polyToE32 (divisorFinitePolyBasis p ρ a s x l u w i)

theorem divisorFiniteZ_cap (p:PrefixParams) (ρ a s x:ℝ) (l:Fin 3→ℝ)
    (u:Fin 5→ℝ) (w:Fin 4→ℝ) :
    HasCap 32 (divisorFiniteZ p ρ a s x l u w) ∧
      (divisorFiniteZ p ρ a s x l u w).coeff 32=1 := by
  obtain ⟨hM,hMc⟩:=genFiniteM_cap p ρ a s x l
  have hA:HasCap 20 (genFiniteM p ρ a s x l+genSeamU p u):=
    hasCap_add hM (hasCap_mono (by decide) (genSeamU_cap p u))
  have hB:HasCap 12 (T_drop p+genSeamW p w):=
    hasCap_add (hasCap_T p) (hasCap_mono (by decide) (genSeamW_cap p w))
  unfold divisorFiniteZ
  refine ⟨hasCap_mul hA hB,?_⟩
  rw [coeff_top_mul hA hB,coeff_add,coeff_add,hMc,coeff_T_12,
    genSeamU_cap p u 20 (by decide),genSeamW_cap p w 12 (by decide)]
  norm_num

theorem divisorFiniteBasis_triangular (p:PrefixParams) (ρ a s x:ℝ) (l:Fin 3→ℝ)
    (u:Fin 5→ℝ) (w:Fin 4→ℝ) (i:Fin 8) :
    HasCap (wirePivotDeg .product20 i) (divisorFinitePolyBasis p ρ a s x l u w i) ∧
      (divisorFinitePolyBasis p ρ a s x l u w i).coeff (wirePivotDeg .product20 i)=1 := by
  fin_cases i
  · exact ⟨hasCap_one,by simp [divisorFinitePolyBasis,wirePivotDeg]⟩
  · exact ⟨hasCap_X,by simp [divisorFinitePolyBasis,wirePivotDeg]⟩
  · exact ⟨hasCap_S,by simp [divisorFinitePolyBasis,wirePivotDeg,S_poly,coeff_X_pow]⟩
  · exact ⟨hasCap_Q,by simp [divisorFinitePolyBasis,wirePivotDeg,Q_poly,coeff_X_pow]⟩
  · exact ⟨hasCap_H p,coeff_H_8 p⟩
  · exact ⟨hasCap_T p,coeff_T_12 p⟩
  · exact genFiniteM_cap p ρ a s x l
  · exact divisorFiniteZ_cap p ρ a s x l u w

theorem divisorFiniteBasis_det (p:PrefixParams) (ρ a s x:ℝ) (l:Fin 3→ℝ)
    (u:Fin 5→ℝ) (w:Fin 4→ℝ) :
    (pivotEvalBasis8 (shapePiv8 .product20) (divisorFiniteBasis p ρ a s x l u w)).det=1 := by
  let A:=pivotEvalBasis8 (shapePiv8 .product20) (divisorFiniteBasis p ρ a s x l u w)
  have ht:A.IsUpperTriangular:=by
    intro i j hij
    change (divisorFinitePolyBasis p ρ a s x l u w j).coeff (wirePivotDeg .product20 i)=0
    exact (divisorFiniteBasis_triangular p ρ a s x l u w j).1 _ ((wirePolyBasis35_triangular .product20 0).1 hij)
  have hd:∀ i,A i i=1:=fun i=>(divisorFiniteBasis_triangular p ρ a s x l u w i).2
  rw [Matrix.det_of_isUpperTriangular ht]
  simp [hd]

theorem divisorFiniteBasis_independent (p:PrefixParams) (ρ a s x:ℝ) (l:Fin 3→ℝ)
    (u:Fin 5→ℝ) (w:Fin 4→ℝ) :
    LinearIndependent ℝ (divisorFiniteBasis p ρ a s x l u w) := by
  let G:=divisorFiniteBasis p ρ a s x l u w
  let A:=pivotEvalBasis8 (shapePiv8 .product20) G
  have hd:A.det≠0:=by rw [divisorFiniteBasis_det]; exact one_ne_zero
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hv:A*ᵥc=0:=by
    funext i
    have hh:=congrFun hc (shapePiv8 .product20 i)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hh
    change ∑ j:Fin 8,G j (shapePiv8 .product20 i)*c j=0
    simpa only [mul_comm] using hh
  exact fun i=>congrFun (Matrix.eq_zero_of_mulVec_eq_zero hd hv) i

def divisorFiniteProj (p:PrefixParams) (ρ a s x:ℝ) (l:Fin 3→ℝ)
    (u:Fin 5→ℝ) (w:Fin 4→ℝ) : Mat33 :=
  projOfFrame (gramSchmidt8 (divisorFiniteBasis p ρ a s x l u w))

theorem divisorFiniteProj_fixes (p:PrefixParams) (ρ a s x:ℝ) (l:Fin 3→ℝ)
    (u:Fin 5→ℝ) (w:Fin 4→ℝ) :
    divisorFiniteProj p ρ a s x l u w∈Gr8 ∧
      ∀ j,matVec33 (divisorFiniteProj p ρ a s x l u w)
        (divisorFiniteBasis p ρ a s x l u w j)=divisorFiniteBasis p ρ a s x l u w j := by
  obtain ⟨hF,hspan⟩:=span_gramSchmidt8 (divisorFiniteBasis_independent p ρ a s x l u w)
  refine ⟨⟨_,hF,rfl⟩,fun j=>?_⟩
  rw [←mem_subspaceOfProj_iff,divisorFiniteProj,subspaceOfProj_projOfFrame hF,hspan]
  exact Submodule.subset_span ⟨j,rfl⟩

theorem divisorFiniteProj_pivotDet (p:PrefixParams) (ρ a s x:ℝ) (l:Fin 3→ℝ)
    (u:Fin 5→ℝ) (w:Fin 4→ℝ) :
    (pivotBlock8 (shapePiv8 .product20) (divisorFiniteProj p ρ a s x l u w)).det≠0 :=
  pivotBlock8_det_ne_of_basis _ (divisorFiniteProj_fixes p ρ a s x l u w).1
    (divisorFiniteProj_fixes p ρ a s x l u w).2 (by rw [divisorFiniteBasis_det];exact one_ne_zero)

theorem divisorFinite_prefixSpan (p:PrefixParams) (ρ a s x:ℝ) (l:Fin 3→ℝ)
    (u:Fin 5→ℝ) (w:Fin 4→ℝ) :
    firstBasisSpan8 (divisorFiniteBasis p ρ a s x l u w) 6=Submodule.map polyToE32 (V_sub p) := by
  unfold firstBasisSpan8 V_sub
  rw [Submodule.map_span,←Set.range_comp]
  congr 1
  ext y
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i.val,hi⟩,by fin_cases i <;> first | rfl | norm_num at hi⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨i.val,by omega⟩,i.isLt,by fin_cases i <;> rfl⟩

#print axioms divisorFiniteProj_pivotDet
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source BDivisorClosedJoint
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Topology Filter
noncomputable section
set_option maxHeartbeats 600000
variable {n:WithTop ℕ∞}

/-- Literal 24-parameter centered B polynomial family, including D0=0.
We reuse solely the ordering of the original seam parameter vector; the
coordinates 9,10,11 are now the original finite psi coefficients, and
12,13,14 the literal L coefficients (not tau or residual). -/
def divisor24Basis (a:Seam24) : Fin 8→E32 :=
  divisorFiniteBasis (seam24Prefix a) (a 8) (a 9) (a 10) (a 11)
    (seam24V a) (seam24U a) (seam24W a)
def divisor24Proj (a:Seam24) : Mat33 :=
  divisorFiniteProj (seam24Prefix a) (a 8) (a 9) (a 10) (a 11)
    (seam24V a) (seam24U a) (seam24W a)

private def SmoothRows (n:WithTop ℕ∞) (a : Seam24) (f : Seam24→ℝ[X]) : Prop :=
  ∀ k : ℕ, ContDiffAt ℝ n (fun z=> (f z).coeff k) a
private theorem smConst (a : Seam24) (P : ℝ[X]) : SmoothRows n a (fun _=>P) :=
  fun _ => contDiffAt_const
private theorem smC (a : Seam24) {f : Seam24→ℝ} (hf : ContDiffAt ℝ n f a) :
    SmoothRows n a (fun z=>C (f z)) := by
  intro k
  cases k with
  | zero => simpa only [coeff_C_zero] using hf
  | succ k => simpa only [coeff_C_succ] using (contDiffAt_const : ContDiffAt ℝ n (fun _ : Seam24=>(0:ℝ)) a)
private theorem smAdd {a : Seam24} {f g : Seam24→ℝ[X]} (hf : SmoothRows n a f) (hg : SmoothRows n a g) :
    SmoothRows n a (fun z=>f z+g z) := by intro k; simp only [coeff_add]; exact (hf k).add (hg k)
private theorem smMul {a : Seam24} {f g : Seam24→ℝ[X]} (hf : SmoothRows n a f) (hg : SmoothRows n a g) :
    SmoothRows n a (fun z=>f z*g z) := by
  intro k
  simp only [coeff_mul]
  have hsum (s : Finset (ℕ×ℕ)) : ContDiffAt ℝ n (fun z=>∑ ij∈s,(f z).coeff ij.1*(g z).coeff ij.2) a := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using contDiffAt_const
    | @insert ij s hij ih =>
      simp only [Finset.sum_insert hij]
      exact ((hf ij.1).mul (hg ij.2)).add ih
  exact hsum _

theorem divisor24Basis_smooth (a:Seam24) (n:WithTop ℕ∞) :
    ContDiffAt ℝ n divisor24Basis a := by
  have hC (i : Fin 24) : SmoothRows n a (fun z=>C (z i)) := smC a (contDiff_apply ℝ (fun _ : Fin 24=>ℝ) i).contDiffAt
  have hX := smConst (n:=n) a (X:ℝ[X])
  have hS := smConst (n:=n) a S_poly
  have hQ := smConst (n:=n) a Q_poly
  have hH : SmoothRows n a (fun z=>H_drop (seam24Prefix z)) := by
    change SmoothRows n a (fun z=>X^8+C (z 0)*X^6+C (z 1)*X^5+C (z 2)*X^3)
    exact smAdd (smAdd (smAdd (smConst (n:=n) a (X^8)) (smMul (hC 0) (smConst (n:=n) a (X^6)))) (smMul (hC 1) (smConst (n:=n) a (X^5)))) (smMul (hC 2) (smConst (n:=n) a (X^3)))
  have hg : ContDiff ℝ n (fun z : Seam24=>(seam24Prefix z).g) := by
    unfold PrefixParams.g PrefixParams.delta PrefixParams.eps seam24Prefix; fun_prop
  have hT : SmoothRows n a (fun z=>T_drop (seam24Prefix z)) := by
    change SmoothRows n a (fun z=>X^12+C (z 3)*X^10+C (z 4)*X^9+C (seam24Prefix z).g*X^7+C (z 5)*X^6+C (z 6)*X^5+C (z 7)*X^3)
    exact smAdd (smAdd (smAdd (smAdd (smAdd (smAdd (smConst (n:=n) a (X^12)) (smMul (hC 3) (smConst (n:=n) a (X^10))))
      (smMul (hC 4) (smConst (n:=n) a (X^9)))) (smMul (smC a hg.contDiffAt) (smConst (n:=n) a (X^7))))
      (smMul (hC 5) (smConst (n:=n) a (X^6)))) (smMul (hC 6) (smConst (n:=n) a (X^5)))) (smMul (hC 7) (smConst (n:=n) a (X^3)))
  have hL:SmoothRows n a (fun z=>eplusPoly (z 12) (z 13) (z 14)):=by
    unfold eplusPoly
    exact smAdd (smAdd (smMul (hC 12) hQ) (smMul (hC 13) hS)) (smMul (hC 14) hX)
  have hψ:SmoothRows n a (fun z=>eplusPoly (z 9) (z 10) (z 11)):=by
    unfold eplusPoly
    exact smAdd (smAdd (smMul (hC 9) hQ) (smMul (hC 10) hS)) (smMul (hC 11) hX)
  have hM:SmoothRows n a (fun z=>genFiniteM (seam24Prefix z) (z 8) (z 9) (z 10) (z 11) (seam24V z)):=by
    unfold genFiniteM M_B_poly
    exact smMul (smAdd (smAdd hT (smMul (hC 8) hH)) hψ) (smAdd hH hL)
  have hU : SmoothRows n a (fun z=>genSeamU (seam24Prefix z) (seam24U z)) := by
    change SmoothRows n a (fun z=>C (z 19)*T_drop (seam24Prefix z)+C (z 18)*H_drop (seam24Prefix z)+
       (C (z 17)*Q_poly+C (z 16)*S_poly+C (z 15)*X))
    exact smAdd (smAdd (smMul (hC 19) hT) (smMul (hC 18) hH))
      (smAdd (smAdd (smMul (hC 17) hQ) (smMul (hC 16) hS)) (smMul (hC 15) hX))
  have hW : SmoothRows n a (fun z=>genSeamW (seam24Prefix z) (seam24W z)) := by
    change SmoothRows n a (fun z=>C (z 23)*H_drop (seam24Prefix z)+(C (z 22)*Q_poly+C (z 21)*S_poly+C (z 20)*X))
    exact smAdd (smMul (hC 23) hH)
      (smAdd (smAdd (smMul (hC 22) hQ) (smMul (hC 21) hS)) (smMul (hC 20) hX))
  have hZ : SmoothRows n a (fun z=>divisorFiniteZ (seam24Prefix z) (z 8) (z 9) (z 10) (z 11) (seam24V z) (seam24U z) (seam24W z)) := by
    unfold divisorFiniteZ
    exact smMul (smAdd hM hU) (smAdd hT hW)
  apply contDiffAt_pi.mpr; intro i
  apply contDiffAt_pi.mpr; intro k
  fin_cases i
  · exact (contDiffAt_const : ContDiffAt ℝ n (fun _ : Seam24=>(1:ℝ[X]).coeff k.val) a)
  · exact (contDiffAt_const : ContDiffAt ℝ n (fun _ : Seam24=>(X:ℝ[X]).coeff k.val) a)
  · exact (contDiffAt_const : ContDiffAt ℝ n (fun _ : Seam24=>S_poly.coeff k.val) a)
  · exact (contDiffAt_const : ContDiffAt ℝ n (fun _ : Seam24=>Q_poly.coeff k.val) a)
  · exact hH k.val
  · exact hT k.val
  · exact hM k.val
  · exact hZ k.val

theorem continuous_divisor24Proj : Continuous divisor24Proj := by
  have hb:Continuous divisor24Basis:=
    continuous_iff_continuousAt.mpr (fun a=>(divisor24Basis_smooth a 0).continuousAt)
  let S:Set (Fin 8→E32):=Set.range divisor24Basis
  have hi:∀ G∈S,LinearIndependent ℝ G:=fun G ⟨a,ha⟩=>ha ▸ divisorFiniteBasis_independent _ _ _ _ _ _ _ _
  exact (cont_projOfFrame.continuousOn.comp (contOn_gramSchmidt8 hi) (mapsTo_univ _ _)).comp_continuous hb (fun a=>⟨a,rfl⟩)

#print axioms divisor24Basis_smooth
#print axioms continuous_divisor24Proj
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source BFiniteReturnInverseMVec
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 900000

def finiteInverseMVec (P:Mat33) : E32 := polyToE32 (finiteInverseM P)

theorem finiteInverseM_cap (P:Mat33):HasCap 20 (finiteInverseM P):=by
  unfold finiteInverseM
  exact (genFiniteM_cap _ _ _ _ _ _).1


theorem finiteInverseMVec_continuousAt (P:Mat33)
    (hd:(pivotBlock8 (shapePiv8 .product20) P).det≠0)
    (hD:(finiteInverseP P).D0_drop≠0)
    (hK:finiteFifthK (seamFifthData P)≠0) : ContinuousAt finiteInverseMVec P := by
  let z:=fun Q:Mat33=>seamFifthData Q
  let p:=fun Q:Mat33=>finiteInverseP Q
  let c:=fun Q:Mat33=>finiteFifthC (z Q)
  have hp:=bProjectorPrefixCoords_continuousAt hd
  have hpcoord (i:Fin 8):ContinuousAt (fun Q:Mat33=>bProjectorPrefixCoords Q i) P:=
    (continuous_apply i).continuousAt.comp hp
  have hz:ContinuousAt z P:=hp.prodMk
    ((continuous_apply (6:Fin 8)).continuousAt.comp (bCanonicalBasis_continuousAt hd))
  obtain ⟨hρ,hl,hs,hx,hv⟩:=seamFifth_read_continuousAt (z P) hD
  have hc:ContinuousAt c P:=(finiteFifthC_continuousAt (z P) hD hK).comp hz
  have hl':ContinuousAt (fun Q:Mat33=>seamFifthL (z Q)) P:=hl.comp hz
  have hs':ContinuousAt (fun Q:Mat33=>seamFifthS (z Q)) P:=hs.comp hz
  have hx':ContinuousAt (fun Q:Mat33=>seamFifthX (z Q)) P:=hx.comp hz
  have hρ':ContinuousAt (fun Q:Mat33=>seamFifthRho (z Q)) P:=hρ.comp hz
  have hE:ContinuousAt (fun Q=>(p Q).eps) P:=
    (hpcoord 4).sub (hpcoord 1)
  have hDel:ContinuousAt (fun Q=>(p Q).delta) P:=
    (hpcoord 3).sub (hpcoord 0)
  let pack:Mat33→Seam24:=fun Q=>seamPack (bProjectorPrefixCoords Q)
    (seamFifthRho (z Q)) (c Q) (seamFifthS (z Q)+c Q*(p Q).delta)
    (seamFifthX (z Q)+c Q*(p Q).eps) (seamFifthL (z Q)) 0 0
  have hpack:ContinuousAt pack P:=
    seamPack_continuous hp hρ' hc (hs'.add (hc.mul hDel)) (hx'.add (hc.mul hE))
      hl' continuousAt_const continuousAt_const
  have he:finiteInverseMVec=(fun Q=>divisor24Basis (pack Q) 6):=by
    funext Q
    unfold finiteInverseMVec finiteInverseM pack divisor24Basis
    rw [seamPack_prefix,seamPack_v,seamPack_u,seamPack_w]
    rfl
  rw [he]
  exact (continuous_apply (6:Fin 8)).continuousAt.comp
    (((divisor24Basis_smooth (pack P) 0).continuousAt).comp hpack)

#print axioms finiteInverseMVec_continuousAt
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source BFiniteReturnInverseContinuity
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 900000

def finiteInverseWData (P:Mat33) : SeamMovingReadInput 4 17 :=
  let z:=bProjectorPrefixCoords P
  let p:=finiteInverseP P
  let M:=finiteInverseMVec P
  (aV2Frame p,genSeamWFrame p,M,bCanonicalBasis P 7-vecProd32 M (centeredTVec z))

theorem finiteInverseWData_continuousAt (P:Mat33)
    (hd:(pivotBlock8 (shapePiv8 .product20) P).det≠0)
    (hD:(finiteInverseP P).D0_drop≠0) (hK:finiteFifthK (seamFifthData P)≠0) :
    ContinuousAt finiteInverseWData P := by
  have hp:=bProjectorPrefixCoords_continuousAt hd
  have hM:=finiteInverseMVec_continuousAt P hd hD hK
  have hT:=continuous_centeredTVec.continuousAt.comp hp
  have hY:ContinuousAt (fun Q:Mat33=>bCanonicalBasis Q 7) P :=
    (continuous_apply (7:Fin 8)).continuousAt.comp (bCanonicalBasis_continuousAt hd)
  have hPr:ContinuousAt (fun Q:Mat33=>vecProd32 (finiteInverseMVec Q)
      (centeredTVec (bProjectorPrefixCoords Q))) P :=
    ContinuousAt.comp (f:=fun Q:Mat33=>(finiteInverseMVec Q,centeredTVec (bProjectorPrefixCoords Q))) continuous_vecProd32.continuousAt (hM.prodMk hT)
  exact (continuous_aV2Frame.continuousAt.comp hp).prodMk
    ((seamWFrame_continuous.continuousAt.comp hp).prodMk (hM.prodMk (hY.sub hPr)))

theorem finiteInverseW_moving (P:Mat33) :
    finiteInverseW P=seamMovingRead (finiteInverseWData P) := by
  let p:=finiteInverseP P
  let M:=finiteInverseM P
  let Y:=bCanonicalBasis P 7
  unfold finiteInverseW finiteInverseWData seamMovingRead genSeamWRead finiteInverseMVec centeredTVec
  change edgeLeftInverse (movingEdgeColumns (aV2Frame p) (genSeamWFrame p) (polyToE32 M)) *ᵥ
      gramAnn (aV2Frame p) (polyToE32 (vecPoly32 Y-M*T_drop p)) =
    edgeLeftInverse (movingEdgeColumns (aV2Frame p) (genSeamWFrame p) (polyToE32 M)) *ᵥ
      gramAnn (aV2Frame p) (Y-vecProd32 (polyToE32 M) (polyToE32 (T_drop p)))
  have hM:HasCap 32 M:=hasCap_mono (by decide) (finiteInverseM_cap P)
  rw [vecProd32_poly _ _ hM (hasCap_mono (by decide) (hasCap_T p)),←polyToE32_vecPoly32 Y,←map_sub,polyToE32_vecPoly32]


def finiteInverseTplusW (P:Mat33) : E32 :=
  centeredTVec (bProjectorPrefixCoords P)+edgeCompVec
    (genSeamWFrame (finiteInverseP P)) (finiteInverseW P)

def finiteInverseUData (P:Mat33) : SeamMovingReadInput 5 7 :=
  let p:=finiteInverseP P
  let M:=finiteInverseMVec P
  let T:=finiteInverseTplusW P
  (genSeamOldFrame p (finiteInverseM P),genSeamUFrame p,T,bCanonicalBasis P 7-vecProd32 M T)

theorem finiteInverseUData_continuousAt (P:Mat33)
    (hd:(pivotBlock8 (shapePiv8 .product20) P).det≠0)
    (hD:(finiteInverseP P).D0_drop≠0) (hK:finiteFifthK (seamFifthData P)≠0)
    (hW:ContinuousAt finiteInverseW P) : ContinuousAt finiteInverseUData P := by
  have hp:=bProjectorPrefixCoords_continuousAt hd
  have hM:=finiteInverseMVec_continuousAt P hd hD hK
  have hT:=continuous_centeredTVec.continuousAt.comp hp
  have hWf:=seamWFrame_continuous.continuousAt.comp hp
  have hTW:ContinuousAt finiteInverseTplusW P:=
    hT.add (seamEdgeComp_continuous.continuousAt.comp (hWf.prodMk hW))
  have hY:ContinuousAt (fun Q:Mat33=>bCanonicalBasis Q 7) P:=
    (continuous_apply (7:Fin 8)).continuousAt.comp (bCanonicalBasis_continuousAt hd)
  have hPr:ContinuousAt (fun Q:Mat33=>vecProd32 (finiteInverseMVec Q) (finiteInverseTplusW Q)) P:=
    ContinuousAt.comp (f:=fun Q:Mat33=>(finiteInverseMVec Q,finiteInverseTplusW Q)) continuous_vecProd32.continuousAt (hM.prodMk hTW)
  have hOld:ContinuousAt (fun Q=>genSeamOldFrame (finiteInverseP Q) (finiteInverseM Q)) P:=by
    have h:ContinuousAt (fun Q:Mat33=>genSeamOldFrame (finiteInverseP Q) (vecPoly32 (finiteInverseMVec Q))) P:=
      ContinuousAt.comp (f:=fun Q:Mat33=>(bProjectorPrefixCoords Q,finiteInverseMVec Q))
        seamOldVec_continuous.continuousAt (hp.prodMk hM)
    apply h.congr_of_eventuallyEq
    exact Eventually.of_forall fun Q=>by
      change genSeamOldFrame (finiteInverseP Q) (finiteInverseM Q)=
        genSeamOldFrame (finiteInverseP Q) (vecPoly32 (polyToE32 (finiteInverseM Q)))
      rw [vecPoly32_polyToE32 (hasCap_mono (by decide : 20≤32) (finiteInverseM_cap Q))]
  exact hOld.prodMk ((seamUFrame_continuous.continuousAt.comp hp).prodMk (hTW.prodMk (hY.sub hPr)))

theorem finiteInverseU_moving (P:Mat33) :
    finiteInverseU P=seamMovingRead (finiteInverseUData P) := by
  let p:=finiteInverseP P
  let M:=finiteInverseM P
  let T:=T_drop p+genSeamW p (finiteInverseW P)
  let Y:=bCanonicalBasis P 7
  have hT:finiteInverseTplusW P=polyToE32 T:=by
    unfold finiteInverseTplusW centeredTVec T
    rw [genSeamWFrame_eq,map_add]
    rfl
  unfold finiteInverseU finiteInverseUData seamMovingRead genSeamURead
  change edgeLeftInverse (movingEdgeColumns (genSeamOldFrame p M) (genSeamUFrame p) (polyToE32 T)) *ᵥ
      gramAnn (genSeamOldFrame p M) (polyToE32 (vecPoly32 Y-M*T)) =
    edgeLeftInverse (movingEdgeColumns (genSeamOldFrame p M) (genSeamUFrame p) (finiteInverseTplusW P)) *ᵥ
      gramAnn (genSeamOldFrame p M) (Y-vecProd32 (polyToE32 M) (finiteInverseTplusW P))
  rw [hT]
  have hM:HasCap 32 M:=hasCap_mono (by decide) (finiteInverseM_cap P)
  have hTc:HasCap 12 T:=hasCap_add (hasCap_T p) (hasCap_mono (by decide) (genSeamW_cap p _))
  rw [vecProd32_poly _ _ hM (hasCap_mono (by decide) hTc),←polyToE32_vecPoly32 Y,←map_sub,polyToE32_vecPoly32]


/-- Open ranks for actual finite B recovery, expressed entirely in
readout coordinates of the actual projector. -/
def finiteInverseGuard (P:Mat33) : Prop :=
  (pivotBlock8 (shapePiv8 .product20) P).det≠0 ∧
  (finiteInverseP P).D0_drop≠0 ∧ finiteFifthK (seamFifthData P)≠0 ∧
  LinearIndependent ℝ (finiteInverseWData P).1 ∧
  LinearIndependent ℝ (movingEdgeColumns (finiteInverseWData P).1
    (finiteInverseWData P).2.1 (finiteInverseWData P).2.2.1) ∧
  LinearIndependent ℝ (finiteInverseUData P).1 ∧
  LinearIndependent ℝ (movingEdgeColumns (finiteInverseUData P).1
    (finiteInverseUData P).2.1 (finiteInverseUData P).2.2.1) ∧
  finiteInverseW P≠bReturnYCoords (finiteInverseP P).eps (finiteInverseP P).delta (finiteInverseCoord P).1

theorem finiteInverseCoord_continuousAt (P:Mat33) (hg:finiteInverseGuard P) :
    ContinuousAt finiteInverseCoord P := by
  obtain ⟨hd,hD,hK,hWG,hWF,hUG,hUF,hWY⟩:=hg
  have hWData:=finiteInverseWData_continuousAt P hd hD hK
  have hW:ContinuousAt finiteInverseW P:=by
    rw [show finiteInverseW=seamMovingRead ∘ finiteInverseWData from funext finiteInverseW_moving]
    exact (seamMovingRead_continuousAt _ hWG hWF).comp hWData
  have hUData:=finiteInverseUData_continuousAt P hd hD hK hW
  have hU:ContinuousAt finiteInverseU P:=by
    rw [show finiteInverseU=seamMovingRead ∘ finiteInverseUData from funext finiteInverseU_moving]
    exact (seamMovingRead_continuousAt _ hUG hUF).comp hUData
  have hp:=bProjectorPrefixCoords_continuousAt hd
  have hz:ContinuousAt seamFifthData P:=hp.prodMk
    ((continuous_apply (6:Fin 8)).continuousAt.comp (bCanonicalBasis_continuousAt hd))
  obtain ⟨hρ,hl,hs,hx,hv⟩:=seamFifth_read_continuousAt (seamFifthData P) hD
  have hc:ContinuousAt (fun Q=>finiteFifthC (seamFifthData Q)) P:=
    (finiteFifthC_continuousAt (seamFifthData P) hD hK).comp hz
  have hk:ContinuousAt (fun Q=>finiteFifthK (seamFifthData Q)) P:=
    (finiteFifthK_continuousAt (seamFifthData P) hD).comp hz
  have ha:ContinuousAt (fun Q=>![seamFifthRho (seamFifthData Q),finiteFifthC (seamFifthData Q),
      seamFifthS (seamFifthData Q),seamFifthX (seamFifthData Q)]) P:=by
    apply continuousAt_pi.mpr; intro i; fin_cases i
    · exact hρ.comp hz
    · exact hc
    · exact hs.comp hz
    · exact hx.comp hz
  exact ha.prodMk (hk.prodMk (hU.prodMk hW))

theorem finiteInverseGuard_eventually {P:Mat33} (hg:finiteInverseGuard P) :
    ∀ᶠ Q in 𝓝 P,finiteInverseGuard Q := by
  obtain ⟨hd,hD,hK,hWG,hWF,hUG,hUF,hWY⟩:=hg
  have hp:=bProjectorPrefixCoords_continuousAt hd
  have hz:ContinuousAt seamFifthData P:=hp.prodMk
    ((continuous_apply (6:Fin 8)).continuousAt.comp (bCanonicalBasis_continuousAt hd))
  have hk:ContinuousAt (fun Q=>finiteFifthK (seamFifthData Q)) P:=
    (finiteFifthK_continuousAt (seamFifthData P) hD).comp hz
  have hDcont:ContinuousAt (fun Q=>(finiteInverseP Q).D0_drop) P:=by
    have hC:Continuous (fun z:Fin 8→ℝ=>(prefixCoords z).D0_drop):=by
      unfold prefixCoords PrefixParams.D0_drop PrefixParams.D_guard PrefixParams.delta PrefixParams.eps
      fun_prop
    exact hC.continuousAt.comp hp
  have hWData:=finiteInverseWData_continuousAt P hd hD hK
  have hW:ContinuousAt finiteInverseW P:=by
    rw [show finiteInverseW=seamMovingRead ∘ finiteInverseWData from funext finiteInverseW_moving]
    exact (seamMovingRead_continuousAt _ hWG hWF).comp hWData
  have hUData:=finiteInverseUData_continuousAt P hd hD hK hW
  have hcoord:=finiteInverseCoord_continuousAt P ⟨hd,hD,hK,hWG,hWF,hUG,hUF,hWY⟩
  have hpcoord (i:Fin 8):ContinuousAt (fun Q:Mat33=>bProjectorPrefixCoords Q i) P:=
    (continuous_apply i).continuousAt.comp hp
  have hE:ContinuousAt (fun Q=>(finiteInverseP Q).eps) P:=(hpcoord 4).sub (hpcoord 1)
  have hDel:ContinuousAt (fun Q=>(finiteInverseP Q).delta) P:=(hpcoord 3).sub (hpcoord 0)
  have ha (i:Fin 4):ContinuousAt (fun Q=>(finiteInverseCoord Q).1 i) P:=
    (continuous_apply i).continuousAt.comp (continuous_fst.continuousAt.comp hcoord)
  have hY:ContinuousAt (fun Q=>bReturnYCoords (finiteInverseP Q).eps (finiteInverseP Q).delta
      (finiteInverseCoord Q).1) P:=by
    apply continuousAt_pi.mpr;intro i;fin_cases i
    · exact (ha 3).add ((ha 1).mul hE)
    · exact (ha 2).add ((ha 1).mul hDel)
    · exact ha 1
    · exact ha 0
  have hdet:ContinuousAt (fun Q:Mat33=>(pivotBlock8 (shapePiv8 .product20) Q).det) P:=by
    have hc:Continuous (fun Q:Mat33=>(pivotBlock8 (shapePiv8 .product20) Q).det):=by
      apply Continuous.matrix_det
      apply continuous_matrix
      intro i j
      exact (continuous_apply _).comp (continuous_apply _)
    exact hc.continuousAt
  have hWYev:∀ᶠ Q in 𝓝 P,finiteInverseW Q≠bReturnYCoords (finiteInverseP Q).eps
      (finiteInverseP Q).delta (finiteInverseCoord Q).1 :=
    (hW.prodMk hY).eventually_mem ((isOpen_ne_fun (continuous_fst:Continuous (Prod.fst:(Fin 4→ℝ)×(Fin 4→ℝ)→Fin 4→ℝ))
      continuous_snd).mem_nhds hWY)
  filter_upwards [hdet.eventually_ne hd,hDcont.eventually_ne hD,hk.eventually_ne hK,
    hWData.tendsto.eventually (seamMovingRead_eventual_rank _ hWG hWF),
    hUData.tendsto.eventually (seamMovingRead_eventual_rank _ hUG hUF),
    hWYev] with Q hQd hQD hQK hQR hQU hQWY
  exact ⟨hQd,hQD,hQK,hQR.1,hQR.2,hQU.1,hQU.2,hQWY⟩

#print axioms finiteInverseU_moving
#print axioms finiteInverseCoord_continuousAt
#print axioms finiteInverseGuard_eventually
#print axioms finiteInverseWData_continuousAt
#print axioms finiteInverseW_moving
#print axioms finiteInverseUData_continuousAt
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

-- Source DropUnion.BOrdinaryAffineHomeo
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

def BOrdinaryShift (t:ℝ) (P:BOrdinary) : BOrdinary := ⟨affineSpaceProj t P.val,affineSpaceProj_BOrdinary t P.property⟩

theorem continuous_BOrdinaryRead : Continuous (fun P:BOrdinary=>bCanonicalBasis P.val) := by
  apply continuous_iff_continuousAt.mpr
  intro P
  exact ContinuousAt.comp (f := fun Q:BOrdinary=>Q.val) (bCanonicalBasis_continuousAt P.property.2) continuous_subtypeVal.continuousAt

/-- Joint real affine action in the ordinary compactified B topology. -/
theorem continuous_BOrdinaryShift : Continuous (fun z:ℝ×BOrdinary=>BOrdinaryShift z.1 z.2) := by
  let f : ℝ×BOrdinary→Fin 8→E32 := fun z i=>shiftVecLin z.1 (bCanonicalBasis z.2.val i)
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    have hi : Continuous (fun Q:BOrdinary=>bCanonicalBasis Q.val i) := (continuous_apply i).comp continuous_BOrdinaryRead
    have hpair : Continuous (fun z:ℝ×BOrdinary=>(z.1,bCanonicalBasis z.2.val i)) := continuous_fst.prodMk (hi.comp continuous_snd)
    exact Continuous.comp (f := fun z:ℝ×BOrdinary=>(z.1,bCanonicalBasis z.2.val i)) (g:=fun z:ℝ×E32=>shiftVec32 z.1 z.2) continuous_shiftVec32 hpair
  let S : Set (Fin 8→E32) := Set.range f
  have hLI : ∀ G∈S,LinearIndependent ℝ G := by
    rintro _ ⟨z,rfl⟩
    exact (pivotReadBasis8_independent (shapePiv8 .product20) z.2.property.2).map' (shiftVecLin z.1) (LinearMap.ker_eq_bot.mpr (shiftVecLin_inj z.1))
  have hgs : ContinuousOn (fun G=>projOfFrame (gramSchmidt8 G)) S :=
    cont_projOfFrame.continuousOn.comp (contOn_gramSchmidt8 hLI) (mapsTo_univ _ _)
  have hc : Continuous (fun z=>projOfFrame (gramSchmidt8 (f z))) := hgs.comp_continuous hf (fun z=>⟨z,rfl⟩)
  have he : (fun z:ℝ×BOrdinary=>(BOrdinaryShift z.1 z.2).val)=(fun z=>projOfFrame (gramSchmidt8 (f z))) := by
    funext z
    exact affineSpaceProj_chart z.1 (shapePiv8 .product20) (OmegaB_subset_Gr8 z.2.property.1) z.2.property.2
  have hc' : Continuous (fun z:ℝ×BOrdinary=>(BOrdinaryShift z.1 z.2).val) := he ▸ hc
  exact Continuous.subtype_mk hc' _

lemma BOrdinaryShift_inverse (t:ℝ) (P:BOrdinary) : BOrdinaryShift (-t) (BOrdinaryShift t P)=P := by
  apply Subtype.ext
  exact affineSpaceProj_inverse t (OmegaB_subset_Gr8 P.property.1)

/-- The fixed free center shift is a homeomorphism of the true relative ordinary B chart. -/
def BOrdinaryShiftHomeo (t:ℝ) : BOrdinary ≃ₜ BOrdinary where
  toFun := BOrdinaryShift t
  invFun := BOrdinaryShift (-t)
  left_inv := BOrdinaryShift_inverse t
  right_inv P := by simpa only [neg_neg] using BOrdinaryShift_inverse (-t) P
  continuous_toFun := by
    exact Continuous.comp (f:=fun P:BOrdinary=>(t,P)) (g:=fun z:ℝ×BOrdinary=>BOrdinaryShift z.1 z.2) continuous_BOrdinaryShift (continuous_const.prodMk continuous_id)
  continuous_invFun := by
    exact Continuous.comp (f:=fun P:BOrdinary=>(-t,P)) (g:=fun z:ℝ×BOrdinary=>BOrdinaryShift z.1 z.2) continuous_BOrdinaryShift (continuous_const.prodMk continuous_id)

/-- Joint affine change with the free center parameter retained. Relative open
sets and chart neighborhoods are carried homeomorphically by this actual map. -/
def BOrdinaryJointShiftHomeo : (ℝ×BOrdinary) ≃ₜ (ℝ×BOrdinary) where
  toFun z := (z.1,BOrdinaryShift z.1 z.2)
  invFun z := (z.1,BOrdinaryShift (-z.1) z.2)
  left_inv z := Prod.ext rfl (BOrdinaryShift_inverse z.1 z.2)
  right_inv z := Prod.ext rfl (by simpa only [neg_neg] using BOrdinaryShift_inverse (-z.1) z.2)
  continuous_toFun := continuous_fst.prodMk continuous_BOrdinaryShift
  continuous_invFun := by
    have h : Continuous (fun z:ℝ×BOrdinary=>BOrdinaryShift (-z.1) z.2):=
      Continuous.comp (f:=fun z:ℝ×BOrdinary=>(-z.1,z.2)) (g:=fun z:ℝ×BOrdinary=>BOrdinaryShift z.1 z.2) continuous_BOrdinaryShift (continuous_fst.neg.prodMk continuous_snd)
    exact continuous_fst.prodMk h

#print axioms continuous_BOrdinaryShift
#print axioms BOrdinaryJointShiftHomeo
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5

-- Source DropUnion.BOrdinaryCenterAction
section PhysicalPart6
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Filter Topology
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

lemma shiftVec32_quartic_cubic (x:E32) (hx:vecCap 4 x) (hx4:x 4=1) (t:ℝ) :
    shiftVec32 t x 3=x 3+4*t := by
  rw [shiftVec32_formula]
  let f : Fin 33→ℝ := fun j=>x j*t^(j.val-(3:Fin 33).val)*(j.val.choose (3:Fin 33).val : ℝ)
  change ∑ j:Fin 33,f j=x 3+4*t
  have h3 : f 3=x 3 := by norm_num [f]
  have h4 : f 4=4*t := by norm_num [f,hx4]; ring
  have h3mem : (3:Fin 33)∈Finset.univ := Finset.mem_univ _
  have h4mem : (4:Fin 33)∈Finset.univ.erase (3:Fin 33) := by simp
  rw [←Finset.sum_erase_add _ _ h3mem,←Finset.sum_erase_add _ _ h4mem,h3,h4]
  have hz : ∑ j∈(Finset.univ.erase (3:Fin 33)).erase (4:Fin 33),f j=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hj4 : j≠4 := (Finset.mem_erase.mp hj).1
    have hj3 : j≠3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    by_cases h : j.val<3
    · simp [f,Nat.choose_eq_zero_of_lt h]
    · have hjgt : 4<j.val := by omega
      simp [f,hx j hjgt]
  rw [hz]; ring

/-- Recovering the true quartic center commutes with arbitrary real affine shift. -/
theorem bProjectorCenter_affine (t:ℝ) {P:Mat33} (hP:P∈BOrdinary) :
    bProjectorCenter (affineSpaceProj t P)=bProjectorCenter P-t := by
  let d := shapePiv8 .product20
  let P' := affineSpaceProj t P
  let G := bCanonicalBasis P
  let B := bCanonicalBasis P'
  let y := shiftVec32 t (G 3)
  have hp' := affineSpaceProj_BOrdinary t hP
  have hG := OmegaB_subset_Gr8 hP.1
  have hG' := affineSpaceProj_Gr8 t hG
  have hfixOriginal : G 3∈subspaceOfProj P := by
    rw [mem_subspaceOfProj_iff]
    exact pivotReadBasis8_fixes d hG 3
  have hy : y∈subspaceOfProj P' := by
    rw [affineSpaceProj_subspace t hG]
    exact ⟨G 3,hfixOriginal,rfl⟩
  have hfix : matVec33 P' y=y := (mem_subspaceOfProj_iff P' y).mp hy
  have hrec := pivotReadBasis8_reconstruct d hG' hp'.2 hfix
  change y=∑ j:Fin 8,y (d j) • B j at hrec
  have hxcap : vecCap 4 (G 3) := bOrdinaryCanon_degree_cap hP 3
  have hx4 : G 3 4=1 := (pivotReadBasis8_coords d hP.2 3 3).trans (by simp)
  have hycap : vecCap 4 y := by
    change vecCap 4 (shiftVec32 t (G 3))
    have hcap : HasCap 4 (vecPoly32 (G 3)) := bOrdinaryCanon_poly_cap hP 3
    rw [←polyToE32_vecPoly32 (G 3),shiftVec32_poly _ (hasCap_mono (by decide : 4≤32) hcap)]
    exact vecCap_polyToE32 (shiftPoly_cap hcap t)
  have hy4 : y (d 3)=1 := by
    change shiftVec32 t (G 3) 4=1
    have hcap : HasCap 4 (vecPoly32 (G 3)) := bOrdinaryCanon_poly_cap hP 3
    rw [←polyToE32_vecPoly32 (G 3),shiftVec32_poly _ (hasCap_mono (by decide : 4≤32) hcap)]
    exact shiftPoly_monicTop hcap (bOrdinaryCanon_poly_top hP 3) t
  have hrow := congrFun hrec (3:Fin 33)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hrow
  rw [Finset.sum_eq_single (3:Fin 8)] at hrow
  · rw [hy4,one_mul] at hrow
    have hs := shiftVec32_quartic_cubic (G 3) hxcap hx4 t
    change y 3=G 3 3+4*t at hs
    unfold bProjectorCenter
    change -B 3 3/4= -G 3 3/4-t
    linarith
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hjlt|hjgt
    · have hl : wirePivotDeg .product20 j < 3 := by
        have hjv : j.val<3 := hjlt
        have hh : j.val=0 ∨ j.val=1 ∨ j.val=2 := by omega
        rcases hh with h|h|h
        · have he : j=0 := Fin.ext h; subst j; decide
        · have he : j=1 := Fin.ext h; subst j; decide
        · have he : j=2 := Fin.ext h; subst j; decide
      have hz : B j 3=0 := bOrdinaryCanon_degree_cap hp' j _ hl
      rw [hz,mul_zero]
    · have hl : 4<(d j).val := (wirePolyBasis35_triangular .product20 0).1 hjgt
      rw [hycap _ hl,zero_mul]
  · simp

#print axioms shiftVec32_quartic_cubic
#print axioms bProjectorCenter_affine
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart6

-- Source DropUnion.BOrdinaryCenterSplit
section PhysicalPart7
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

def BCenterCoord (P:BOrdinary) : ℝ := bProjectorCenter P.val

def BCenteredOrdinary : Set BOrdinary := {P | BCenterCoord P=0}

lemma BCenterCoord_shift (t:ℝ) (P:BOrdinary) : BCenterCoord (BOrdinaryShift t P)=BCenterCoord P-t := bProjectorCenter_affine t P.property

theorem continuous_BCenterCoord : Continuous BCenterCoord := by
  apply continuous_iff_continuousAt.mpr
  intro P
  exact ContinuousAt.comp (f:=fun Q:BOrdinary=>Q.val) (bProjectorCenter_continuousAt P.property.2) continuous_subtypeVal.continuousAt

def BCenterSplit (P:BOrdinary) : ℝ×BCenteredOrdinary :=
  (BCenterCoord P,⟨BOrdinaryShift (BCenterCoord P) P,by
    change BCenterCoord (BOrdinaryShift (BCenterCoord P) P)=0
    rw [BCenterCoord_shift,sub_self]⟩)

def BCenterJoin (z:ℝ×BCenteredOrdinary) : BOrdinary := BOrdinaryShift (-z.1) z.2.val

lemma BCenterJoin_split (P:BOrdinary) : BCenterJoin (BCenterSplit P)=P := BOrdinaryShift_inverse (BCenterCoord P) P

lemma BCenterSplit_join (z:ℝ×BCenteredOrdinary) : BCenterSplit (BCenterJoin z)=z := by
  have hc : BCenterCoord (BCenterJoin z)=z.1 := by
    unfold BCenterJoin
    rw [BCenterCoord_shift,z.2.property,zero_sub,neg_neg]
  apply Prod.ext hc
  apply Subtype.ext
  change BOrdinaryShift (BCenterCoord (BCenterJoin z)) (BCenterJoin z)=z.2.val
  rw [hc]
  unfold BCenterJoin
  simpa only [neg_neg] using BOrdinaryShift_inverse (-z.1) z.2.val

theorem continuous_BCenterJoin : Continuous BCenterJoin := by
  have hp : Continuous (fun z:ℝ×BCenteredOrdinary=>(-z.1,z.2.val)) := continuous_fst.neg.prodMk (continuous_subtypeVal.comp continuous_snd)
  exact Continuous.comp (f:=fun z:ℝ×BCenteredOrdinary=>(-z.1,z.2.val)) (g:=fun z:ℝ×BOrdinary=>BOrdinaryShift z.1 z.2) continuous_BOrdinaryShift hp

theorem continuous_BCenterSplit : Continuous BCenterSplit := by
  have hp : Continuous (fun P:BOrdinary=>(BCenterCoord P,P)) := continuous_BCenterCoord.prodMk continuous_id
  have hs : Continuous (fun P:BOrdinary=>BOrdinaryShift (BCenterCoord P) P) :=
    Continuous.comp (f:=fun P:BOrdinary=>(BCenterCoord P,P)) (g:=fun z:ℝ×BOrdinary=>BOrdinaryShift z.1 z.2) continuous_BOrdinaryShift hp
  have hc : Continuous (fun P:BOrdinary=>(BCenterSplit P).2) := Continuous.subtype_mk hs _
  exact continuous_BCenterCoord.prodMk hc

/-- True relative ordinary B chart splits as the real free center times its centered slice.
This is a homeomorphism of the actual compactified family, not only a forward parameter map. -/
def BOrdinaryCenterHomeo : (ℝ×BCenteredOrdinary) ≃ₜ BOrdinary where
  toFun := BCenterJoin
  invFun := BCenterSplit
  left_inv := BCenterSplit_join
  right_inv := BCenterJoin_split
  continuous_toFun := continuous_BCenterJoin
  continuous_invFun := continuous_BCenterSplit

/-- Any centered relative open neighborhood extends to a relative open neighborhood
with a free centering parameter, via the exact original affine-space chart. -/
theorem BCenterJoin_open {U:Set BCenteredOrdinary} (hU:IsOpen U) (I:Set ℝ) (hI:IsOpen I) :
    IsOpen (BCenterJoin '' (I×ˢU)) := BOrdinaryCenterHomeo.isOpenMap _ (hI.prod hU)

#print axioms BOrdinaryCenterHomeo
#print axioms BCenterJoin_open
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart7
