module
public import Ch4Geom.M021
public import Ch4Geom.M024
public import Ch4Geom.M023
public import Ch4Geom.M015
public import Ch4Geom.M011

-- Source DropUnion.ATerminalMeanContinuous
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
open scoped Matrix
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

lemma aV2Frame_formula (z:Fin 8→ℝ) :
    aV2Frame (prefixCoords z) =
    ![polyToE32 1,polyToE32 X,polyToE32 S_poly,polyToE32 Q_poly,centeredHVec z,centeredTVec z,
      vecProd32 (centeredTVec z) (centeredTVec z),vecProd32 (centeredTVec z) (centeredHVec z),
      vecProd32 (centeredTVec z) (polyToE32 Q_poly),vecProd32 (centeredTVec z) (polyToE32 S_poly),
      vecProd32 (centeredTVec z) (polyToE32 X),vecProd32 (centeredHVec z) (centeredHVec z),
      vecProd32 (centeredHVec z) (polyToE32 S_poly),vecProd32 (centeredHVec z) (polyToE32 X),
      vecProd32 (polyToE32 Q_poly) (polyToE32 S_poly),vecProd32 (polyToE32 Q_poly) (polyToE32 X),polyToE32 (X^3)] := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change polyToE32 ((T_drop (prefixCoords z))^2)=vecProd32 (polyToE32 (T_drop (prefixCoords z))) (polyToE32 (T_drop (prefixCoords z)))
    rw [vecProd32_poly _ _ (hasCap_mono (by decide) (hasCap_T _)) (hasCap_mono (by decide) (hasCap_T _)),pow_two]
  · change polyToE32 ((T_drop (prefixCoords z))*(H_drop (prefixCoords z)))=vecProd32 (polyToE32 (T_drop (prefixCoords z))) (polyToE32 (H_drop (prefixCoords z)))
    rw [vecProd32_poly _ _ (hasCap_mono (by decide) (hasCap_T _)) (hasCap_mono (by decide) (hasCap_H _))]
  · change polyToE32 ((T_drop (prefixCoords z))*(Q_poly))=vecProd32 (polyToE32 (T_drop (prefixCoords z))) (polyToE32 (Q_poly))
    rw [vecProd32_poly _ _ (hasCap_mono (by decide) (hasCap_T _)) (hasCap_mono (by decide) (hasCap_Q))]
  · change polyToE32 ((T_drop (prefixCoords z))*(S_poly))=vecProd32 (polyToE32 (T_drop (prefixCoords z))) (polyToE32 (S_poly))
    rw [vecProd32_poly _ _ (hasCap_mono (by decide) (hasCap_T _)) (hasCap_mono (by decide) (hasCap_S))]
  · change polyToE32 ((T_drop (prefixCoords z))*(X))=vecProd32 (polyToE32 (T_drop (prefixCoords z))) (polyToE32 (X))
    rw [vecProd32_poly _ _ (hasCap_mono (by decide) (hasCap_T _)) (hasCap_mono (by decide) (hasCap_X))]
  · change polyToE32 ((H_drop (prefixCoords z))^2)=vecProd32 (polyToE32 (H_drop (prefixCoords z))) (polyToE32 (H_drop (prefixCoords z)))
    rw [vecProd32_poly _ _ (hasCap_mono (by decide) (hasCap_H _)) (hasCap_mono (by decide) (hasCap_H _)),pow_two]
  · change polyToE32 ((H_drop (prefixCoords z))*(S_poly))=vecProd32 (polyToE32 (H_drop (prefixCoords z))) (polyToE32 (S_poly))
    rw [vecProd32_poly _ _ (hasCap_mono (by decide) (hasCap_H _)) (hasCap_mono (by decide) (hasCap_S))]
  · change polyToE32 ((H_drop (prefixCoords z))*(X))=vecProd32 (polyToE32 (H_drop (prefixCoords z))) (polyToE32 (X))
    rw [vecProd32_poly _ _ (hasCap_mono (by decide) (hasCap_H _)) (hasCap_mono (by decide) (hasCap_X))]
  · change polyToE32 ((Q_poly)*(S_poly))=vecProd32 (polyToE32 (Q_poly)) (polyToE32 (S_poly))
    rw [vecProd32_poly _ _ (hasCap_mono (by decide) (hasCap_Q)) (hasCap_mono (by decide) (hasCap_S))]
  · change polyToE32 ((Q_poly)*(X))=vecProd32 (polyToE32 (Q_poly)) (polyToE32 (X))
    rw [vecProd32_poly _ _ (hasCap_mono (by decide) (hasCap_Q)) (hasCap_mono (by decide) (hasCap_X))]
  · rfl

lemma continuous_vecProd32_comp {T:Type*} [TopologicalSpace T] {x y:T→E32}
    (hx:Continuous x) (hy:Continuous y) : Continuous (fun t=>vecProd32 (x t) (y t)) := by
  change Continuous ((fun z:E32×E32=>vecProd32 z.1 z.2) ∘ (fun t:T=>(x t,y t)))
  exact continuous_vecProd32.comp (hx.prodMk hy)

theorem continuous_aV2Frame : Continuous (fun z:Fin 8→ℝ=>aV2Frame (prefixCoords z)) := by
  apply continuous_pi
  intro i
  simp only [aV2Frame_formula]
  fin_cases i
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_centeredHVec
  · exact continuous_centeredTVec
  · exact continuous_vecProd32_comp continuous_centeredTVec continuous_centeredTVec
  · exact continuous_vecProd32_comp continuous_centeredTVec continuous_centeredHVec
  · exact continuous_vecProd32_comp continuous_centeredTVec continuous_const
  · exact continuous_vecProd32_comp continuous_centeredTVec continuous_const
  · exact continuous_vecProd32_comp continuous_centeredTVec continuous_const
  · exact continuous_vecProd32_comp continuous_centeredHVec continuous_centeredHVec
  · exact continuous_vecProd32_comp continuous_centeredHVec continuous_const
  · exact continuous_vecProd32_comp continuous_centeredHVec continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const

abbrev ATerminalReadInput := (Fin 8→ℝ)×E32×E32
def aTermReadFrame (w:ATerminalReadInput) : Fin 5→E32 :=
  movingEdgeColumns (aV2Frame (prefixCoords w.1)) (aSquareFullFrame (prefixCoords w.1)) ((2:ℝ) • w.2.1)
def aTermReadTarget (w:ATerminalReadInput) : E32 :=
  gramAnn (aV2Frame (prefixCoords w.1)) (w.2.2-vecProd32 w.2.1 w.2.1)
def aTermReadVec (w:ATerminalReadInput) : Fin 5→ℝ :=
  edgeLeftInverse (aTermReadFrame w) *ᵥ aTermReadTarget w

lemma aTermFrame_contAt (w:ATerminalReadInput)
    (hG:LinearIndependent ℝ (aV2Frame (prefixCoords w.1))) :
    ContinuousAt aTermReadFrame w := by
  have hGT : Continuous (fun w:ATerminalReadInput=>aV2Frame (prefixCoords w.1)) := continuous_aV2Frame.comp continuous_fst
  have hBT : Continuous (fun w:ATerminalReadInput=>aSquareFullFrame (prefixCoords w.1)) := continuous_aSquareFullFrame.comp continuous_fst
  have hD0 : Continuous (fun w:ATerminalReadInput=>w.2.1) := continuous_fst.comp continuous_snd
  have hDT : Continuous (fun w:ATerminalReadInput=>(2:ℝ) • w.2.1) := by
    change Continuous ((fun _ : ATerminalReadInput=>(2:ℝ)) • (fun w:ATerminalReadInput=>w.2.1))
    exact continuous_const.smul hD0
  exact movingEdgeColumns_tendsto hG hGT.continuousAt hBT.continuousAt hDT.continuousAt

lemma aTermTarget_contAt (w:ATerminalReadInput)
    (hG:LinearIndependent ℝ (aV2Frame (prefixCoords w.1))) :
    ContinuousAt aTermReadTarget w := by
  have hGT : Continuous (fun w:ATerminalReadInput=>aV2Frame (prefixCoords w.1)) := continuous_aV2Frame.comp continuous_fst
  have hAnn := ContinuousAt.comp (f := fun w:ATerminalReadInput=>aV2Frame (prefixCoords w.1)) (gramAnnMatrix_continuousAt hG) hGT.continuousAt
  have hM : Continuous (fun w:ATerminalReadInput=>w.2.1) := continuous_fst.comp continuous_snd
  have hm : Continuous (fun w:ATerminalReadInput=>w.2.2-vecProd32 w.2.1 w.2.1) :=
    (continuous_snd.comp continuous_snd).sub (continuous_vecProd32_comp hM hM)
  have hmv : Continuous (fun z:Mat33×E32=>matVec33 z.1 z.2) := by
    open StructureCompetition.SemiGeometry StructureCompetition.RealProjection in
    exact pmap_continuous pmap_matVec33
  exact hmv.continuousAt.comp (hAnn.prodMk hm.continuousAt)

lemma aTermReadVec_contAt_aux (w:ATerminalReadInput)
    (hG:LinearIndependent ℝ (aV2Frame (prefixCoords w.1)))
    (hF:LinearIndependent ℝ (aTermReadFrame w)) :
    ContinuousAt aTermReadVec w := by
  have hI := (edgeLeftInverse_continuousAt hF).comp (aTermFrame_contAt w hG)
  have hY:=aTermTarget_contAt w hG
  have hfinal : Continuous (fun z:Matrix (Fin 5) (Fin 33) ℝ×E32=>z.1 *ᵥ z.2) := by
    apply continuous_pi; intro i
    change Continuous (fun z:Matrix (Fin 5) (Fin 33) ℝ×E32=>∑ j:Fin 33,z.1 i j*z.2 j)
    exact continuous_finsetSum _ (fun j _=>((continuous_apply j).comp ((continuous_apply i).comp
      (continuous_fst : Continuous (Prod.fst : Matrix (Fin 5) (Fin 33) ℝ×E32→Matrix (Fin 5) (Fin 33) ℝ)))).mul
      ((continuous_apply j).comp continuous_snd))
  exact hfinal.continuousAt.comp (hI.prodMk hY)

theorem aTermReadVec_contAt (z:Fin 8→ℝ) (M Y:ℝ[X]) (a b ω:ℝ) {P:ℝ[X]}
    (hP:P∈EPlus_sub) (hω:(prefixCoords z).h+a-(prefixCoords z).d0≠0)
    (hD:(prefixCoords z).D_guard a b≠0) (hD0:(prefixCoords z).D0_drop≠0)
    (hM:M=M_A_poly (prefixCoords z) a b ω P) :
    ContinuousAt aTermReadVec (z,polyToE32 M,polyToE32 Y) := by
  subst M
  apply aTermReadVec_contAt_aux
  · exact centered_V2_vecBasis_independent _ hD0
  · exact aActualMeanColumns_independent _ _ _ _ hP hω hD hD0

lemma aTermReadVec_poly (z:Fin 8→ℝ) (M Y:ℝ[X]) (hM:HasCap 32 M) :
    aTermReadVec (z,polyToE32 M,polyToE32 Y)=aTerminalMeanRead (prefixCoords z) M Y := by
  unfold aTermReadVec aTermReadTarget aTermReadFrame aTerminalMeanRead
  rw [vecProd32_poly _ _ hM hM,←pow_two]
  rfl

#print axioms aTermReadVec_contAt
#print axioms aTermReadVec_poly
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source BGeneralSeamReadContinuous
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Topology Filter
noncomputable section
set_option maxHeartbeats 500000

abbrev SeamMovingReadInput (r s : ℕ) := (Fin s→E32)×(Fin r→E32)×E32×E32
def seamMovingRead {r s : ℕ} (z : SeamMovingReadInput r s) : Fin r→ℝ :=
  edgeLeftInverse (movingEdgeColumns z.1 z.2.1 z.2.2.1) *ᵥ gramAnn z.1 z.2.2.2

theorem seamMovingRead_continuousAt {r s : ℕ} (z : SeamMovingReadInput r s)
    (hG : LinearIndependent ℝ z.1)
    (hF : LinearIndependent ℝ (movingEdgeColumns z.1 z.2.1 z.2.2.1)) :
    ContinuousAt seamMovingRead z := by
  have hGT : Continuous (fun z:SeamMovingReadInput r s=>z.1) := continuous_fst
  have hBT : Continuous (fun z:SeamMovingReadInput r s=>z.2.1) := continuous_fst.comp continuous_snd
  have hDT : Continuous (fun z:SeamMovingReadInput r s=>z.2.2.1) := continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hYT : Continuous (fun z:SeamMovingReadInput r s=>z.2.2.2) := continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hFrame : ContinuousAt (fun z:SeamMovingReadInput r s=>movingEdgeColumns z.1 z.2.1 z.2.2.1) z :=
    movingEdgeColumns_tendsto hG hGT.continuousAt hBT.continuousAt hDT.continuousAt
  have hI : ContinuousAt (fun t:SeamMovingReadInput r s=>edgeLeftInverse (movingEdgeColumns t.1 t.2.1 t.2.2.1)) z :=
    ContinuousAt.comp (f:=fun t:SeamMovingReadInput r s=>movingEdgeColumns t.1 t.2.1 t.2.2.1) (edgeLeftInverse_continuousAt hF) hFrame
  have hAnn := (gramAnnMatrix_continuousAt hG).comp hGT.continuousAt
  have hmv : Continuous (fun v:Mat33×E32=>matVec33 v.1 v.2) := by
    open StructureCompetition.SemiGeometry StructureCompetition.RealProjection in
    exact pmap_continuous pmap_matVec33
  have hY : ContinuousAt (fun z:SeamMovingReadInput r s=>gramAnn z.1 z.2.2.2) z :=
    hmv.continuousAt.comp (hAnn.prodMk hYT.continuousAt)
  have hfinal : Continuous (fun z:Matrix (Fin r) (Fin 33) ℝ×E32=>z.1 *ᵥ z.2) := by
    apply continuous_pi; intro i
    change Continuous (fun z:Matrix (Fin r) (Fin 33) ℝ×E32=>∑ j:Fin 33,z.1 i j*z.2 j)
    exact continuous_finsetSum _ (fun j _=>((continuous_apply j).comp ((continuous_apply i).comp
      (continuous_fst : Continuous (Prod.fst : Matrix (Fin r) (Fin 33) ℝ×E32→Matrix (Fin r) (Fin 33) ℝ)))).mul
      ((continuous_apply j).comp continuous_snd))
  exact hfinal.continuousAt.comp (hI.prodMk hY)

theorem seamMovingRead_eventual_rank {r s : ℕ} (z : SeamMovingReadInput r s)
    (hG : LinearIndependent ℝ z.1)
    (hF : LinearIndependent ℝ (movingEdgeColumns z.1 z.2.1 z.2.2.1)) :
    ∀ᶠ t in 𝓝 z, LinearIndependent ℝ t.1 ∧ LinearIndependent ℝ (movingEdgeColumns t.1 t.2.1 t.2.2.1) := by
  have hGT : Continuous (fun z:SeamMovingReadInput r s=>z.1) := continuous_fst
  have hBT : Continuous (fun z:SeamMovingReadInput r s=>z.2.1) := continuous_fst.comp continuous_snd
  have hDT : Continuous (fun z:SeamMovingReadInput r s=>z.2.2.1) := continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hFrame : ContinuousAt (fun z:SeamMovingReadInput r s=>movingEdgeColumns z.1 z.2.1 z.2.2.1) z :=
    movingEdgeColumns_tendsto hG hGT.continuousAt hBT.continuousAt hDT.continuousAt
  have hGc : Continuous (fun z:SeamMovingReadInput r s=>(coeffGram z.1).det) := continuous_coeffGram.matrix_det.comp hGT
  have hFc : ContinuousAt (fun z:SeamMovingReadInput r s=>(coeffGram (movingEdgeColumns z.1 z.2.1 z.2.2.1)).det) z :=
    continuous_coeffGram.matrix_det.continuousAt.comp hFrame
  have hGe := hGc.continuousAt.eventually_ne (coeffGram_det_ne hG)
  have hFe := hFc.eventually_ne (coeffGram_det_ne hF)
  have hInv (n:ℕ) (G:Fin n→E32) (h:(coeffGram G).det≠0) : LinearIndependent ℝ G := by
    apply Matrix.mulVec_injective_iff.mp
    have hI := Matrix.mulVec_injective_iff_isUnit.mpr ((coeffGram G).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h))
    intro x y hxy
    change coeffColumns G *ᵥ x=coeffColumns G *ᵥ y at hxy
    apply hI
    unfold coeffGram
    rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,hxy]
  filter_upwards [hGe,hFe] with t ht hs
  exact ⟨hInv _ _ ht,hInv _ _ hs⟩

#print axioms seamMovingRead_continuousAt
#print axioms seamMovingRead_eventual_rank
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source BGeneralSeamFifthContinuous
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Set Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 500000

abbrev SeamFifthInput := (Fin 8→ℝ)×E32
private def RRows (z : SeamFifthInput) (F : SeamFifthInput→ℝ[X]) : Prop :=
    ∀ n : ℕ, ContinuousAt (fun t=>(F t).coeff n) z
private theorem rnConst (z : SeamFifthInput) (P : ℝ[X]) : RRows z (fun _=>P) :=
  fun _=>continuousAt_const
private theorem rnC {z : SeamFifthInput} {f : SeamFifthInput→ℝ} (hf : ContinuousAt f z) :
    RRows z (fun t=>C (f t)) := by
  intro n
  cases n with
  | zero => simpa only [coeff_C_zero] using hf
  | succ n => simpa only [coeff_C_succ] using (continuousAt_const : ContinuousAt (fun _ : SeamFifthInput=>(0:ℝ)) z)
private theorem rnAdd {z : SeamFifthInput} {F G : SeamFifthInput→ℝ[X]} (hF : RRows z F) (hG : RRows z G) :
    RRows z (fun t=>F t+G t) := by intro n; simp only [coeff_add]; exact (hF n).add (hG n)
private theorem rnSub {z : SeamFifthInput} {F G : SeamFifthInput→ℝ[X]} (hF : RRows z F) (hG : RRows z G) :
    RRows z (fun t=>F t-G t) := by intro n; simp only [coeff_sub]; exact (hF n).sub (hG n)
private theorem rnMul {z : SeamFifthInput} {F G : SeamFifthInput→ℝ[X]} (hF : RRows z F) (hG : RRows z G) :
    RRows z (fun t=>F t*G t) := by
  intro n
  simp only [coeff_mul]
  have hsum (s : Finset (ℕ×ℕ)) : ContinuousAt (fun z=>∑ ij∈s,(F z).coeff ij.1*(G z).coeff ij.2) z := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using continuousAt_const
    | @insert ij s hij ih =>
      simp only [Finset.sum_insert hij]
      exact ((hF ij.1).mul (hG ij.2)).add ih
  exact hsum _

private theorem rnH (z : SeamFifthInput) : RRows z (fun t=>H_drop (prefixCoords t.1)) := by
  intro n
  by_cases hn:n<33
  · exact ((continuous_apply (⟨n,hn⟩:Fin 33)).comp (continuous_centeredHVec.comp continuous_fst)).continuousAt
  · have he : (fun t:SeamFifthInput=>(H_drop (prefixCoords t.1)).coeff n)=fun _=>0 := by funext t; exact hasCap_H _ n (by omega)
    rw [he]; exact continuousAt_const
private theorem rnT (z : SeamFifthInput) : RRows z (fun t=>T_drop (prefixCoords t.1)) := by
  intro n
  by_cases hn:n<33
  · exact ((continuous_apply (⟨n,hn⟩:Fin 33)).comp (continuous_centeredTVec.comp continuous_fst)).continuousAt
  · have he : (fun t:SeamFifthInput=>(T_drop (prefixCoords t.1)).coeff n)=fun _=>0 := by funext t; exact hasCap_T _ n (by omega)
    rw [he]; exact continuousAt_const
private theorem rnP (z : SeamFifthInput) : RRows z (fun t=>vecPoly32 t.2) := by
  intro n
  by_cases hn:n<33
  · have he : (fun t:SeamFifthInput=>(vecPoly32 t.2).coeff n)=fun t=>t.2 ⟨n,hn⟩ := by funext t; exact vecPoly32_coeff t.2 ⟨n,hn⟩
    rw [he]; exact ((continuous_apply _).comp continuous_snd).continuousAt
  · have he : (fun t:SeamFifthInput=>(vecPoly32 t.2).coeff n)=fun _=>0 := by funext t; exact vecPoly32_cap _ n (by omega)
    rw [he]; exact continuousAt_const
private theorem rnE {z : SeamFifthInput} {a b c : SeamFifthInput→ℝ}
    (ha : ContinuousAt a z) (hb : ContinuousAt b z) (hc : ContinuousAt c z) :
    RRows z (fun t=>eplusPoly (a t) (b t) (c t)) :=
  rnAdd (rnAdd (rnMul (rnC ha) (rnConst z Q_poly)) (rnMul (rnC hb) (rnConst z S_poly)))
    (rnMul (rnC hc) (rnConst z X))

def seamFifthRho (z : SeamFifthInput) : ℝ := genSeamRhoRead (prefixCoords z.1) (vecPoly32 z.2)
def seamFifthL (z : SeamFifthInput) : Fin 3→ℝ := genSeamLRead (prefixCoords z.1) (vecPoly32 z.2)
def seamFifthS (z : SeamFifthInput) : ℝ := genSeamSRead (prefixCoords z.1) (vecPoly32 z.2)
def seamFifthX (z : SeamFifthInput) : ℝ := genSeamXRead (prefixCoords z.1) (vecPoly32 z.2)
def seamFifthV (z : SeamFifthInput) : Fin 3→ℝ := genSeamVRead (prefixCoords z.1) (vecPoly32 z.2)
def seamFifthTau (z : SeamFifthInput) : ℝ := genSeamTauRead (prefixCoords z.1) (vecPoly32 z.2)

theorem seamFifth_read_continuousAt (z : SeamFifthInput) (hD : (prefixCoords z.1).D0_drop≠0) :
    ContinuousAt seamFifthRho z ∧ ContinuousAt seamFifthL z ∧ ContinuousAt seamFifthS z ∧
      ContinuousAt seamFifthX z ∧ ContinuousAt seamFifthV z := by
  let p := fun t:SeamFifthInput=>prefixCoords t.1
  let P := fun t:SeamFifthInput=>vecPoly32 t.2
  let R := fun t=>P t-T_drop (p t)*H_drop (p t)
  let lp := fun t=>genSeamHighLprime (p t) (P t)
  have hR : RRows z R := rnSub (rnP z) (rnMul (rnT z) (rnH z))
  have hcoord (i : Fin 8) : ContinuousAt (fun t:SeamFifthInput=>t.1 i) z :=
    ((continuous_apply i).comp continuous_fst).continuousAt
  have hlp : ContinuousAt lp z := by
    apply continuousAt_pi.mpr; intro i; fin_cases i
    · exact hR 16
    · exact (hR 14).sub ((hcoord 3).mul (hR 16))
    · exact (hR 13).sub ((hcoord 4).mul (hR 16))
  have hlpc (i : Fin 3) : ContinuousAt (fun t=>lp t i) z := (continuous_apply i).continuousAt.comp hlp
  have hSub := rnSub (rnSub (rnP z) (rnMul (rnT z) (rnH z)))
    (rnMul (rnT z) (rnE (hlpc 0) (hlpc 1) (hlpc 2)))
  have hDen : Continuous (fun t:SeamFifthInput=>(p t).D0_drop) := by
    unfold p prefixCoords PrefixParams.D0_drop PrefixParams.D_guard PrefixParams.delta PrefixParams.eps
    fun_prop
  have hρ : ContinuousAt seamFifthRho z := by
    unfold seamFifthRho genSeamRhoRead
    exact (hSub 11).div hDen.continuousAt hD
  have hk0 : Continuous (fun t:SeamFifthInput=>(![1,(p t).h-(p t).delta,(p t).B-(p t).eps]:Fin 3→ℝ)) := by
    apply continuous_pi; intro i; fin_cases i
    · exact continuous_const
    · change Continuous (fun t:SeamFifthInput=>t.1 0-(t.1 3-t.1 0)); fun_prop
    · change Continuous (fun t:SeamFifthInput=>t.1 1-(t.1 4-t.1 1)); fun_prop
  have hL : ContinuousAt seamFifthL z := hlp.sub (hρ.smul hk0.continuousAt)
  have hLc (i : Fin 3) : ContinuousAt (fun t=>seamFifthL t i) z := (continuous_apply i).continuousAt.comp hL
  have hLp := rnE (hLc 0) (hLc 1) (hLc 2)
  let A:=fun t=>P t-(T_drop (p t)+C (seamFifthRho t)*H_drop (p t))*(H_drop (p t)+genSeamLpolyRead (p t) (P t))
  have hA : RRows z A := rnSub (rnP z) (rnMul
    (rnAdd (rnT z) (rnMul (rnC hρ) (rnH z))) (rnAdd (rnH z) hLp))
  have hTail : RRows z (fun t=>genSeamTailRead (p t) (P t)) :=
    rnSub hA (rnMul (rnC (hA 12)) (rnT z))
  have hs : ContinuousAt seamFifthS z := hTail 10
  have hx : ContinuousAt seamFifthX z := hTail 9
  have hFinal := rnSub hTail (rnMul (rnE (continuousAt_const : ContinuousAt (fun _ : SeamFifthInput=>(0:ℝ)) z) hs hx) (rnAdd (rnH z) hLp))
  have hv : ContinuousAt seamFifthV z := by
    apply continuousAt_pi.mpr; intro i
    unfold seamFifthV genSeamVRead
    simp only [pi8653_apply]
    exact (hFinal (![6,5,3] i)).sub ((hFinal 8).mul (rnH z (![6,5,3] i)))
  exact ⟨hρ,hL,hs,hx,hv⟩

theorem seamFifth_tau_continuousAt (z : SeamFifthInput) (hD : (prefixCoords z.1).D0_drop≠0)
    (hv : seamFifthV z≠0) : ContinuousAt seamFifthTau z := by
  obtain ⟨_,hL,_,_,hV⟩:=seamFifth_read_continuousAt z hD
  let p:=fun t:SeamFifthInput=>prefixCoords t.1
  have hLc (i : Fin 3) : ContinuousAt (fun t=>seamFifthL t i) z := (continuous_apply i).continuousAt.comp hL
  have hVc (i : Fin 3) : ContinuousAt (fun t=>seamFifthV t i) z := (continuous_apply i).continuousAt.comp hV
  have hδ : Continuous (fun t:SeamFifthInput=>(p t).delta) := by unfold p prefixCoords PrefixParams.delta; fun_prop
  have hε : Continuous (fun t:SeamFifthInput=>(p t).eps) := by unfold p prefixCoords PrefixParams.eps; fun_prop
  have hL0 : RRows z (fun t=>L0_drop (p t)) := by
    unfold L0_drop
    exact rnAdd (rnAdd (rnConst z Q_poly) (rnMul (rnC hδ.continuousAt) (rnConst z S_poly))) (rnMul (rnC hε.continuousAt) (rnConst z X))
  have hP := rnSub (rnMul (rnAdd (rnH z) (rnE (hLc 0) (hLc 1) (hLc 2))) hL0) (rnT z)
  have hk (i:Fin 3) : ContinuousAt (fun t=>K_drop (p t) (genSeamLpolyRead (p t) (vecPoly32 t.2)) i) z := by
    unfold K_drop
    simp only [pi8653_apply]
    exact (hP (![6,5,3] i)).sub ((hP 8).mul (rnH z (![6,5,3] i)))
  have hp : 0<∑ i : Fin 3,(seamFifthV z i)^2 := by
    obtain ⟨i,hi⟩ : ∃ i,seamFifthV z i≠0 := by by_contra h; push Not at h; exact hv (funext h)
    exact Finset.sum_pos' (fun _ _=>sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
  have hNum (i:Fin 3) := (hk i).mul (hVc i)
  have hDen (i:Fin 3) := (hVc i).pow 2
  unfold seamFifthTau genSeamTauRead
  simp only [Fin.sum_univ_three]
  have hp' := hp.ne'
  rw [Fin.sum_univ_three] at hp'
  exact (((hNum 0).add (hNum 1)).add (hNum 2)).div (((hDen 0).add (hDen 1)).add (hDen 2)) hp'

#print axioms seamFifth_read_continuousAt
#print axioms seamFifth_tau_continuousAt
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source BFiniteReturnFifthReadout
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Set Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 500000

/-- Read the finite original c from the true K and residual v=cK; unlike
the seam inverse this is regular at c=0, precisely on K≠0. -/
def genFiniteCRead (p:PrefixParams) (P:ℝ[X]) : ℝ :=
  let v := genSeamVRead p P
  let k := K_drop p (genSeamLpolyRead p P)
  (∑ j : Fin 3, k j*v j)/(∑ j : Fin 3,k j^2)

theorem genFiniteCRead_exact (p:PrefixParams) (hD:p.D0_drop≠0)
    (ρ c s x:ℝ) (l:Fin 3→ℝ) (q:ℝ[X]) (hq:q∈V_sub p)
    (hK:K_drop p (eplusPoly (l 0) (l 1) (l 2))≠0) :
    genFiniteCRead p
      (M_B_poly p ρ (C c*L0_drop p+eplusPoly 0 s x) (eplusPoly (l 0) (l 1) (l 2))+q)=c := by
  let L:=eplusPoly (l 0) (l 1) (l 2)
  let k:=K_drop p L
  let P:=M_B_poly p ρ (C c*L0_drop p+eplusPoly 0 s x) L+q
  obtain ⟨_,hL,_,_,hV⟩ := genSeam_finite_residual p hD ρ c s x l q hq
  have hLp:genSeamLpolyRead p P=L:=by unfold genSeamLpolyRead L; rw [hL]
  have hp:0<∑ j:Fin 3,k j^2:=by
    obtain ⟨j,hj⟩:∃ j,k j≠0:=by
      by_contra hn
      push Not at hn
      exact hK (funext hn)
    exact Finset.sum_pos' (fun _ _=>sq_nonneg _) ⟨j,Finset.mem_univ _,sq_pos_of_ne_zero hj⟩
  change genFiniteCRead p P=c
  unfold genFiniteCRead
  rw [hV,hLp]
  change (∑ j:Fin 3,k j*(c*k j))/(∑ j:Fin 3,k j^2)=c
  have hs:∑ j:Fin 3,k j*(c*k j)=c*(∑ j:Fin 3,k j^2):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hs,mul_div_cancel_right₀ _ hp.ne']

def finiteFifthK (z:SeamFifthInput) : Fin 3→ℝ :=
  K_drop (prefixCoords z.1) (genSeamLpolyRead (prefixCoords z.1) (vecPoly32 z.2))

def finiteFifthC (z:SeamFifthInput) : ℝ :=
  genFiniteCRead (prefixCoords z.1) (vecPoly32 z.2)

theorem finiteFifthK_continuousAt (z:SeamFifthInput)
    (hD:(prefixCoords z.1).D0_drop≠0) : ContinuousAt finiteFifthK z := by
  obtain ⟨_,hL,_,_,_⟩:=seamFifth_read_continuousAt z hD
  have hlc (i:Fin 3):ContinuousAt (fun t=>seamFifthL t i) z:=
    (continuous_apply i).continuousAt.comp hL
  have hEq : finiteFifthK=(fun t:SeamFifthInput=>
    seamB0 (prefixCoords t.1)+J_mat (prefixCoords t.1)
      (prefixCoords t.1).delta (prefixCoords t.1).eps *ᵥ seamFifthL t) := by
    funext t
    unfold finiteFifthK genSeamLpolyRead seamFifthL
    rw [K_affine_exact,seamB0_eq]
  rw [hEq]
  apply continuousAt_pi.mpr
  intro i
  fin_cases i <;> simp [seamB0,J_mat,dotProduct,Fin.sum_univ_three,
    prefixCoords,PrefixParams.delta,PrefixParams.eps] <;> fun_prop

theorem finiteFifthC_continuousAt (z:SeamFifthInput)
    (hD:(prefixCoords z.1).D0_drop≠0) (hK:finiteFifthK z≠0) :
    ContinuousAt finiteFifthC z := by
  have hk:=finiteFifthK_continuousAt z hD
  obtain ⟨_,_,_,_,hv⟩:=seamFifth_read_continuousAt z hD
  have hp:0<∑ j:Fin 3,finiteFifthK z j^2:=by
    obtain ⟨j,hj⟩:∃ j,finiteFifthK z j≠0:=by
      by_contra hn; push Not at hn; exact hK (funext hn)
    exact Finset.sum_pos' (fun _ _=>sq_nonneg _) ⟨j,Finset.mem_univ _,sq_pos_of_ne_zero hj⟩
  change ContinuousAt (fun t:SeamFifthInput=>
    (∑ j:Fin 3,finiteFifthK t j*seamFifthV t j)/
      (∑ j:Fin 3,finiteFifthK t j^2)) z
  have hkc (j:Fin 3):ContinuousAt (fun t=>finiteFifthK t j) z:=
    (continuous_apply j).continuousAt.comp hk
  have hvc (j:Fin 3):ContinuousAt (fun t=>seamFifthV t j) z:=
    (continuous_apply j).continuousAt.comp hv
  have hn:ContinuousAt (fun t:SeamFifthInput=>∑ j:Fin 3,finiteFifthK t j*seamFifthV t j) z:=by
    have hh:=(((hkc 0).mul (hvc 0)).add ((hkc 1).mul (hvc 1))).add ((hkc 2).mul (hvc 2))
    rw [show (fun t:SeamFifthInput=>∑ j:Fin 3,finiteFifthK t j*seamFifthV t j)=
      (((fun t=>finiteFifthK t 0)*(fun t=>seamFifthV t 0))+
       ((fun t=>finiteFifthK t 1)*(fun t=>seamFifthV t 1)))+
       ((fun t=>finiteFifthK t 2)*(fun t=>seamFifthV t 2)) by
      funext t; simp only [Fin.sum_univ_three,Pi.add_apply,Pi.mul_apply]]
    exact hh
  have hd:ContinuousAt (fun t:SeamFifthInput=>∑ j:Fin 3,finiteFifthK t j^2) z:=by
    have hh:=(((hkc 0).pow 2).add ((hkc 1).pow 2)).add ((hkc 2).pow 2)
    rw [show (fun t:SeamFifthInput=>∑ j:Fin 3,finiteFifthK t j^2)=
      ((fun t=>finiteFifthK t 0)^2+(fun t=>finiteFifthK t 1)^2)+(fun t=>finiteFifthK t 2)^2 by
      funext t; simp only [Fin.sum_univ_three,Pi.add_apply,Pi.pow_apply]]
    exact hh
  exact hn.div hd hp.ne'

#print axioms genFiniteCRead_exact
#print axioms finiteFifthK_continuousAt
#print axioms finiteFifthC_continuousAt
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

-- Source DropUnion.AHalfSpaceActual
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
open scoped Matrix
noncomputable section

def aLowShift (u : Fin 25→ℝ) (v : Fin 5→ℝ) : ℝ[X] :=
  C (v 0)*normX .square16 u+C (v 1)*normS .square16 u+C (v 2)*normQ .square16 u+
    C (v 3)*normH .square16 u+C (v 4)*normT .square16 u

def aHalfY (u : Fin 25→ℝ) (v k : Fin 5→ℝ) (τ:ℝ) : ℝ[X] :=
  (normPolyBasis25 .square16 u 6+aLowShift u v)^2-
      C 2*(X*aLowShift u k)-C τ*(aLowShift u k)^2

def aHalfG (u:Fin 25→ℝ) (v k:Fin 5→ℝ) (τ:ℝ) (i:Fin 8) : E32 :=
  if i=7 then polyToE32 (aHalfY u v k τ) else normBasis25 .square16 u i

def aHalfProj (u:Fin 25→ℝ) (v k:Fin 5→ℝ) (τ:ℝ) : Mat33 :=
  projOfFrame (gramSchmidt8 (aHalfG u v k τ))

lemma aLowShift_mem (u:Fin 25→ℝ) (v:Fin 5→ℝ) : aLowShift u v ∈ normPrefixPoly6 .square16 u := by
  unfold aLowShift normX normS normQ normH normT
  rw [←poly_smul,←poly_smul,←poly_smul,←poly_smul,←poly_smul]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (np_mem _ _ 1 (by decide))) (Submodule.smul_mem _ _ (np_mem _ _ 2 (by decide))))
    (Submodule.smul_mem _ _ (np_mem _ _ 3 (by decide)))) (Submodule.smul_mem _ _ (np_mem _ _ 4 (by decide))))
    (Submodule.smul_mem _ _ (np_mem _ _ 5 (by decide)))

lemma aHalfY_cap_monic (u:Fin 25→ℝ) (v k:Fin 5→ℝ) (τ:ℝ) :
    HasCap 32 (aHalfY u v k τ) ∧ (aHalfY u v k τ).coeff 32=1 := by
  have hM : HasCap 16 (normPolyBasis25 .square16 u 6) := (normPolyBasis25_triangular .square16 u 6).1
  have hv := normPrefixPoly6_cap12 .square16 u (aLowShift_mem u v)
  have hk := normPrefixPoly6_cap12 .square16 u (aLowShift_mem u k)
  have hcap : HasCap 16 (normPolyBasis25 .square16 u 6+aLowShift u v) :=
    hasCap_add hM (hasCap_mono (by decide) hv)
  have hm16 : (normPolyBasis25 .square16 u 6).coeff 16=1 := (normPolyBasis25_triangular .square16 u 6).2
  have h16 : (normPolyBasis25 .square16 u 6+aLowShift u v).coeff 16=1 := by
    rw [Polynomial.coeff_add,hm16,hv 16 (by decide),add_zero]
  have hx : HasCap 13 (X*aLowShift u k) := hasCap_mul hasCap_X hk
  have hs : HasCap 24 ((aLowShift u k)^2) := by rw [pow_two]; exact hasCap_mul hk hk
  refine ⟨?_,?_⟩
  · unfold aHalfY
    rw [pow_two]
    exact hasCap_sub (hasCap_sub (hasCap_mul hcap hcap)
      (hasCap_mono (by decide) (hasCap_C_mul _ hx))) (hasCap_mono (by decide) (hasCap_C_mul _ hs))
  · unfold aHalfY
    rw [Polynomial.coeff_sub,Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,
      hx 32 (by decide),hs 32 (by decide),mul_zero,mul_zero,sub_zero,sub_zero,pow_two,
      show (32:ℕ)=16+16 by decide,coeff_top_mul hcap hcap,h16,mul_one]

lemma aHalfG_pivot_det (u:Fin 25→ℝ) (v k:Fin 5→ℝ) (τ:ℝ) :
    (pivotEvalBasis8 (shapePiv8 .square16) (aHalfG u v k τ)).det=1 := by
  let A := pivotEvalBasis8 (shapePiv8 .square16) (aHalfG u v k τ)
  have htri : A.IsUpperTriangular := by
    intro i j hij
    have hj : j≠7 := by
      intro h; subst j; have hle := Fin.le_last i; exact (not_lt_of_ge hle) hij
    change aHalfG u v k τ j (shapePiv8 .square16 i)=0
    simp only [aHalfG,hj,ite_false]
    exact (normPolyBasis25_triangular .square16 u j).1 _ ((wirePolyBasis35_triangular .square16 0).1 hij)
  have hdiag : ∀ i,A i i=1 := by
    intro i
    by_cases hi:i=7
    · subst i
      change aHalfG u v k τ 7 (shapePiv8 .square16 7)=1
      simp only [aHalfG,eq_self,ite_true]
      exact (aHalfY_cap_monic u v k τ).2
    · change aHalfG u v k τ i (shapePiv8 .square16 i)=1
      simp only [aHalfG,hi,ite_false]
      exact (normPolyBasis25_triangular .square16 u i).2
  rw [Matrix.det_of_isUpperTriangular htri]
  simp [hdiag]

lemma independent_of_pivot_det {G:Fin 8→E32} {d:Fin 8→Fin 33}
    (hd:(pivotEvalBasis8 d G).det≠0) : LinearIndependent ℝ G := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hvec : pivotEvalBasis8 d G *ᵥ c=0 := by
    ext j
    have hj := congrFun hc (d j)
    simpa [pivotEvalBasis8,Matrix.mulVec,dotProduct,mul_comm] using hj
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr ((pivotEvalBasis8 d G).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd))
  exact congrFun (hinj (hvec.trans (Matrix.mulVec_zero _).symm)) i

lemma aHalfG_independent (u:Fin 25→ℝ) (v k:Fin 5→ℝ) (τ:ℝ) :
    LinearIndependent ℝ (aHalfG u v k τ) :=
  independent_of_pivot_det (by rw [aHalfG_pivot_det]; exact one_ne_zero)

lemma aHalfProj_span (u:Fin 25→ℝ) (v k:Fin 5→ℝ) (τ:ℝ) :
    aHalfProj u v k τ∈Gr8 ∧ subspaceOfProj (aHalfProj u v k τ)=Submodule.span ℝ (Set.range (aHalfG u v k τ)) := by
  obtain ⟨hf,hs⟩ := span_gramSchmidt8 (aHalfG_independent u v k τ)
  refine ⟨⟨_,hf,rfl⟩,?_⟩
  rw [aHalfProj,subspaceOfProj_projOfFrame hf,hs]

lemma aHalfProj_fixes (u:Fin 25→ℝ) (v k:Fin 5→ℝ) (τ:ℝ) (i:Fin 8) :
    matVec33 (aHalfProj u v k τ) (aHalfG u v k τ i)=aHalfG u v k τ i := by
  rw [←mem_subspaceOfProj_iff,(aHalfProj_span u v k τ).2]
  exact Submodule.subset_span ⟨i,rfl⟩

theorem aHalfProj_pivot (u:Fin 25→ℝ) (v k:Fin 5→ℝ) (τ:ℝ) :
    (pivotBlock8 (shapePiv8 .square16) (aHalfProj u v k τ)).det≠0 :=
  pivotBlock8_det_ne_of_basis _ (aHalfProj_span u v k τ).1 (aHalfProj_fixes u v k τ)
    (by rw [aHalfG_pivot_det]; exact one_ne_zero)

theorem aHalfProj_prefix_fixes (u:Fin 25→ℝ) (v k:Fin 5→ℝ) (τ:ℝ) (i:Fin 8)
    (hi:i.val < 7) :
    matVec33 (aHalfProj u v k τ) (normBasis25 .square16 u i)=normBasis25 .square16 u i := by
  have hj:i≠7 := by intro h; subst i; omega
  simpa only [aHalfG,hj,ite_false] using aHalfProj_fixes u v k τ i

theorem continuous_aHalfG (u:Fin 25→ℝ) (v k:Fin 5→ℝ) : Continuous (aHalfG u v k) := by
  apply continuous_pi
  intro i
  by_cases hi:i=7
  · simp only [aHalfG,hi,ite_true]
    apply continuous_pi; intro r
    change Continuous (fun τ:ℝ=>(aHalfY u v k τ).coeff r.val)
    simp only [aHalfY,Polynomial.coeff_sub,Polynomial.coeff_C_mul]
    fun_prop
  · simp only [aHalfG,hi,ite_false]
    exact continuous_const

theorem continuous_aHalfProj (u:Fin 25→ℝ) (v k:Fin 5→ℝ) : Continuous (aHalfProj u v k) := by
  let S : Set (Fin 8→E32):=Set.range (aHalfG u v k)
  have hli : ∀ F∈S,LinearIndependent ℝ F := by rintro _ ⟨τ,rfl⟩;exact aHalfG_independent u v k τ
  have hgs : ContinuousOn (fun G=>projOfFrame (gramSchmidt8 G)) S :=
    cont_projOfFrame.continuousOn.comp (contOn_gramSchmidt8 hli) (mapsTo_univ _ _)
  exact hgs.comp_continuous (continuous_aHalfG u v k) (fun τ=>⟨τ,rfl⟩)

#print axioms aHalfProj_pivot
#print axioms continuous_aHalfProj
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5
