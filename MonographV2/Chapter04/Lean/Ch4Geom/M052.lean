module
public import Ch4Geom.M051
public import Ch4Geom.M049
public import Ch4Geom.M050

-- Source DropUnion.CFifthActualTop
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

lemma cFifth_top_generic (p:PrefixParams) {M N:ℝ[X]} (hM:HasCap 8 M) (hN:HasCap 8 N) :
    HasCap 24 (cFifth p M N) ∧ (cFifth p M N).coeff 24=1 ∧ (cFifth p M N).coeff 23=0 := by
  let R := C p.d0 * X ^ 10 + C p.f * X ^ 9 + C p.g * X ^ 7 +
    C p.t6 * X ^ 6 + C p.t5 * X ^ 5 + C p.t3 * X ^ 3 + M
  have hTc:(T_drop p+M)=X^12+R := by unfold T_drop R;ring
  have hR:HasCap 10 R := by
    unfold R
    exact hasCap_add (hasCap_add (hasCap_add (hasCap_add (hasCap_add
      (hasCap_add (hasCap_C_mul _ (hasCap_X_pow 10)) (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow 9))))
      (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow 7)))) (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow 6))))
      (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow 5)))) (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow 3))))
      (hasCap_mono (by decide) hM)
  have hEq:cFifth p M N=X^24+(C 2*(X^12*R)+R*R-N*N):=by unfold cFifth;rw [hTc,map_ofNat];ring
  have hcap:HasCap 22 (C 2*(X^12*R)+R*R-N*N):=
    hasCap_sub (hasCap_add (hasCap_C_mul _ (hasCap_mul (hasCap_X_pow 12) hR)) (hasCap_mono (by decide) (hasCap_mul hR hR)))
      (hasCap_mono (by decide) (hasCap_mul hN hN))
  rw [hEq]
  refine ⟨hasCap_add (hasCap_X_pow 24) (hasCap_mono (by decide) hcap),?_,?_⟩
  · rw [coeff_add,hcap 24 (by decide),add_zero]; simp [coeff_X_pow]
  · rw [coeff_add,hcap 23 (by decide),add_zero]; simp [coeff_X_pow]

theorem cProjectorFifthPoly_top (u:Fin 25→ℝ) :
    let P:=cProjectorFifthPoly (normProj25 .product24 u)
    HasCap 24 P ∧ P.coeff 24=1 ∧ P.coeff 23=0 := by
  intro P
  let p:=bCenteredPrefix u
  let M:=lowN p (cMeanJ u) (eplusPoly (cMeanQ u) (cMeanS u) (cMeanX u))
  let N:=lowN p (cDiffJ u) (eplusPoly (cDiffQ u) (cDiffS u) (cDiffX u))
  have hM:HasCap 8 M := lowN_cap8 _ _ ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩)
  have hN:HasCap 8 N := lowN_cap8 _ _ ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩)
  obtain ⟨hF,h24,h23⟩:=cFifth_top_generic p hM hN
  have hdiff:P-cFifth p M N∈V_sub p := by
    have h:=Submodule.sub_mem _ (cActualFifth_mod_V u) (cProjectorFifth_diff_raw u)
    convert h using 1
    ring
  have hc:HasCap 12 (P-cFifth p M N):=(mem_V_sub_props p hdiff).1
  have hE:P=cFifth p M N+(P-cFifth p M N):=by ring
  rw [hE]
  refine ⟨hasCap_add hF (hasCap_mono (by decide) hc),?_,?_⟩
  · rw [coeff_add,h24,hc 24 (by decide),add_zero]
  · rw [coeff_add,h23,hc 23 (by decide),add_zero]

#print axioms cProjectorFifthPoly_top
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source DropUnion.CTerminalInverseContinuous
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
open scoped Matrix
noncomputable section
abbrev CTermInput := (Fin 8→ℝ)×E32×E32
def cTermResidual (w:CTermInput) : E32 := w.2.2-vecProd32 w.2.1 (centeredHVec w.1)
def cTermWRead (w:CTermInput) : Fin 3→ℝ :=
  let r:=cTermResidual w
  ![r 28,r 26-w.2.1 22*r 28,r 25-w.2.1 21*r 28]
def cTermWPoly (w:CTermInput) : ℝ[X] := eplusPoly (cTermWRead w 0) (cTermWRead w 1) (cTermWRead w 2)
def cTermWVec (w:CTermInput) : E32 :=
  cTermWRead w 0 • polyToE32 Q_poly+cTermWRead w 1 • polyToE32 S_poly+cTermWRead w 2 • polyToE32 X
def cTermDVec (w:CTermInput) : E32 := centeredHVec w.1+cTermWVec w
def cTermCols (w:CTermInput) : Fin 5→E32 :=
  movingEdgeColumns (cTerminalUFrame w.1 w.2.1) (aSquareFullFrame (prefixCoords w.1)) (cTermDVec w)
def cTermTarget (w:CTermInput) : E32 :=
  gramAnn (cTerminalUFrame w.1 w.2.1) (w.2.2-vecProd32 w.2.1 (cTermDVec w))
def cTermURead (w:CTermInput) : Fin 5→ℝ := edgeLeftInverse (cTermCols w) *ᵥ cTermTarget w

theorem cTermWRead_exact (z:Fin 8→ℝ) (P Z U:ℝ[X]) (wQ wS wX:ℝ)
    (hP:HasCap 24 P) (h24:P.coeff 24=1) (h23:P.coeff 23=0) (hU:U∈VPlus_sub (prefixCoords z))
    (hEq: Z-cTerminal (prefixCoords z) P U (eplusPoly wQ wS wX)∈
      V_sub (prefixCoords z)⊔Submodule.span ℝ ({P}:Set ℝ[X])) :
    cTermWRead (z,polyToE32 P,polyToE32 Z)=![wQ,wS,wX] := by
  let p:=prefixCoords z
  let w:= eplusPoly wQ wS wX
  have hcap:=cVplusP_cap24 p hP hEq
  have hR:Z-P*H_drop p=(P*w+U*(H_drop p+w))+(Z-cTerminal p P U w):=by unfold cTerminal;ring
  obtain ⟨h28,h26,h25⟩:=cEdge_shift_w_recovery p hP h24 h23 (cVPlus_cap12 p hU) wQ wS wX
  have hR28:((P*w+U*(H_drop p+w))+(Z-cTerminal p P U w)).coeff 28=wQ := by
    rw [coeff_add,hcap 28 (by decide),add_zero];exact h28
  have hR26:((P*w+U*(H_drop p+w))+(Z-cTerminal p P U w)).coeff 26=wS+P.coeff 22*wQ := by
    rw [coeff_add,hcap 26 (by decide),add_zero];exact h26
  have hR25:((P*w+U*(H_drop p+w))+(Z-cTerminal p P U w)).coeff 25=wX+P.coeff 21*wQ := by
    rw [coeff_add,hcap 25 (by decide),add_zero];exact h25
  unfold cTermWRead cTermResidual centeredHVec
  dsimp only
  rw [vecProd32_poly _ _ (hasCap_mono (by decide) hP) (hasCap_mono (by decide) (hasCap_H p)),←map_sub,hR]
  funext i
  fin_cases i
  · change ((P*w+U*(H_drop p+w))+(Z-cTerminal p P U w)).coeff 28=wQ
    exact hR28
  · change ((P*w+U*(H_drop p+w))+(Z-cTerminal p P U w)).coeff 26-
      P.coeff 22*((P*w+U*(H_drop p+w))+(Z-cTerminal p P U w)).coeff 28=wS
    rw [hR26,hR28];ring
  · change ((P*w+U*(H_drop p+w))+(Z-cTerminal p P U w)).coeff 25-
      P.coeff 21*((P*w+U*(H_drop p+w))+(Z-cTerminal p P U w)).coeff 28=wX
    rw [hR25,hR28];ring

lemma cTermDVec_poly (w:CTermInput) :
    cTermDVec w=polyToE32 (H_drop (prefixCoords w.1)+cTermWPoly w) := by
  unfold cTermDVec cTermWVec cTermWPoly centeredHVec eplusPoly
  simp only [map_add,←poly_smul,map_smul]

theorem cTerminalColumns_independent (z:Fin 8→ℝ) (P:ℝ[X]) (w:ℝ[X])
    (hP:HasCap 24 P) (h24:P.coeff 24=1) (hD:(prefixCoords z).D0_drop≠0)
    (hw:w∈EPlus_sub) (hK:K_drop (prefixCoords z) w≠0) :
    LinearIndependent ℝ (movingEdgeColumns (cTerminalUFrame z (polyToE32 P)) (aSquareFullFrame (prefixCoords z))
      (polyToE32 (H_drop (prefixCoords z)+w))) := by
  let p:=prefixCoords z
  let G:=cTerminalUFrame z (polyToE32 P)
  let D:=H_drop p+w
  have hG:LinearIndependent ℝ G:=cTerminalUFrame_independent _ _ hD h24
  have hwcap:HasCap 4 w:=by
    obtain ⟨q,s,x,he⟩:=(mem_EPlus_iff w).mp hw
    rw [he];exact hasCap_eplus q s x
  have hDc:HasCap 8 D:=hasCap_add (hasCap_H _) (hasCap_mono (by decide) hwcap)
  rw [Fintype.linearIndependent_iff]
  intro x hx
  let U:=aN p (x 0) (x 1) (eplusPoly (x 2) (x 3) (x 4))
  have hE:eplusPoly (x 2) (x 3) (x 4)∈EPlus_sub := (mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  have hUc:=aN_cap p (x 0) (x 1) hE
  have hsum:=edgeCompVec_ann_mul G (aSquareFullFrame p) (polyToE32 D) x
  rw [aSquareFullFrame_eq,vecProd32_poly _ _ (hasCap_mono (by decide) hDc) (hasCap_mono (by decide) hUc)] at hsum
  change edgeCompVec (movingEdgeColumns G (aSquareFullFrame p) (polyToE32 D)) x=0 at hx
  rw [hx] at hsum
  have hmem:polyToE32 (D*U)∈Submodule.map polyToE32 (V_sub p⊔Submodule.span ℝ ({P}:Set ℝ[X])) := by
    rw [←cTerminalUFrame_span]
    exact (gramAnn_ker_iff hG _).mp hsum
  obtain ⟨R,hR,hER⟩:=Submodule.mem_map.mp hmem
  have he:=polyToE32_inj_cap32 (hasCap_mono (by decide) (cVplusP_cap24 p hP hR))
    (hasCap_mono (by decide) (hasCap_mul hDc hUc)) hER
  rw [he,mul_comm D U] at hR
  have hU:U∈VPlus_sub p:=aN_mem_VPlus _ _ _ hE
  have hz:=cEdge_shift_u_injective p h24 hw hK hU hR
  intro i
  exact congrFun (aN_zero_coordinates p x hz) i

theorem cTermURead_exact (z:Fin 8→ℝ) (P Z:ℝ[X]) (x:Fin 5→ℝ) (wQ wS wX:ℝ)
    (hP:HasCap 24 P) (h24:P.coeff 24=1) (h23:P.coeff 23=0) (hD:(prefixCoords z).D0_drop≠0)
    (hK:K_drop (prefixCoords z) (eplusPoly wQ wS wX)≠0)
    (hEq: Z-cTerminal (prefixCoords z) P
      (aN (prefixCoords z) (x 0) (x 1) (eplusPoly (x 2) (x 3) (x 4))) (eplusPoly wQ wS wX)∈
      V_sub (prefixCoords z)⊔Submodule.span ℝ ({P}:Set ℝ[X])) :
    cTermURead (z,polyToE32 P,polyToE32 Z)=x := by
  let p:=prefixCoords z
  let w:=eplusPoly wQ wS wX
  let U:=aN p (x 0) (x 1) (eplusPoly (x 2) (x 3) (x 4))
  let D:=H_drop p+w
  let G:=cTerminalUFrame z (polyToE32 P)
  have hw:w∈EPlus_sub := (mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  have hE:eplusPoly (x 2) (x 3) (x 4)∈EPlus_sub := (mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  have hU:U∈VPlus_sub p:=aN_mem_VPlus _ _ _ hE
  have hW:=cTermWRead_exact z P Z U wQ wS wX hP h24 h23 hU hEq
  have hDvec:cTermDVec (z,polyToE32 P,polyToE32 Z)=polyToE32 D := by
    rw [cTermDVec_poly]
    unfold cTermWPoly
    rw [hW]
    rfl
  have hwcap:HasCap 4 w:=by
    obtain ⟨q,s,x,he⟩:=(mem_EPlus_iff w).mp hw
    rw [he];exact hasCap_eplus q s x
  have hDc:HasCap 8 D:=hasCap_add (hasCap_H _) (hasCap_mono (by decide) hwcap)
  have hUc:=aN_cap p (x 0) (x 1) hE
  have hG:LinearIndependent ℝ G:=cTerminalUFrame_independent _ _ hD h24
  have hF:=cTerminalColumns_independent z P w hP h24 hD hw hK
  unfold cTermURead cTermCols cTermTarget
  rw [hDvec]
  change edgeLeftInverse (movingEdgeColumns G (aSquareFullFrame p) (polyToE32 D))*ᵥ
    gramAnn G (polyToE32 Z-vecProd32 (polyToE32 P) (polyToE32 D))=x
  rw [vecProd32_poly _ _ (hasCap_mono (by decide) hP) (hasCap_mono (by decide) hDc),←map_sub]
  have hRest:Z-P*D-D*U∈V_sub p⊔Submodule.span ℝ ({P}:Set ℝ[X]) := by
    convert hEq using 1;unfold cTerminal D;ring
  have hzero:gramAnn G (polyToE32 (Z-P*D-D*U))=0 :=
    (gramAnn_ker_iff hG _).mpr (by rw [cTerminalUFrame_span];exact Submodule.mem_map_of_mem hRest)
  rw [map_sub,map_sub,sub_eq_zero] at hzero
  have hEq':=edgeCompVec_ann_mul G (aSquareFullFrame p) (polyToE32 D) x
  rw [aSquareFullFrame_eq,vecProd32_poly _ _ (hasCap_mono (by decide) hDc)
    (hasCap_mono (by decide) hUc)] at hEq'
  rw [hEq'] at hzero
  rw [hzero,edgeLeftInverse_exact hF]

#print axioms cTermWRead_exact
#print axioms cTermURead_exact
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source DropUnion.CTerminalReadContinuity
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
open scoped Matrix
noncomputable section
set_option maxHeartbeats 1000000

theorem continuous_cTermResidual : Continuous cTermResidual := by
  unfold cTermResidual
  exact (continuous_snd.comp continuous_snd).sub
    (continuous_vecProd32_comp (continuous_fst.comp continuous_snd) (continuous_centeredHVec.comp continuous_fst))

theorem continuous_cTermWRead : Continuous cTermWRead := by
  have hR (i:Fin 33):Continuous (fun w:CTermInput=>cTermResidual w i):=(continuous_apply _).comp continuous_cTermResidual
  have hP (i:Fin 33):Continuous (fun w:CTermInput=>w.2.1 i):=
    (continuous_apply _).comp (continuous_fst.comp continuous_snd)
  apply continuous_pi;intro i;fin_cases i
  · exact hR 28
  · exact (hR 26).sub ((hP 22).mul (hR 28))
  · exact (hR 25).sub ((hP 21).mul (hR 28))

theorem continuous_cTermDVec : Continuous cTermDVec := by
  have hv (i:Fin 3):Continuous (fun w:CTermInput=>cTermWRead w i):=(continuous_apply _).comp continuous_cTermWRead
  unfold cTermDVec cTermWVec
  exact (continuous_centeredHVec.comp continuous_fst).add
    ((((hv 0).smul continuous_const).add ((hv 1).smul continuous_const)).add ((hv 2).smul continuous_const))

lemma cTermFrame_contAt (w:CTermInput) (hG:LinearIndependent ℝ (cTerminalUFrame w.1 w.2.1)) :
    ContinuousAt cTermCols w := by
  have hGT : Continuous (fun w:CTermInput=>cTerminalUFrame w.1 w.2.1) :=
    by
      change Continuous ((fun w:(Fin 8→ℝ)×E32=>cTerminalUFrame w.1 w.2) ∘
        (fun w:CTermInput=>(w.1,w.2.1)))
      exact cTerminalUFrame_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hBT : Continuous (fun w:CTermInput=>aSquareFullFrame (prefixCoords w.1)) := continuous_aSquareFullFrame.comp continuous_fst
  exact movingEdgeColumns_tendsto hG hGT.continuousAt hBT.continuousAt continuous_cTermDVec.continuousAt

lemma cTermTarget_contAt (w:CTermInput) (hG:LinearIndependent ℝ (cTerminalUFrame w.1 w.2.1)) :
    ContinuousAt cTermTarget w := by
  have hGT : Continuous (fun w:CTermInput=>cTerminalUFrame w.1 w.2.1) :=
    by
      change Continuous ((fun w:(Fin 8→ℝ)×E32=>cTerminalUFrame w.1 w.2) ∘
        (fun w:CTermInput=>(w.1,w.2.1)))
      exact cTerminalUFrame_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hAnn := ContinuousAt.comp (f := fun w:CTermInput=>cTerminalUFrame w.1 w.2.1) (gramAnnMatrix_continuousAt hG) hGT.continuousAt
  have hP : Continuous (fun w:CTermInput=>w.2.1) := continuous_fst.comp continuous_snd
  have hm : Continuous (fun w:CTermInput=>w.2.2-vecProd32 w.2.1 (cTermDVec w)) :=
    (continuous_snd.comp continuous_snd).sub (continuous_vecProd32_comp hP continuous_cTermDVec)
  have hmv : Continuous (fun z:Mat33×E32=>matVec33 z.1 z.2) := by
    open StructureCompetition.SemiGeometry StructureCompetition.RealProjection in
    exact pmap_continuous pmap_matVec33
  exact hmv.continuousAt.comp (hAnn.prodMk hm.continuousAt)

lemma cTermURead_contAt_aux (w:CTermInput) (hG:LinearIndependent ℝ (cTerminalUFrame w.1 w.2.1))
    (hF:LinearIndependent ℝ (cTermCols w)) : ContinuousAt cTermURead w := by
  have hI := (edgeLeftInverse_continuousAt hF).comp (cTermFrame_contAt w hG)
  have hY:=cTermTarget_contAt w hG
  have hfinal : Continuous (fun z:Matrix (Fin 5) (Fin 33) ℝ×E32=>z.1 *ᵥ z.2) := by
    apply continuous_pi; intro i
    change Continuous (fun z:Matrix (Fin 5) (Fin 33) ℝ×E32=>∑ j:Fin 33,z.1 i j*z.2 j)
    exact continuous_finsetSum _ (fun j _=>((continuous_apply j).comp ((continuous_apply i).comp
      (continuous_fst : Continuous (Prod.fst : Matrix (Fin 5) (Fin 33) ℝ×E32→Matrix (Fin 5) (Fin 33) ℝ)))).mul
      ((continuous_apply j).comp continuous_snd))
  exact hfinal.continuousAt.comp (hI.prodMk hY)

theorem cTermURead_contAt (z:Fin 8→ℝ) (P Z:ℝ[X]) (hP:HasCap 24 P)
    (h24:P.coeff 24=1) (hD:(prefixCoords z).D0_drop≠0)
    (hK:K_drop (prefixCoords z) (cTermWPoly (z,polyToE32 P,polyToE32 Z))≠0) :
    ContinuousAt cTermURead (z,polyToE32 P,polyToE32 Z) := by
  apply cTermURead_contAt_aux
  · exact cTerminalUFrame_independent _ _ hD h24
  · unfold cTermCols
    rw [cTermDVec_poly]
    exact cTerminalColumns_independent _ _ _ hP h24 hD ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩) hK

#print axioms cTermURead_contAt
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source DropUnion.CProjectorTerminalRead
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
def cProjectorTermInput (P:Mat33) : CTermInput :=
  (acProjectorPrefixCoords .product24 P,
    shiftVec32 (acProjectorCenter .product24 P) (acCanonicalBasis .product24 P 6),
    shiftVec32 (acProjectorCenter .product24 P) (acCanonicalBasis .product24 P 7))
def cProjectorTermWRead (P:Mat33) : Fin 3→ℝ := cTermWRead (cProjectorTermInput P)
def cProjectorTermURead (P:Mat33) : Fin 5→ℝ := cTermURead (cProjectorTermInput P)

lemma cProjectorTermInput_poly (P:Mat33) : cProjectorTermInput P=
    (acProjectorPrefixCoords .product24 P,polyToE32 (cProjectorFifthPoly P),polyToE32 (cProjectorLastPoly P)) := rfl

lemma cProjectorTermInput_contAt {P:Mat33} (hd:(pivotBlock8 (shapePiv8 .product24) P).det≠0) :
    ContinuousAt cProjectorTermInput P := by
  have hz:=acProjectorPrefixCoords_continuousAt .product24 hd
  have hc:=acProjectorCenter_continuousAt .product24 hd
  have h6:=bShift_continuousAt (acProjectorCenter .product24) (fun Q=>acCanonicalBasis .product24 Q 6) hc
    (acCanonicalRow_continuousAt .product24 hd 6)
  have h7:=bShift_continuousAt (acProjectorCenter .product24) (fun Q=>acCanonicalBasis .product24 Q 7) hc
    (acCanonicalRow_continuousAt .product24 hd 7)
  exact hz.prodMk (h6.prodMk h7)

theorem cProjectorTermWRead_contAt {P:Mat33} (hd:(pivotBlock8 (shapePiv8 .product24) P).det≠0) :
    ContinuousAt cProjectorTermWRead P := continuous_cTermWRead.continuousAt.comp (cProjectorTermInput_contAt hd)

theorem cProjectorTermURead_contAt {P:Mat33} (hd:(pivotBlock8 (shapePiv8 .product24) P).det≠0)
    (hP:HasCap 24 (cProjectorFifthPoly P)) (h24:(cProjectorFifthPoly P).coeff 24=1)
    (hD:(prefixCoords (acProjectorPrefixCoords .product24 P)).D0_drop≠0)
    (hK:K_drop (prefixCoords (acProjectorPrefixCoords .product24 P)) (cTermWPoly (cProjectorTermInput P))≠0) :
    ContinuousAt cProjectorTermURead P := by
  have hh:ContinuousAt cTermURead (cProjectorTermInput P) := by
    rw [cProjectorTermInput_poly]
    exact cTermURead_contAt _ _ _ hP h24 hD (by rwa [←cProjectorTermInput_poly])
  exact hh.comp (cProjectorTermInput_contAt hd)

theorem cProjectorTermWRead_actual (u:Fin 25→ℝ) :
    cTermWPoly (cProjectorTermInput (normProj25 .product24 u))=cTermW u := by
  let P0:=normProj25 .product24 u
  let P:=cProjectorFifthPoly P0
  let Z:=cProjectorLastPoly P0
  let z:=acProjectorPrefixCoords .product24 P0
  obtain ⟨hc,h24,h23⟩:=cProjectorFifthPoly_top u
  obtain ⟨v,hv,hEq⟩:=cActualTerminal_repr u
  obtain ⟨q,s,x,hw⟩:=(mem_EPlus_iff (cTermW u)).mp (cTermW_mem u)
  have hp:=acCanonicalPrefix_actual .product24 u
  have h := cTermWRead_exact z P Z v q s x hc h24 h23 (by rw [hp];exact hv)
    (by rw [hp,←hw];exact hEq)
  unfold cTermWPoly
  rw [cProjectorTermInput_poly,h,hw]
  rfl

theorem cProjectorTermURead_actual (u:Fin 25→ℝ) (hD:(bCenteredPrefix u).D0_drop≠0)
    (hK:K_drop (bCenteredPrefix u) (cTermW u)≠0) :
    let P0:=normProj25 .product24 u
    let P:=cProjectorFifthPoly P0
    let Z:=cProjectorLastPoly P0
    let p:=bCenteredPrefix u
    let x:=cProjectorTermURead P0
    Z-cTerminal p P (aN p (x 0) (x 1) (eplusPoly (x 2) (x 3) (x 4))) (cTermW u)∈
      V_sub p⊔Submodule.span ℝ ({P}:Set ℝ[X]) := by
  intro P0 P Z p x
  let z:=acProjectorPrefixCoords .product24 P0
  obtain ⟨hc,h24,h23⟩:=cProjectorFifthPoly_top u
  obtain ⟨v,hv,hEq⟩:=cActualTerminal_repr u
  obtain ⟨q,j,r,s,t,hv'⟩:=(mem_VPlus_iff p v).mp hv
  obtain ⟨wQ,wS,wX,hw⟩:=(mem_EPlus_iff (cTermW u)).mp (cTermW_mem u)
  let y:Fin 5→ℝ:=![q,j,r,s,t]
  have hy:aN p (y 0) (y 1) (eplusPoly (y 2) (y 3) (y 4))=v := by rw [hv']; rfl
  have hp:=acCanonicalPrefix_actual .product24 u
  have h := cTermURead_exact z P Z y wQ wS wX hc h24 h23 (by rw [hp];exact hD)
    (by rw [hp,←hw];exact hK) (by rw [hp,←hw,hy];exact hEq)
  have hx:x=y:=by unfold x cProjectorTermURead; rw [cProjectorTermInput_poly];exact h
  rw [hx,hy]
  exact hEq

#print axioms cProjectorTermWRead_actual
#print axioms cProjectorTermURead_actual
#print axioms cProjectorTermURead_contAt
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

-- Source DropUnion.CActualHalfTerminal
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
def cHalfW (u:Fin 25→ℝ) (b:Fin 3→ℝ) : ℝ[X] :=
  eplusPoly (bCenteredH4 u+b 2) (bCenteredH2 u+b 1-6*b 2*bCenter u^2)
    (bCenteredH1 u+b 0+2*b 1*bCenter u-8*b 2*bCenter u^3)

lemma cHalfW_raw (u:Fin 25→ℝ) (v k:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ) (τ:ℝ) :
    cTermW (cHalfNorm u v k a b τ)=cHalfW u b := rfl

theorem cHalfFifthPoly_top (u:Fin 25→ℝ) (v k:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ) :
    let P:=cProjectorFifthPoly (cHalfProj u v k a b 0)
    HasCap 24 P ∧ P.coeff 24=1 ∧ P.coeff 23=0 := by
  intro P
  let f:=fun τ=>cProjectorFifthPoly (cHalfProj u v k a b τ)
  let l:=𝓝[Set.Ioi (0:ℝ)] 0
  have : NeBot l := mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioi];exact le_rfl)
  have ht:Tendsto (cHalfProj u v k a b) l (𝓝 (cHalfProj u v k a b 0)) :=
    (continuous_cHalfProj u v k a b).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hc:= (cProjectorTermInput_contAt (cHalfProj_pivot u v k a b 0)).tendsto.comp ht
  have hV:Tendsto (fun τ=>polyToE32 (f τ)) l (𝓝 (polyToE32 P)) :=
    ((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hc)
  have htop : ∀ᶠ τ in l,HasCap 24 (f τ)∧(f τ).coeff 24=1∧(f τ).coeff 23=0 := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    unfold f
    rw [cHalfProj_eq_actual_norm u v k a b hτ]
    exact cProjectorFifthPoly_top _
  have hcoeff (i:Fin 33) (c:ℝ) (h:∀ᶠ τ in l,(f τ).coeff i.val=c) : P.coeff i.val=c := by
    exact tendsto_nhds_unique ((continuous_apply i).continuousAt.tendsto.comp hV)
      (tendsto_const_nhds.congr' (EventuallyEq.symm h))
  have hP32:HasCap 32 P := by
    unfold P cProjectorFifthPoly
    apply natDegree_le_iff_coeff_eq_zero.mp
    have h : (vecPoly32 (acCanonicalBasis .product24 (cHalfProj u v k a b 0) 6)).natDegree≤32 :=
      natDegree_le_iff_coeff_eq_zero.mpr (vecPoly32_cap _)
    exact natDegree_comp_le.trans (by rw [natDegree_X_add_C,mul_one]; exact h)
  refine ⟨?_,hcoeff 24 1 (htop.mono fun _ h=>h.2.1),hcoeff 23 0 (htop.mono fun _ h=>h.2.2)⟩
  intro n hn
  by_cases h:n≤32
  · exact hcoeff ⟨n,by omega⟩ 0 (htop.mono fun _ hh=>hh.1 n hn)
  · exact hP32 n (by omega)

/-- The bounded terminal coordinate readback extends continuously to the genuine
C boundary. The exact w is the original last lower-factor shift after centering. -/
theorem cHalfTermW_readback (u:Fin 25→ℝ) (v k:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ) :
    cTermWPoly (cProjectorTermInput (cHalfProj u v k a b 0))=cHalfW u b := by
  let l:=𝓝[Set.Ioi (0:ℝ)] 0
  have : NeBot l := mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioi];exact le_rfl)
  have ht:Tendsto (cHalfProj u v k a b) l (𝓝 (cHalfProj u v k a b 0)) :=
    (continuous_cHalfProj u v k a b).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hr:= (cProjectorTermWRead_contAt (cHalfProj_pivot u v k a b 0)).tendsto.comp ht
  let v0:Fin 3→ℝ:=![bCenteredH4 u+b 2,bCenteredH2 u+b 1-6*b 2*bCenter u^2,
    bCenteredH1 u+b 0+2*b 1*bCenter u-8*b 2*bCenter u^3]
  have he : ∀ᶠ τ in l,cProjectorTermWRead (cHalfProj u v k a b τ)=v0 := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    rw [cHalfProj_eq_actual_norm u v k a b hτ]
    have h:=cProjectorTermWRead_actual (cHalfNorm u v k a b τ)
    rw [cHalfW_raw] at h
    unfold cTermWPoly cHalfW at h
    change eplusPoly (cProjectorTermWRead _ 0) (cProjectorTermWRead _ 1) (cProjectorTermWRead _ 2)=eplusPoly (v0 0) (v0 1) (v0 2) at h
    have h4:=congrArg (fun x:ℝ[X]=>x.coeff 4) h
    have h2:=congrArg (fun x:ℝ[X]=>x.coeff 2) h
    have h1:=congrArg (fun x:ℝ[X]=>x.coeff 1) h
    simp only [eplusPoly,Q_poly,S_poly,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X] at h4 h2 h1
    norm_num at h4 h2 h1
    funext i;fin_cases i
    · exact h4
    · exact h2
    · exact h1
  have h:=tendsto_nhds_unique hr (tendsto_const_nhds.congr' (EventuallyEq.symm he))
  unfold cTermWPoly
  change eplusPoly (cProjectorTermWRead _ 0) (cProjectorTermWRead _ 1) (cProjectorTermWRead _ 2)=_
  rw [h]
  rfl

theorem cHalfTermRead_continuous (u:Fin 25→ℝ) (v k:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ)
    (hD:(bCenteredPrefix u).D0_drop≠0) (hK:K_drop (bCenteredPrefix u) (cHalfW u b)≠0) :
    let P0:=cHalfProj u v k a b 0
    ContinuousAt cProjectorTermWRead P0 ∧ ContinuousAt cProjectorTermURead P0 := by
  intro P0
  have hp:=cHalf_prefix_readback u v k a b
  have hw:=cHalfTermW_readback u v k a b
  obtain ⟨hcap,h24,_⟩:=cHalfFifthPoly_top u v k a b
  have hd:=cHalfProj_pivot u v k a b 0
  exact ⟨cProjectorTermWRead_contAt hd,cProjectorTermURead_contAt hd hcap h24
    (by rw [hp];exact hD) (by rw [hp,hw];exact hK)⟩

#print axioms cHalfTermRead_continuous
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5

-- Source DropUnion.CTerminalGuardContinuity
section PhysicalPart6
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

def cGuardWVec (w:CTermInput) : E32 := cTermWVec w
def cGuardLVec (w:CTermInput) : E32 :=
  polyToE32 Q_poly+(w.1 3-w.1 0) • polyToE32 S_poly+(w.1 4-w.1 1) • polyToE32 X
def cGuardRVec (w:CTermInput) : E32 :=
  vecProd32 (cTermDVec w) (cGuardLVec w)-centeredTVec w.1
def cGuardKVec (w:CTermInput) : Fin 3→ℝ :=
  ![cGuardRVec w 6-cGuardRVec w 8*w.1 0,
    cGuardRVec w 5-cGuardRVec w 8*w.1 1,cGuardRVec w 3-cGuardRVec w 8*w.1 2]

lemma cGuardLVec_poly (w:CTermInput) :
    cGuardLVec w=polyToE32 (L0_drop (prefixCoords w.1)) := by
  unfold cGuardLVec L0_drop PrefixParams.delta PrefixParams.eps
  simp only [map_add,←poly_smul,map_smul]
  rfl

lemma cGuardKVec_poly (w:CTermInput) :
    cGuardKVec w=K_drop (prefixCoords w.1) (cTermWPoly w) := by
  let p:=prefixCoords w.1
  have hw:cTermWPoly w∈EPlus_sub := (mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  have hc:HasCap 4 (cTermWPoly w):=hasCap_eplus _ _ _
  have hd:HasCap 8 (H_drop p+cTermWPoly w):=hasCap_add (hasCap_H _) (hasCap_mono (by decide) hc)
  have hR:cGuardRVec w=polyToE32 ((H_drop p+cTermWPoly w)*L0_drop p-T_drop p) := by
    unfold cGuardRVec centeredTVec
    rw [cTermDVec_poly,cGuardLVec_poly,vecProd32_poly _ _ (hasCap_mono (by decide) hd)
      (hasCap_mono (by decide) (hasCap_L0 p)),map_sub]
  unfold cGuardKVec K_drop
  rw [hR]
  funext i
  fin_cases i <;> simp [p,pi8653_apply,prefixCoords,H_drop,polyToE32,coeff_C_mul,coeff_X_pow]

theorem continuous_cGuardKVec : Continuous cGuardKVec := by
  have hz(i:Fin 8):Continuous (fun w:CTermInput=>w.1 i):=(continuous_apply i).comp continuous_fst
  have hL:Continuous cGuardLVec:=by
    unfold cGuardLVec
    exact (continuous_const.add (((hz 3).sub (hz 0)).smul continuous_const)).add
      (((hz 4).sub (hz 1)).smul continuous_const)
  have hR:Continuous cGuardRVec:=(continuous_vecProd32_comp continuous_cTermDVec hL).sub
    (continuous_centeredTVec.comp continuous_fst)
  have hr(i:Fin 33):Continuous (fun w:CTermInput=>cGuardRVec w i):=(continuous_apply _).comp hR
  apply continuous_pi; intro i; fin_cases i
  · exact (hr 6).sub ((hr 8).mul (hz 0))
  · exact (hr 5).sub ((hr 8).mul (hz 1))
  · exact (hr 3).sub ((hr 8).mul (hz 2))

theorem cActualHalf_terminal_limit (u0:Fin 25→ℝ) (v k:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ)
    (hD:(bCenteredPrefix u0).D0_drop≠0) (hK:K_drop (bCenteredPrefix u0) (cHalfW u0 b)≠0)
    {u:ℕ→Fin 25→ℝ} (hP:Tendsto (fun n=>normProj25 .product24 (u n)) atTop (𝓝 (cHalfProj u0 v k a b 0))) :
    let P0:=cHalfProj u0 v k a b 0
    let P:=fun n=>normProj25 .product24 (u n)
    (∀ᶠ n in atTop,(bCenteredPrefix (u n)).D0_drop≠0 ∧ K_drop (bCenteredPrefix (u n)) (cTermW (u n))≠0) ∧
    Tendsto (fun n=>cProjectorTermWRead (P n)) atTop (𝓝 (cProjectorTermWRead P0)) ∧
    Tendsto (fun n=>cProjectorTermURead (P n)) atTop (𝓝 (cProjectorTermURead P0)) := by
  intro P0 P
  have hd:=cHalfProj_pivot u0 v k a b 0
  have hp:=cHalf_prefix_readback u0 v k a b
  have hw:=cHalfTermW_readback u0 v k a b
  have hK0:cGuardKVec (cProjectorTermInput P0)≠0:=by
    rw [cGuardKVec_poly]
    change K_drop (prefixCoords (acProjectorPrefixCoords .product24 P0)) (cTermWPoly (cProjectorTermInput P0))≠0
    rw [hp,hw];exact hK
  have hDn:∀ᶠ n in atTop,(bCenteredPrefix (u n)).D0_drop≠0 := by
    have hc:Continuous (fun z:Fin 8→ℝ=>(prefixCoords z).D0_drop):=by
      unfold PrefixParams.D0_drop PrefixParams.D_guard PrefixParams.delta PrefixParams.eps prefixCoords;fun_prop
    have hd0:(prefixCoords (acProjectorPrefixCoords .product24 P0)).D0_drop≠0:=by rw [hp];exact hD
    have h:= (hc.continuousAt.tendsto.comp ((acProjectorPrefixCoords_continuousAt .product24 hd).tendsto.comp hP)).eventually_ne hd0
    filter_upwards [h] with n hn
    change (prefixCoords (acProjectorPrefixCoords .product24 (P n))).D0_drop≠0 at hn
    simpa only [P,acCanonicalPrefix_actual] using hn
  have hKn:∀ᶠ n in atTop,K_drop (bCenteredPrefix (u n)) (cTermW (u n))≠0:=by
    have h:= (continuous_cGuardKVec.continuousAt.tendsto.comp
      ((cProjectorTermInput_contAt hd).tendsto.comp hP)).eventually_ne hK0
    filter_upwards [h] with n hn
    change cGuardKVec (cProjectorTermInput (normProj25 .product24 (u n)))≠0 at hn
    rw [cGuardKVec_poly] at hn
    change K_drop (prefixCoords (acProjectorPrefixCoords .product24 (normProj25 .product24 (u n))))
      (cTermWPoly (cProjectorTermInput (normProj25 .product24 (u n))))≠0 at hn
    simpa only [acCanonicalPrefix_actual,cProjectorTermWRead_actual] using hn
  have hcont:=cHalfTermRead_continuous u0 v k a b hD hK
  exact ⟨hDn.and hKn,hcont.1.tendsto.comp hP,hcont.2.tendsto.comp hP⟩

#print axioms cActualHalf_terminal_limit
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart6

-- Source DropUnion.CCompleteHalfComponents
section PhysicalPart7
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
abbrev CCompleteCoordComponents := ℝ × (Fin 8→ℝ) × (Fin 4→ℝ) × ℝ × (Fin 3→ℝ) × (Fin 3→ℝ) × (Fin 5→ℝ)
def cCompleteRawCoordsComponents (u:Fin 25→ℝ) : CCompleteCoordComponents :=
  let P:=normProj25 .product24 u
  let c:=cActualNCoords u 3
  (acProjectorCenter .product24 P,acProjectorPrefixCoords .product24 P,cProjectorMeanRead P,
    c⁻¹^2,c • (fun i=>cActualNCoords u (cAxisOther false i)),
    cProjectorTermWRead P,cProjectorTermURead P)

theorem cCompleteRawCoords_components (u0:Fin 25→ℝ) (v:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ)
    (hD:(bCenteredPrefix u0).D0_drop≠0)
    (hχ:2*(bCenteredPrefix u0).chi≠(bCenteredPrefix u0).h*(bCenteredPrefix u0).B)
    (hK:K_drop (bCenteredPrefix u0) (cHalfW u0 b)≠0)
    {u:ℕ→Fin 25→ℝ} (hP:Tendsto (fun n=>normProj25 .product24 (u n)) atTop (𝓝 (cHalfProj u0 v cEdgeK a b 0))) :
    let P0:=cHalfProj u0 v cEdgeK a b 0
    let P:=fun n=>normProj25 .product24 (u n)
    Tendsto (fun n=>acProjectorCenter .product24 (P n)) atTop (𝓝 (acProjectorCenter .product24 P0)) ∧
    Tendsto (fun n=>acProjectorPrefixCoords .product24 (P n)) atTop (𝓝 (acProjectorPrefixCoords .product24 P0)) ∧
    Tendsto (fun n=>cProjectorMeanRead (P n)) atTop (𝓝 (cProjectorMeanRead P0)) ∧
    Tendsto (fun n=>(cActualNCoords (u n) 3)⁻¹^2) atTop (𝓝 0) ∧
    Tendsto (fun n=>cActualNCoords (u n) 3 • (fun i=>cActualNCoords (u n) (cAxisOther false i))) atTop
      (𝓝 (![1,bCenteredH4 u0,bCenteredH2 u0]:Fin 3→ℝ)) ∧
    Tendsto (fun n=>cProjectorTermWRead (P n)) atTop (𝓝 (cProjectorTermWRead P0)) ∧
    Tendsto (fun n=>cProjectorTermURead (P n)) atTop (𝓝 (cProjectorTermURead P0)) := by
  intro P0 P
  have hd:=cHalfProj_pivot u0 v cEdgeK a b 0
  have hc:= (acProjectorCenter_continuousAt .product24 hd).tendsto.comp hP
  have hp:= (acProjectorPrefixCoords_continuousAt .product24 hd).tendsto.comp hP
  have hD0':(prefixCoords (cProjectorFifthInput P0).1).D0_drop≠0:=by
    change (prefixCoords (acProjectorPrefixCoords .product24 P0)).D0_drop≠0
    rw [cHalf_prefix_readback u0 v cEdgeK a b];exact hD
  have hm:=(cProjectorMeanRead_contAt hd hD0').tendsto.comp hP
  have hX:=cActualHalf_limit u0 v a b hD hχ hP
  dsimp only at hX
  rw [cHalfK_exact u0 v a b hD] at hX
  have hτ:=hX.1.pow 2
  simp only [zero_pow (by decide : (2:ℕ)≠0)] at hτ
  have hTerm:=cActualHalf_terminal_limit u0 v cEdgeK a b hD hK hP
  exact ⟨hc,hp,hm,hτ,hX.2,hTerm.2.1,hTerm.2.2⟩

#print axioms cCompleteRawCoords_components
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart7

-- Source DropUnion.LocalHalfImageBridge
section PhysicalPart8
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Metric
noncomputable section

/-- Sequential recovery of actual raw points turns a compact half-chart into
the actual local closure, provided its forward map has the genuine realization
and all approaching raw points admit the recovered parameters. -/
theorem local_half_image_of_seq {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (R : Set Y) (H : Set X) (F : X→Y) (y₀:Y)
    (hH:IsCompact H) (hcont:ContinuousOn F H)
    (hreal:F '' H⊆closure R)
    (hseq:∀ y:ℕ→Y,(∀ n,y n∈R)→Tendsto y atTop (𝓝 y₀)→
      ∀ᶠ n in atTop, y n∈F '' H) :
    ∃ δ>0, closure R∩ball y₀ δ=(F '' H)∩ball y₀ δ := by
  classical
  have hnear:∃ δ>0,R∩ball y₀ δ⊆F '' H := by
    by_contra h
    push Not at h
    have hbad (n:ℕ):∃ y∈R,dist y y₀<1/((n:ℝ)+1) ∧ y∉F '' H := by
      obtain ⟨y,hy,hnot⟩:=Set.not_subset.mp (h (1/((n:ℝ)+1)) (by positivity))
      exact ⟨y,hy.1,hy.2,hnot⟩
    choose y hyR hyd hybad using hbad
    have hy:Tendsto y atTop (𝓝 y₀):=by
      apply Metric.tendsto_atTop.mpr
      intro e he
      obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)) e he
      refine ⟨N,fun n hn=>lt_trans (hyd n) ?_⟩
      have hh:=hN n hn
      change dist (1/((n:ℝ)+1)) 0<e at hh
      rwa [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at hh
    obtain ⟨n,hn⟩:=(hseq y hyR hy).exists
    exact hybad n hn
  obtain ⟨δ,hδ,hn⟩:=hnear
  have hclosed:IsClosed (F '' H) := (hH.image_of_continuousOn hcont).isClosed
  refine ⟨δ,hδ,Set.Subset.antisymm ?_ (inter_subset_inter_left _ hreal)⟩
  intro y hy
  refine ⟨?_,hy.2⟩
  have hcl:y∈closure (R∩ball y₀ δ):=by
    rw [inter_comm]
    exact isOpen_ball.inter_closure ⟨hy.2,hy.1⟩
  exact hclosed.closure_eq ▸ closure_mono hn hcl

/-- The same compact local image is homeomorphic to its parameter domain once
the original forward parameterization is injective (e.g. from its local IFT). -/
theorem local_half_image_homeomorphic {X Y:Type*} [MetricSpace X] [MetricSpace Y]
    {H:Set X} {F:X→Y} (hH:IsCompact H) (hc:ContinuousOn F H) (hi:Set.InjOn F H) :
    Nonempty (H ≃ₜ (F '' H)) := by
  let _ : CompactSpace H := isCompact_iff_compactSpace.mp hH
  let f : H→(F '' H) := fun x=>⟨F x,⟨x,x.property,rfl⟩⟩
  have hf:Continuous f := (continuousOn_iff_continuous_domRestrict.mp hc).subtype_mk _
  have hb:Function.Bijective f := ⟨fun a b h=>Subtype.ext (hi a.property b.property (congrArg Subtype.val h)),
    by rintro ⟨y,x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective f hb) hf⟩

#print axioms local_half_image_of_seq
#print axioms local_half_image_homeomorphic
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart8
