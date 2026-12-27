import Ch4Geom.M064
import Ch4Geom.M066
import Ch4Geom.M029
import DropUnion.AZeroSeam
import Ch4Geom.M038

-- Source ActualCFiniteEdgeAssembly
section PhysicalPart1
namespace MultiplicationBudget.DropUnion
open Set Polynomial Filter Topology
open scoped Matrix
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 1300000

/-- Exact original raw-slot assembly, abstract in prefix and operands. -/
lemma cFiniteLower_of_slots (u w:Fin 25→ℝ)
    (h0:w 0=u 0) (h1:w 1=u 1) (h2:w 2=u 2) (h3:w 3=u 3)
    (h4:w 4=u 4) (h5:w 5=u 5) (h6:w 6=u 6) (h7:w 7=u 7) (h8:w 8=u 8):
    normX .product24 w=normX .product24 u ∧ normS .product24 w=normS .product24 u ∧
    normQ .product24 w=normQ .product24 u ∧ normH .product24 w=normH .product24 u ∧
    normT .product24 w=normT .product24 u:=by
  have hX:normX .product24 w=normX .product24 u:=by rw [normX_eq,normX_eq]
  have hS:normS .product24 w=normS .product24 u:=by rw [normS_eq,normS_eq]
  have hQ:normQ .product24 w=normQ .product24 u:=by rw [normQ_eq,normQ_eq,h0]
  have hH:normH .product24 w=normH .product24 u:=by
    rw [normH_eq _ w,normH_eq _ u,hQ,hS,hX,h1,h2,h3]
  have hT:normT .product24 w=normT .product24 u:=by
    rw [normT_eq _ w,normT_eq _ u,hQ,hS,hX,hH,h4,h5,h6,h7,h8]
  exact ⟨hX,hS,hQ,hH,hT⟩

lemma cFiniteEdge_fifth (u:Fin 25→ℝ) (v:Fin 4→ℝ) (b:Fin 3→ℝ)
    (z:CEdgeCoords) (a:Fin 5→ℝ):
    let d:=cEdgeNormCoeffs (centeredPrefixOfNorm u) z
    normPolyBasis25 .product24 (cEdgeNorm u v b z a) 6=
      (normT .product24 u+cLow8 u (v+d))*(normT .product24 u+cLow8 u (v-d)):=by
  intro d
  let w:=cEdgeNorm u v b z a
  change (normT .product24 w+C (w 9)*normX .product24 w+C (w 10)*normS .product24 w+
      C (w 11)*normQ .product24 w+C (w 12)*normH .product24 w)*
    (normT .product24 w+C (w 13)*normX .product24 w+C (w 14)*normS .product24 w+
      C (w 15)*normQ .product24 w+C (w 16)*normH .product24 w)=_
  obtain ⟨hX,hS,hQ,hH,hT⟩:=cFiniteLower_of_slots u w rfl rfl rfl rfl rfl rfl rfl rfl rfl
  rw [hX,hS,hQ,hH,hT]
  change (normT .product24 u+C (v 0+d 0)*normX .product24 u+
      C (v 1+d 1)*normS .product24 u+C (v 2+d 2)*normQ .product24 u+C (v 3+d 3)*normH .product24 u)*
    (normT .product24 u+C (v 0-d 0)*normX .product24 u+
      C (v 1-d 1)*normS .product24 u+C (v 2-d 2)*normQ .product24 u+C (v 3-d 3)*normH .product24 u)=_
  unfold cLow8 normLower3
  simp only [Pi.add_apply,Pi.sub_apply];ring

lemma cFiniteEdge_terminal (u:Fin 25→ℝ) (v:Fin 4→ℝ) (b:Fin 3→ℝ)
    (z:CEdgeCoords) (a:Fin 5→ℝ):
    normPolyBasis25 .product24 (cEdgeNorm u v b z a) 7=
      (normH .product24 u+normLower3 .product24 u (b 0) (b 1) (b 2))*
      (normPolyBasis25 .product24 (cEdgeNorm u v b z a) 6+cLow12 u a):=by
  let w:=cEdgeNorm u v b z a
  change (normH .product24 w+C (w 17)*normX .product24 w+C (w 18)*normS .product24 w+
      C (w 19)*normQ .product24 w)*
    (normPolyBasis25 .product24 w 6+C (w 20)*normX .product24 w+C (w 21)*normS .product24 w+
      C (w 22)*normQ .product24 w+C (w 23)*normH .product24 w+C (w 24)*normT .product24 w)=_
  obtain ⟨hX,hS,hQ,hH,hT⟩:=cFiniteLower_of_slots u w rfl rfl rfl rfl rfl rfl rfl rfl rfl
  rw [hX,hS,hQ,hH,hT]
  change (normH .product24 u+C (b 0)*normX .product24 u+C (b 1)*normS .product24 u+
      C (b 2)*normQ .product24 u)*
    (normPolyBasis25 .product24 w 6+C (a 0)*normX .product24 u+C (a 1)*normS .product24 u+
      C (a 2)*normQ .product24 u+C (a 3)*normH .product24 u+C (a 4)*normT .product24 u)=_
  unfold cLow12 normLower3
  ring

#print axioms cFiniteEdge_fifth
#print axioms cFiniteEdge_terminal
end
end MultiplicationBudget.DropUnion

end PhysicalPart1

-- Source ActualCFiniteRawForward
section PhysicalPart2
namespace MultiplicationBudget.DropUnion
open Set Polynomial Filter Topology
open scoped Matrix
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 1300000

abbrev CFiniteChartCoords := ℝ×(Fin 8→ℝ)×(Fin 4→ℝ)×(Fin 4→ℝ)×(Fin 3→ℝ)×(Fin 5→ℝ)

/-- The original C normalized finite raw slots, including the actual
inverse shear of the Q,S,X difference. No X-nonzero escape assumption. -/
def cFiniteRawLift (w:CFiniteChartCoords):Fin 25→ℝ :=
  let p:=prefixCoords w.2.1
  let u:=genBPrefix p
  let n:=w.2.2.2.1
  let z:CEdgeCoords:=(n 0,n 1,n 2-p.delta*n 1,n 3-p.eps*n 1)
  cEdgeNorm u (cLiftMean u w.2.2.1) (cLiftW w.2.2.2.2.1) z
    (acChartLower5 u w.2.2.2.2.2)

def cFiniteForward (w:CFiniteChartCoords):Mat33 :=
  affineSpaceProj (-w.1) (normProj25 .product24 (cFiniteRawLift w))

theorem cFiniteForward_actual (w:CFiniteChartCoords):cFiniteForward w∈ActualSpacesC:=by
  unfold cFiniteForward
  exact affineSpaceProj_actual_C _ (cNormProj_actual _)

lemma cFiniteRawLift_centered (w:CFiniteChartCoords):cFiniteRawLift w 0=0:=rfl
lemma cFiniteRawLift_prefix (w:CFiniteChartCoords) (hD:(prefixCoords w.2.1).D0_drop≠0):
    centeredPrefixOfNorm (cFiniteRawLift w)=prefixCoords w.2.1:=genBPrefix_inverse _ hD

lemma cFiniteRawLift_fifth (w:CFiniteChartCoords) (hD:(prefixCoords w.2.1).D0_drop≠0):
    normPolyBasis25 .product24 (cFiniteRawLift w) 6=
      cFifth (prefixCoords w.2.1) (cChartMean (prefixCoords w.2.1) w.2.2.1)
        (cChartMean (prefixCoords w.2.1) w.2.2.2.1):=by
  let p:=prefixCoords w.2.1
  let u:=genBPrefix p
  let m:=w.2.2.1
  let n:=w.2.2.2.1
  let z:CEdgeCoords:=(n 0,n 1,n 2-p.delta*n 1,n 3-p.eps*n 1)
  let v:=cLiftMean u m
  let d:=cEdgeNormCoeffs (centeredPrefixOfNorm u) z
  have hp:=genBPrefix_inverse p hD
  have hv:=cLiftMean_exact u m (by rfl)
  have hd:=cEdgeNorm_low_identity u (by rfl) z
  have hShear: lowCpart p z.2.1 z.2.2.1 z.2.2.2=eplusPoly (n 1) (n 2) (n 3):=by
    unfold z lowCpart L0_drop eplusPoly
    simp only [map_sub,map_mul]
    ring
  have hraw:normPolyBasis25 .product24 (cFiniteRawLift w) 6=
      (normT .product24 u+cLow8 u (v+d))*(normT .product24 u+cLow8 u (v-d)):=
    cFiniteEdge_fifth u v (cLiftW w.2.2.2.2.1) z (acChartLower5 u w.2.2.2.2.2)
  rw [hraw]
  have hplus:cLow8 u (v+d)=cLow8 u v+cLow8 u d:=by
    unfold cLow8 normLower3
    simp only [Pi.add_apply,map_add]
    ring
  have hminus:cLow8 u (v-d)=cLow8 u v-cLow8 u d:=by
    unfold cLow8 normLower3
    simp only [Pi.sub_apply,map_sub]
    ring
  have hAlg:(normT .product24 u+cLow8 u (v+d))*(normT .product24 u+cLow8 u (v-d))=
      (normT .product24 u+cLow8 u v+cLow8 u d)*(normT .product24 u+cLow8 u v-cLow8 u d):=by
    rw [hplus,hminus]
    ring
  rw [hAlg,hv,hd,hp,hShear]
  change (T_drop p+cChartMean p m+cChartMean p n)*
      (T_drop p+cChartMean p m-cChartMean p n)=cFifth p (cChartMean p m) (cChartMean p n)
  unfold cFifth
  ring

lemma cFiniteRawLift_terminal (w:CFiniteChartCoords) (hD:(prefixCoords w.2.1).D0_drop≠0):
    normPolyBasis25 .product24 (cFiniteRawLift w) 7=
      cTerminal (prefixCoords w.2.1)
        (cFifth (prefixCoords w.2.1) (cChartMean (prefixCoords w.2.1) w.2.2.1) (cChartMean (prefixCoords w.2.1) w.2.2.2.1))
        (cChartU (prefixCoords w.2.1) w.2.2.2.2.2)
        (eplusPoly (w.2.2.2.2.1 0) (w.2.2.2.2.1 1) (w.2.2.2.2.1 2)):=by
  let p:=prefixCoords w.2.1
  let u:=genBPrefix p
  let b:=cLiftW w.2.2.2.2.1
  let a:=acChartLower5 u w.2.2.2.2.2
  let n:=w.2.2.2.1
  let z:CEdgeCoords:=(n 0,n 1,n 2-p.delta*n 1,n 3-p.eps*n 1)
  have hraw:normPolyBasis25 .product24 (cFiniteRawLift w) 7=
      (normH .product24 u+normLower3 .product24 u (b 0) (b 1) (b 2))*
      (normPolyBasis25 .product24 (cFiniteRawLift w) 6+cLow12 u a):=
    cFiniteEdge_terminal u (cLiftMean u w.2.2.1) b z a
  rw [hraw]
  rw [cLiftW_exact _ _ (by rfl),cLiftU_exact _ _ (by rfl),genBPrefix_inverse _ hD,
    cFiniteRawLift_fifth w hD]
  unfold cTerminal
  ring

theorem cFiniteForward_frame (w:CFiniteChartCoords) (hD:(prefixCoords w.2.1).D0_drop≠0):
    cFiniteForward w=affineSpaceProj (-w.1) (acCenteredProj (prefixCoords w.2.1)
      (cFifth (prefixCoords w.2.1) (cChartMean (prefixCoords w.2.1) w.2.2.1) (cChartMean (prefixCoords w.2.1) w.2.2.2.1))
      (cTerminal (prefixCoords w.2.1)
        (cFifth (prefixCoords w.2.1) (cChartMean (prefixCoords w.2.1) w.2.2.1) (cChartMean (prefixCoords w.2.1) w.2.2.2.1))
        (cChartU (prefixCoords w.2.1) w.2.2.2.2.2)
        (eplusPoly (w.2.2.2.2.1 0) (w.2.2.2.2.1 1) (w.2.2.2.2.1 2)))):=by
  let u:=cFiniteRawLift w
  let p:=prefixCoords w.2.1
  let M:=cFifth p (cChartMean p w.2.2.1) (cChartMean p w.2.2.2.1)
  let Y:=cTerminal p M (cChartU p w.2.2.2.2.2)
    (eplusPoly (w.2.2.2.2.1 0) (w.2.2.2.2.1 1) (w.2.2.2.2.1 2))
  let P:=normProj25 .product24 u
  have hp:normPrefixPoly6 .product24 u=V_sub p:=by
    rw [centered_normPrefix_eq _ _ (cFiniteRawLift_centered w),cFiniteRawLift_prefix w hD]
  have hM:normPolyBasis25 .product24 u 6=M:=cFiniteRawLift_fifth w hD
  have hY:normPolyBasis25 .product24 u 7=Y:=cFiniteRawLift_terminal w hD
  have hLI:LinearIndependent ℝ (acCenteredFrame p M Y):=by
    apply acCenteredFrame_independent _ _ _ hD (by decide:12<24) (by decide)
    · rw [←hM];exact (normPolyBasis25_triangular .product24 u 6).1
    · rw [←hM];exact (normPolyBasis25_triangular .product24 u 6).2
    · rw [←hY];exact (normPolyBasis25_triangular .product24 u 7).2
  have hlow:Submodule.map polyToE32 (V_sub p)≤subspaceOfProj P:=by
    rw [←hp,normPrefixPoly6_eq_span,Submodule.map_span,←Set.range_comp]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    simp only [Function.comp_apply,normBasis6_agrees]
    exact (mem_subspaceOfProj_iff P
      (polyToE32 (normPolyBasis25 .product24 u (Fin.castLE (by decide) i)))).mpr
        ((normProj25_frame_fixes .product24 u).2 (Fin.castLE (by decide) i))
  have hfix:∀ i,matVec33 P (acCenteredFrame p M Y i)=acCenteredFrame p M Y i:=by
    intro i;rw [←mem_subspaceOfProj_iff]
    fin_cases i
    · exact hlow (Submodule.mem_map_of_mem (Submodule.subset_span ⟨0,rfl⟩))
    · exact hlow (Submodule.mem_map_of_mem (Submodule.subset_span ⟨1,rfl⟩))
    · exact hlow (Submodule.mem_map_of_mem (Submodule.subset_span ⟨2,rfl⟩))
    · exact hlow (Submodule.mem_map_of_mem (Submodule.subset_span ⟨3,rfl⟩))
    · exact hlow (Submodule.mem_map_of_mem (Submodule.subset_span ⟨4,rfl⟩))
    · exact hlow (Submodule.mem_map_of_mem (Submodule.subset_span ⟨5,rfl⟩))
    · change polyToE32 M∈subspaceOfProj P
      rw [←hM,mem_subspaceOfProj_iff]
      exact (normProj25_frame_fixes .product24 u).2 6
    · change polyToE32 Y∈subspaceOfProj P
      rw [←hY,mem_subspaceOfProj_iff]
      exact (normProj25_frame_fixes .product24 u).2 7
  have he:P=acCenteredProj p M Y:=(eq_projOfFrame_gramSchmidt8_of_fixes (normProj25_frame_fixes .product24 u).1 hLI hfix).2
  change affineSpaceProj (-w.1) P=affineSpaceProj (-w.1) (acCenteredProj p M Y)
  rw [he]
#print axioms cFiniteForward_actual
#print axioms cFiniteRawLift_fifth
#print axioms cFiniteRawLift_terminal
#print axioms cFiniteForward_frame
end
end MultiplicationBudget.DropUnion

end PhysicalPart2

-- Source ActualCFiniteFifthVec
section PhysicalPart3
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 900000

/-- Fifth polynomial in the actual full finite C chart, including the
previously recovered positive full difference, not an infinity chart. -/
def cFiniteFifthVec (z:Fin 8→ℝ) (m n:Fin 4→ℝ):E32:=
  let U:=centeredTVec z+edgeCompVec (cSquareFullFrame (prefixCoords z)) m
  let V:=edgeCompVec (cSquareFullFrame (prefixCoords z)) n
  vecProd32 U U-vecProd32 V V

lemma cFiniteFifthVec_poly (z:Fin 8→ℝ) (m n:Fin 4→ℝ):
    cFiniteFifthVec z m n=polyToE32
      (cFifth (prefixCoords z) (cChartMean (prefixCoords z) m) (cChartMean (prefixCoords z) n)):=by
  unfold cFiniteFifthVec
  dsimp only
  rw [cSquareFullFrame_eq,cSquareFullFrame_eq,centeredTVec,←map_add]
  let p:=prefixCoords z
  let U:=T_drop p+cChartMean p m
  let V:=cChartMean p n
  have hm:HasCap 8 (cChartMean p m):=lowN_cap8 _ _ ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩)
  have hn:HasCap 8 V:=lowN_cap8 _ _ ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩)
  have hu:HasCap 32 U:=hasCap_mono (by decide) (hasCap_add (hasCap_T _) (hasCap_mono (by decide) hm))
  change vecProd32 (polyToE32 U) (polyToE32 U)-vecProd32 (polyToE32 V) (polyToE32 V)=_
  rw [vecProd32_poly _ _ hu hu,vecProd32_poly _ _ (hasCap_mono (by decide) hn) (hasCap_mono (by decide) hn),
    ←pow_two,←pow_two,←map_sub]
  rfl

theorem continuous_cFiniteFifthVec : Continuous (fun w:CFiniteChartCoords=>
    cFiniteFifthVec w.2.1 w.2.2.1 w.2.2.2.1):=by
  let z:=fun w:CFiniteChartCoords=>w.2.1
  let m:=fun w:CFiniteChartCoords=>w.2.2.1
  let n:=fun w:CFiniteChartCoords=>w.2.2.2.1
  have hz:Continuous z:=by unfold z;fun_prop
  have hm:Continuous m:=by unfold m;fun_prop
  have hn:Continuous n:=by unfold n;fun_prop
  have hM:Continuous (fun w=>edgeCompVec (cSquareFullFrame (prefixCoords (z w))) (m w)):=by
    change Continuous ((fun t:(Fin 4→E32)×(Fin 4→ℝ)=>edgeCompVec t.1 t.2) ∘
      (fun w:CFiniteChartCoords=>(cSquareFullFrame (prefixCoords (z w)),m w)))
    exact edgeCompVec_continuous.comp ((continuous_cSquareFullFrame.comp hz).prodMk hm)
  have hN:Continuous (fun w=>edgeCompVec (cSquareFullFrame (prefixCoords (z w))) (n w)):=by
    change Continuous ((fun t:(Fin 4→E32)×(Fin 4→ℝ)=>edgeCompVec t.1 t.2) ∘
      (fun w:CFiniteChartCoords=>(cSquareFullFrame (prefixCoords (z w)),n w)))
    exact edgeCompVec_continuous.comp ((continuous_cSquareFullFrame.comp hz).prodMk hn)
  have hU:Continuous (fun w=>centeredTVec (z w)+edgeCompVec (cSquareFullFrame (prefixCoords (z w))) (m w)):=
    (continuous_centeredTVec.comp hz).add hM
  exact (continuous_vecProd32_comp hU hU).sub (continuous_vecProd32_comp hN hN)

#print axioms cFiniteFifthVec_poly
#print axioms continuous_cFiniteFifthVec
end
end MultiplicationBudget.DropUnion

end PhysicalPart3

-- Source ActualCFiniteFifthContinuityCompose
section PhysicalPart4
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 700000

abbrev CFiniteFifthInput := (Fin 8→ℝ)×(Fin 4→ℝ)×(Fin 4→ℝ)
def cFiniteFifthOfInput (w:CFiniteFifthInput):E32:=
  cFiniteFifthVec w.1 w.2.1 w.2.2

def cFiniteFifthLift (w:CFiniteFifthInput):CFiniteChartCoords:=
  (0,w.1,w.2.1,w.2.2,0,0)

theorem continuous_cFiniteFifthOfInput : Continuous cFiniteFifthOfInput:=by
  have hf:Continuous cFiniteFifthLift:=
    continuous_const.prodMk (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_snd.comp continuous_snd).prodMk (continuous_const.prodMk continuous_const))))
  change Continuous ((fun w:CFiniteChartCoords=>cFiniteFifthVec w.2.1 w.2.2.1 w.2.2.2.1) ∘ cFiniteFifthLift)
  exact continuous_cFiniteFifthVec.comp hf

theorem cFiniteFifthComp_contAt {X:Type*} [TopologicalSpace X] {P:X}
    {z:X→(Fin 8→ℝ)} {m n:X→(Fin 4→ℝ)}
    (cz:ContinuousAt z P) (cm:ContinuousAt m P) (cn:ContinuousAt n P):
    ContinuousAt (fun R=>cFiniteFifthVec (z R) (m R) (n R)) P:=by
  change ContinuousAt (cFiniteFifthOfInput ∘ (fun R=>(z R,m R,n R))) P
  exact ContinuousAt.comp (f:=fun R=>(z R,m R,n R)) (g:=cFiniteFifthOfInput)
    continuous_cFiniteFifthOfInput.continuousAt (cz.prodMk (cm.prodMk cn))

#print axioms continuous_cFiniteFifthOfInput
#print axioms cFiniteFifthComp_contAt
end
end MultiplicationBudget.DropUnion

end PhysicalPart4

-- Source ActualCFiniteNRead
section PhysicalPart5
namespace MultiplicationBudget.DropUnion
open Set Polynomial
open scoped Matrix
noncomputable section
set_option maxHeartbeats 1000000

/-- Finite positive-H original C terminal difference recovered from its
actual square quotient. The two original guard coordinates determine the
remaining quartic coefficient through the existing exact cRecoverK. -/
def cFiniteNRead (p:PrefixParams) (R:ℝ[X]) : Fin 4→ℝ :=
  let j:=Real.sqrt (R.coeff 16)
  let Z₀:=R-C (j^2)*H_drop p^2
  let Z:=Z₀-C (Z₀.coeff 12)*T_drop p
  let l:=Z.coeff 10/(2*j)
  let m:=(Z.coeff 9-2*j*l*(H_drop p*S_poly).coeff 9)/(2*j)
  let W:=Z-C (2*j*l)*(H_drop p*S_poly)-C (2*j*m)*(H_drop p*X)
  let k:=cRecoverK p j l m (pi8653 p W)
  ![j,k,l,m]

theorem cFiniteNRead_exact (p:PrefixParams) (j k l m:ℝ) {R:ℝ[X]}
    (hD:p.D0_drop≠0) (hj:0<j)
    (hg:cGuard1 p j l≠0 ∨ cGuard2 p j m≠0)
    (hR:cSquare p j k l m-R∈V_sub p) :
    cFiniteNRead p R=![j,k,l,m] := by
  let V:=cSquare p j k l m-R
  let W:=V-C (V.coeff 12)*T_drop p
  let E:=cRemainder p j k l m
  let Z₀:=R-C (j^2)*H_drop p^2
  let Z:=Z₀-C (Z₀.coeff 12)*T_drop p
  have hV:V∈V_sub p:=hR
  have hVcap:HasCap 12 V:=(mem_V_sub_props p hV).1
  have hWM:W∈V_sub p:=by
    unfold W
    rw [←Polynomial.smul_eq_C_mul]
    exact Submodule.sub_mem _ hV (Submodule.smul_mem _ _ (Submodule.subset_span ⟨5,rfl⟩))
  have hW12:W.coeff 12=0:=by
    unfold W
    rw [coeff_sub,coeff_C_mul,coeff_T_12,mul_one,sub_self]
  obtain ⟨hW10,hW9,_,hWpi⟩:=(mem_V_sub_props p hWM).2.2 hW12
  have hE:HasCap 8 E:=(cRemainder_spec p j k l m).1
  have hHS:HasCap 10 (H_drop p*S_poly):=hasCap_mul (hasCap_H p) hasCap_S
  have hHX:HasCap 9 (H_drop p*X):=by simpa using hasCap_mul (hasCap_H p) (hasCap_X_pow 1)
  have hHsq:(H_drop p^2).coeff 16=1:=by
    rw [pow_two,show (16:ℕ)=8+8 by decide,coeff_top_mul (hasCap_H p) (hasCap_H p),coeff_H_8,mul_one]
  have hD16:(cSquare p j k l m).coeff 16=j^2:=by
    rw [cSquare_decomp]
    change (C (j^2)*H_drop p^2+C (2*j*l)*(H_drop p*S_poly)+
      C (2*j*m)*(H_drop p*X)+C (2*j*k)*T_drop p+E).coeff 16=j^2
    simp only [coeff_add,coeff_C_mul,hHsq,mul_one,hHS 16 (by decide),
      hHX 16 (by decide),hasCap_T p 16 (by decide),hE 16 (by decide),mul_zero,add_zero]
  have hV16:=hVcap 16 (by decide)
  change (cSquare p j k l m-R).coeff 16=0 at hV16
  rw [coeff_sub,hD16] at hV16
  have hjread:Real.sqrt (R.coeff 16)=j:=by
    rw [←sub_eq_zero.mp hV16,Real.sqrt_sq_eq_abs,abs_of_pos hj]
  have hZ0: Z₀=C (2*j*l)*(H_drop p*S_poly)+C (2*j*m)*(H_drop p*X)+C (2*j*k)*T_drop p+E-V:=by
    unfold Z₀ V E
    rw [cSquare_decomp]
    ring
  have hZ12:Z₀.coeff 12=2*j*k-V.coeff 12:=by
    rw [hZ0,coeff_sub]
    simp only [coeff_add,coeff_C_mul,hHS 12 (by decide),hHX 12 (by decide),hE 12 (by decide),
      coeff_T_12,mul_one,mul_zero,zero_add,add_zero]
  have hZ:Z=C (2*j*l)*(H_drop p*S_poly)+C (2*j*m)*(H_drop p*X)+E-W:=by
    unfold Z W
    rw [hZ12,hZ0,map_sub]
    ring
  have hHS10:(H_drop p*S_poly).coeff 10=1:=by
    rw [show (10:ℕ)=8+2 by decide, coeff_top_mul (hasCap_H p) hasCap_S,coeff_H_8]
    simp [S_poly]
  have hHX9:(H_drop p*X).coeff 9=1:=by
    rw [←pow_one (X:ℝ[X]),show (9:ℕ)=8+1 by decide,
      coeff_top_mul (hasCap_H p) (hasCap_X_pow 1),coeff_H_8]
    simp
  have hlread:Z.coeff 10/(2*j)=l:=by
    rw [hZ,coeff_sub]
    simp only [coeff_add,coeff_C_mul,hHS10,hHX 10 (by decide),hE 10 (by decide),
      hW10,mul_one,mul_zero,add_zero,sub_zero]
    exact (div_eq_iff (by positivity : (2*j:ℝ)≠0)).mpr (by ring)
  have hmread:(Z.coeff 9-2*j*l*(H_drop p*S_poly).coeff 9)/(2*j)=m:=by
    rw [hZ,coeff_sub]
    simp only [coeff_add,coeff_C_mul,hHX9,hE 9 (by decide),hW9,mul_one,add_zero,sub_zero]
    exact (div_eq_iff (by positivity : (2*j:ℝ)≠0)).mpr (by ring)
  have hRem:Z-C (2*j*l)*(H_drop p*S_poly)-C (2*j*m)*(H_drop p*X)=E-W:=by
    rw [hZ];ring
  have hkread:cRecoverK p j l m
      (pi8653 p (Z-C (2*j*l)*(H_drop p*S_poly)-C (2*j*m)*(H_drop p*X)))=k:=by
    rw [hRem,map_sub,hWpi,sub_zero,(cRemainder_spec p j k l m).2.2]
    exact cRecoverK_correct p hD j k l m hg
  unfold cFiniteNRead
  dsimp only
  rw [hjread,show R-C (j^2)*H_drop p^2=Z₀ from rfl,
    show Z₀-C (Z₀.coeff 12)*T_drop p=Z from rfl,hlread,hmread,hkread]

/-- Exact representative of the actual C square quotient, using the
same original normalized difference and the original V. -/
theorem cFiniteActual_representative (u:Fin 25→ℝ)
    (hD:(bCenteredPrefix u).D0_drop≠0) :
    cSquare (bCenteredPrefix u) (cDiffJ u) (cDiffQ u)
      (cDiffS u-(bCenteredPrefix u).delta*cDiffQ u)
      (cDiffX u-(bCenteredPrefix u).eps*cDiffQ u)-
      vecPoly32 (cProjectorSquareQuotient (normProj25 .product24 u))∈V_sub (bCenteredPrefix u) := by
  let p:=bCenteredPrefix u
  let G:=cVFrame p
  let l:=cDiffS u-p.delta*cDiffQ u
  let m:=cDiffX u-p.eps*cDiffQ u
  let D:=cSquare p (cDiffJ u) (cDiffQ u) l m
  let x:=polyToE32 D
  have hPart:lowCpart p (cDiffQ u) l m=eplusPoly (cDiffQ u) (cDiffS u) (cDiffX u):=by
    unfold l m lowCpart L0_drop eplusPoly
    simp only [map_sub,map_mul]
    ring
  have hN:HasCap 8 (lowN p (cDiffJ u) (lowCpart p (cDiffQ u) l m)):=
    lowN_cap8 p (cDiffJ u) (lowCpart_mem p (cDiffQ u) l m)
  have hcap:HasCap 32 D:=by
    unfold D
    rw [←lowN_Csquare,pow_two]
    exact hasCap_mono (by decide : 16≤32) (hasCap_mul hN hN)
  have hform:gramAnn G x=x-coeffColumns G *ᵥ ((coeffGram G)⁻¹ *ᵥ ((coeffColumns G)ᵀ *ᵥ x)):=by
    change ((1-coeffColumns G*(coeffGram G)⁻¹*(coeffColumns G)ᵀ : Matrix _ _ ℝ) *ᵥ x)=_
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec]
  have hsub:x-gramAnn G x∈Submodule.span ℝ (Set.range G):=by
    rw [hform,sub_sub_cancel,coeffColumns_mulVec]
    exact Submodule.sum_mem _ fun j _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  rw [show Submodule.span ℝ (Set.range G)=Submodule.map polyToE32 (V_sub p) from cVFrame_span p] at hsub
  obtain ⟨Y,hY,hy⟩:=Submodule.mem_map.mp hsub
  have he:=congrArg vecPoly32 hy
  rw [vecPoly32_polyToE32 (hasCap_mono (by decide) ((mem_V_sub_props p hY).1)),vecPoly32_sub] at he
  change Y=vecPoly32 (polyToE32 D)-vecPoly32 (gramAnn G x) at he
  rw [vecPoly32_polyToE32 hcap] at he
  have hread:=cProjectorSquareQuotient_actual u hD
  change cProjectorSquareQuotient (normProj25 .product24 u)=gramAnn G
    (polyToE32 ((lowN p (cDiffJ u) (eplusPoly (cDiffQ u) (cDiffS u) (cDiffX u)))^2)) at hread
  rw [←hPart,lowN_Csquare] at hread
  change cProjectorSquareQuotient (normProj25 .product24 u)=gramAnn G x at hread
  rw [hread,←he]
  exact hY

/-- The finite residual uses the original L0 quartic coordinates, whereas
cActualNCoords uses the raw Q,S,X centered readout. Undo exactly the
original delta/eps shear, not a substitute set of C coordinates. -/
def cFiniteNReadRaw (p:PrefixParams) (R:ℝ[X]) : Fin 4→ℝ :=
  let x:=cFiniteNRead p R
  ![x 0,x 1,x 2+p.delta*x 1,x 3+p.eps*x 1]

theorem cFiniteActual_N_read (u:Fin 25→ℝ)
    (hD:(bCenteredPrefix u).D0_drop≠0) (hj:0<cDiffJ u)
    (hg:cGuard1 (bCenteredPrefix u) (cDiffJ u) (cDiffS u-(bCenteredPrefix u).delta*cDiffQ u)≠0 ∨
      cGuard2 (bCenteredPrefix u) (cDiffJ u) (cDiffX u-(bCenteredPrefix u).eps*cDiffQ u)≠0) :
    cFiniteNReadRaw (bCenteredPrefix u) (vecPoly32 (cProjectorSquareQuotient (normProj25 .product24 u)))=
      cActualNCoords u := by
  unfold cFiniteNReadRaw
  dsimp only
  rw [cFiniteNRead_exact _ _ _ _ _ hD hj hg (cFiniteActual_representative u hD)]
  unfold cActualNCoords
  funext i
  fin_cases i <;> simp

#print axioms cFiniteNRead_exact
#print axioms cFiniteActual_representative
#print axioms cFiniteActual_N_read
end
end MultiplicationBudget.DropUnion

end PhysicalPart5

-- Source ActualCFiniteNVec
section PhysicalPart6
namespace MultiplicationBudget.DropUnion
open Set Polynomial Filter Topology Matrix
open scoped Matrix
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 2000000
abbrev CFiniteVecInput := (Fin 8→ℝ)×E32
def cFiniteVj (w:CFiniteVecInput) := Real.sqrt (w.2 16)
def cFiniteVHS (w:CFiniteVecInput) := vecProd32 (centeredHVec w.1) (polyToE32 S_poly)
def cFiniteVHX (w:CFiniteVecInput) := vecProd32 (centeredHVec w.1) (polyToE32 X)
def cFiniteVZ0 (w:CFiniteVecInput) := w.2-(cFiniteVj w)^2 • vecProd32 (centeredHVec w.1) (centeredHVec w.1)
def cFiniteVZ (w:CFiniteVecInput) := cFiniteVZ0 w-(cFiniteVZ0 w 12) • centeredTVec w.1
def cFiniteVl (w:CFiniteVecInput) := cFiniteVZ w 10/(2*cFiniteVj w)
def cFiniteVm (w:CFiniteVecInput) := (cFiniteVZ w 9-2*cFiniteVj w*cFiniteVl w*cFiniteVHS w 9)/(2*cFiniteVj w)
def cFiniteVW (w:CFiniteVecInput) := cFiniteVZ w-(2*cFiniteVj w*cFiniteVl w) • cFiniteVHS w-
    (2*cFiniteVj w*cFiniteVm w) • cFiniteVHX w
def cFiniteVPi (w:CFiniteVecInput) : Fin 3→ℝ :=
  ![cFiniteVW w 6-cFiniteVW w 8*w.1 0,cFiniteVW w 5-cFiniteVW w 8*w.1 1,
    cFiniteVW w 3-cFiniteVW w 8*w.1 2]
def cFiniteVk (w:CFiniteVecInput) := cRecoverK (prefixCoords w.1) (cFiniteVj w) (cFiniteVl w) (cFiniteVm w) (cFiniteVPi w)
def cFiniteVRead (w:CFiniteVecInput) : Fin 4→ℝ :=
  ![cFiniteVj w,cFiniteVk w,cFiniteVl w+(prefixCoords w.1).delta*cFiniteVk w,
    cFiniteVm w+(prefixCoords w.1).eps*cFiniteVk w]

/-- Original raw Q,S,X coordinates, with the same pi8653 and cRecoverK;
each finite vector calculation equals the original polynomial. -/
theorem cFiniteVRead_poly (w:CFiniteVecInput) :
    cFiniteVRead w=cFiniteNReadRaw (prefixCoords w.1) (vecPoly32 w.2) :=by
  let p:=prefixCoords w.1
  let R:=vecPoly32 w.2
  let j:=Real.sqrt (R.coeff 16)
  let Z0:=R-C (j^2)*H_drop p^2
  let Z:=Z0-C (Z0.coeff 12)*T_drop p
  let l:=Z.coeff 10/(2*j)
  let m:=(Z.coeff 9-2*j*l*(H_drop p*S_poly).coeff 9)/(2*j)
  let W:=Z-C (2*j*l)*(H_drop p*S_poly)-C (2*j*m)*(H_drop p*X)
  have hj:cFiniteVj w=j:=congrArg Real.sqrt (vecPoly32_coeff w.2 (16:Fin 33)).symm
  have hh:HasCap 32 (H_drop p):=hasCap_mono (by decide) (hasCap_H p)
  have hHS:cFiniteVHS w=polyToE32 (H_drop p*S_poly):=by
    unfold cFiniteVHS
    change vecProd32 (polyToE32 (H_drop p)) (polyToE32 S_poly)=_
    exact vecProd32_poly _ _ hh (hasCap_mono (by decide) hasCap_S)
  have hHX:cFiniteVHX w=polyToE32 (H_drop p*X):=by
    unfold cFiniteVHX
    change vecProd32 (polyToE32 (H_drop p)) (polyToE32 X)=_
    exact vecProd32_poly _ _ hh (hasCap_mono (by decide) hasCap_X)
  have hZ0:cFiniteVZ0 w=polyToE32 Z0:=by
    unfold cFiniteVZ0
    change w.2-(cFiniteVj w)^2 • vecProd32 (polyToE32 (H_drop p)) (polyToE32 (H_drop p))=_
    rw [hj,vecProd32_poly _ _ hh hh,←pow_two,←polyToE32_vecPoly32 w.2,←map_smul,←map_sub,Polynomial.smul_eq_C_mul]
  have hZ:cFiniteVZ w=polyToE32 Z:=by
    unfold cFiniteVZ
    rw [hZ0]
    change polyToE32 Z0-Z0.coeff 12 • polyToE32 (T_drop p)=_
    rw [←map_smul,←map_sub,Polynomial.smul_eq_C_mul]
  have hl:cFiniteVl w=l:=by
    unfold cFiniteVl
    rw [hZ,hj]
    rfl
  have hm:cFiniteVm w=m:=by
    unfold cFiniteVm
    rw [hZ,hj,hl,hHS]
    rfl
  have hW:cFiniteVW w=polyToE32 W:=by
    unfold cFiniteVW
    rw [hZ,hj,hl,hm,hHS,hHX,←map_smul,←map_sub,←map_smul,←map_sub,Polynomial.smul_eq_C_mul,Polynomial.smul_eq_C_mul]
  have hPi:cFiniteVPi w=pi8653 p W:=by
    unfold cFiniteVPi
    rw [hW]
    funext i
    fin_cases i <;> simp [p,pi8653_apply,prefixCoords,H_drop,polyToE32,coeff_C_mul,coeff_X_pow]
  unfold cFiniteVRead cFiniteVk cFiniteNReadRaw cFiniteNRead
  dsimp only
  rw [hj,hl,hm,hPi]
  rfl

def cFiniteProjectorInput (P:Mat33):CFiniteVecInput := (acProjectorPrefixCoords .product24 P,cProjectorSquareQuotient P)
def cFiniteProjectorNRead (P:Mat33):Fin 4→ℝ := cFiniteVRead (cFiniteProjectorInput P)
theorem cFiniteProjectorNRead_exact (u:Fin 25→ℝ)
    (hD:(bCenteredPrefix u).D0_drop≠0) (hj:0<cDiffJ u)
    (hg:cGuard1 (bCenteredPrefix u) (cDiffJ u) (cDiffS u-(bCenteredPrefix u).delta*cDiffQ u)≠0 ∨
      cGuard2 (bCenteredPrefix u) (cDiffJ u) (cDiffX u-(bCenteredPrefix u).eps*cDiffQ u)≠0) :
    cFiniteProjectorNRead (normProj25 .product24 u)=cActualNCoords u:=by
  unfold cFiniteProjectorNRead cFiniteProjectorInput
  rw [cFiniteVRead_poly]
  dsimp only
  rw [acCanonicalPrefix_actual]
  exact cFiniteActual_N_read u hD hj hg

#print axioms cFiniteVRead_poly
#print axioms cFiniteProjectorNRead_exact
end
end MultiplicationBudget.DropUnion

end PhysicalPart6

-- Source ActualCFiniteBasisContinuous
section PhysicalPart7
namespace MultiplicationBudget.DropUnion
open Set Polynomial Filter Topology Matrix
open scoped Matrix
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 2000000

/-- The actual cBasis and B0 coefficient maps are continuous in the
original eight-dimensional prefix. The matrix inverse is only taken
at the original nonvanishing D0. -/
theorem cFiniteBasis_cont : Continuous (fun z:Fin 8→ℝ=>cBasis (prefixCoords z)):=by
  apply continuous_matrix;intro i j
  fin_cases i <;> fin_cases j <;>
    simp [cBasis,A_cEdge,C1_cEdge,C2_cEdge,J_mat,prefixCoords,PrefixParams.delta,PrefixParams.eps] <;> fun_prop

theorem cFiniteB0_cont : Continuous (fun z:Fin 8→ℝ=>B0_cEdge (prefixCoords z)):=by
  apply continuous_pi;intro i
  fin_cases i <;> simp [cActualB0_formula,prefixCoords,PrefixParams.delta,PrefixParams.eps] <;> fun_prop

theorem cFiniteCoord_contAt (w:CFiniteVecInput) (hD:(prefixCoords w.1).D0_drop≠0)
    (F:CFiniteVecInput→Fin 3→ℝ) (hF:ContinuousAt F w):
    ContinuousAt (fun t=>cCoord (prefixCoords t.1) (F t)) w:=by
  let p:=fun t:CFiniteVecInput=>prefixCoords t.1
  let B:=fun t:CFiniteVecInput=>cBasis (p t)
  have cB:Continuous B:=cFiniteBasis_cont.comp continuous_fst
  have hbdet:(B w).det≠0:=by
    unfold B cBasis
    rw [det_cEdge_basis]
    exact neg_ne_zero.mpr hD
  have cI:ContinuousAt (fun t=>(B t)⁻¹) w:=by
    apply ContinuousAt.comp (continuousAt_matrix_inv _ ?_) cB.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hbdet
  apply continuousAt_pi.mpr;intro i
  change ContinuousAt (fun t=>∑ j:Fin 3,(B t)⁻¹ i j*F t j) w
  have hh (j:Fin 3):ContinuousAt (fun t=>(B t)⁻¹ i j*F t j) w:=
    ((continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp cI)).mul
    ((continuous_apply j).continuousAt.comp hF)
  simp only [Fin.sum_univ_three]
  exact ((hh 0).add (hh 1)).add (hh 2)
#print axioms cFiniteBasis_cont
#print axioms cFiniteB0_cont
#print axioms cFiniteCoord_contAt

end
end MultiplicationBudget.DropUnion

end PhysicalPart7

-- Source ActualCFiniteKRecoverContinuous
section PhysicalPart8
namespace MultiplicationBudget.DropUnion
open Set Polynomial Filter Topology Matrix
open scoped Matrix
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 700000
abbrev CCoordInput := (Fin 8→ℝ)×(Fin 3→ℝ)
def cFiniteCoordPair (w:CCoordInput):Fin 3→ℝ:=cCoord (prefixCoords w.1) w.2

/-- The exact original coefficient inverse, now in its independent
prefix/vector input rather than any recursively expanded readout. -/
theorem cFiniteCoordPair_contAt (w:CCoordInput) (hD:(prefixCoords w.1).D0_drop≠0):
    ContinuousAt cFiniteCoordPair w :=by
  let B:=fun t:CCoordInput=>cBasis (prefixCoords t.1)
  have cB:Continuous B:=cFiniteBasis_cont.comp continuous_fst
  have hbdet:(B w).det≠0:=by
    unfold B cBasis
    rw [det_cEdge_basis]
    exact neg_ne_zero.mpr hD
  have cI:ContinuousAt (fun t=>(B t)⁻¹) w:=by
    apply ContinuousAt.comp (continuousAt_matrix_inv _ ?_) cB.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hbdet
  apply continuousAt_pi.mpr;intro i
  change ContinuousAt (fun t=>∑ j:Fin 3,(B t)⁻¹ i j*t.2 j) w
  have hh (j:Fin 3):ContinuousAt (fun t=>(B t)⁻¹ i j*t.2 j) w:=
    ((continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp cI)).mul
      ((continuous_apply j).comp continuous_snd).continuousAt
  simp only [Fin.sum_univ_three]
  exact ((hh 0).add (hh 1)).add (hh 2)

abbrev CFiniteKInput := (Fin 8→ℝ)×ℝ×ℝ×ℝ×(Fin 3→ℝ)
def cFiniteKRecover (w:CFiniteKInput):ℝ:=
  cRecoverK (prefixCoords w.1) w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2

/-- Original cRecoverK continuous on independent data using exactly the
same two nonzero guards and original D0 determinant. -/
theorem cFiniteKRecover_contAt (w:CFiniteKInput) (hD:(prefixCoords w.1).D0_drop≠0)
    (hg:cGuard1 (prefixCoords w.1) w.2.1 w.2.2.1≠0 ∨
      cGuard2 (prefixCoords w.1) w.2.1 w.2.2.2.1≠0):
    ContinuousAt cFiniteKRecover w:=by
  let p:=fun t:CFiniteKInput=>prefixCoords t.1
  let j:=fun t:CFiniteKInput=>t.2.1
  let l:=fun t:CFiniteKInput=>t.2.2.1
  let m:=fun t:CFiniteKInput=>t.2.2.2.1
  let V:=fun t:CFiniteKInput=>B0_cEdge (p t)
  let F:=fun t:CFiniteKInput=>t.2.2.2.2-![0,0,2*l t*m t]
  have cz:Continuous (fun t:CFiniteKInput=>t.1):=continuous_fst
  have cj:Continuous j:=by unfold j;fun_prop
  have cl:Continuous l:=by unfold l;fun_prop
  have cm:Continuous m:=by unfold m;fun_prop
  have cV:Continuous V:=cFiniteB0_cont.comp cz
  have csub:Continuous (fun t:CFiniteKInput=>(![0,0,2*l t*m t]:Fin 3→ℝ)):=by
    apply continuous_pi;intro i;fin_cases i
    · exact continuous_const
    · exact continuous_const
    · exact (continuous_const.mul cl).mul cm
  have cF:Continuous F:=by
    unfold F
    exact (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).sub csub
  have cco:ContinuousAt (fun t=>cCoord (p t) (V t)) w:=by
    change ContinuousAt (cFiniteCoordPair ∘ (fun t:CFiniteKInput=>(t.1,V t))) w
    exact ContinuousAt.comp (f:=fun t:CFiniteKInput=>(t.1,V t)) (g:=cFiniteCoordPair)
      (cFiniteCoordPair_contAt (w.1,V w) hD) (cz.prodMk cV).continuousAt
  have cg1:ContinuousAt (fun t=>cGuard1 (p t) (j t) (l t)) w:=
    (cj.continuousAt.mul ((continuous_apply 1).continuousAt.comp cco)).add cl.continuousAt
  have cg2:ContinuousAt (fun t=>cGuard2 (p t) (j t) (m t)) w:=
    (cj.continuousAt.mul ((continuous_apply 2).continuousAt.comp cco)).add cm.continuousAt
  have ccalc:ContinuousAt (fun t=>cCoord (p t) (F t)) w:=by
    change ContinuousAt (cFiniteCoordPair ∘ (fun t:CFiniteKInput=>(t.1,F t))) w
    exact ContinuousAt.comp (f:=fun t:CFiniteKInput=>(t.1,F t)) (g:=cFiniteCoordPair)
      (cFiniteCoordPair_contAt (w.1,F w) hD) (cz.prodMk cF).continuousAt
  have hc1:ContinuousAt (fun t=>cCoord (p t) (F t) 1) w:=(continuous_apply 1).continuousAt.comp ccalc
  have hc2:ContinuousAt (fun t=>cCoord (p t) (F t) 2) w:=(continuous_apply 2).continuousAt.comp ccalc
  have hpos:0<cGuard1 (p w) (j w) (l w)^2+cGuard2 (p w) (j w) (m w)^2:=by
    rcases hg with h|h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  have hden:(2:ℝ)*(cGuard1 (p w) (j w) (l w)^2+cGuard2 (p w) (j w) (m w)^2)≠0:=by positivity
  have cTwo:ContinuousAt (fun _:CFiniteKInput=>(2:ℝ)) w:=continuousAt_const
  unfold cFiniteKRecover cRecoverK
  dsimp only
  exact ((hc1.mul cg1).add (hc2.mul cg2)).div (cTwo.mul ((cg1.pow 2).add (cg2.pow 2))) hden

#print axioms cFiniteCoordPair_contAt
#print axioms cFiniteKRecover_contAt
end
end MultiplicationBudget.DropUnion

end PhysicalPart8
