import Ch4Geom.L014
import Ch4Geom.L013
import Ch4Geom.M064
import Ch4Geom.M052

-- Source ActualCFiniteChartRecovery
section PhysicalPart1
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 900000

/-- Full finite C chart right inverse: genuine normalized original
projectors, not merely congruence of one residual. -/
theorem cFiniteForward_recovers_actual (u:Fin 25→ℝ)
    (hD:(bCenteredPrefix u).D0_drop≠0) (hK:K_drop (bCenteredPrefix u) (cTermW u)≠0)
    (hj:0<cDiffJ u)
    (hg:cGuard1 (bCenteredPrefix u) (cDiffJ u) (cDiffS u-(bCenteredPrefix u).delta*cDiffQ u)≠0 ∨
      cGuard2 (bCenteredPrefix u) (cDiffJ u) (cDiffX u-(bCenteredPrefix u).eps*cDiffQ u)≠0):
    cFiniteForward (cFiniteChartRead (normProj25 .product24 u))=normProj25 .product24 u:=by
  let P0:=normProj25 .product24 u
  let p:=bCenteredPrefix u
  let w:=cFiniteChartRead P0
  let P:=cFifth p (cChartMean p w.2.2.1) (cChartMean p w.2.2.2.1)
  let Y:=cTerminal p P (cChartU p w.2.2.2.2.2)
    (eplusPoly (w.2.2.2.2.1 0) (w.2.2.2.2.1 1) (w.2.2.2.2.1 2))
  let W:=Submodule.map (bShiftLin (bCenter u)) (Submodule.span ℝ (range (normPolyBasis25 .product24 u)))
  have hp:=acCanonicalPrefix_actual .product24 u
  have hcenter:=acProjectorCenter_cross .product24 _ u
    (acCanonical_cross_lower_diff .product24 .product24 u (actual_norm_pivot_det .product24 u))
  have hGr:P0∈Gr8:=(normProj25_frame_fixes .product24 u).1
  have hS:subspaceOfProj (affineSpaceProj (bCenter u) P0)=Submodule.map polyToE32 W:=affine_normProj_span _ _ _
  have hV:V_sub p≤W:=actual_shifted_V_subset .product24 u
  have hdiff:cProjectorFifthPoly P0-P∈V_sub p:=cFiniteChartActualP_diff u hD hj hg
  have hPcan:=actual_shifted_canonical_member .product24 u 6
  have hPcan':polyToE32 (cProjectorFifthPoly P0)∈subspaceOfProj (affineSpaceProj (bCenter u) P0):=by
    unfold cProjectorFifthPoly P0;rw [hcenter];exact hPcan
  rw [hS] at hPcan'
  have hPm:polyToE32 P∈Submodule.map polyToE32 W:=by
    have hh:=Submodule.sub_mem _ hPcan' (Submodule.mem_map_of_mem (hV hdiff))
    rw [map_sub,sub_sub_cancel] at hh
    exact hh
  have hOld:Submodule.map polyToE32 (V_sub p⊔Submodule.span ℝ ({P}:Set ℝ[X]))≤Submodule.map polyToE32 W:=by
    rw [Submodule.map_sup,Submodule.map_span,Set.image_singleton]
    exact sup_le (Submodule.map_mono hV) (Submodule.span_le.mpr fun _ h=>by rw [Set.mem_singleton_iff] at h;rwa [h])
  have hZdiff:=hOld (Submodule.mem_map_of_mem (cFiniteChartActualZ_diff u hD hK hj hg))
  have hZcan:=actual_shifted_canonical_member .product24 u 7
  have hZcan':polyToE32 (cProjectorLastPoly P0)∈subspaceOfProj (affineSpaceProj (bCenter u) P0):=by
    unfold cProjectorLastPoly P0;rw [hcenter];exact hZcan
  rw [hS] at hZcan'
  have hYm:polyToE32 Y∈Submodule.map polyToE32 W:=by
    have hh:=Submodule.sub_mem _ hZcan' hZdiff
    rw [map_sub,sub_sub_cancel] at hh
    exact hh
  have hwD:(prefixCoords w.2.1).D0_drop≠0:=by
    change (prefixCoords (acProjectorPrefixCoords .product24 P0)).D0_drop≠0
    rw [hp];exact hD
  have hm:HasCap 8 (cChartMean p w.2.2.1):=lowN_cap8 _ _ ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩)
  have hn:HasCap 8 (cChartMean p w.2.2.2.1):=lowN_cap8 _ _ ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩)
  obtain ⟨hPcap,hP24,_⟩:=cFifth_top_generic p hm hn
  have hY32:Y.coeff 32=1:=(cFiniteTerminal_top p w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2).2
  have hG:LinearIndependent ℝ (acCenteredFrame p P Y):=
    acCenteredFrame_independent _ _ _ hD (by decide:12<24) (by decide) hPcap hP24 hY32
  have hfix:∀ i,matVec33 (affineSpaceProj (bCenter u) P0) (acCenteredFrame p P Y i)=acCenteredFrame p P Y i:=by
    intro i;rw [←mem_subspaceOfProj_iff,hS]
    fin_cases i
    · exact Submodule.mem_map_of_mem (hV (Submodule.subset_span ⟨0,rfl⟩))
    · exact Submodule.mem_map_of_mem (hV (Submodule.subset_span ⟨1,rfl⟩))
    · exact Submodule.mem_map_of_mem (hV (Submodule.subset_span ⟨2,rfl⟩))
    · exact Submodule.mem_map_of_mem (hV (Submodule.subset_span ⟨3,rfl⟩))
    · exact Submodule.mem_map_of_mem (hV (Submodule.subset_span ⟨4,rfl⟩))
    · exact Submodule.mem_map_of_mem (hV (Submodule.subset_span ⟨5,rfl⟩))
    · exact hPm
    · exact hYm
  have hS':affineSpaceProj (bCenter u) P0=acCenteredProj p P Y:=
    (eq_projOfFrame_gramSchmidt8_of_fixes (affineSpaceProj_Gr8 _ hGr) hG hfix).2
  change cFiniteForward w=P0
  rw [cFiniteForward_frame w hwD]
  have hpw:prefixCoords w.2.1=p:=hp
  have hcw:w.1=bCenter u:=hcenter
  rw [hpw,hcw]
  exact (congrArg (affineSpaceProj (-bCenter u)) hS'.symm).trans (affineSpaceProj_inverse _ hGr)

#print axioms cFiniteForward_recovers_actual
end
end MultiplicationBudget.DropUnion

end PhysicalPart1

-- Source ActualCFiniteChartReadContinuous
section PhysicalPart2
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 700000

/-- The full 25-dimensional chart inverse is actually continuous on
every retained positive finite C program with the original guards. -/
theorem cFiniteChartRead_contAt (u:Fin 25→ℝ) (hD:(bCenteredPrefix u).D0_drop≠0)
    (hK:K_drop (bCenteredPrefix u) (cTermW u)≠0) (hj:0<cDiffJ u)
    (hg:cGuard1 (bCenteredPrefix u) (cDiffJ u) (cDiffS u-(bCenteredPrefix u).delta*cDiffQ u)≠0 ∨
      cGuard2 (bCenteredPrefix u) (cDiffJ u) (cDiffX u-(bCenteredPrefix u).eps*cDiffQ u)≠0):
    ContinuousAt cFiniteChartRead (normProj25 .product24 u):=by
  let P:=normProj25 .product24 u
  have hd:=actual_norm_pivot_det .product24 u
  have hp:=acCanonicalPrefix_actual .product24 u
  have hw:=cProjectorTermWRead_actual u
  obtain ⟨hcap,h24,_⟩:=cProjectorFifthPoly_top u
  have hD':(prefixCoords (acProjectorPrefixCoords .product24 P)).D0_drop≠0:=by rw [hp];exact hD
  have hK':K_drop (prefixCoords (acProjectorPrefixCoords .product24 P))
      (cTermWPoly (cProjectorTermInput P))≠0:=by rw [hp,hw];exact hK
  exact cFiniteChartRead_of_continuous_data P (acProjectorCenter_continuousAt .product24 hd)
    (acProjectorPrefixCoords_continuousAt .product24 hd) (cProjectorMeanRead_contAt hd hD')
    (cFiniteProjectorNRead_contAt u hD hj hg) (cProjectorTermWRead_contAt hd)
    (cProjectorTermURead_contAt hd hcap h24 hD' hK') (cProjectorTermInput_contAt hd)

#print axioms cFiniteChartRead_contAt
end
end MultiplicationBudget.DropUnion

end PhysicalPart2

-- Source ActualCFiniteForwardInjective
section PhysicalPart3
namespace MultiplicationBudget.DropUnion
open Set Polynomial
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 1000000

def cFiniteChartGuard (w:CFiniteChartCoords):Prop:=
  let p:=prefixCoords w.2.1
  let n:=w.2.2.2.1
  let b:=w.2.2.2.2.1
  p.D0_drop≠0 ∧ 0<n 0 ∧
    (cGuard1 p (n 0) (n 2-p.delta*n 1)≠0 ∨ cGuard2 p (n 0) (n 3-p.eps*n 1)≠0) ∧
    K_drop p (eplusPoly (b 0) (b 1) (b 2))≠0

lemma cFiniteSquare_raw (p:PrefixParams) (n:Fin 4→ℝ):
    cSquare p (n 0) (n 1) (n 2-p.delta*n 1) (n 3-p.eps*n 1)=
      (cChartMean p n)^2:=by
  rw [←lowN_Csquare]
  unfold cChartMean
  have he:lowCpart p (n 1) (n 2-p.delta*n 1) (n 3-p.eps*n 1)=
      eplusPoly (n 1) (n 2) (n 3):=by
    unfold lowCpart L0_drop eplusPoly
    simp only [map_sub,map_mul]
    ring
  rw [he]

/-- True full finite C injectivity through its original flag, exact
positive-H square inverse and original terminal uniqueness. -/
theorem cFiniteForward_injOn : Set.InjOn cFiniteForward {w|cFiniteChartGuard w}:=by
  rintro ⟨t,z,m,n,b,u⟩ h ⟨t',z',m',n',b',u'⟩ h' he
  dsimp only [cFiniteChartGuard] at h h'
  let p:=prefixCoords z
  let q:=prefixCoords z'
  let P:=cFifth p (cChartMean p m) (cChartMean p n)
  let P':=cFifth q (cChartMean q m') (cChartMean q n')
  let Y:=cTerminal p P (cChartU p u) (eplusPoly (b 0) (b 1) (b 2))
  let Y':=cTerminal q P' (cChartU q u') (eplusPoly (b' 0) (b' 1) (b' 2))
  have hmCap:HasCap 8 (cChartMean p m):=lowN_cap8 _ _ ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩)
  have hnCap:HasCap 8 (cChartMean p n):=lowN_cap8 _ _ ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩)
  have hmCap':HasCap 8 (cChartMean q m'):=lowN_cap8 _ _ ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩)
  have hnCap':HasCap 8 (cChartMean q n'):=lowN_cap8 _ _ ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩)
  obtain ⟨hP0,hP1,hP23⟩:=cFifth_top_generic p hmCap hnCap
  obtain ⟨hP'0,hP'1,_⟩:=cFifth_top_generic q hmCap' hnCap'
  have hYraw:normPolyBasis25 .product24 (cFiniteRawLift (t,z,m,n,b,u)) 7=Y:=
    cFiniteRawLift_terminal (t,z,m,n,b,u) h.1
  have hYraw':normPolyBasis25 .product24 (cFiniteRawLift (t',z',m',n',b',u')) 7=Y':=
    cFiniteRawLift_terminal (t',z',m',n',b',u') h'.1
  have hY0:HasCap 32 Y:=hYraw ▸ (normPolyBasis25_triangular .product24 (cFiniteRawLift (t,z,m,n,b,u)) 7).1
  have hY1:Y.coeff 32=1:=hYraw ▸ (normPolyBasis25_triangular .product24 (cFiniteRawLift (t,z,m,n,b,u)) 7).2
  have hY'0:HasCap 32 Y':=hYraw' ▸ (normPolyBasis25_triangular .product24 (cFiniteRawLift (t',z',m',n',b',u')) 7).1
  have hY'1:Y'.coeff 32=1:=hYraw' ▸ (normPolyBasis25_triangular .product24 (cFiniteRawLift (t',z',m',n',b',u')) 7).2
  have he':affineSpaceProj (-t) (acCenteredProj p P Y)=affineSpaceProj (-t') (acCenteredProj q P' Y'):=by
    rw [←cFiniteForward_frame (t,z,m,n,b,u) h.1,←cFiniteForward_frame (t',z',m',n',b',u') h'.1]
    exact he
  obtain ⟨ht,hz,hP,hY⟩:=acCenteredFlags_equal .product24 t t' p q P P' Y Y'
    h.1 h'.1 (by decide) (by decide) hP0 hP1 hP'0 hP'1 hY0 hY1 hY'0 hY'1 he'
  have hz':z=z':=prefixCoords_injective hz
  subst t';subst z'
  have hE:eplusPoly (n 1) (n 2) (n 3)∈EPlus_sub:=(mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  have hE':eplusPoly (n' 1) (n' 2) (n' 3)∈EPlus_sub:=(mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  have hPz:P-P∈V_sub p:=by rw [sub_self];exact Submodule.zero_mem _
  have hm:=cVecMeanRead_exact z P h.1 (m 0) (m 1) (m 2) (m 3) (n 0) hE hPz
  have hm':=cVecMeanRead_exact z P h.1 (m' 0) (m' 1) (m' 2) (m' 3) (n' 0) hE' hP
  have hmeq:m=m':=by
    have hh:=hm.symm.trans hm'
    funext i
    fin_cases i
    · change m 0=m' 0;exact congrFun hh 0
    · change m 1=m' 1;exact congrFun hh 1
    · change m 2=m' 2;exact congrFun hh 2
    · change m 3=m' 3;exact congrFun hh 3
  subst m'
  let R:ℝ[X]:=(cChartMean p n)^2
  have hR0:cSquare p (n 0) (n 1) (n 2-p.delta*n 1) (n 3-p.eps*n 1)-R∈V_sub p:=by
    rw [cFiniteSquare_raw];change R-R∈_
    rw [sub_self];exact Submodule.zero_mem _
  have hR1:cSquare p (n' 0) (n' 1) (n' 2-p.delta*n' 1) (n' 3-p.eps*n' 1)-R∈V_sub p:=by
    rw [cFiniteSquare_raw]
    convert hP using 1
    unfold P P' cFifth R
    ring
  have hr:=cFiniteNRead_exact p (n 0) (n 1) (n 2-p.delta*n 1) (n 3-p.eps*n 1) h.1 h.2.1 h.2.2.1 hR0
  have hr':=cFiniteNRead_exact p (n' 0) (n' 1) (n' 2-p.delta*n' 1) (n' 3-p.eps*n' 1) h.1 h'.2.1 h'.2.2.1 hR1
  have hh:=hr.symm.trans hr'
  have h0:n 0=n' 0:=congrFun hh 0
  have h1:n 1=n' 1:=congrFun hh 1
  have h2:n 2-p.delta*n 1=n' 2-p.delta*n' 1:=congrFun hh 2
  have h3:n 3-p.eps*n 1=n' 3-p.eps*n' 1:=congrFun hh 3
  rw [h1] at h2 h3
  have hneq:n=n':=by
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · change n 2=n' 2;linarith only [h2]
    · change n 3=n' 3;linarith only [h3]
  subst n'
  have hu:cChartU p u∈VPlus_sub p:=(mem_VPlus_iff _ _).mpr ⟨_,_,_,_,_,rfl⟩
  have hu':cChartU p u'∈VPlus_sub p:=(mem_VPlus_iff _ _).mpr ⟨_,_,_,_,_,rfl⟩
  have hw:eplusPoly (b 0) (b 1) (b 2)∈EPlus_sub:=(mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  have hw':eplusPoly (b' 0) (b' 1) (b' 2)∈EPlus_sub:=(mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  obtain ⟨huE,hwE⟩:=cTerminal_unique p hP0 hP1 hP23 hu hu' hw hw' h.2.2.2 hY
  have hU:=cChartU_injective p huE
  have hW:=eplusCoords_injective hwE
  subst u';subst b'
  rfl

#print axioms cFiniteForward_injOn
end
end MultiplicationBudget.DropUnion

end PhysicalPart3

-- Source ActualCFiniteReadDomainGuard
section PhysicalPart4
namespace MultiplicationBudget.DropUnion
open Set Polynomial Filter Topology
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 900000

theorem cFiniteChartRead_guard_actual (u:Fin 25→ℝ)
    (hD:(bCenteredPrefix u).D0_drop≠0) (hK:K_drop (bCenteredPrefix u) (cTermW u)≠0)
    (hj:0<cDiffJ u)
    (hg:cGuard1 (bCenteredPrefix u) (cDiffJ u) (cDiffS u-(bCenteredPrefix u).delta*cDiffQ u)≠0 ∨
      cGuard2 (bCenteredPrefix u) (cDiffJ u) (cDiffX u-(bCenteredPrefix u).eps*cDiffQ u)≠0):
    cFiniteChartGuard (cFiniteChartRead (normProj25 .product24 u)):=by
  let P:=normProj25 .product24 u
  let z:=acProjectorPrefixCoords .product24 P
  let b:=cProjectorTermWRead P
  let n:=cFiniteProjectorNRead P
  change (prefixCoords z).D0_drop≠0 ∧ 0<n 0 ∧
    (cGuard1 (prefixCoords z) (n 0) (n 2-(prefixCoords z).delta*n 1)≠0 ∨
      cGuard2 (prefixCoords z) (n 0) (n 3-(prefixCoords z).eps*n 1)≠0) ∧
    K_drop (prefixCoords z) (eplusPoly (b 0) (b 1) (b 2))≠0
  have hp:prefixCoords z=bCenteredPrefix u:=acCanonicalPrefix_actual .product24 u
  have hn:n=cActualNCoords u:=cFiniteProjectorNRead_exact u hD hj hg
  have hb:eplusPoly (b 0) (b 1) (b 2)=cTermW u:=cProjectorTermWRead_actual u
  rw [hp,hn,hb]
  exact ⟨hD,hj,hg,hK⟩

#print axioms cFiniteChartRead_guard_actual
end
end MultiplicationBudget.DropUnion

end PhysicalPart4

-- Source ActualCFiniteDomainOpen
section PhysicalPart5
namespace MultiplicationBudget.DropUnion
open Set Polynomial Filter Topology
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 900000

/-- Exact terminal K guard vector in the actual full chart, from the
verified polynomial L0 and the physical terminal octic. -/
def cFiniteChartKVec (w:CFiniteChartCoords):Fin 3→ℝ:=
  let z:=w.2.1
  let b:=w.2.2.2.2.1
  let R:=vecProd32 (cChartWVec z b) (cGuardLVec (z,0,0))-centeredTVec z
  ![R 6-R 8*z 0,R 5-R 8*z 1,R 3-R 8*z 2]

lemma cFiniteChartKVec_poly (w:CFiniteChartCoords):
    cFiniteChartKVec w=K_drop (prefixCoords w.2.1)
      (eplusPoly (w.2.2.2.2.1 0) (w.2.2.2.2.1 1) (w.2.2.2.2.1 2)):=by
  let z:=w.2.1
  let b:=w.2.2.2.2.1
  let p:=prefixCoords z
  let W:=eplusPoly (b 0) (b 1) (b 2)
  have hW:HasCap 4 W:=hasCap_eplus _ _ _
  have hd:HasCap 8 (H_drop p+W):=hasCap_add (hasCap_H _) (hasCap_mono (by decide) hW)
  have hR:vecProd32 (cChartWVec z b) (cGuardLVec (z,0,0))-centeredTVec z=
      polyToE32 ((H_drop p+W)*L0_drop p-T_drop p):=by
    unfold centeredTVec
    rw [cChartWVec_poly,cGuardLVec_poly,vecProd32_poly _ _ (hasCap_mono (by decide) hd)
      (hasCap_mono (by decide) (hasCap_L0 p)),map_sub]
  unfold cFiniteChartKVec K_drop
  dsimp only
  rw [hR]
  funext i
  fin_cases i <;> simp [p,pi8653_apply,prefixCoords,H_drop,polyToE32,coeff_C_mul,coeff_X_pow]
  all_goals rfl

theorem continuous_cFiniteChartKVec:Continuous cFiniteChartKVec:=by
  let z:=fun w:CFiniteChartCoords=>w.2.1
  let b:=fun w:CFiniteChartCoords=>w.2.2.2.2.1
  have hz:Continuous z:=by unfold z;fun_prop
  have hz' (i:Fin 8):Continuous (fun w=>z w i):=(continuous_apply i).comp hz
  have hb (i:Fin 3):Continuous (fun w=>b w i):=by unfold b;fun_prop
  have hW:Continuous (fun w=>cChartWVec (z w) (b w)):=
    ((((continuous_centeredHVec.comp hz).add ((hb 0).smul continuous_const)).add ((hb 1).smul continuous_const)).add ((hb 2).smul continuous_const))
  have hL:Continuous (fun w:CFiniteChartCoords=>cGuardLVec (z w,0,0)):=by
    unfold cGuardLVec
    exact (continuous_const.add (((hz' 3).sub (hz' 0)).smul continuous_const)).add
      (((hz' 4).sub (hz' 1)).smul continuous_const)
  have hR:Continuous (fun w=>vecProd32 (cChartWVec (z w) (b w)) (cGuardLVec (z w,0,0))-centeredTVec (z w)):=
    (continuous_vecProd32_comp hW hL).sub (continuous_centeredTVec.comp hz)
  have hr(i:Fin 33):Continuous (fun w=>(vecProd32 (cChartWVec (z w) (b w))
    (cGuardLVec (z w,0,0))-centeredTVec (z w)) i):=(continuous_apply _).comp hR
  apply continuous_pi;intro i;fin_cases i
  · exact (hr 6).sub ((hr 8).mul (hz' 0))
  · exact (hr 5).sub ((hr 8).mul (hz' 1))
  · exact (hr 3).sub ((hr 8).mul (hz' 2))

theorem cFiniteChartGuard_open:IsOpen {w:CFiniteChartCoords|cFiniteChartGuard w}:=by
  apply isOpen_iff_mem_nhds.mpr
  intro w hw
  obtain ⟨hD,hj,hg,hK⟩:=hw
  let z:=fun t:CFiniteChartCoords=>t.2.1
  let n:=fun t:CFiniteChartCoords=>t.2.2.2.1
  have hz:Continuous z:=by unfold z;fun_prop
  have cD:Continuous (fun t:CFiniteChartCoords=>(prefixCoords t.2.1).D0_drop):=by
    unfold PrefixParams.D0_drop PrefixParams.D_guard PrefixParams.delta PrefixParams.eps prefixCoords
    dsimp only
    fun_prop
  have cj:Continuous (fun t=>n t 0):=by unfold n;fun_prop
  have cl:Continuous (fun t=>n t 2-(prefixCoords (z t)).delta*n t 1):=by
    unfold n z PrefixParams.delta prefixCoords;dsimp only;fun_prop
  have cm:Continuous (fun t=>n t 3-(prefixCoords (z t)).eps*n t 1):=by
    unfold n z PrefixParams.eps prefixCoords;dsimp only;fun_prop
  have cB:Continuous (fun t=>B0_cEdge (prefixCoords (z t))):=cFiniteB0_cont.comp hz
  have cco:ContinuousAt (fun t=>cCoord (prefixCoords (z t)) (B0_cEdge (prefixCoords (z t)))) w:=by
    change ContinuousAt (cFiniteCoordPair ∘ (fun t:CFiniteChartCoords=>(z t,B0_cEdge (prefixCoords (z t))))) w
    exact ContinuousAt.comp (f:=fun t:CFiniteChartCoords=>(z t,B0_cEdge (prefixCoords (z t)))) (g:=cFiniteCoordPair)
      (cFiniteCoordPair_contAt (z w,B0_cEdge (prefixCoords (z w))) hD) (hz.prodMk cB).continuousAt
  have cg1:ContinuousAt (fun t=>cGuard1 (prefixCoords (z t)) (n t 0)
      (n t 2-(prefixCoords (z t)).delta*n t 1)) w:=
    (cj.continuousAt.mul ((continuous_apply 1).continuousAt.comp cco)).add cl.continuousAt
  have cg2:ContinuousAt (fun t=>cGuard2 (prefixCoords (z t)) (n t 0)
      (n t 3-(prefixCoords (z t)).eps*n t 1)) w:=
    (cj.continuousAt.mul ((continuous_apply 2).continuousAt.comp cco)).add cm.continuousAt
  have hkv:cFiniteChartKVec w≠0:=by rw [cFiniteChartKVec_poly];exact hK
  have hKe:=continuous_cFiniteChartKVec.continuousAt.eventually_ne hkv
  have hd:=cD.continuousAt.eventually_ne hD
  have hjp:=continuousAt_const.eventually_lt cj.continuousAt hj
  rcases hg with hg|hg
  · filter_upwards [hd,hjp,cg1.eventually_ne hg,hKe] with t htD htj htg htK
    rw [cFiniteChartKVec_poly] at htK
    exact ⟨htD,htj,Or.inl htg,htK⟩
  · filter_upwards [hd,hjp,cg2.eventually_ne hg,hKe] with t htD htj htg htK
    rw [cFiniteChartKVec_poly] at htK
    exact ⟨htD,htj,Or.inr htg,htK⟩

#print axioms cFiniteChartGuard_open
end
end MultiplicationBudget.DropUnion

end PhysicalPart5

-- Source ActualCFiniteForwardContinuous
section PhysicalPart6
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 1000000

def cFiniteChartZVec (z:Fin 8→ℝ) (m n:Fin 4→ℝ) (b:Fin 3→ℝ) (u:Fin 5→ℝ):E32:=
  vecProd32 (cFiniteFifthVec z m n+edgeCompVec (aSquareFullFrame (prefixCoords z)) u) (cChartWVec z b)
lemma cFiniteChartZVec_poly (z:Fin 8→ℝ) (m n:Fin 4→ℝ) (b:Fin 3→ℝ) (u:Fin 5→ℝ):
    cFiniteChartZVec z m n b u=polyToE32
      (cTerminal (prefixCoords z)
        (cFifth (prefixCoords z) (cChartMean (prefixCoords z) m) (cChartMean (prefixCoords z) n))
        (cChartU (prefixCoords z) u) (eplusPoly (b 0) (b 1) (b 2))):=by
  unfold cFiniteChartZVec
  rw [cFiniteFifthVec_poly,aSquareFullFrame_eq,cChartWVec_poly,←map_add]
  let p:=prefixCoords z
  have hm:HasCap 8 (cChartMean p m):=lowN_cap8 _ _ ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩)
  have hn:HasCap 8 (cChartMean p n):=lowN_cap8 _ _ ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩)
  have hP:=(cFifth_top_generic p hm hn).1
  have hU:=aN_cap p (u 0) (u 1) ((mem_EPlus_iff (eplusPoly (u 2) (u 3) (u 4))).mpr ⟨u 2,u 3,u 4,rfl⟩)
  rw [vecProd32_poly _ _ (hasCap_mono (by decide) (hasCap_add hP (hasCap_mono (by decide) hU)))
    (hasCap_mono (by decide) (hasCap_add (hasCap_H _) (hasCap_mono (by decide) (hasCap_eplus _ _ _))))]
  rfl

def cFiniteForwardFrame (w:CFiniteChartCoords):Fin 8→E32:=
  let z:=w.2.1
  ![polyToE32 1,polyToE32 X,polyToE32 S_poly,polyToE32 Q_poly,centeredHVec z,centeredTVec z,
    cFiniteFifthVec z w.2.2.1 w.2.2.2.1,cFiniteChartZVec z w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2]
lemma cFiniteForwardFrame_eq (w:CFiniteChartCoords):
    cFiniteForwardFrame w=acCenteredFrame (prefixCoords w.2.1)
      (cFifth (prefixCoords w.2.1) (cChartMean (prefixCoords w.2.1) w.2.2.1) (cChartMean (prefixCoords w.2.1) w.2.2.2.1))
      (cTerminal (prefixCoords w.2.1)
        (cFifth (prefixCoords w.2.1) (cChartMean (prefixCoords w.2.1) w.2.2.1) (cChartMean (prefixCoords w.2.1) w.2.2.2.1))
        (cChartU (prefixCoords w.2.1) w.2.2.2.2.2)
        (eplusPoly (w.2.2.2.2.1 0) (w.2.2.2.2.1 1) (w.2.2.2.2.1 2))):=by
  unfold cFiniteForwardFrame acCenteredFrame
  dsimp only
  rw [cFiniteFifthVec_poly,cFiniteChartZVec_poly]
  rfl

lemma cFiniteForwardFrame_cont:Continuous cFiniteForwardFrame:=by
  let z:=fun w:CFiniteChartCoords=>w.2.1
  let v:=fun w:CFiniteChartCoords=>w.2.2.2.2.1
  let u:=fun w:CFiniteChartCoords=>w.2.2.2.2.2
  have hz:Continuous z:=by unfold z;fun_prop
  have hu:Continuous u:=by unfold u;fun_prop
  have hU:Continuous (fun w=>edgeCompVec (aSquareFullFrame (prefixCoords (z w))) (u w)):=by
    change Continuous ((fun t:(Fin 5→E32)×(Fin 5→ℝ)=>edgeCompVec t.1 t.2) ∘
      (fun w:CFiniteChartCoords=>(aSquareFullFrame (prefixCoords (z w)),u w)))
    exact edgeCompVec_continuous.comp ((continuous_aSquareFullFrame.comp hz).prodMk hu)
  have hv(i:Fin 3):Continuous (fun w=>v w i):=by unfold v;fun_prop
  have hW:Continuous (fun w=>cChartWVec (z w) (v w)):=
    ((((continuous_centeredHVec.comp hz).add ((hv 0).smul continuous_const)).add ((hv 1).smul continuous_const)).add ((hv 2).smul continuous_const))
  have hZ:=continuous_vecProd32_comp (continuous_cFiniteFifthVec.add hU) hW
  apply continuous_pi;intro i;fin_cases i
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_centeredHVec.comp hz
  · exact continuous_centeredTVec.comp hz
  · exact continuous_cFiniteFifthVec
  · exact hZ

theorem cFiniteForward_contOn:ContinuousOn cFiniteForward {w:CFiniteChartCoords|(prefixCoords w.2.1).D0_drop≠0}:=by
  let S:Set CFiniteChartCoords:={w|(prefixCoords w.2.1).D0_drop≠0}
  let G:=fun w:CFiniteChartCoords=>fun i=>shiftVecLin (-w.1) (cFiniteForwardFrame w i)
  have hG:Continuous G:=by
    apply continuous_pi;intro i
    change Continuous (fun w:CFiniteChartCoords=>shiftVec32 (-w.1) (cFiniteForwardFrame w i))
    change Continuous ((fun t:ℝ×E32=>shiftVec32 t.1 t.2) ∘ (fun w:CFiniteChartCoords=>(-w.1,cFiniteForwardFrame w i)))
    exact continuous_shiftVec32.comp ((continuous_fst.neg).prodMk ((continuous_apply i).comp cFiniteForwardFrame_cont))
  have hli:∀ w∈S,LinearIndependent ℝ (cFiniteForwardFrame w):=by
    intro w hw
    rw [cFiniteForwardFrame_eq]
    apply acCenteredFrame_independent _ _ _ hw (by decide:12<24) (by decide)
    · rw [←cFiniteRawLift_fifth w hw];exact (normPolyBasis25_triangular .product24 (cFiniteRawLift w) 6).1
    · rw [←cFiniteRawLift_fifth w hw];exact (normPolyBasis25_triangular .product24 (cFiniteRawLift w) 6).2
    · rw [←cFiniteRawLift_terminal w hw];exact (normPolyBasis25_triangular .product24 (cFiniteRawLift w) 7).2
  have hli':∀ Q∈G '' S,LinearIndependent ℝ Q:=by
    rintro _ ⟨w,hw,rfl⟩
    exact (hli w hw).map' (shiftVecLin (-w.1)) (LinearMap.ker_eq_bot.mpr (shiftVecLin_inj _))
  have hC:ContinuousOn (fun w=>projOfFrame (gramSchmidt8 (G w))) S:=
    (cont_projOfFrame.continuousOn.comp (contOn_gramSchmidt8 hli') (mapsTo_univ _ _)).comp hG.continuousOn (fun w hw=>⟨w,hw,rfl⟩)
  exact hC.congr fun w hw=>by
    rw [cFiniteForward_frame w hw]
    unfold acCenteredProj
    rw [←cFiniteForwardFrame_eq,affineSpaceProj_basis _ _ (hli w hw)]
    rfl

#print axioms cFiniteForward_contOn
end
end MultiplicationBudget.DropUnion

end PhysicalPart6

-- Source ActualCFinitePartialPolynomial
section PhysicalPart7
namespace MultiplicationBudget.DropUnion
open Set Polynomial
noncomputable section
set_option maxHeartbeats 1000000

/-- Exact high partial read of the original positive-H C difference,
including the exceptional collision. No noncollision guard is needed
for these three coordinates. -/
theorem cFiniteNPartial_exact (p:PrefixParams) (j k l m:ℝ) {R:ℝ[X]}
    (hj:0<j) (hR:cSquare p j k l m-R∈V_sub p):
    let jR:=Real.sqrt (R.coeff 16)
    let Z₀:=R-C (jR^2)*H_drop p^2
    let Z:=Z₀-C (Z₀.coeff 12)*T_drop p
    let lR:=Z.coeff 10/(2*jR)
    jR=j ∧ lR=l ∧ (Z.coeff 9-2*jR*lR*(H_drop p*S_poly).coeff 9)/(2*jR)=m:=by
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
  obtain ⟨hW10,hW9,_,_⟩:=(mem_V_sub_props p hWM).2.2 hW12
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
  dsimp only
  rw [hjread]
  exact ⟨rfl,hlread,by rw [hlread];exact hmread⟩

#print axioms cFiniteNPartial_exact
end
end MultiplicationBudget.DropUnion

end PhysicalPart7

-- Source ActualCFinitePartialVec
section PhysicalPart8
namespace MultiplicationBudget.DropUnion
open Set Polynomial Filter Topology
open scoped Matrix
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 900000

/-- The original vector quotient reads its first three independent high
coordinates exactly, before testing either noncollision guard. -/
theorem cFiniteVPartial_poly (w:CFiniteVecInput):
    let p:=prefixCoords w.1
    let R:=vecPoly32 w.2
    let j:=Real.sqrt (R.coeff 16)
    let Z0:=R-C (j^2)*H_drop p^2
    let Z:=Z0-C (Z0.coeff 12)*T_drop p
    let l:=Z.coeff 10/(2*j)
    cFiniteVj w=j ∧ cFiniteVl w=l ∧
      cFiniteVm w=(Z.coeff 9-2*j*l*(H_drop p*S_poly).coeff 9)/(2*j):=by
  let p:=prefixCoords w.1
  let R:=vecPoly32 w.2
  let j:=Real.sqrt (R.coeff 16)
  let Z0:=R-C (j^2)*H_drop p^2
  let Z:=Z0-C (Z0.coeff 12)*T_drop p
  let l:=Z.coeff 10/(2*j)
  let m:=(Z.coeff 9-2*j*l*(H_drop p*S_poly).coeff 9)/(2*j)
  have hj:cFiniteVj w=j:=congrArg Real.sqrt (vecPoly32_coeff w.2 (16:Fin 33)).symm
  have hh:HasCap 32 (H_drop p):=hasCap_mono (by decide) (hasCap_H p)
  have hHS:cFiniteVHS w=polyToE32 (H_drop p*S_poly):=by
    unfold cFiniteVHS
    change vecProd32 (polyToE32 (H_drop p)) (polyToE32 S_poly)=_
    exact vecProd32_poly _ _ hh (hasCap_mono (by decide) hasCap_S)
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
  exact ⟨hj,hl,hm⟩

theorem cFiniteVPartial_actual (u:Fin 25→ℝ) (hD:(bCenteredPrefix u).D0_drop≠0)
    (hj:0<cDiffJ u):
    let w:=cFiniteProjectorInput (normProj25 .product24 u)
    cFiniteVj w=cDiffJ u ∧
      cFiniteVl w=cDiffS u-(bCenteredPrefix u).delta*cDiffQ u ∧
      cFiniteVm w=cDiffX u-(bCenteredPrefix u).eps*cDiffQ u:=by
  intro w
  have hr:=cFiniteActual_representative u hD
  have hp:prefixCoords w.1=bCenteredPrefix u:=acCanonicalPrefix_actual .product24 u
  have hR:vecPoly32 w.2=vecPoly32 (cProjectorSquareQuotient (normProj25 .product24 u)):=rfl
  obtain ⟨h1,h2,h3⟩:=cFiniteVPartial_poly w
  have h:=cFiniteNPartial_exact (bCenteredPrefix u) (cDiffJ u) (cDiffQ u)
      (cDiffS u-(bCenteredPrefix u).delta*cDiffQ u)
      (cDiffX u-(bCenteredPrefix u).eps*cDiffQ u) hj hr
  rw [hp,hR] at h2 h3
  exact ⟨h1.trans h.1,h2.trans h.2.1,h3.trans h.2.2⟩

#print axioms cFiniteVPartial_actual
end
end MultiplicationBudget.DropUnion

end PhysicalPart8

-- Source ActualCFiniteObservedGuard
section PhysicalPart9
namespace MultiplicationBudget.DropUnion
open Set Polynomial Filter Topology
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 700000

def cFiniteObservedGuard (w:CFiniteVecInput):Prop:=
  (prefixCoords w.1).D0_drop≠0 ∧ 0<cFiniteVj w ∧
    (cGuard1 (prefixCoords w.1) (cFiniteVj w) (cFiniteVl w)≠0 ∨
      cGuard2 (prefixCoords w.1) (cFiniteVj w) (cFiniteVm w)≠0)

theorem cFiniteObservedGuard_eventually (w:CFiniteVecInput) (hw:cFiniteObservedGuard w):
    ∀ᶠ t in 𝓝 w,cFiniteObservedGuard t:=by
  obtain ⟨hD,hj,hg⟩:=hw
  obtain ⟨cj,cl,cm,_⟩:=cFiniteVPrelim_contAt w hj
  have cD:Continuous (fun t:CFiniteVecInput=>(prefixCoords t.1).D0_drop):=by
    unfold PrefixParams.D0_drop PrefixParams.D_guard PrefixParams.delta PrefixParams.eps prefixCoords
    dsimp only
    fun_prop
  have cB:Continuous (fun t:CFiniteVecInput=>B0_cEdge (prefixCoords t.1)):=cFiniteB0_cont.comp continuous_fst
  have cco:ContinuousAt (fun t:CFiniteVecInput=>cCoord (prefixCoords t.1) (B0_cEdge (prefixCoords t.1))) w:=
    cFiniteCoord_contAt w hD _ cB.continuousAt
  have cg1:ContinuousAt (fun t:CFiniteVecInput=>cGuard1 (prefixCoords t.1) (cFiniteVj t) (cFiniteVl t)) w:=
    (cj.mul ((continuous_apply 1).continuousAt.comp cco)).add cl
  have cg2:ContinuousAt (fun t:CFiniteVecInput=>cGuard2 (prefixCoords t.1) (cFiniteVj t) (cFiniteVm t)) w:=
    (cj.mul ((continuous_apply 2).continuousAt.comp cco)).add cm
  rcases hg with hg|hg
  · filter_upwards [cD.continuousAt.eventually_ne hD,(continuousAt_const : ContinuousAt (fun _ : CFiniteVecInput=>(0:ℝ)) w).eventually_lt cj hj,
      cg1.eventually_ne hg] with t htD htj htg
    exact ⟨htD,htj,Or.inl htg⟩
  · filter_upwards [cD.continuousAt.eventually_ne hD,(continuousAt_const : ContinuousAt (fun _ : CFiniteVecInput=>(0:ℝ)) w).eventually_lt cj hj,
      cg2.eventually_ne hg] with t htD htj htg
    exact ⟨htD,htj,Or.inr htg⟩

#print axioms cFiniteObservedGuard_eventually
end
end MultiplicationBudget.DropUnion

end PhysicalPart9
