import Ch4Geom.M059
import Ch4Geom.L003
import Ch4Geom.M042
import Ch4Geom.L007
import Ch4Geom.L005
import Ch4Geom.L006
import Ch4Geom.M046
import DropUnion.ACFiniteCharts

-- Source ActualDipolePhysicalPaste
section PhysicalPart1
namespace MultiplicationBudget.DropUnion
open Set Metric Topology Matrix
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 1800

private theorem actualFullTubeCompact : IsCompact TubeFull25:=by
  have he:TubeFull25=(closedBall (0:ℝ) 2)×ˢ(closedBall (0:Fin 24→ℝ) 1):=by
    ext z
    change (|z.1|≤2∧supNorm24 z.2≤1)↔z.1∈closedBall (0:ℝ) 2∧z.2∈closedBall (0:Fin 24→ℝ) 1
    rw [mem_closedBall,Real.dist_eq,sub_zero,mem_closedBall,dist_eq_norm,sub_zero,
      supNorm24_le_iff,pi_norm_le_iff_of_nonneg (by norm_num)]
    simp only [Real.norm_eq_abs]
  rw [he]
  exact (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)

theorem actual_dipole_physical_paste
    (s:Rank32.Shape) (w w₀:FlatActualUnionPoint→E32) (hw:Continuous w)
    (hperp:∀ Z,matVec33 Z.val (w Z)=0)
    (hD:∀ Z,Z.val∈Gr8Pi31→w Z=e32)
    (F:Set FlatActualUnionPoint)
    (hgerm:∀ Z∈F,w=ᶠ[𝓝 Z] w₀)
    (P:ActualDipoleCoords→FlatActualUnionPoint)
    (ψ:FlatActualUnionPoint→ActualDipoleCoords)
    (V:Set FlatActualUnionPoint) (hV:IsOpen V)
    (hP:ContinuousOn P TubeFull25) (hψ:ContinuousOn ψ V)
    (hPV:MapsTo P TubeFull25 V) (hleft:∀ z∈TubeFull25,ψ (P z)=z)
    (hright:∀ Z∈V,P (ψ Z)=Z)
    (hguard:∀ z∈TubeFull25,(pivotBlock8 (normPivotIndex s) (P z).val).det≠0)
    (hdrop:∀ z∈TubeFull25,(P z).val∉Gr8Pi31)
    (havoid:∀ z∈TubeFull25,P z∉F)
    (hzeros:∀ Z,w Z=0↔Z∈F∨Z=P (-1,0)∨Z=P (1,0))
    (e:Nonpivot25 s≃DipoleIndex)
    (f:ActualDipoleCoords→ActualDipoleCoords)
    (hread:∀ z∈TubeFull25,dipolePack (f z)∘e=actualPerpDualRead25 s (P z).val (w (P z)))
    (d:ℝ) (hd:0<d) (hd1:d≤1)
    (out:ActualDipoleCoords→ActualDipoleCoords) (hout:ContinuousOn out TubeFull25)
    (hnz:∀ z∈TubeFull25,out z≠0)
    (hEq:EqOn out (fun z=>f (z.1,d • z.2)) TubeFullBdry):
    ∃ w':FlatActualUnionPoint→E32,Continuous w' ∧
      (∀ Z,matVec33 Z.val (w' Z)=0) ∧
      (∀ Z,Z.val∈Gr8Pi31→w' Z=e32) ∧
      (∀ Z,w' Z=0↔Z∈F) ∧ (∀ Z∈F,w'=ᶠ[𝓝 Z] w₀) := by
  classical
  let scale:ActualDipoleCoords→ActualDipoleCoords:=fun z=>(z.1,d • z.2)
  let unscale:ActualDipoleCoords→ActualDipoleCoords:=fun z=>(z.1,d⁻¹ • z.2)
  have hs:Continuous scale:=continuous_fst.prodMk (continuous_snd.const_smul d)
  have hu:Continuous unscale:=continuous_fst.prodMk (continuous_snd.const_smul d⁻¹)
  have hsu (z:ActualDipoleCoords):scale (unscale z)=z:=by
    unfold scale unscale
    rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
  have hus (z:ActualDipoleCoords):unscale (scale z)=z:=by
    unfold scale unscale
    rw [smul_smul,inv_mul_cancel₀ hd.ne',one_smul]
  have hst:MapsTo scale TubeFull25 TubeFull25:=by
    intro z hz
    refine ⟨hz.1,?_⟩
    change supNorm24 (d • z.2)≤1
    rw [supNorm24_smul hd.le]
    exact (mul_le_mul_of_nonneg_left hz.2 hd.le).trans (by simpa using hd1)
  let P':ActualDipoleCoords→FlatActualUnionPoint:=P ∘ scale
  let ψ':FlatActualUnionPoint→ActualDipoleCoords:=unscale ∘ ψ
  have hPt:ContinuousOn P' TubeFull25:=hP.comp hs.continuousOn hst
  have hψV:ContinuousOn ψ' V:=hu.comp_continuousOn hψ
  let T:Set FlatActualUnionPoint:=P' '' TubeFull25
  have hclosed:IsClosed T:=(actualFullTubeCompact.image_of_continuousOn hPt).isClosed
  have hTV:T⊆V:=by rintro _ ⟨z,hz,rfl⟩;exact hPV (hst hz)
  have hl (z:ActualDipoleCoords) (hz:z∈TubeFull25):ψ' (P' z)=z:=by
    change unscale (ψ (P (scale z)))=z
    rw [hleft _ (hst hz),hus]
  have hr (Z:FlatActualUnionPoint) (hZ:Z∈V):P' (ψ' Z)=Z:=by
    change P (scale (unscale (ψ Z)))=Z
    rw [hsu,hright _ hZ]
  have hmap:MapsTo ψ' T TubeFull25:=by
    rintro _ ⟨z,hz,rfl⟩;rwa [hl z hz]
  have hfront (Z:FlatActualUnionPoint) (hZ:Z∈frontier T):ψ' Z∈TubeFullBdry:=by
    have hZT:Z∈T:=by
      have hh:=frontier_subset_closure hZ
      rwa [hclosed.closure_eq] at hh
    have hrad:tubeRadius (ψ' Z)≤1:=(fullTube_radius_iff _).mp (hmap hZT)
    rw [fullBdry_radius_iff]
    apply le_antisymm hrad
    by_contra! hh
    let U:Set FlatActualUnionPoint := V∩ψ' ⁻¹' {z|tubeRadius z<1}
    have hU:IsOpen U:=hψV.isOpen_inter_preimage hV (isOpen_lt continuous_tubeRadius continuous_const)
    have hZU:Z∈U:=⟨hTV hZT,hh⟩
    have hUT:U⊆T:=fun Z hZ=>⟨ψ' Z,(fullTube_radius_iff _).mpr hZ.2.le,hr Z hZ.1⟩
    exact hZ.2 ((interior_maximal hUT hU) hZU)
  let decode:ActualDipoleCoords×ActualDipoleCoords→E32:=fun z=>
    actualPerpDualDecode25 s (P' z.1).val (dipolePack z.2 ∘ e)
  have hdec:ContinuousOn decode {z:ActualDipoleCoords×ActualDipoleCoords|z.1∈TubeFull25}:=by
    intro z hz
    have hp:ContinuousWithinAt (fun q:ActualDipoleCoords×ActualDipoleCoords=>(P' q.1).val)
        {q|q.1∈TubeFull25} z:=
      (continuous_subtypeVal.comp_continuousOn
        (hPt.comp continuous_fst.continuousOn (fun _ h=>h))) z hz
    have hq:Continuous (fun q:ActualDipoleCoords×ActualDipoleCoords=>dipolePack q.2∘e):=by
      apply continuous_pi
      intro i
      exact (continuous_apply (e i)).comp (continuous_dipolePack.comp continuous_snd)
    let J:ActualDipoleCoords×ActualDipoleCoords→Mat33×(Nonpivot25 s→ℝ):=
      fun q=>((P' q.1).val,dipolePack q.2∘e)
    have hJ:ContinuousWithinAt J {q|q.1∈TubeFull25} z:=hp.prodMk hq.continuousWithinAt
    have hC:ContinuousAt (fun q:Mat33×(Nonpivot25 s→ℝ)=>actualPerpDualDecode25 s q.1 q.2)
        (J z):=actualPerpDualDecode_continuousAt s (hguard _ (hst hz)) _
    exact hC.comp_continuousWithinAt (f:=J) hJ
  let g:ActualDipoleCoords→E32:=fun z=>decode (z,out z)
  have hg:ContinuousOn g TubeFull25:=hdec.comp (continuous_id.continuousOn.prodMk hout) (fun _ hz=>hz)
  have hgp (z:ActualDipoleCoords) (hz:z∈TubeFull25):matVec33 (P' z).val (g z)=0:=
    actualPerpDualDecode_perp s (OmegaUnion_subset_Gr8 (P' z).property) (hguard _ (hst hz)) _
  have hgn (z:ActualDipoleCoords) (hz:z∈TubeFull25):g z≠0:=by
    intro hh
    have he:dipolePack (out z)∘e=0:=(actualPerpDualDecode_zero_iff s _ _).mp hh
    have hz0:dipolePack (out z)=0:=by
      funext i
      have h:=congrFun he (e.symm i)
      simpa only [Function.comp_apply,Equiv.apply_symm_apply,Pi.zero_apply] using h
    exact hnz z hz ((dipolePack_zero_iff _).mp hz0)
  have hge (z:ActualDipoleCoords) (hz:z∈TubeFullBdry):g z=w (P' z):=by
    change actualPerpDualDecode25 s (P' z).val (dipolePack (out z)∘e)=_
    rw [hEq hz,hread _ (hst hz.1)]
    exact actualPerpDualDecode_read s (OmegaUnion_subset_Gr8 (P' z).property) (hguard _ (hst hz.1)) (hperp _)
  let q:FlatActualUnionPoint→E32:=g∘ψ'
  have hq:ContinuousOn q T:=hg.comp (hψV.mono hTV) hmap
  have hfrontEq:EqOn q w (frontier T):=by
    intro Z hZ
    have hZT:Z∈T:=by
      have hh:=frontier_subset_closure hZ
      rwa [hclosed.closure_eq] at hh
    change g (ψ' Z)=w Z
    rw [hge _ (hfront Z hZ),hr Z (hTV hZT)]
  let w':FlatActualUnionPoint→E32:=T.piecewise q w
  have hw':Continuous w':=by
    rw [←continuousOn_univ]
    apply ContinuousOn.piecewise
    · intro Z hZ;exact hfrontEq hZ.2
    · rw [hclosed.closure_eq];exact hq.mono inter_subset_right
    · exact hw.continuousOn
  have hTF (Z:FlatActualUnionPoint) (hZ:Z∈T):Z∉F:=by
    obtain ⟨z,hz,rfl⟩:=hZ;exact havoid _ (hst hz)
  have hminus:(P (-1,0))∈T:=by
    refine ⟨(-1,0),?_,?_⟩
    · change |(-1:ℝ)|≤2∧supNorm24 (0:Fin 24→ℝ)≤1
      rw [(supNorm24_eq_zero_iff _).mpr rfl];norm_num
    · change P (scale (-1,0))=P (-1,0);simp [scale]
  have hplus:(P (1,0))∈T:=by
    refine ⟨(1,0),?_,?_⟩
    · change |(1:ℝ)|≤2∧supNorm24 (0:Fin 24→ℝ)≤1
      rw [(supNorm24_eq_zero_iff _).mpr rfl];norm_num
    · change P (scale (1,0))=P (1,0);simp [scale]
  refine ⟨w',hw',?_,?_,?_,?_⟩
  · intro Z
    by_cases hZ:Z∈T
    · rw [show w' Z=q Z from piecewise_eq_of_mem _ _ _ hZ]
      change matVec33 Z.val (g (ψ' Z))=0
      exact (congrArg (fun R:FlatActualUnionPoint=>matVec33 R.val (g (ψ' Z)))
        (hr Z (hTV hZ)).symm).trans (hgp _ (hmap hZ))
    · rw [show w' Z=w Z from piecewise_eq_of_notMem _ _ _ hZ]
      exact hperp Z
  · intro Z hZ
    have hn:Z∉T:=by
      rintro ⟨z,hz,rfl⟩
      exact hdrop _ (hst hz) hZ
    rw [show w' Z=w Z from piecewise_eq_of_notMem _ _ _ hn]
    exact hD Z hZ
  · intro Z
    by_cases hZ:Z∈T
    · rw [show w' Z=q Z from piecewise_eq_of_mem _ _ _ hZ]
      exact iff_of_false (hgn (ψ' Z) (hmap hZ)) (hTF Z hZ)
    · rw [show w' Z=w Z from piecewise_eq_of_notMem _ _ _ hZ,hzeros]
      have h₁:Z≠P (-1,0):=fun he=>hZ (he.symm ▸ hminus)
      have h₂:Z≠P (1,0):=fun he=>hZ (he.symm ▸ hplus)
      simp [h₁,h₂]
  · intro Z hZ
    have hn:Z∉T:=fun he=>hTF Z he hZ
    have hh:w'=ᶠ[𝓝 Z] w:=Filter.mem_of_superset (hclosed.isOpen_compl.mem_nhds hn)
      (fun R hR=>piecewise_eq_of_notMem _ _ _ hR)
    exact hh.trans (hgerm Z hZ)

#print axioms actual_dipole_physical_paste
end
end MultiplicationBudget.DropUnion

end PhysicalPart1

-- Source ActualDipolePairChartCancellation
section PhysicalPart2
namespace MultiplicationBudget.DropUnion
open Set Metric Matrix Topology Filter
noncomputable section
set_option maxRecDepth 1600
set_option maxHeartbeats 700000
theorem erase_actual_opposite_pair_chart {Q:FlatActualUnionPoint}
    (C:ActualPivotOpenChart Q)
    (F:Set FlatActualUnionPoint)
    (q:FlatLocal25) {a r:ℝ} (ha:0<a) (har:2*a<r)
    (hU:ball q r⊆C.U)
    (hdrop:∀ z∈ball q r,(C.P z).val∉Gr8Pi31)
    (havoid:∀ z∈ball q r,C.P z∉F)
    (w w₀:FlatActualUnionPoint→E32) (hw:Continuous w)
    (hperp:∀ Z,matVec33 Z.val (w Z)=0)
    (hD:∀ Z,Z.val∈Gr8Pi31→w Z=e32)
    (hgerm:∀ Z∈F,w=ᶠ[𝓝 Z] w₀)
    (L R:FlatLocal25≃L[ℝ]FlatLocal25)
    (hL:LinearMap.det L.toLinearEquiv.toLinearMap<0)
    (hR:0<LinearMap.det R.toLinearEquiv.toLinearMap)
    (hzeros:∀ Z,w Z=0↔Z∈F∨
      Z=C.P (actualDipoleFlatCoord q a (-1,0))∨Z=C.P (actualDipoleFlatCoord q a (1,0)))
    {ρ σ:ℝ} (hρ:0<ρ) (hσ:0<σ)
    (hleftGerm:∀ u,‖u‖≤ρ→
      dualLocalRead C.s (C.P (actualDipoleFlatCoord q a (-1,0)+u)).val
        (w (C.P (actualDipoleFlatCoord q a (-1,0)+u)))=L u)
    (hrightGerm:∀ u,‖u‖≤σ→
      dualLocalRead C.s (C.P (actualDipoleFlatCoord q a (1,0)+u)).val
        (w (C.P (actualDipoleFlatCoord q a (1,0)+u)))=R u):
    ∃ w':FlatActualUnionPoint→E32,Continuous w' ∧
      (∀ Z,matVec33 Z.val (w' Z)=0) ∧
      (∀ Z,Z.val∈Gr8Pi31→w' Z=e32) ∧
      (∀ Z,w' Z=0↔Z∈F) ∧ (∀ Z∈F,w'=ᶠ[𝓝 Z] w₀) := by
  let P:=dipoleChartP C q a
  let ψ:=dipoleChartInv C q a
  obtain ⟨hP,hψ,hPV,hleft,hright,hguard,hdrop',havoid'⟩:=
    actual_dipole_chart_geometry C F q ha har hU hdrop havoid
  let e:Nonpivot25 C.s≃DipoleIndex:=(dualLocalIndex C.s).trans dipoleFlatIndex.symm
  let read:ActualDipoleCoords→(Nonpivot25 C.s→ℝ):=fun z=>actualPerpDualRead25 C.s (P z).val (w (P z))
  have hreadC:ContinuousOn read TubeFull25:=actual_dipole_read_continuousOn C.s
    (fun z=>(P z).val) (fun z=>w (P z))
    (continuous_subtypeVal.comp_continuousOn hP) (hw.comp_continuousOn hP) hguard
  obtain ⟨f,hf,hread⟩:=tube_read_extension read hreadC e
  have hpack (z:ActualDipoleCoords) (hz:z∈TubeFull25):
      dipolePack (f z)=dipoleFlatLinear.symm (dualLocalRead C.s (P z).val (w (P z))) :=
    dipoleFlat_reindex (dualLocalIndex C.s) (read z) (dipolePack (f z)) (hread z hz)
  obtain ⟨η,H⟩:=actual_dipole_chart_local_data C F q ha w hperp hguard havoid' hleft hzeros
    f hf hpack L R hL hR hρ hσ hleftGerm hrightGerm
  obtain ⟨d,hd,_,hd1,out,hout,hnz,hEq⟩:=
    opposite_dipole_packed_fill f η η (actualDipoleMatrix a L) (actualDipoleMatrix a R) H
  exact actual_dipole_physical_paste C.s w w₀ hw hperp hD F hgerm P ψ C.V C.hV
    hP hψ hPV hleft hright hguard hdrop' havoid' hzeros e f hread d hd hd1 out hout hnz hEq

#print axioms erase_actual_opposite_pair_chart
end
end MultiplicationBudget.DropUnion

end PhysicalPart2

-- Source BActualPairErase
section PhysicalPart3
namespace MultiplicationBudget.DropUnion
open Set Metric Filter Topology
noncomputable section
set_option maxRecDepth 2000
set_option maxHeartbeats 1200000

/-- Erase two original generic B collar zeros. The first is linearized
and its sign made negative in the actual retained finite component. The
second is moved through the actual finite-sign bridge if needed, and
made positive by the true seam loop. The two zeros then cancel in one
actual physical chart ball. All other original zero germs and the
prescribed degree-drop section survive. -/
theorem erase_actual_B_pair (p:Point33) (hp:0<p (Fin.last 32))
    (hi:AlgebraicIndependent ℚ p)
    (F:Set FlatActualUnionPoint) (hF:F.Finite)
    (X Y:FlatActualUnionPoint) (hXY:X≠Y) (hXF:X∉F) (hYF:Y∉F)
    (u v:GatePoint25)
    (hu:normProj25 .product20 u=X.val) (hv:normProj25 .product20 v=Y.val)
    (w:FlatActualUnionPoint→E32) (hw:Continuous w)
    (hperp:∀ R,matVec33 R.val (w R)=0)
    (hD:∀ R,R.val∈Gr8Pi31→w R=e32)
    (hzero:∀ R,w R=0↔R∈F∨R=X∨R=Y)
    (hgerm:∀ R,R∈F∨R=X∨R=Y→w=ᶠ[𝓝 R] (fun S=>collarSection p S.val))
    (hfixX:matVec33 X.val p=p) (hfixY:matVec33 Y.val p=p):
    ∃ w':FlatActualUnionPoint→E32,Continuous w' ∧
      (∀ R,matVec33 R.val (w' R)=0) ∧
      (∀ R,R.val∈Gr8Pi31→w' R=e32) ∧
      (∀ R,w' R=0↔R∈F) ∧
      (∀ R∈F,w'=ᶠ[𝓝 R] (fun S=>collarSection p S.val)):=by
  classical
  let w₀:FlatActualUnionPoint→E32:=fun S=>collarSection p S.val
  let e:=transSeamEquiv.trans divisorFullFlat
  obtain ⟨C,hCs,hCf,hcover,x,s,hs,hx,hqx⟩:=bInitial_finite_physical_chart e u hi
    (by rw [hu];exact hfixX) X hu
  obtain ⟨y,s',hs',hy,hyP⟩:=bInitialActualFiniteCoords v hi (by rw [hv];exact hfixY)
  have hyU:e y∈C.U:=hcover _ (bActualFiniteSignedDomain_subset _ hy) (actualFinite_signed_coordinate_model _ _ hy).1
  have hyQ:C.P (e y)=Y:=by
    apply Subtype.ext
    rw [hCf _ hyU,e.symm_apply_apply,hyP,hv]
  have hXdrop:X.val∉Gr8Pi31:=by rw [←hu];exact actualNorm_not_drop _ _
  have hYdrop:Y.val∉Gr8Pi31:=by rw [←hv];exact actualNorm_not_drop _ _
  let FX:=F∪{Y}
  have hFX:FX.Finite:=hF.union (finite_singleton _)
  have hXFX:X∉FX:=by simp [FX,hXF,hXY]
  let T:Set FlatLocal25:={z|(transFiniteEquiv (e.symm z)).2∈bActualFiniteSignedDomain s}
  have hT:IsOpen T:=(bActualFiniteSignedDomain_open s).preimage
    (continuous_snd.comp (transFiniteEquiv.continuous.comp e.symm.continuous))
  have hqT:C.q∈T:=by
    change (transFiniteEquiv (e.symm C.q)).2∈bActualFiniteSignedDomain s
    rw [hqx,e.symm_apply_apply]
    exact hx
  let U:=T∩(C.U∩C.P ⁻¹' FXᶜ)
  have hU:IsOpen U:=hT.inter (C.hP.isOpen_inter_preimage C.hU hFX.isClosed.isOpen_compl)
  have hqU:C.q∈U:=⟨hqT,C.hq,by change C.P C.q∉FX;rw [C.hQ];exact hXFX⟩
  obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.mp hU C.q hqU
  let a:=r/4
  have ha:0<a:=by dsimp [a];positivity
  have har:2*a<r:=by dsimp [a];linarith
  let xm:=actualDipoleFlatCoord C.q a (-1,0)
  let xp:=actualDipoleFlatCoord C.q a (1,0)
  have htm:(-1,(0:Fin 24→ℝ))∈TubeFull25:=⟨by norm_num,by rw [(supNorm24_eq_zero_iff _).mpr rfl];norm_num⟩
  have htp:(1,(0:Fin 24→ℝ))∈TubeFull25:=⟨by norm_num,by rw [(supNorm24_eq_zero_iff _).mpr rfl];norm_num⟩
  have hm: xm∈ball C.q r:=actualDipoleFlatCoord_ball _ ha har _ htm
  have hp':xp∈ball C.q r:=actualDipoleFlatCoord_ball _ ha har _ htp
  have hmU:xm∈C.U:=(hball hm).2.1
  have hpU:xp∈C.U:=(hball hp').2.1
  have hmFX:C.P xm∉FX:=(hball hm).2.2
  have hpFX:C.P xp∉FX:=(hball hp').2.2
  have hmF:C.P xm∉F:=fun h=>hmFX (Or.inl h)
  have hpF:C.P xp∉F:=fun h=>hpFX (Or.inl h)
  have hmY:C.P xm≠Y:=fun h=>hmFX (Or.inr h)
  have hmp:C.P xm≠C.P xp:=by
    intro h
    have hh:=congrArg C.ψ h
    rw [C.hleft _ hmU,C.hleft _ hpU] at hh
    have hxy:=congrArg (actualDipoleFlatInv C.q a) hh
    change actualDipoleFlatInv C.q a (actualDipoleFlatCoord C.q a (-1,0))=
      actualDipoleFlatInv C.q a (actualDipoleFlatCoord C.q a (1,0)) at hxy
    rw [actualDipoleFlatInv_left _ _ ha.ne',actualDipoleFlatInv_left _ _ ha.ne'] at hxy
    have h:=congrArg Prod.fst hxy
    norm_num at h
  let mx:=e.symm xm
  let px:=e.symm xp
  have hmx:(transFiniteEquiv mx).2∈bActualFiniteSignedDomain s:=(hball hm).1
  have hpx:(transFiniteEquiv px).2∈bActualFiniteSignedDomain s:=(hball hp').1
  have hD0:(prefixCoords (transFiniteEquiv (e.symm C.q)).2.1).D0_drop≠0:=by
    rw [hqx,e.symm_apply_apply];exact (bActualFiniteSignedDomain_subset _ hx).1
  obtain ⟨L,hL⟩:=bInitialFiniteGermDerivative p hp hi e C hCs hCf hD0 hfixX w
    (hgerm X (Or.inr (Or.inl rfl)))
  have hzeroX:∀ R,w R=0↔R∈FX∨R=C.P C.q:=by
    intro R;rw [hzero,C.hQ];simp only [FX,mem_union,mem_singleton_iff];tauto
  have hgermX:∀ R∈FX,w=ᶠ[𝓝 R] w₀:=by
    intro R hR
    rcases hR with hR|hR
    · exact hgerm R (Or.inl hR)
    · exact hgerm R (Or.inr (Or.inr (mem_singleton_iff.mp hR)))
  have hlin:=actual_dual_linearize_one C FX hFX w w₀ hw hperp hD C.q C.hq
    (by rw [C.hQ];exact hXFX) (by rw [C.hQ];exact hXdrop)
    hzeroX hgermX L hL
  have hlinX:ActualDualLinearZeros C FX w₀ L (e x):=hqx ▸ hlin
  let pp:=prefixCoords (transFiniteEquiv x).2.1
  have hsp:0<s*pp.D0_drop:=by rw [←bRawPrefixD0_exact];exact hx.1
  obtain ⟨LX,hLX,hXm⟩:∃ LX:FlatLocal25≃L[ℝ]FlatLocal25,
      LinearMap.det LX.toLinearEquiv.toLinearMap<0 ∧ ActualDualLinearZeros C FX w₀ LX (e x):=by
    by_cases hn:LinearMap.det L.toLinearEquiv.toLinearMap<0
    · exact ⟨L,hn,hlinX⟩
    · obtain ⟨L',hL',hh⟩:=bActual_finite_germ_reverse e C hCs hCf hcover s hs pp hsp FX hFX w₀ L x hx
        (by rw [←hqx,C.hQ];exact hXFX) hlinX
      have hpos:0<LinearMap.det L.toLinearEquiv.toLinearMap:=
        lt_of_le_of_ne (le_of_not_gt hn) ((L.toLinearEquiv.isUnit_det').ne_zero.symm)
      exact ⟨L',(mul_neg_iff.mp hL').resolve_left (fun h=>not_lt_of_ge hpos.le h.2) |>.1,hh⟩
  have hmoveX:=bActual_finite_signed_germ_move e C hCf hcover s hs FX hFX w₀ LX x mx hx hmx
    (by rw [←hqx,C.hQ];exact hXFX) (by rw [e.apply_symm_apply];exact hmFX) hXm
  rw [e.apply_symm_apply] at hmoveX
  obtain ⟨w₁,hw₁,hperp₁,hD₁,hzero₁,hgerm₁,ρ,hρ,hleft⟩:=hmoveX
  let FY:=F∪{C.P xm}
  have hFY:FY.Finite:=hF.union (finite_singleton _)
  have hYFY:Y∉FY:=by simp [FY,hYF,hmY.symm]
  let CY:ActualPivotOpenChart Y:=
    ⟨C.s,C.P,C.ψ,C.U,C.V,e y,C.hU,C.hV,C.hP,C.hψ,C.hPV,C.hleft,C.hright,C.hdet,hyU,hyQ⟩
  have hzeroY:∀ R,w₁ R=0↔R∈FY∨R=CY.P CY.q:=by
    intro R;rw [hzero₁]
    change (R∈FX∨R=C.P xm)↔R∈FY∨R=C.P (e y)
    rw [hyQ];simp only [FX,FY,mem_union,mem_singleton_iff];tauto
  have hD0Y:(prefixCoords (transFiniteEquiv (e.symm CY.q)).2.1).D0_drop≠0:=by
    change (prefixCoords (transFiniteEquiv (e.symm (e y))).2.1).D0_drop≠0
    rw [e.symm_apply_apply];exact (bActualFiniteSignedDomain_subset _ hy).1
  obtain ⟨LY,hLY⟩:=bInitialFiniteGermDerivative p hp hi e CY hCs hCf hD0Y hfixY w₁ (hgerm₁ Y (Or.inr rfl))
  have hlinY:ActualDualLinearZeros C FY w₁ LY (e y):=
    actual_dual_linearize_one CY FY hFY w₁ w₁ hw₁ hperp₁ hD₁ CY.q CY.hq
      (by rw [CY.hQ];exact hYFY) (by rw [CY.hQ];exact hYdrop) hzeroY
      (fun _ _=>Filter.EventuallyEq.rfl) LY hLY
  have hpxFY:C.P (e px)∉FY:=by
    rw [e.apply_symm_apply]
    simp [FY,hpF,hmp.symm]
  obtain ⟨LY',hmoveY⟩:∃ LY':FlatLocal25≃L[ℝ]FlatLocal25,ActualDualLinearZeros C FY w₁ LY' (e px):=by
    by_cases hh:s'*s<0
    · exact bActual_finite_germ_cross_sign e C hCs hCf hcover s' s hh FY hFY w₁ LY y px hy hpx
        (by rw [hyQ];exact hYFY) hpxFY hlinY
    · have hy':(transFiniteEquiv y).2∈bActualFiniteSignedDomain s:=by
        refine ⟨?_,hy.2⟩
        have hsp':0<s'*bRawPrefixD0 (transFiniteEquiv y).2.1:=hy.1
        rcases mul_pos_iff.mp hsp' with hpos|hneg
        · have hpos':0<s:=by by_contra! hn;have hlt:s<0:=lt_of_le_of_ne hn hs;exact hh (mul_neg_of_pos_of_neg hpos.1 hlt)
          exact mul_pos hpos' hpos.2
        · have hneg':s<0:=by by_contra! hp;have hlt:0<s:=lt_of_le_of_ne hp hs.symm;exact hh (mul_neg_of_neg_of_pos hneg.1 hlt)
          exact mul_pos_of_neg_of_neg hneg' hneg.2
      exact ⟨LY,bActual_finite_signed_germ_move e C hCf hcover s hs FY hFY w₁ LY y px hy' hpx
        (by rw [hyQ];exact hYFY) hpxFY hlinY⟩
  obtain ⟨RY,hRY,hfinal⟩:∃ RY:FlatLocal25≃L[ℝ]FlatLocal25,
      0<LinearMap.det RY.toLinearEquiv.toLinearMap ∧ ActualDualLinearZeros C FY w₁ RY (e px):=by
    by_cases hpos:0<LinearMap.det LY'.toLinearEquiv.toLinearMap
    · exact ⟨LY',hpos,hmoveY⟩
    · obtain ⟨R,hR,hh⟩:=bActual_finite_germ_reverse e C hCs hCf hcover s hs pp hsp FY hFY w₁ LY' px hpx hpxFY hmoveY
      have hn:LinearMap.det LY'.toLinearEquiv.toLinearMap<0:=
        lt_of_le_of_ne (le_of_not_gt hpos) (LY'.toLinearEquiv.isUnit_det').ne_zero
      exact ⟨R,(mul_neg_iff.mp hR).resolve_right (fun h=>not_lt_of_ge hn.le h.2) |>.1,hh⟩
  rw [e.apply_symm_apply] at hfinal
  obtain ⟨w₂,hw₂,hperp₂,hD₂,hzero₂,hgerm₂,σ,hσ,hright⟩:=hfinal
  have hsame: w₂=ᶠ[𝓝 (C.P xm)] w₁:=hgerm₂ _ (Or.inr rfl)
  have hcP:ContinuousAt C.P xm:=(C.hP xm hmU).continuousAt (C.hU.mem_nhds hmU)
  have hc:ContinuousAt (fun d:FlatLocal25=>C.P (xm+d)) 0:=by
    have hc':ContinuousAt C.P (xm+(0:FlatLocal25)):=by rw [add_zero];exact hcP
    exact hc'.comp (continuousAt_const.add continuousAt_id)
  have hsame':∀ᶠ d in 𝓝 (0:FlatLocal25),w₂ (C.P (xm+d))=w₁ (C.P (xm+d)):=by
    have hpre:∀ᶠ R in 𝓝 (C.P (xm+(0:FlatLocal25))),w₂ R=w₁ R:=by rw [add_zero];exact hsame
    exact hc hpre
  obtain ⟨δ,hδ,hδall⟩:=Metric.mem_nhds_iff.mp hsame'
  let ρ':=min ρ (δ/2)
  have hρ':0<ρ':=lt_min hρ (by positivity)
  have hleft':∀ d:FlatLocal25,‖d‖≤ρ'→dualLocalRead C.s (C.P (xm+d)).val (w₂ (C.P (xm+d)))=LX d:=by
    intro d hd
    have hball:d∈ball (0:FlatLocal25) δ:=by
      rw [mem_ball,dist_zero_right]
      exact (hd.trans (min_le_right _ _)).trans_lt (by linarith)
    rw [hδall hball]
    exact hleft d (hd.trans (min_le_left _ _))
  have hzero₂':∀ R,w₂ R=0↔R∈F∨R=C.P xm∨R=C.P xp:=by
    intro R;rw [hzero₂];simp only [FY,mem_union,mem_singleton_iff];tauto
  have hgerm₂':∀ R∈F,w₂=ᶠ[𝓝 R] w₀:=fun R hR=>
    (hgerm₂ R (Or.inl hR)).trans (hgerm₁ R (Or.inl hR))
  exact erase_actual_opposite_pair_chart C F C.q ha har
    (fun z hz=>(hball hz).2.1)
    (fun z hz=>by rw [hCf _ (hball hz).2.1];exact (actualFinite_signed_coordinate_model _ _ (hball hz).1).2)
    (fun z hz h=>((hball hz).2.2) (Or.inl h))
    w₂ w₀ hw₂ hperp₂ hD₂ hgerm₂' LX RY hLX hRY hzero₂' hρ' hσ hleft' hright

#print axioms erase_actual_B_pair
end
end MultiplicationBudget.DropUnion

end PhysicalPart3

-- Source ActualAFiniteSquareSplit
section PhysicalPart4
namespace MultiplicationBudget.DropUnion
open Set Polynomial
noncomputable section

/-- Exact centered raw A square reconstruction after eliminating the original
fifth representative from the quotient. This is the finite interior
branch, with the original quartic and all three low coordinates retained.
In particular the remaining unknown quartic coefficient occurs in a
quadratic one-variable polynomial, rather than an unrelated witness. -/
theorem aFinite_square_quotient_split
    (p:PrefixParams) (a b ω q j k l m:ℝ) {P R:ℝ[X]}
    (hP:P∈EPlus_sub)
    (hR:(aN p q j (eplusPoly k l m))^2-R∈aOld p a b ω P) :
    let e:=monicQuartic a b
    let L:=C q*T_drop p+C j*H_drop p
    let E₀:=eplusPoly 0 (l-k*a) (m-k*b)
    let M:=M_A_poly p a b ω P
    let Z:=R-L^2-C ((R-L^2).coeff 16)*M
    let F:=2*L*E₀+E₀^2+
      e*(C (2*k*(j-q*ω))*H_drop p+C (2*k)*(E₀-C q*P)+C (k^2)*e)
    Z-F∈V_sub p := by
  intro e L E₀ M Z F
  have hE : eplusPoly k l m=C k*e+E₀:=by
    unfold e E₀ eplusPoly monicQuartic
    simp only [map_sub,map_mul,map_zero,zero_mul]
    ring
  have hE0cap : HasCap 2 E₀:=by
    have heq:E₀=C (l-k*a)*S_poly+C (m-k*b)*X:=by
      unfold E₀ eplusPoly
      simp
    rw [heq]
    exact hasCap_add (hasCap_C_mul _ hasCap_S) (hasCap_mono (by decide) (hasCap_C_mul _ hasCap_X))
  have hLcap:HasCap 12 L:=hasCap_add (hasCap_C_mul _ (hasCap_T p))
    (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_H p)))
  have hPcap:HasCap 4 P:=ePlus_cap4 P hP
  have hecap:HasCap 4 e:=hasCap_monicQuartic a b
  have hLin:HasCap 14 (2*L*E₀):=by
    rw [←map_ofNat C 2]
    exact hasCap_mul (hasCap_C_mul _ hLcap) hE0cap
  have hE0sq:HasCap 4 (E₀^2):=by rw [pow_two];exact hasCap_mul hE0cap hE0cap
  have hInner:HasCap 8 (C (2*k*(j-q*ω))*H_drop p+
      C (2*k)*(E₀-C q*P)+C (k^2)*e):=by
    refine hasCap_add (hasCap_add (hasCap_C_mul _ (hasCap_H p)) ?_) ?_
    · exact hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_sub
        (hasCap_mono (by decide) hE0cap) (hasCap_C_mul _ hPcap)))
    · exact hasCap_mono (by decide) (hasCap_C_mul _ hecap)
  have hFcap:HasCap 14 F:=hasCap_add
    (hasCap_add hLin (hasCap_mono (by decide) hE0sq))
    (hasCap_mono (by decide) (hasCap_mul hecap hInner))
  have hAlg:(aN p q j (eplusPoly k l m))^2-L^2=C (2*q*k)*M+F:=by
    rw [hE]
    unfold aN M F L M_A_poly e
    simp only [map_mul,map_sub,map_pow,map_ofNat]
    ring
  obtain ⟨V,hV,W,hW,hvw⟩:=Submodule.mem_sup.mp hR
  obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp hW
  have hVcap:HasCap 12 V:=(mem_V_sub_props p hV).1
  have hQ:R-L^2=C (2*q*k-c)*M+F-V:=by
    rw [poly_smul] at hvw
    have h1 := calc
      R-L^2 = (aN p q j (eplusPoly k l m))^2-L^2-(V+C c*M) := by
        rw [hvw];ring
      _ = C (2*q*k-c)*M+F-V:=by rw [hAlg,map_sub];ring
    exact h1
  have h16:(R-L^2).coeff 16=2*q*k-c:=by
    rw [hQ,coeff_sub,coeff_add,coeff_C_mul,aM16 p a b ω hP,
      hFcap 16 (by decide),hVcap 16 (by decide),mul_one,add_zero,sub_zero]
  have hZF:Z-F= -V:=by
    unfold Z
    rw [h16,hQ]
    ring
  rw [hZF]
  exact Submodule.neg_mem _ hV

#print axioms aFinite_square_quotient_split
end
end MultiplicationBudget.DropUnion

end PhysicalPart4

-- Source ActualAFiniteHighLow
section PhysicalPart5
namespace MultiplicationBudget.DropUnion
open Set Polynomial
noncomputable section

/-- Recover the original q and j on the finite q-positive branch from the
24th and 20th coefficients of any exact representative of its square
quotient. No assumed continuous inverse is introduced. -/
theorem aFinite_high_readout
    (p:PrefixParams) (a b ω q j k l m:ℝ) {P R:ℝ[X]}
    (hP:P∈EPlus_sub)
    (hR:(aN p q j (eplusPoly k l m))^2-R∈aOld p a b ω P)
    (hq:0<q) :
    Real.sqrt (R.coeff 24)=q ∧
    (R-(C q*T_drop p)^2).coeff 20/(2*q)=j := by
  let E:=eplusPoly k l m
  have hE:E∈EPlus_sub:=(mem_EPlus_iff _).mpr ⟨k,l,m,rfl⟩
  have hcap:=aOld_cap16 p a b ω hP hR
  have h24:=hcap 24 (by decide)
  rw [coeff_sub,pow_two,show (24:ℕ)=12+12 by decide,
    coeff_top_mul (aN_cap p q j hE) (aN_cap p q j hE),
    aN12 p q j hE] at h24
  have hr24:R.coeff 24=q^2:=by nlinarith
  have hqread:Real.sqrt (R.coeff 24)=q:=by rw [hr24,Real.sqrt_sq_eq_abs,abs_of_pos hq]
  have h20:=hcap 20 (by decide)
  rw [coeff_sub] at h20
  let L:=C q*T_drop p
  let G:=C j*H_drop p+E
  have hL:HasCap 12 L:=hasCap_C_mul _ (hasCap_T p)
  have hG:HasCap 8 G:=hasCap_add (hasCap_C_mul _ (hasCap_H p))
    (hasCap_mono (by decide) (ePlus_cap4 E hE))
  have hG8:G.coeff 8=j:=by
    unfold G
    rw [coeff_add,coeff_C_mul,coeff_H_8,ePlus_cap4 E hE 8 (by decide),mul_one,add_zero]
  have hL12:L.coeff 12=q:=by unfold L;rw [coeff_C_mul,coeff_T_12,mul_one]
  have hAlg:(aN p q j (eplusPoly k l m))^2-L^2=2*L*G+G^2:=by
    unfold aN L G E
    ring
  have hLG:HasCap 16 (G^2):=by rw [pow_two];exact hasCap_mul hG hG
  have hcoeff:(2*L*G+G^2).coeff 20=2*q*j:=by
    rw [coeff_add,hLG 20 (by decide),add_zero,show (2*L*G:ℝ[X])=C 2*(L*G) by rw [map_ofNat];ring,
      coeff_C_mul,show (20:ℕ)=12+8 by decide,coeff_top_mul hL hG,hL12,hG8]
    ring
  have hh:=congrArg (fun Z:ℝ[X]=>Z.coeff 20) hAlg
  rw [coeff_sub,hcoeff] at hh
  refine ⟨hqread,?_⟩
  change (R-L^2).coeff 20/(2*q)=j
  rw [coeff_sub,div_eq_iff (by positivity : (2*q:ℝ)≠0)]
  nlinarith

/-- Recover the original low coordinates transverse to the monic quartic
direction. The input is the same raw square quotient as in the split
lemma, not an independently selected representative. -/
theorem aFinite_transverse_low_readout
    (p:PrefixParams) (a b ω q j k l m:ℝ) {P R:ℝ[X]}
    (hP:P∈EPlus_sub)
    (hR:(aN p q j (eplusPoly k l m))^2-R∈aOld p a b ω P) :
    let L:=C q*T_drop p+C j*H_drop p
    let M:=M_A_poly p a b ω P
    let Z:=R-L^2-C ((R-L^2).coeff 16)*M
    Z.coeff 14=2*q*(l-k*a) ∧
    Z.coeff 13=2*((l-k*a)*L.coeff 11+(m-k*b)*q) := by
  intro L M Z
  let e:=monicQuartic a b
  let E₀:=eplusPoly 0 (l-k*a) (m-k*b)
  let W:=e*(C (2*k*(j-q*ω))*H_drop p+C (2*k)*(E₀-C q*P)+C (k^2)*e)
  let F:=2*L*E₀+E₀^2+W
  have hs:Z-F∈V_sub p:=aFinite_square_quotient_split p a b ω q j k l m hP hR
  have hc:HasCap 12 (Z-F):=(mem_V_sub_props p hs).1
  have hE0:E₀=C (l-k*a)*S_poly+C (m-k*b)*X:=by
    unfold E₀ eplusPoly; simp
  have hEcap:HasCap 2 E₀:=by
    rw [hE0]
    exact hasCap_add (hasCap_C_mul _ hasCap_S) (hasCap_mono (by decide) (hasCap_C_mul _ hasCap_X))
  have hE2:HasCap 4 (E₀^2):=by rw [pow_two];exact hasCap_mul hEcap hEcap
  have hecap:HasCap 4 e:=hasCap_monicQuartic a b
  have hInner:HasCap 8 (C (2*k*(j-q*ω))*H_drop p+
      C (2*k)*(E₀-C q*P)+C (k^2)*e):=by
    refine hasCap_add (hasCap_add (hasCap_C_mul _ (hasCap_H p)) ?_) ?_
    · exact hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_sub
        (hasCap_mono (by decide) hEcap) (hasCap_C_mul _ (ePlus_cap4 P hP))))
    · exact hasCap_mono (by decide) (hasCap_C_mul _ hecap)
  have hW:HasCap 12 W:=hasCap_mul hecap hInner
  have hL12:L.coeff 12=q:=by
    unfold L
    rw [coeff_add,coeff_C_mul,coeff_T_12,coeff_C_mul,hasCap_H p 12 (by decide),mul_zero,add_zero,mul_one]
  have hL13:L.coeff 13=0:=by
    exact (hasCap_add (hasCap_C_mul q (hasCap_T p))
      (hasCap_mono (by decide) (hasCap_C_mul j (hasCap_H p)))) 13 (by decide)
  have hLin:2*L*E₀=C (2*(l-k*a))*(L*X^2)+C (2*(m-k*b))*(L*X):=by
    rw [hE0]
    unfold S_poly
    simp only [map_mul,map_ofNat]
    ring
  have hf14:F.coeff 14=2*q*(l-k*a):=by
    unfold F
    rw [coeff_add,coeff_add,hE2 14 (by decide),hW 14 (by decide),add_zero,add_zero,hLin,
      coeff_add,coeff_C_mul,coeff_C_mul]
    norm_num [Polynomial.coeff_mul_X_pow',Polynomial.coeff_mul_X,hL12,hL13]
    ring
  have hf13:F.coeff 13=2*((l-k*a)*L.coeff 11+(m-k*b)*q):=by
    unfold F
    rw [coeff_add,coeff_add,hE2 13 (by decide),hW 13 (by decide),add_zero,add_zero,hLin,
      coeff_add,coeff_C_mul,coeff_C_mul]
    norm_num [Polynomial.coeff_mul_X_pow',Polynomial.coeff_mul_X,hL12]
    ring
  have h14:=hc 14 (by decide)
  have h13:=hc 13 (by decide)
  rw [coeff_sub,hf14] at h14
  rw [coeff_sub,hf13] at h13
  exact ⟨sub_eq_zero.mp h14,sub_eq_zero.mp h13⟩

#print axioms aFinite_high_readout
#print axioms aFinite_transverse_low_readout
end
end MultiplicationBudget.DropUnion

end PhysicalPart5
