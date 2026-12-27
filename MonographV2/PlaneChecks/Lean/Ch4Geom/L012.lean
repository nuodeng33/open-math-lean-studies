import Ch4Geom.L011
import Ch4Geom.M061
import Ch4Geom.L010
import Ch4Geom.M052
import Ch4Geom.M065
import Ch4Geom.M066

-- Source ActualAFiniteForwardContinuous
section PhysicalPart1
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 1000000

def aFiniteChartYVec (z:Fin 8→ℝ) (f:Fin 6→ℝ) (m n:Fin 5→ℝ):E32:=
  let U:=aFifthParamsVec z f+edgeCompVec (aSquareFullFrame (prefixCoords z)) m
  let N:=edgeCompVec (aSquareFullFrame (prefixCoords z)) n
  vecProd32 U U-vecProd32 N N
lemma aFiniteChartYVec_poly (z:Fin 8→ℝ) (f:Fin 6→ℝ) (m n:Fin 5→ℝ):
    aFiniteChartYVec z f m n=polyToE32
      (aTerminal (aChartFifth z f) (aChartMean (prefixCoords z) m) (aChartMean (prefixCoords z) n)):=by
  unfold aFiniteChartYVec
  dsimp only
  rw [aFifthParamsVec_poly,aSquareFullFrame_eq,aSquareFullFrame_eq,←map_add]
  let p:=prefixCoords z
  let U:=aChartFifth z f+aChartMean p m
  let N:=aChartMean p n
  have hu:HasCap 32 U:=hasCap_mono (by decide) (hasCap_add (aChartFifth_top z f).1
    (hasCap_mono (by decide) (aN_cap _ _ _ ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩))))
  have hn:HasCap 32 N:=hasCap_mono (by decide) (aN_cap _ _ _ ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩))
  change vecProd32 (polyToE32 U) (polyToE32 U)-vecProd32 (polyToE32 N) (polyToE32 N)=_
  rw [vecProd32_poly _ _ hu hu,vecProd32_poly _ _ hn hn,←pow_two,←pow_two,←map_sub]
  apply congrArg polyToE32
  unfold U N aTerminal
  ring

def aFiniteForwardFrame (w:AFiniteChartCoords):Fin 8→E32:=
  let z:=w.2.1
  ![polyToE32 1,polyToE32 X,polyToE32 S_poly,polyToE32 Q_poly,centeredHVec z,centeredTVec z,
    aFifthParamsVec z w.2.2.1,aFiniteChartYVec z w.2.2.1 w.2.2.2.1 w.2.2.2.2]
lemma aFiniteForwardFrame_eq (w:AFiniteChartCoords):
    aFiniteForwardFrame w=acCenteredFrame (prefixCoords w.2.1) (aChartFifth w.2.1 w.2.2.1)
      (aTerminal (aChartFifth w.2.1 w.2.2.1) (aChartMean (prefixCoords w.2.1) w.2.2.2.1)
        (aChartMean (prefixCoords w.2.1) w.2.2.2.2)):=by
  unfold aFiniteForwardFrame acCenteredFrame
  dsimp only
  rw [aFifthParamsVec_poly,aFiniteChartYVec_poly]
  rfl

lemma aFiniteForwardFrame_cont:Continuous aFiniteForwardFrame:=by
  let z:=fun w:AFiniteChartCoords=>w.2.1
  let f:=fun w:AFiniteChartCoords=>w.2.2.1
  let m:=fun w:AFiniteChartCoords=>w.2.2.2.1
  let n:=fun w:AFiniteChartCoords=>w.2.2.2.2
  have hz:Continuous z:=by unfold z;fun_prop
  have hf:Continuous f:=by unfold f;fun_prop
  have hm:Continuous m:=by unfold m;fun_prop
  have hn:Continuous n:=by unfold n;fun_prop
  have hM:Continuous (fun w=>aFifthParamsVec (z w) (f w)):=by
    change Continuous ((fun t:(Fin 8→ℝ)×(Fin 6→ℝ)=>aFifthParamsVec t.1 t.2) ∘ (fun w:AFiniteChartCoords=>(z w,f w)))
    exact continuous_aFifthParamsVec.comp (hz.prodMk hf)
  have hU:Continuous (fun w=>edgeCompVec (aSquareFullFrame (prefixCoords (z w))) (m w)):=by
    change Continuous ((fun t:(Fin 5→E32)×(Fin 5→ℝ)=>edgeCompVec t.1 t.2) ∘
      (fun w:AFiniteChartCoords=>(aSquareFullFrame (prefixCoords (z w)),m w)))
    exact edgeCompVec_continuous.comp ((continuous_aSquareFullFrame.comp hz).prodMk hm)
  have hN:Continuous (fun w=>edgeCompVec (aSquareFullFrame (prefixCoords (z w))) (n w)):=by
    change Continuous ((fun t:(Fin 5→E32)×(Fin 5→ℝ)=>edgeCompVec t.1 t.2) ∘
      (fun w:AFiniteChartCoords=>(aSquareFullFrame (prefixCoords (z w)),n w)))
    exact edgeCompVec_continuous.comp ((continuous_aSquareFullFrame.comp hz).prodMk hn)
  have hY:Continuous (fun w=>aFiniteChartYVec (z w) (f w) (m w) (n w)):=
    (continuous_vecProd32_comp (hM.add hU) (hM.add hU)).sub (continuous_vecProd32_comp hN hN)
  apply continuous_pi;intro i;fin_cases i
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_centeredHVec.comp hz
  · exact continuous_centeredTVec.comp hz
  · exact hM
  · exact hY

theorem aFiniteForward_contOn:ContinuousOn aFiniteForward {w:AFiniteChartCoords|(prefixCoords w.2.1).D0_drop≠0}:=by
  let S:Set AFiniteChartCoords:={w|(prefixCoords w.2.1).D0_drop≠0}
  let G:=fun w:AFiniteChartCoords=>fun i=>shiftVecLin (-w.1) (aFiniteForwardFrame w i)
  have hG:Continuous G:=by
    apply continuous_pi;intro i
    change Continuous (fun w:AFiniteChartCoords=>shiftVec32 (-w.1) (aFiniteForwardFrame w i))
    change Continuous ((fun t:ℝ×E32=>shiftVec32 t.1 t.2) ∘ (fun w:AFiniteChartCoords=>(-w.1,aFiniteForwardFrame w i)))
    exact continuous_shiftVec32.comp ((continuous_fst.neg).prodMk ((continuous_apply i).comp aFiniteForwardFrame_cont))
  have hli:∀ w∈S,LinearIndependent ℝ (aFiniteForwardFrame w):=by
    intro w hw
    rw [aFiniteForwardFrame_eq]
    exact acCenteredFrame_independent _ _ _ hw (by decide :12<16) (by decide)
      (aChartFifth_top _ _).1 (aChartFifth_top _ _).2
      (by rw [←aFiniteRawLift_terminal w hw];exact (normPolyBasis25_triangular .square16 (aFiniteRawLift w) 7).2)
  have hli':∀ Q∈G '' S,LinearIndependent ℝ Q:=by
    rintro _ ⟨w,hw,rfl⟩
    exact (hli w hw).map' (shiftVecLin (-w.1)) (LinearMap.ker_eq_bot.mpr (shiftVecLin_inj _))
  have hC:ContinuousOn (fun w=>projOfFrame (gramSchmidt8 (G w))) S:=
    (cont_projOfFrame.continuousOn.comp (contOn_gramSchmidt8 hli') (mapsTo_univ _ _)).comp hG.continuousOn (fun w hw=>⟨w,hw,rfl⟩)
  exact hC.congr fun w hw=>by
    rw [aFiniteForward_frame w hw]
    unfold acCenteredProj
    rw [←aFiniteForwardFrame_eq,affineSpaceProj_basis _ _ (hli w hw)]
    rfl

#print axioms aFiniteForward_contOn
end
end MultiplicationBudget.DropUnion

end PhysicalPart1

-- Source ActualAFiniteRelativeImage
section PhysicalPart2
namespace MultiplicationBudget.DropUnion
open Set Metric Filter Topology Polynomial
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 1300000

/-- Every original actual retained positive finite A point has a true
relative full-dimensional chart in the closure of the actual circuit
spaces. The approximating raw programs need not themselves initially
be in the retained branch. -/
theorem aFiniteActualRelativeImage (u0:Fin 25→ℝ)
    (hω:(bCenteredPrefix u0).h+aShiftA u0-(bCenteredPrefix u0).d0≠0)
    (hD:(bCenteredPrefix u0).D_guard (aShiftA u0) (aShiftB u0)≠0)
    (hD0:(bCenteredPrefix u0).D0_drop≠0) (hq:0<aActualNCoords u0 0)
    (hRet:¬(aActualNCoords u0 1=aActualNCoords u0 0*aShiftOmega u0 ∧
      ∃ r:ℝ,eplusPoly (aActualNCoords u0 2) (aActualNCoords u0 3) (aActualNCoords u0 4)=
      C (aActualNCoords u0 0)*aShiftP u0+C r*monicQuartic (aShiftA u0) (aShiftB u0))):
    let P0:=normProj25 .square16 u0
    let x0:=aFiniteChartRead P0
    ∃ r>0,∃ δ>0,
      let H:=closedBall x0 r
      H⊆{w|aFiniteChartGuard w} ∧
      OmegaA∩ball P0 δ=(aFiniteForward '' H)∩ball P0 δ ∧
      Nonempty (H ≃ₜ (aFiniteForward '' H)):=by
  intro P0 x0
  have hopen:aFiniteChartGuard x0:=aFiniteChartRead_guard_actual u0 hω hD hD0 hq hRet
  obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp (aFiniteChartGuard_open.mem_nhds hopen)
  let H:=closedBall x0 (r/2)
  have hsmall:r/2<r:=by linarith
  have hsmallBall:H⊆ball x0 r:=closedBall_subset_ball hsmall
  have hFull:H⊆{w|aFiniteChartGuard w}:=hsmallBall.trans hball
  have hGuard:H⊆{w|(prefixCoords w.2.1).D0_drop≠0}:=fun w hw=>(hFull hw).1
  have hcompact:IsCompact H:=isCompact_closedBall _ _
  have hreal:aFiniteForward '' H⊆closure ActualSpacesA:=by
    rintro _ ⟨w,hw,rfl⟩
    exact subset_closure (aFiniteForward_actual w)
  have hobs:aFiniteInputGuard (aFiniteProjectorInput P0):=aFiniteInputGuard_actual u0 hω hD hD0 hq hRet
  have hI:ContinuousAt aFiniteProjectorInput P0:=
    aFiniteProjectorInput_contAt P0 (actual_norm_pivot_det .square16 u0) hobs.2.1 hobs.2.2.1 hobs.1
  have hread:ContinuousAt aFiniteChartRead P0:=aFiniteChartRead_contAt u0 hω hD hD0 hq hRet
  have hseq:∀ y:ℕ→Mat33,(∀ n,y n∈ActualSpacesA)→Tendsto y atTop (𝓝 P0)→
      ∀ᶠ n in atTop,y n∈aFiniteForward '' H:=by
    intro y hy hyT
    have hR:∀ n,∃ u:Fin 25→ℝ,normProj25 .square16 u=y n:=by
      intro n;have h:=hy n;rw [aActualSpaces_eq_normProj_range] at h;exact h
    choose u hu using hR
    have hP:Tendsto (fun n=>normProj25 .square16 (u n)) atTop (𝓝 P0):=hyT.congr fun n=>(hu n).symm
    have hw:∀ᶠ n in atTop,aFiniteInputGuard (aFiniteProjectorInput (normProj25 .square16 (u n))):=
      (hI.tendsto.comp hP).eventually (aFiniteInputGuard_eventually _ hobs)
    have hCoord:Tendsto (fun n=>aFiniteChartRead (normProj25 .square16 (u n))) atTop (𝓝 x0):=
      hread.tendsto.comp hP
    have hHN:H∈𝓝 x0:=Metric.closedBall_mem_nhds _ (by linarith)
    have hclose:∀ᶠ n in atTop,aFiniteChartRead (normProj25 .square16 (u n))∈H:=
      hCoord.eventually hHN
    filter_upwards [hclose,hw] with n hn hreg
    obtain ⟨v,hP',hqv,hωv,hDv,hD0v,hRetv⟩:=aFiniteInputGuard_raw_retained (u n) hreg
    have he:=aFiniteForward_recovers_actual v hωv hDv hD0v hqv hRetv
    rw [hP'] at he
    let Q:=normProj25 .square16 (u n)
    let x:=aFiniteChartRead Q
    exact ⟨x,hn,he.trans (hu n)⟩
  obtain ⟨δ,hδ,he⟩:=local_half_image_of_seq ActualSpacesA H aFiniteForward P0 hcompact
    (aFiniteForward_contOn.mono hGuard) hreal hseq
  refine ⟨r/2,by linarith,δ,hδ,hFull,he,?_⟩
  exact local_half_image_homeomorphic hcompact (aFiniteForward_contOn.mono hGuard)
    (aFiniteForward_injOn.mono hFull)

#print axioms aFiniteActualRelativeImage
end
end MultiplicationBudget.DropUnion

end PhysicalPart2

-- Source ActualCompactFullLocalOpen
section PhysicalPart3
namespace MultiplicationBudget.DropUnion
open Set Metric Filter Topology
noncomputable section

/-- Turn the actual full compact-ball local image into an open relative
chart centered at its original point. The actual map, not an arbitrary
homeomorphism of compact sets, induces the chart. -/
theorem compact_full_local_open_chart {X Y:Type*} [MetricSpace X] [MetricSpace Y]
    (F:X→Y) (Ω:Set Y) (x0:X) (y0:Y) (r δ:ℝ)
    (hr:0<r) (hδ:0<δ) (hy:F x0=y0)
    (hH:IsCompact (closedBall x0 r))
    (hc:ContinuousOn F (closedBall x0 r))
    (hi:Set.InjOn F (closedBall x0 r))
    (hreal:F '' (closedBall x0 r)⊆Ω)
    (he:Ω∩ball y0 δ=(F '' closedBall x0 r)∩ball y0 δ):
    ∃ U:Set X,IsOpen U ∧ x0∈U ∧ U⊆closedBall x0 r ∧ F '' U⊆Ω ∧
      IsOpen ((Subtype.val : Ω→Y) ⁻¹' (F '' U)) ∧
      Nonempty (U ≃ₜ (F '' U)):=by
  classical
  let H:=closedBall x0 r
  let U:=ball x0 r∩F ⁻¹' ball y0 δ
  let B:=H\ball x0 r
  have hUH:U⊆H:=fun _ hx=>ball_subset_closedBall hx.1
  have hU:IsOpen U:=
    (hc.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball isOpen_ball
  have hx0:x0∈U:=⟨mem_ball_self hr,by change F x0∈ball y0 δ;rw [hy];exact mem_ball_self hδ⟩
  have hUreal:F '' U⊆Ω:=(Set.image_mono hUH).trans hreal
  have hBcompact:IsCompact B:=hH.diff isOpen_ball
  have hBclosed:IsClosed (F '' B):=(hBcompact.image_of_continuousOn (hc.mono (fun _ hx=>hx.1))).isClosed
  have hVeq:F '' U=(Ω∩ball y0 δ)\(F '' B):=by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨⟨hUreal ⟨x,hx,rfl⟩,hx.2⟩,?_⟩
      rintro ⟨b,hb,hfb⟩
      have hb':b=x:=hi hb.1 (hUH hx) hfb
      exact hb.2 (hb'.symm ▸ hx.1)
    · intro hy'
      have hy0:y∈(F '' H)∩ball y0 δ:=he ▸ hy'.1
      obtain ⟨x,hx,rfl⟩:=hy0.1
      have hxB:x∈ball x0 r:=by
        by_contra hnot
        exact hy'.2 ⟨x,⟨hx,hnot⟩,rfl⟩
      exact ⟨x,⟨hxB,hy0.2⟩,rfl⟩
  have hV:IsOpen ((Subtype.val : Ω→Y) ⁻¹' (F '' U)):=by
    rw [hVeq]
    have hv:((Subtype.val : Ω→Y) ⁻¹' ((Ω∩ball y0 δ)\(F '' B)))=
        ((Subtype.val : Ω→Y) ⁻¹' (ball y0 δ∩(F '' B)ᶜ)):=by
      ext y
      simp only [Set.mem_preimage,Set.mem_sdiff,Set.mem_inter_iff,Set.mem_compl_iff]
      exact ⟨fun h=>⟨h.1.2,h.2⟩,fun h=>⟨⟨y.property,h.1⟩,h.2⟩⟩
    rw [hv]
    exact (isOpen_ball.inter hBclosed.isOpen_compl).preimage continuous_subtypeVal
  let _ : CompactSpace H:=isCompact_iff_compactSpace.mp hH
  let f:H→(F '' H):=fun x=>⟨F x,⟨x,x.property,rfl⟩⟩
  have hf:Continuous f:=(continuousOn_iff_continuous_domRestrict.mp hc).subtype_mk _
  have hb:Function.Bijective f:=⟨fun a b h=>Subtype.ext (hi a.property b.property (congrArg Subtype.val h)),
    by rintro ⟨y,x,hx,rfl⟩;exact ⟨⟨x,hx⟩,rfl⟩⟩
  let e:H≃ₜ (F '' H):=Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective f hb) hf
  have hEmbed:IsEmbedding (fun x:U=>F x):=
    (IsEmbedding.subtypeVal.comp e.isEmbedding).comp (IsEmbedding.inclusion hUH)
  have hRange:Set.range (fun x:U=>F x)=F '' U:=by
    ext y
    constructor
    · rintro ⟨x,rfl⟩;exact ⟨x,x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩;exact ⟨⟨x,hx⟩,rfl⟩
  exact ⟨U,hU,hx0,hUH,hUreal,hV,⟨hEmbed.toHomeomorph.trans (Homeomorph.setCongr hRange)⟩⟩

#print axioms compact_full_local_open_chart
end
end MultiplicationBudget.DropUnion

end PhysicalPart3

-- Source ActualAFiniteOpenChart
section PhysicalPart4
namespace MultiplicationBudget.DropUnion
open Set Metric Filter Topology Polynomial
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 900000

theorem aFiniteActualOpenChart (u:Fin 25→ℝ)
    (hω:(bCenteredPrefix u).h+aShiftA u-(bCenteredPrefix u).d0≠0)
    (hD:(bCenteredPrefix u).D_guard (aShiftA u) (aShiftB u)≠0)
    (hD0:(bCenteredPrefix u).D0_drop≠0) (hq:0<aActualNCoords u 0)
    (hRet:¬(aActualNCoords u 1=aActualNCoords u 0*aShiftOmega u ∧
      ∃ r:ℝ,eplusPoly (aActualNCoords u 2) (aActualNCoords u 3) (aActualNCoords u 4)=
      C (aActualNCoords u 0)*aShiftP u+C r*monicQuartic (aShiftA u) (aShiftB u))):
    let P:=normProj25 .square16 u
    ∃ U:Set AFiniteChartCoords,IsOpen U ∧ aFiniteChartRead P∈U ∧
      U⊆{w|aFiniteChartGuard w} ∧ aFiniteForward '' U⊆OmegaA ∧
      IsOpen ((Subtype.val : OmegaA→Mat33) ⁻¹' (aFiniteForward '' U)) ∧
      Nonempty (U ≃ₜ (aFiniteForward '' U)):=by
  intro P
  let x:=aFiniteChartRead P
  obtain ⟨r,hr,δ,hδ,hFull,he,_⟩:=aFiniteActualRelativeImage u hω hD hD0 hq hRet
  have hguard:closedBall x r⊆{w|(prefixCoords w.2.1).D0_drop≠0}:=fun _ hw=>(hFull hw).1
  have hreal:aFiniteForward '' closedBall x r⊆OmegaA:=by
    rintro _ ⟨w,hw,rfl⟩;exact subset_closure (aFiniteForward_actual w)
  obtain ⟨U,hU,hx,hSub,hreal',hopen,hh⟩:=compact_full_local_open_chart aFiniteForward OmegaA x P r δ hr hδ
    (aFiniteForward_recovers_actual u hω hD hD0 hq hRet) (isCompact_closedBall _ _)
    (aFiniteForward_contOn.mono hguard) (aFiniteForward_injOn.mono hFull) hreal he
  exact ⟨U,hU,hx,hSub.trans hFull,hreal',hopen,hh⟩

#print axioms aFiniteActualOpenChart
end
end MultiplicationBudget.DropUnion

end PhysicalPart4

-- Source ActualAFiniteExclusive
section PhysicalPart5
namespace MultiplicationBudget.DropUnion
open Set Polynomial Filter Topology
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 900000

/-- The original retained finite A chart is absent from both competing
closed actual histories; use the actual normal fifth exclusion, not
genericity. -/
theorem aFiniteForward_exclusive (w:AFiniteChartCoords) (hg:aFiniteChartGuard w):
    aFiniteForward w∉OmegaB ∧ aFiniteForward w∉OmegaC:=by
  let p:=prefixCoords w.2.1
  let f:=w.2.2.1
  let u:=aFiniteRawLift w
  let P:=normProj25 .square16 u
  have h0:u 0=0:=aFiniteRawLift_centered w
  have hp:centeredPrefixOfNorm u=p:=aFiniteRawLift_prefix w hg.1
  have hD:(centeredPrefixOfNorm u).D0_drop≠0:=by rw [hp];exact hg.1
  have ha:u 10=f 0:=rfl
  have hb:u 9=f 1:=rfl
  have hω:(centeredPrefixOfNorm u).h+u 10-(centeredPrefixOfNorm u).d0≠0:=by rw [hp,ha];exact hg.2.1
  have hDab:(centeredPrefixOfNorm u).D_guard (u 10) (u 9)≠0:=by rw [hp,ha,hb];exact hg.2.2.1
  have hG:P∈Gr8:=(normProj25_frame_fixes .square16 u).1
  have hB:P∉OmegaB:=by
    intro h
    obtain ⟨Q,hQ,hlim⟩:=mem_closure_iff_seq_limit.mp h
    choose n hn using fun i=>actualSpaces_subset_range_normProj25 .product20 (hQ i)
    exact centered_A_normal_no_higher u h0 hD hω hDab .product20 (by decide) n
      (hlim.congr fun i=>(hn i).symm)
  have hC:P∉OmegaC:=by
    intro h
    obtain ⟨Q,hQ,hlim⟩:=mem_closure_iff_seq_limit.mp h
    choose n hn using fun i=>actualSpaces_subset_range_normProj25 .product24 (hQ i)
    exact centered_A_normal_no_higher u h0 hD hω hDab .product24 (by decide) n
      (hlim.congr fun i=>(hn i).symm)
  have hd:(pivotBlock8 (shapePiv8 .square16) (aFiniteForward w)).det≠0:=by
    obtain ⟨n,hn⟩:=actualSpaces_subset_range_normProj25 .square16 (aFiniteForward_actual w)
    rw [←hn]
    exact actual_norm_pivot_det .square16 n
  change (pivotBlock8 (shapePiv8 .square16) (affineSpaceProj (-w.1) P)).det≠0 at hd
  change affineSpaceProj (-w.1) P∉OmegaB ∧ affineSpaceProj (-w.1) P∉OmegaC
  have hinv:affineSpaceProj w.1 (affineSpaceProj (-w.1) P)=P:=by
    simpa only [neg_neg] using affineSpaceProj_inverse (-w.1) hG
  constructor
  · intro h
    have hh:=affineSpaceProj_OmegaB w.1 (shapePiv8 .square16) h (affineSpaceProj_Gr8 _ hG) hd
    rw [hinv] at hh
    exact hB hh
  · intro h
    have hh:=affineSpaceProj_OmegaC w.1 (shapePiv8 .square16) h (affineSpaceProj_Gr8 _ hG) hd
    rw [hinv] at hh
    exact hC hh

#print axioms aFiniteForward_exclusive
end
end MultiplicationBudget.DropUnion

end PhysicalPart5

-- Source ActualRelativeOpenExclusive
section PhysicalPart6
namespace MultiplicationBudget.DropUnion
open Set Topology
noncomputable section
theorem relativeOpen_exclusive_union {Y:Type*} [TopologicalSpace Y]
    (A D V:Set Y) (hVA:V⊆A) (hD:IsClosed D) (hVD:Disjoint V D)
    (hVAopen:IsOpen ((Subtype.val : A→Y) ⁻¹' V)):
    IsOpen ((Subtype.val : ↥(A∪D)→Y) ⁻¹' V):=by
  obtain ⟨O,hO,he⟩:=isOpen_induced_iff.mp hVAopen
  have hv:((Subtype.val : ↥(A∪D)→Y) ⁻¹' V)=
      ((Subtype.val : ↥(A∪D)→Y) ⁻¹' (O∩Dᶜ)):=by
    ext y
    change y.val∈V ↔ y.val∈O∩Dᶜ
    constructor
    · intro hy
      have hA:y.val∈A:=hVA hy
      have h':(⟨y.val,hA⟩:A)∈((Subtype.val : A→Y) ⁻¹' V):=hy
      rw [←he] at h'
      exact ⟨h',fun hd=>Set.disjoint_left.mp hVD hy hd⟩
    · rintro ⟨ho,hd⟩
      have hA:y.val∈A:=y.property.resolve_right hd
      have h':(⟨y.val,hA⟩:A)∈((Subtype.val : A→Y) ⁻¹' O):=ho
      rw [he] at h'
      exact h'
  rw [hv]
  exact (hO.inter hD.isOpen_compl).preimage continuous_subtypeVal
#print axioms relativeOpen_exclusive_union
end
end MultiplicationBudget.DropUnion

end PhysicalPart6

-- Source ActualAFiniteJointOpenChart
section PhysicalPart7
namespace MultiplicationBudget.DropUnion
open Set Metric Filter Topology Polynomial
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 900000
private theorem aRelativeOpenSetTransport {Y:Type*} [TopologicalSpace Y]
    {S T V:Set Y} (h:S=T) (hv:IsOpen ((Subtype.val : S→Y) ⁻¹' V)):
    IsOpen ((Subtype.val : T→Y) ⁻¹' V):=by
  subst T
  exact hv

theorem aFiniteActualJointOpenChart (u:Fin 25→ℝ)
    (hω:(bCenteredPrefix u).h+aShiftA u-(bCenteredPrefix u).d0≠0)
    (hD:(bCenteredPrefix u).D_guard (aShiftA u) (aShiftB u)≠0)
    (hD0:(bCenteredPrefix u).D0_drop≠0) (hq:0<aActualNCoords u 0)
    (hRet:¬(aActualNCoords u 1=aActualNCoords u 0*aShiftOmega u ∧
      ∃ r:ℝ,eplusPoly (aActualNCoords u 2) (aActualNCoords u 3) (aActualNCoords u 4)=
      C (aActualNCoords u 0)*aShiftP u+C r*monicQuartic (aShiftA u) (aShiftB u))):
    let P:=normProj25 .square16 u
    ∃ U:Set AFiniteChartCoords,IsOpen U ∧ aFiniteChartRead P∈U ∧
      U⊆{w|aFiniteChartGuard w} ∧ aFiniteForward '' U⊆OmegaA ∧
      IsOpen ((Subtype.val : ↥(OmegaA∪OmegaB∪OmegaC)→Mat33) ⁻¹' (aFiniteForward '' U)) ∧
      Nonempty (U ≃ₜ (aFiniteForward '' U)):=by
  intro P
  obtain ⟨U,hU,hx,hguard,hreal,hopen,hh⟩:=aFiniteActualOpenChart u hω hD hD0 hq hRet
  have hd:Disjoint (aFiniteForward '' U) (OmegaB∪OmegaC):=by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ hm
    obtain ⟨hn1,hn2⟩:=aFiniteForward_exclusive x (hguard hx)
    exact hm.elim hn1 hn2
  have hjoint:=relativeOpen_exclusive_union OmegaA (OmegaB∪OmegaC) (aFiniteForward '' U)
    hreal (isClosed_closure.union isClosed_closure) hd hopen
  have hEq:OmegaA∪(OmegaB∪OmegaC)=OmegaA∪OmegaB∪OmegaC:=by
    ext y
    simp only [Set.mem_union]
    tauto
  exact ⟨U,hU,hx,hguard,hreal,aRelativeOpenSetTransport hEq hjoint,hh⟩
#print axioms aFiniteActualJointOpenChart
end
end MultiplicationBudget.DropUnion

end PhysicalPart7

-- Source ActualAFiniteFiberOpen
section PhysicalPart8
namespace MultiplicationBudget.DropUnion
open Set Metric Topology Polynomial
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 900000
/-- Every point of the SAME actual retained finite path used to reach
the free half face has an exclusive open chart in the full union. -/
theorem aActualPositiveFiber_openCharts (u:Fin 25→ℝ) (v:Fin 5→ℝ)
    (hω:(bCenteredPrefix u).h+aShiftA u-(bCenteredPrefix u).d0≠0)
    (hD:(bCenteredPrefix u).D_guard (aShiftA u) (aShiftB u)≠0)
    (hD0:(bCenteredPrefix u).D0_drop≠0) :
    ∀ P∈aActualPositiveFiber u v,∃ U:Set AFiniteChartCoords,IsOpen U ∧ P∈aFiniteForward '' U ∧
      IsOpen ((Subtype.val : ↥(OmegaA∪OmegaB∪OmegaC)→Mat33) ⁻¹' (aFiniteForward '' U)) ∧
      Nonempty (U≃ₜ (aFiniteForward '' U)):=by
  rintro P ⟨z,hz,rfl⟩
  let n:=aEdgeNorm u v z
  have hp:bCenteredPrefix n=bCenteredPrefix u:=rfl
  have ha:aShiftA n=aShiftA u:=rfl
  have hb:aShiftB n=aShiftB u:=rfl
  have hωn:(bCenteredPrefix n).h+aShiftA n-(bCenteredPrefix n).d0≠0:=by rw [hp,ha];exact hω
  have hDn:(bCenteredPrefix n).D_guard (aShiftA n) (aShiftB n)≠0:=by rw [hp,ha,hb];exact hD
  have hD0n:(bCenteredPrefix n).D0_drop≠0:=by rw [hp];exact hD0
  obtain ⟨hq,hret⟩:=aPositiveFiber_actual_guard u v z hz
  obtain ⟨U,hU,hx,_,_,ho,hh⟩:=aFiniteActualJointOpenChart n hωn hDn hD0n hq hret
  exact ⟨U,hU,⟨_,hx,aFiniteForward_recovers_actual n hωn hDn hD0n hq hret⟩,ho,hh⟩
#print axioms aActualPositiveFiber_openCharts
end
end MultiplicationBudget.DropUnion

end PhysicalPart8

-- Source ActualAChartedFreePath
section PhysicalPart9
namespace MultiplicationBudget.DropUnion
open Set Metric Topology Polynomial
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 900000

def aActualChartedFiniteLocus:Set Mat33:=
  {P|∃ U:Set AFiniteChartCoords,IsOpen U ∧ P∈aFiniteForward '' U ∧
    IsOpen ((Subtype.val : ↥(OmegaA∪OmegaB∪OmegaC)→Mat33) ⁻¹' (aFiniteForward '' U)) ∧
    Nonempty (U≃ₜ (aFiniteForward '' U))}

/-- Actual algebraically generic incident A point reaches the same original
free half boundary through a path every finite intermediate point of which
has a real full-dimensional open chart in the physical joint closure. -/
theorem actualA_generic_incident_charted_free_path (u:Fin 25→ℝ) {p:E32}
    (hg:AlgebraicIndependent ℚ p) (hi:matVec33 (normProj25 .square16 u) p=p):
    let v:=aRawMean u
    let e:=aHalfProj u v (aEdgeK u) 0
    let x0:=aHalfCoordCenter u v
    e∈OmegaA ∧ e∉Gr8Pi31 ∧
      JoinedIn (aActualChartedFiniteLocus∪{e}) (normProj25 .square16 u) e ∧
      ∃ r>0,∃ δ>0,
        let H:=closedBall x0 r∩{w|0≤w.2.2.2.2.1}
        OmegaUnion∩ball e δ=(aHalfForward '' H)∩ball e δ ∧
        Nonempty (H≃ₜ (aHalfForward '' H)):=by
  intro v e x0
  have hraw:=norm_params_independent_of_fix .square16 u hg hi
  obtain ⟨hD0,_,hω,hD⟩:=actualA_open_guards u hraw
  obtain ⟨he,hDrop,_,_,hh⟩:=actualA_generic_free_half u hraw
  have hP:=aGenericActualInPositiveFiber u hraw
  have hpath:=aPositivePathToFreeEdge u v hP
  have hs:aActualPositiveFiber u v⊆aActualChartedFiniteLocus:=aActualPositiveFiber_openCharts u v hω hD hD0
  exact ⟨he,hDrop,hpath.mono (union_subset_union hs Subset.rfl),hh⟩

#print axioms actualA_generic_incident_charted_free_path
end
end MultiplicationBudget.DropUnion

end PhysicalPart9
