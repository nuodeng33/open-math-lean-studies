module
public import Ch4Geom.M061
public import Ch4Geom.M062
public import Ch4Geom.M060
public import Ch4Geom.M052

-- Source ActualAHalfForwardInjective
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial
noncomputable section
set_option maxHeartbeats 700000

def aActualHalfGuard (w:ACompleteCoordComponents) : Prop :=
  let p:=prefixCoords w.2.1
  let f:=w.2.2.1
  let k:=w.2.2.2.2.2
  p.D0_drop≠0 ∧ p.h+f 0-p.d0≠0 ∧ p.D_guard (f 0) (f 1)≠0 ∧
    0≤w.2.2.2.2.1 ∧ 0<k 0 ∧ k 1≠k 0*f 2

lemma aChartMean_mem (p:PrefixParams) (m:Fin 5→ℝ) :
    aChartMean p m∈VPlus_sub p :=
  aN_mem_VPlus _ _ _ ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩)
lemma aChartK_mem (p:PrefixParams) (k:Fin 4→ℝ) :
    aChartK p k∈VPlus_sub p :=
  aN_mem_VPlus _ _ _ ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩)

lemma aReducedSquare_memV2 (p:PrefixParams) (τ:ℝ) (k:Fin 4→ℝ) :
    aReducedSquare p τ k∈V2_sub p := by
  have hX:(X:ℝ[X])∈V_sub p:=Submodule.subset_span ⟨1,rfl⟩
  have hK:aChartK p k∈V_sub p:=aVPlus_le_V p (aChartK_mem p k)
  have hXK:=aV_mul_mem_V2 p hX hK
  have hKK:=aV_mul_mem_V2 p hK hK
  unfold aReducedSquare
  rw [pow_two,←poly_smul,←poly_smul]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hXK) (Submodule.smul_mem _ _ hKK)

/-- Literal actual A half-chart mean is uniquely determined modulo the
physical old seven-space, even at τ=0 where the reduced square is not
a finite square. Uses the original multiplication-mod-V² injectivity. -/
theorem aHalfChartMean_unique (z:Fin 8→ℝ) (f:Fin 6→ℝ)
    (hω:(prefixCoords z).h+f 0-(prefixCoords z).d0≠0)
    (hD:(prefixCoords z).D_guard (f 0) (f 1)≠0)
    (m m':Fin 5→ℝ) (τ τ':ℝ) (k k':Fin 4→ℝ)
    (h:aChartY z f m τ k-aChartY z f m' τ' k'∈
      aOld (prefixCoords z) (f 0) (f 1) (f 2) (eplusPoly (f 3) (f 4) (f 5))) :
    m=m' := by
  let p:=prefixCoords z
  let M:=aChartFifth z f
  let U:=aChartMean p m
  let U':=aChartMean p m'
  have hP:eplusPoly (f 3) (f 4) (f 5)∈EPlus_sub:=(mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  have hU:U∈VPlus_sub p:=aChartMean_mem p m
  have hU':U'∈VPlus_sub p:=aChartMean_mem p m'
  have hUU:=aV_mul_mem_V2 p (aVPlus_le_V p hU) (aVPlus_le_V p hU)
  have hUU':=aV_mul_mem_V2 p (aVPlus_le_V p hU') (aVPlus_le_V p hU')
  have hr:=aReducedSquare_memV2 p τ k
  have hr':=aReducedSquare_memV2 p τ' k'
  have hold:=aOld_le_V2 p (f 0) (f 1) (f 2) hP h
  have htwo:C 2*(M*(U-U'))∈V2_sub p:=by
    have he:C 2*(M*(U-U'))=
      (aChartY z f m τ k-aChartY z f m' τ' k')-(U*U-U'*U')+
      (aReducedSquare p τ k-aReducedSquare p τ' k'):=by
      unfold M U U' aChartY aReducedSquare p
      simp only [map_ofNat]
      ring
    rw [he]
    exact Submodule.add_mem _ (Submodule.sub_mem _ hold (Submodule.sub_mem _ hUU hUU'))
      (Submodule.sub_mem _ hr hr')
  have hprod:M*(U-U')∈V2_sub p:=by
    have hh:=Submodule.smul_mem (V2_sub p) (2⁻¹:ℝ) htwo
    rw [poly_smul,←mul_assoc,←map_mul,inv_mul_cancel₀ (by norm_num : (2:ℝ)≠0),map_one,one_mul] at hh
    exact hh
  have hz:U-U'=0:=A_mul_mod_V2_injective p hP hω hD (Submodule.sub_mem _ hU hU') hprod
  have he:aChartMean p (m-m')=U-U':=by
    unfold U U' aChartMean aN eplusPoly
    simp only [Pi.sub_apply,map_sub]
    ring
  have he':aChartMean p (m-m')=0:=he.trans hz
  exact sub_eq_zero.mp (aN_zero_coordinates p _ he')

/-- True original A forward half-chart injectivity: center, common prefix,
fifth and terminal mean recovered from original flags, then square
coordinates by the repaired exact boundary/finite separation. -/
theorem aHalfForward_actual_injOn : Set.InjOn aHalfForward {w | aActualHalfGuard w} := by
  rintro ⟨t,z,f,m,τ,k⟩ h ⟨t',z',f',m',τ',k'⟩ h' he
  dsimp [aActualHalfGuard] at h h'
  let p:=prefixCoords z
  let q:=prefixCoords z'
  let M:=aChartFifth z f
  let M':=aChartFifth z' f'
  let Y:=aChartY z f m τ k
  let Y':=aChartY z' f' m' τ' k'
  obtain ⟨hM0,hM1⟩:=aChartFifth_top z f
  obtain ⟨hM'0,hM'1⟩:=aChartFifth_top z' f'
  obtain ⟨hY0,hY1⟩:=aChartY_top z f m τ k
  obtain ⟨hY'0,hY'1⟩:=aChartY_top z' f' m' τ' k'
  obtain ⟨ht,hp,hM,hY⟩:=acCenteredFlags_equal .square16 t t' p q M M' Y Y'
    h.1 h'.1 (by decide) (by decide) hM0 hM1 hM'0 hM'1 hY0 hY1 hY'0 hY'1 he
  have hz:z=z':=prefixCoords_injective hp
  subst t';subst z'
  have hf0:M-M_A_poly p (f 0) (f 1) (f 2) (eplusPoly (f 3) (f 4) (f 5))∈V_sub p:=by
    change M-M∈V_sub p
    rw [sub_self];exact Submodule.zero_mem _
  have hf1:M-M_A_poly p (f' 0) (f' 1) (f' 2) (eplusPoly (f' 3) (f' 4) (f' 5))∈V_sub p:=hM
  obtain ⟨ha,hb,hω,hE⟩:=aFifth_inverse_exact p (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) hf0 h.2.1 h.2.2.1
  obtain ⟨ha',hb',hω',hE'⟩:=aFifth_inverse_exact p (f' 0) (f' 1) (f' 2) (f' 3) (f' 4) (f' 5) hf1 h'.2.1 h'.2.2.1
  have hEeq:=hE.symm.trans hE'
  have hf:f=f':=by
    funext i
    fin_cases i
    · exact ha.symm.trans ha'
    · exact hb.symm.trans hb'
    · exact hω.symm.trans hω'
    · exact congrFun hEeq 0
    · exact congrFun hEeq 1
    · exact congrFun hEeq 2
  subst f'
  have hYY:Y-Y'∈aOld p (f 0) (f 1) (f 2) (eplusPoly (f 3) (f 4) (f 5)):=hY
  have hm:=aHalfChartMean_unique z f h.2.1 h.2.2.1 m m' τ τ' k k' hYY
  subst m'
  have hsq:aReducedSquare p τ k-aReducedSquare p τ' k'∈aOld p (f 0) (f 1) (f 2) (eplusPoly (f 3) (f 4) (f 5)):=by
    have hh:=Submodule.neg_mem _ hYY
    convert hh using 1
    unfold Y Y' aChartY aReducedSquare p
    ring
  obtain ⟨hτ,hk⟩:=aReducedSquare_injective p (f 0) (f 1) (f 2)
    ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩) h.2.1 h.2.2.1 h.1 h.2.2.2.1 h'.2.2.2.1
    k k' h.2.2.2.2.1 h'.2.2.2.2.1 h.2.2.2.2.2 hsq
  subst τ';subst k';rfl

#print axioms aHalfChartMean_unique
#print axioms aHalfForward_actual_injOn
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source DropUnion.AForwardLocalImage
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial Metric
noncomputable section

def aForwardTau (w:ACompleteCoordComponents) (τ:ℝ) : ACompleteCoordComponents :=
  (w.1,w.2.1,w.2.2.1,w.2.2.2.1,τ,w.2.2.2.2.2)

theorem aHalfForward_nonneg_real (w:ACompleteCoordComponents)
    (hD:(prefixCoords w.2.1).D0_drop≠0) (hτ:0≤w.2.2.2.2.1) :
    aHalfForward w∈OmegaA := by
  by_cases h:w.2.2.2.2.1=0
  · have hc:Continuous (fun τ=>aHalfForward (aForwardTau w τ)) :=
      aHalfForward_contOn.comp_continuous (by unfold aForwardTau;fun_prop) (fun _=>hD)
    have ht:(0:ℝ)∈closure (Ioi 0):=by rw [closure_Ioi];exact le_rfl
    have hmem : aHalfForward (aForwardTau w 0)∈closure ((fun τ=>aHalfForward (aForwardTau w τ)) '' Ioi 0) :=
      image_closure_subset_closure_image hc ⟨0,ht,rfl⟩
    have hsub:(fun τ=>aHalfForward (aForwardTau w τ)) '' Ioi 0⊆ActualSpacesA := by
      rintro _ ⟨τ,hτ,rfl⟩
      exact aHalfForward_positive_actual _ hD hτ
    have he:aForwardTau w 0=w:=by unfold aForwardTau;rw [←h]
    rw [he] at hmem
    exact closure_mono hsub hmem
  · exact subset_closure (aHalfForward_positive_actual w hD (lt_of_le_of_ne hτ (Ne.symm h)))

/-- Raw guard preservation is obtained by continuity of the exact recovered
high coefficients, not by an assumption on approaching raw programs. -/
theorem aHalfRawGuards_eventually (u0:Fin 25→ℝ) (v:Fin 5→ℝ)
    (hω:(bCenteredPrefix u0).h+aShiftA u0-(bCenteredPrefix u0).d0≠0)
    (hD:(bCenteredPrefix u0).D_guard (aShiftA u0) (aShiftB u0)≠0)
    (hD0:(bCenteredPrefix u0).D0_drop≠0)
    {u:ℕ→Fin 25→ℝ} (hP:Tendsto (fun n=>normProj25 .square16 (u n)) atTop
      (𝓝 (aHalfProj u0 v (aEdgeK u0) 0))) :
    ∀ᶠ n in atTop,(bCenteredPrefix (u n)).h+aShiftA (u n)-(bCenteredPrefix (u n)).d0≠0 ∧
      (bCenteredPrefix (u n)).D_guard (aShiftA (u n)) (aShiftB (u n))≠0 ∧ (bCenteredPrefix (u n)).D0_drop≠0 := by
  let P0:=aHalfProj u0 v (aEdgeK u0) 0
  have hd:=aHalfProj_pivot u0 v (aEdgeK u0) 0
  have hp0:=aHalf_prefix_readback u0 v (aEdgeK u0)
  have hv0:=aHalf_fifth_readback u0 v (aEdgeK u0) hω hD
  have hω':(prefixCoords (acProjectorPrefixCoords .square16 P0)).h+aProjectorFifthRead P0 0-
    (prefixCoords (acProjectorPrefixCoords .square16 P0)).d0≠0:=by rw [hp0,hv0];exact hω
  have hD':(prefixCoords (acProjectorPrefixCoords .square16 P0)).D_guard (aProjectorFifthRead P0 0)
    (aProjectorFifthRead P0 1)≠0:=by rw [hp0,hv0];exact hD
  have hD0':(prefixCoords (acProjectorPrefixCoords .square16 P0)).D0_drop≠0:=by rw [hp0];exact hD0
  have hp:= (acProjectorPrefixCoords_continuousAt .square16 hd).tendsto.comp hP
  have hg:=aProjectorRead_guards P0 ⟨hω',hD'⟩
  have hv:= (aProjectorFifthRead_contAt hd hg.1 hg.2).tendsto.comp hP
  let z:=fun n=>acProjectorPrefixCoords .square16 (normProj25 .square16 (u n))
  let a:=fun n=>aProjectorFifthRead (normProj25 .square16 (u n))
  have hωfun:Continuous (fun w:(Fin 8→ℝ)×(Fin 6→ℝ)=>(prefixCoords w.1).h+w.2 0-(prefixCoords w.1).d0) := by
    unfold prefixCoords;fun_prop
  have hDfun:Continuous (fun w:(Fin 8→ℝ)×(Fin 6→ℝ)=>(prefixCoords w.1).D_guard (w.2 0) (w.2 1)) := by
    unfold PrefixParams.D_guard prefixCoords;fun_prop
  have hD0fun:Continuous (fun z:Fin 8→ℝ=>(prefixCoords z).D0_drop) := by
    unfold PrefixParams.D0_drop PrefixParams.D_guard PrefixParams.delta PrefixParams.eps prefixCoords;fun_prop
  have hωn:= (hωfun.continuousAt.tendsto.comp (hp.prodMk_nhds hv)).eventually_ne hω'
  have hDn:= (hDfun.continuousAt.tendsto.comp (hp.prodMk_nhds hv)).eventually_ne hD'
  have hD0n:= (hD0fun.continuousAt.tendsto.comp hp).eventually_ne hD0'
  filter_upwards [hωn,hDn,hD0n] with n ho hd' h0
  have hAB:=aProjectorFifth_AB_actual (u n)
  change (prefixCoords (z n)).h+a n 0-(prefixCoords (z n)).d0≠0 at ho
  change (prefixCoords (z n)).D_guard (a n 0) (a n 1)≠0 at hd'
  change (prefixCoords (z n)).D0_drop≠0 at h0
  dsimp only [z,a] at ho hd' h0
  rw [acCanonicalPrefix_actual,hAB.1] at ho
  rw [acCanonicalPrefix_actual,hAB.1,hAB.2] at hd'
  rw [acCanonicalPrefix_actual] at h0
  exact ⟨ho,hd',h0⟩

def aHalfCoordCenter (u0:Fin 25→ℝ) (v:Fin 5→ℝ) : ACompleteCoordComponents :=
  let P0:=aHalfProj u0 v (aEdgeK u0) 0
  (acProjectorCenter .square16 P0,acProjectorPrefixCoords .square16 P0,aProjectorFifthRead P0,
    aProjectorMeanRead P0,0,aHalfActualComp u0)

theorem aActualRelativeLocalImage (u0:Fin 25→ℝ) (v:Fin 5→ℝ)
    (hω:(bCenteredPrefix u0).h+aShiftA u0-(bCenteredPrefix u0).d0≠0)
    (hD:(bCenteredPrefix u0).D_guard (aShiftA u0) (aShiftB u0)≠0)
    (hD0:(bCenteredPrefix u0).D0_drop≠0)
    (hχ:2*(bCenteredPrefix u0).chi≠(bCenteredPrefix u0).h*(bCenteredPrefix u0).B) :
    let P0:=aHalfProj u0 v (aEdgeK u0) 0
    let x0:=aHalfCoordCenter u0 v
    ∃ r>0,∃ δ>0,OmegaA∩ball P0 δ=(aHalfForward '' (closedBall x0 r∩{w|0≤w.2.2.2.2.1}))∩ball P0 δ := by
  intro P0 x0
  let guard:=fun w:ACompleteCoordComponents=>(prefixCoords w.2.1).D0_drop
  have hg:Continuous guard:=by
    unfold guard PrefixParams.D0_drop PrefixParams.D_guard PrefixParams.delta PrefixParams.eps prefixCoords;fun_prop
  have hg0:guard x0≠0:=by
    unfold guard x0 aHalfCoordCenter
    dsimp only
    rw [aHalf_prefix_readback u0 v (aEdgeK u0)];exact hD0
  have hN:{w|guard w≠0}∈𝓝 x0:= (hg.continuousAt.eventually_ne hg0)
  obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp hN
  let H:=closedBall x0 (r/2)∩{w:ACompleteCoordComponents|0≤w.2.2.2.2.1}
  have hGuard:H⊆{w|guard w≠0}:=by
    intro w hw
    apply hball
    change dist w x0<r
    have hd:dist w x0≤r/2:=hw.1
    exact lt_of_le_of_lt hd (by linarith)
  have hclosed:IsClosed {w:ACompleteCoordComponents|0≤w.2.2.2.2.1}:=isClosed_le continuous_const (by fun_prop)
  have hcompact:IsCompact H:= (isCompact_closedBall _ _).inter_right hclosed
  have hreal:aHalfForward '' H⊆closure ActualSpacesA:=by
    rintro _ ⟨w,hw,rfl⟩
    exact aHalfForward_nonneg_real w (hGuard hw) hw.2
  have hseq:∀ y:ℕ→Mat33,(∀ n,y n∈ActualSpacesA)→Tendsto y atTop (𝓝 P0)→
      ∀ᶠ n in atTop,y n∈aHalfForward '' H:=by
    intro y hy hyT
    have hR:∀ n,∃ u:Fin 25→ℝ,normProj25 .square16 u=y n:=by
      intro n;have h:=hy n;rw [aActualSpaces_eq_normProj_range] at h;exact h
    choose u hu using hR
    have hP:Tendsto (fun n=>normProj25 .square16 (u n)) atTop (𝓝 P0):=hyT.congr fun n=>(hu n).symm
    have hCoord:=aCompleteRawCoords_components u0 v hω hD hD0 hχ hP
    have ht:Tendsto (fun n=>aCompleteRawCoordsComponents (u n)) atTop (𝓝 x0):=by
      exact hCoord.1.prodMk_nhds (hCoord.2.1.prodMk_nhds (hCoord.2.2.1.prodMk_nhds (hCoord.2.2.2.1.prodMk_nhds
        (hCoord.2.2.2.2.1.prodMk_nhds hCoord.2.2.2.2.2))))
    have hclose:=Metric.tendsto_nhds.mp ht (r/2) (by linarith)
    have hguards:=aHalfRawGuards_eventually u0 v hω hD hD0 hP
    have hne:aHalfActualComp u0≠0:=by intro hh;have he:=congrFun hh 0;norm_num [aHalfActualComp] at he
    have hc:=scale_nonzero_eventually hCoord.2.2.2.2.2 hne
    filter_upwards [hclose,hguards,hc] with n hn hreg hc
    refine ⟨aCompleteRawCoordsComponents (u n),⟨le_of_lt hn,?_⟩,?_⟩
    · change 0≤(aActualNCoords (u n) 4)⁻¹^2
      exact sq_nonneg _
    · rw [aHalfForward_recovers_raw _ hreg.1 hreg.2.1 hreg.2.2 hc,hu]
  obtain ⟨δ,hδ,he⟩:=local_half_image_of_seq ActualSpacesA H aHalfForward P0 hcompact
    (aHalfForward_contOn.mono hGuard) hreal hseq
  exact ⟨r/2,by linarith,δ,hδ,he⟩

#print axioms aActualRelativeLocalImage
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source ActualAGuardedHalfImage
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Metric Filter Topology Polynomial
noncomputable section
set_option maxHeartbeats 1000000

/-- Open original A half-chart guards before imposing τ≥0. -/
def aActualHalfOpenGuard (w:ACompleteCoordComponents) : Prop :=
  let p:=prefixCoords w.2.1
  let f:=w.2.2.1
  let k:=w.2.2.2.2.2
  p.D0_drop≠0 ∧ p.h+f 0-p.d0≠0 ∧ p.D_guard (f 0) (f 1)≠0 ∧
    0<k 0 ∧ k 1≠k 0*f 2

theorem aActualHalfOpenGuard_open : IsOpen {w|aActualHalfOpenGuard w} := by
  let D:=fun w:ACompleteCoordComponents=>(prefixCoords w.2.1).D0_drop
  let O:=fun w:ACompleteCoordComponents=>(prefixCoords w.2.1).h+w.2.2.1 0-(prefixCoords w.2.1).d0
  let G:=fun w:ACompleteCoordComponents=>(prefixCoords w.2.1).D_guard (w.2.2.1 0) (w.2.2.1 1)
  let K:=fun w:ACompleteCoordComponents=>w.2.2.2.2.2 0
  let R:=fun w:ACompleteCoordComponents=>w.2.2.2.2.2 1-w.2.2.2.2.2 0*w.2.2.1 2
  have hD:Continuous D:=by unfold D PrefixParams.D0_drop PrefixParams.D_guard PrefixParams.delta PrefixParams.eps prefixCoords;fun_prop
  have hO:Continuous O:=by unfold O prefixCoords;fun_prop
  have hG:Continuous G:=by unfold G PrefixParams.D_guard prefixCoords;fun_prop
  have hK:Continuous K:=by unfold K;fun_prop
  have hR:Continuous R:=by unfold R;fun_prop
  have he:{w|aActualHalfOpenGuard w}={w|D w≠0}∩{w|O w≠0}∩{w|G w≠0}∩{w|0<K w}∩{w|R w≠0}:=by
    ext w
    simp [aActualHalfOpenGuard,D,O,G,K,R,sub_ne_zero]
    tauto
  rw [he]
  exact ((((isOpen_ne.preimage hD).inter (isOpen_ne.preimage hO)).inter (isOpen_ne.preimage hG)).inter
    (isOpen_Ioi.preimage hK)).inter (isOpen_ne.preimage hR)

theorem aActualGuardedRelativeHalfImage (u0:Fin 25→ℝ) (v:Fin 5→ℝ)
    (hω:(bCenteredPrefix u0).h+aShiftA u0-(bCenteredPrefix u0).d0≠0)
    (hD:(bCenteredPrefix u0).D_guard (aShiftA u0) (aShiftB u0)≠0)
    (hD0:(bCenteredPrefix u0).D0_drop≠0)
    (hχ:2*(bCenteredPrefix u0).chi≠(bCenteredPrefix u0).h*(bCenteredPrefix u0).B) :
    let P0:=aHalfProj u0 v (aEdgeK u0) 0
    let x0:=aHalfCoordCenter u0 v
    ∃ r>0,∃ δ>0,
      let H:=closedBall x0 r∩{w|0≤w.2.2.2.2.1}
      H⊆{w|aActualHalfGuard w} ∧
      OmegaA∩ball P0 δ=(aHalfForward '' H)∩ball P0 δ ∧
      Nonempty (H ≃ₜ (aHalfForward '' H)) := by
  intro P0 x0
  have hOpen:aActualHalfOpenGuard x0:=by
    unfold x0 aHalfCoordCenter aActualHalfOpenGuard
    dsimp only
    rw [aHalf_prefix_readback u0 v (aEdgeK u0),
      aHalf_fifth_readback u0 v (aEdgeK u0) hω hD]
    refine ⟨hD0,hω,hD,?_,?_⟩
    · change 0<aHalfActualComp u0 0; norm_num [aHalfActualComp]
    · unfold aHalfActualComp aShiftOmega
      simp
  have hN:{w|aActualHalfOpenGuard w}∈𝓝 x0:=
    (aActualHalfOpenGuard_open.mem_nhds hOpen)
  obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp hN
  let H:=closedBall x0 (r/2)∩{w:ACompleteCoordComponents|0≤w.2.2.2.2.1}
  have hFull:H⊆{w|aActualHalfGuard w}:=by
    intro w hw
    have ho:aActualHalfOpenGuard w:=hball (show dist w x0<r from
      lt_of_le_of_lt hw.1 (by linarith))
    exact ⟨ho.1,ho.2.1,ho.2.2.1,hw.2,ho.2.2.2.1,ho.2.2.2.2⟩
  have hGuard:H⊆{w|(prefixCoords w.2.1).D0_drop≠0}:=fun w hw=>(hFull hw).1
  have hclosed:IsClosed {w:ACompleteCoordComponents|0≤w.2.2.2.2.1}:=isClosed_le continuous_const (by fun_prop)
  have hcompact:IsCompact H:= (isCompact_closedBall _ _).inter_right hclosed
  have hreal:aHalfForward '' H⊆closure ActualSpacesA:=by
    rintro _ ⟨w,hw,rfl⟩
    exact aHalfForward_nonneg_real w (hGuard hw) hw.2
  have hseq:∀ y:ℕ→Mat33,(∀ n,y n∈ActualSpacesA)→Tendsto y atTop (𝓝 P0)→
      ∀ᶠ n in atTop,y n∈aHalfForward '' H:=by
    intro y hy hyT
    have hR:∀ n,∃ u:Fin 25→ℝ,normProj25 .square16 u=y n:=by
      intro n;have h:=hy n;rw [aActualSpaces_eq_normProj_range] at h;exact h
    choose u hu using hR
    have hP:Tendsto (fun n=>normProj25 .square16 (u n)) atTop (𝓝 P0):=hyT.congr fun n=>(hu n).symm
    have hCoord:=aCompleteRawCoords_components u0 v hω hD hD0 hχ hP
    have ht:Tendsto (fun n=>aCompleteRawCoordsComponents (u n)) atTop (𝓝 x0):=by
      exact hCoord.1.prodMk_nhds (hCoord.2.1.prodMk_nhds (hCoord.2.2.1.prodMk_nhds (hCoord.2.2.2.1.prodMk_nhds
        (hCoord.2.2.2.2.1.prodMk_nhds hCoord.2.2.2.2.2))))
    have hclose:=Metric.tendsto_nhds.mp ht (r/2) (by linarith)
    have hguards:=aHalfRawGuards_eventually u0 v hω hD hD0 hP
    have hne:aHalfActualComp u0≠0:=by intro hh;have he:=congrFun hh 0;norm_num [aHalfActualComp] at he
    have hc:=scale_nonzero_eventually hCoord.2.2.2.2.2 hne
    filter_upwards [hclose,hguards,hc] with n hn hreg hc
    refine ⟨aCompleteRawCoordsComponents (u n),⟨le_of_lt hn,?_⟩,?_⟩
    · change 0≤(aActualNCoords (u n) 4)⁻¹^2
      exact sq_nonneg _
    · rw [aHalfForward_recovers_raw _ hreg.1 hreg.2.1 hreg.2.2 hc,hu]
  obtain ⟨δ,hδ,he⟩:=local_half_image_of_seq ActualSpacesA H aHalfForward P0 hcompact
    (aHalfForward_contOn.mono hGuard) hreal hseq
  refine ⟨r/2,by linarith,δ,hδ,hFull,he,?_⟩
  exact local_half_image_homeomorphic hcompact (aHalfForward_contOn.mono hGuard)
    (aHalfForward_actual_injOn.mono hFull)

#print axioms aActualGuardedRelativeHalfImage
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source DropUnion.ACLowReadback
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

def acLowRead (z:Fin 8→ℝ) (Y:E32) : Fin 5→ℝ :=
  let q:=Y 12
  let R:=Y-q • centeredTVec z
  let j:=R 8
  let L:=R-j • centeredHVec z
  ![q,j,L 4,L 2,L 1]

lemma acLowRead_exact (z:Fin 8→ℝ) (v:Fin 5→ℝ) (c:ℝ) :
    acLowRead z (polyToE32 (aN (prefixCoords z) (v 0) (v 1) (eplusPoly (v 2) (v 3) (v 4))+C c))=v := by
  let p:=prefixCoords z
  let U:=aN p (v 0) (v 1) (eplusPoly (v 2) (v 3) (v 4))
  have hE:eplusPoly (v 2) (v 3) (v 4)∈EPlus_sub := (mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  have hq:(U+C c).coeff 12=v 0:=by rw [coeff_add,aN12 _ _ _ hE,coeff_C,ite_eq_right (by decide),add_zero]
  have he:U+C c-C (v 0)*T_drop p=C (v 1)*H_drop p+eplusPoly (v 2) (v 3) (v 4)+C c:=by unfold U aN;ring
  have hj:(U+C c-C (v 0)*T_drop p).coeff 8=v 1:=by
    rw [he,coeff_add,coeff_add,coeff_C_mul,coeff_H_8,hasCap_eplus _ _ _ 8 (by decide),coeff_C,
      ite_eq_right (by decide),mul_one,add_zero,add_zero]
  have hL:U+C c-C (v 0)*T_drop p-C (v 1)*H_drop p=eplusPoly (v 2) (v 3) (v 4)+C c:=by unfold U aN;ring
  let W:=U+C c
  have hqv:(polyToE32 W) 12=v 0:=hq
  have hRv:polyToE32 W-(polyToE32 W 12) • centeredTVec z=polyToE32 (W-C (v 0)*T_drop p):=by
    rw [hqv,centeredTVec,←map_smul,←map_sub,poly_smul]
  have hjv:(polyToE32 (W-C (v 0)*T_drop p)) 8=v 1:=hj
  have hLv:polyToE32 (W-C (v 0)*T_drop p)-
    polyToE32 (W-C (v 0)*T_drop p) 8 • centeredHVec z=
      polyToE32 (eplusPoly (v 2) (v 3) (v 4)+C c):=by
    rw [hjv,centeredHVec,←map_smul,←map_sub,poly_smul]
    exact congrArg polyToE32 hL
  change acLowRead z (polyToE32 W)=v
  unfold acLowRead
  dsimp only
  rw [hRv,hLv,hqv,hjv]
  funext i;fin_cases i
  · rfl
  · rfl
  · change (eplusPoly (v 2) (v 3) (v 4)+C c).coeff 4=v 2
    simp [eplusPoly,Q_poly,S_poly,coeff_C_mul,coeff_X_pow]
  · change (eplusPoly (v 2) (v 3) (v 4)+C c).coeff 2=v 3
    simp [eplusPoly,Q_poly,S_poly,coeff_C_mul,coeff_X_pow]
  · change (eplusPoly (v 2) (v 3) (v 4)+C c).coeff 1=v 4
    simp [eplusPoly,Q_poly,S_poly,coeff_C_mul,coeff_X_pow]

lemma acLowRead_repr (z:Fin 8→ℝ) (R:ℝ[X]) (hR:R∈V_sub (prefixCoords z)) :
    let v:=acLowRead z (polyToE32 R)
    R=aN (prefixCoords z) (v 0) (v 1) (eplusPoly (v 2) (v 3) (v 4))+C (R.coeff 0) := by
  intro v
  let p:=prefixCoords z
  have h:=aV_split_constant p hR
  obtain ⟨q,j,k,l,m,he⟩:=(mem_VPlus_iff p (R-C (R.coeff 0))).mp h
  let x:Fin 5→ℝ:=![q,j,k,l,m]
  have hx:R=aN p (x 0) (x 1) (eplusPoly (x 2) (x 3) (x 4))+C (R.coeff 0):=by
    have hEq: R-C (R.coeff 0)=aN p (x 0) (x 1) (eplusPoly (x 2) (x 3) (x 4)):=he
    rw [←hEq,sub_add_cancel]
  have hv:v=x:=by
    unfold v
    rw [hx]
    exact acLowRead_exact _ _ _
  rwa [hv]

theorem continuous_acLowRead : Continuous (fun w:(Fin 8→ℝ)×E32=>acLowRead w.1 w.2) := by
  let q:=fun w:(Fin 8→ℝ)×E32=>w.2 12
  have hq:Continuous q:=(continuous_apply _).comp continuous_snd
  let R:=fun w:(Fin 8→ℝ)×E32=>w.2-q w • centeredTVec w.1
  have hR:Continuous R:=continuous_snd.sub (hq.smul (continuous_centeredTVec.comp continuous_fst))
  let j:=fun w:(Fin 8→ℝ)×E32=>R w 8
  have hj:Continuous j:=(continuous_apply _).comp hR
  let L:=fun w:(Fin 8→ℝ)×E32=>R w-j w • centeredHVec w.1
  have hL:Continuous L:=hR.sub (hj.smul (continuous_centeredHVec.comp continuous_fst))
  apply continuous_pi;intro i;fin_cases i
  · exact hq
  · exact hj
  · exact (continuous_apply (4:Fin 33)).comp hL
  · exact (continuous_apply (2:Fin 33)).comp hL
  · exact (continuous_apply (1:Fin 33)).comp hL
#print axioms acLowRead_repr
#print axioms continuous_acLowRead
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

-- Source DropUnion.CForwardHalfFrame
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

def cChartMean (p:PrefixParams) (m:Fin 4→ℝ) := lowN p (m 0) (eplusPoly (m 1) (m 2) (m 3))
def cChartK (p:PrefixParams) (k:Fin 3→ℝ) := lowN p (k 0) (eplusPoly (k 1) (k 2) 0)
def cChartP (p:PrefixParams) (m:Fin 4→ℝ) (τ:ℝ) (k:Fin 3→ℝ) : ℝ[X] :=
  (T_drop p+cChartMean p m)^2-C 2*(X*cChartK p k)-C τ*(cChartK p k)^2
def cChartU (p:PrefixParams) (u:Fin 5→ℝ) := aN p (u 0) (u 1) (eplusPoly (u 2) (u 3) (u 4))
def cChartZ (p:PrefixParams) (m:Fin 4→ℝ) (τ:ℝ) (k w:Fin 3→ℝ) (u:Fin 5→ℝ) :=
  (cChartP p m τ k+cChartU p u)*(H_drop p+eplusPoly (w 0) (w 1) (w 2))

def cHalfForward (w:CCompleteCoordComponents) : Mat33 :=
  let p:=prefixCoords w.2.1
  affineSpaceProj (-w.1) (acCenteredProj p
    (cChartP p w.2.2.1 w.2.2.2.1 w.2.2.2.2.1)
    (cChartZ p w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2.1 w.2.2.2.2.2.2))

lemma cChartP_top (p:PrefixParams) (m:Fin 4→ℝ) (τ:ℝ) (k:Fin 3→ℝ) :
    HasCap 24 (cChartP p m τ k) ∧ (cChartP p m τ k).coeff 24=1 := by
  let M:=cChartMean p m
  let K:=cChartK p k
  have hM:HasCap 8 M:=lowN_cap8 _ _ ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩)
  have hK:HasCap 8 K:=lowN_cap8 _ _ ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩)
  have hcap:HasCap 12 (T_drop p+M):=hasCap_add (hasCap_T _) (hasCap_mono (by decide) hM)
  have h12:(T_drop p+M).coeff 12=1:=by rw [coeff_add,coeff_T_12,hM 12 (by decide),add_zero]
  have hX:HasCap 9 (X*K):=hasCap_mul hasCap_X hK
  have hsq:HasCap 16 (K^2):=by rw [pow_two];exact hasCap_mul hK hK
  change HasCap 24 ((T_drop p+M)^2-C 2*(X*K)-C τ*K^2) ∧
    ((T_drop p+M)^2-C 2*(X*K)-C τ*K^2).coeff 24=1
  refine ⟨?_,?_⟩
  · rw [pow_two]
    exact hasCap_sub (hasCap_sub (hasCap_mul hcap hcap) (hasCap_mono (by decide) (hasCap_C_mul _ hX)))
      (hasCap_mono (by decide) (hasCap_C_mul _ hsq))
  · rw [coeff_sub,coeff_sub,coeff_C_mul,coeff_C_mul,hX 24 (by decide),hsq 24 (by decide),
      mul_zero,mul_zero,sub_zero,sub_zero,pow_two,show (24:ℕ)=12+12 by decide,coeff_top_mul hcap hcap,h12,mul_one]

lemma cChartZ_top (p:PrefixParams) (m:Fin 4→ℝ) (τ:ℝ) (k w:Fin 3→ℝ) (u:Fin 5→ℝ) :
    HasCap 32 (cChartZ p m τ k w u) ∧ (cChartZ p m τ k w u).coeff 32=1 := by
  let P:=cChartP p m τ k
  let U:=cChartU p u
  let D:=H_drop p+eplusPoly (w 0) (w 1) (w 2)
  obtain ⟨hP,h24⟩:=cChartP_top p m τ k
  have hU:HasCap 12 U:=aN_cap _ _ _ ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩)
  have hPU:HasCap 24 (P+U):=hasCap_add hP (hasCap_mono (by decide) hU)
  have h24':(P+U).coeff 24=1:=by rw [coeff_add,h24,hU 24 (by decide),add_zero]
  have hD:HasCap 8 D:=hasCap_add (hasCap_H _) (hasCap_mono (by decide) (hasCap_eplus _ _ _))
  have h8:D.coeff 8=1:=by unfold D;rw [coeff_add,coeff_H_8,hasCap_eplus _ _ _ 8 (by decide),add_zero]
  exact ⟨hasCap_mul hPU hD,by change ((P+U)*D).coeff 32=1;rw [show (32:ℕ)=24+8 by decide,coeff_top_mul hPU hD,h24',h8,mul_one]⟩

lemma cChartActualP_diff (u:Fin 25→ℝ) (hD:(bCenteredPrefix u).D0_drop≠0)
    (hc:cActualNCoords u 3≠0) :
    let P0:=normProj25 .product24 u
    let p:=bCenteredPrefix u
    let m:=cProjectorMeanRead P0
    let x:=cActualNCoords u
    let k:=x 3 • (fun i=>x (cAxisOther false i))
    cProjectorFifthPoly P0-cChartP p m ((x 3)⁻¹^2) k∈V_sub p := by
  intro P0 p m x k
  let M:=lowN p (cMeanJ u) (eplusPoly (cMeanQ u) (cMeanS u) (cMeanX u))
  let N:=lowN p (cDiffJ u) (eplusPoly (cDiffQ u) (cDiffS u) (cDiffX u))
  let R:=cChartK p (fun i=>x (cAxisOther false i))
  let c:=x 3
  have hM:cChartMean p m=M := by unfold cChartMean m P0 M;rw [cProjectorMeanRead_actual _ hD];rfl
  have hN:N=C c*X+R := by unfold N c R x cActualNCoords cChartK cAxisOther lowN eplusPoly;simp;ring
  have hK:cChartK p k=C c*R := by
    dsimp only [k,R,c];unfold cChartK lowN eplusPoly
    simp only [Pi.smul_apply,smul_eq_mul,map_mul,map_zero,zero_mul,add_zero]
    ring
  have hsq:N^2=C (c^2)*S_poly+C 2*(X*cChartK p k)+C ((c⁻¹)^2)*(cChartK p k)^2 := by
    rw [hN,hK];exact xEnd_exact_square c R hc
  have hdiff:=Submodule.sub_mem _ (cActualFifth_mod_V u) (cProjectorFifth_diff_raw u)
  have hPdiff:cProjectorFifthPoly P0-cFifth p M N∈V_sub p:=by convert hdiff using 1;ring
  have he:cChartP p m ((x 3)⁻¹^2) k=cFifth p M N+C (c^2)*S_poly:=by
    unfold cChartP cFifth;rw [hM,hsq];ring
  rw [he]
  have hs:C (c^2)*S_poly∈V_sub p:=by rw [←poly_smul];exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2,rfl⟩)
  convert Submodule.sub_mem _ hPdiff hs using 1
  ring

#print axioms cChartActualP_diff
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5

-- Source DropUnion.CHalfSquareInjective
section PhysicalPart6
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

def cReducedSquare (p:PrefixParams) (τ:ℝ) (k:Fin 3→ℝ) : ℝ[X] :=
  C 2*(X*cChartK p k)+C τ*(cChartK p k)^2

def cHalfGuard (p:PrefixParams) (τ:ℝ) (k:Fin 3→ℝ) : ℝ :=
  1+τ*(k 0*cCoord p (B0_cEdge p) 2-k 1*p.eps)

def cFiniteHalfN (p:PrefixParams) (τ:ℝ) (k:Fin 3→ℝ) : ℝ[X] :=
  let s:=Real.sqrt τ
  C (s*k 0)*H_drop p+C (s*k 1)*L0_drop p+
    C (s*(k 2-k 1*p.delta))*S_poly+C (s⁻¹-s*k 1*p.eps)*X

lemma cFiniteHalfN_formula (p:PrefixParams) (τ:ℝ) (k:Fin 3→ℝ) :
    cFiniteHalfN p τ k=C ((Real.sqrt τ)⁻¹)*X+C (Real.sqrt τ)*cChartK p k := by
  unfold cFiniteHalfN cChartK lowN eplusPoly L0_drop
  simp only [map_mul,map_sub,map_zero,zero_mul,add_zero]
  ring

lemma cFiniteHalfN_low (p:PrefixParams) (τ:ℝ) (k:Fin 3→ℝ) :
    cFiniteHalfN p τ k=lowN p (Real.sqrt τ*k 0)
      (eplusPoly (Real.sqrt τ*k 1) (Real.sqrt τ*k 2) (Real.sqrt τ)⁻¹) := by
  rw [cFiniteHalfN_formula]
  unfold cChartK lowN eplusPoly
  simp only [map_mul,map_zero,zero_mul,add_zero];ring

lemma cFiniteHalfN_square (p:PrefixParams) {τ:ℝ} (k:Fin 3→ℝ) (ht:0<τ) :
    (cFiniteHalfN p τ k)^2=cReducedSquare p τ k+C (τ⁻¹)*S_poly := by
  rw [cFiniteHalfN_formula]
  have hs:Real.sqrt τ≠0:=(Real.sqrt_pos.2 ht).ne'
  have hsc:C (Real.sqrt τ)*C ((Real.sqrt τ)⁻¹)=(1:ℝ[X]):=by rw [←map_mul,mul_inv_cancel₀ hs,map_one]
  have hss:C (Real.sqrt τ)^2=C τ:=by rw [←map_pow,Real.sq_sqrt ht.le]
  have hsi:C ((Real.sqrt τ)⁻¹)^2=C (τ⁻¹):=by rw [←map_pow,inv_pow,Real.sq_sqrt ht.le]
  unfold cReducedSquare S_poly
  calc
    _=C ((Real.sqrt τ)⁻¹)^2*X^2+2*(C (Real.sqrt τ)*C ((Real.sqrt τ)⁻¹))*(X*cChartK p k)+C (Real.sqrt τ)^2*(cChartK p k)^2:=by ring
    _=_:=by rw [hsc,hss,hsi,map_ofNat];ring

lemma cChartK_scale2 (p:PrefixParams) (k:Fin 3→ℝ) :
    C 2*cChartK p k=lowN p (2*k 0) (eplusPoly (2*k 1) (2*k 2) 0) := by
  unfold cChartK lowN eplusPoly
  simp only [map_mul,map_zero,zero_mul,add_zero];ring

lemma cHalfGuard_scaled (p:PrefixParams) {τ:ℝ} (k:Fin 3→ℝ) (ht:0<τ) :
    Real.sqrt τ*cGuard2 p (Real.sqrt τ*k 0) ((Real.sqrt τ)⁻¹-Real.sqrt τ*k 1*p.eps)=cHalfGuard p τ k := by
  have hs:Real.sqrt τ≠0:=(Real.sqrt_pos.2 ht).ne'
  unfold cGuard2 cHalfGuard
  calc
    _=(Real.sqrt τ)^2*(k 0*cCoord p (B0_cEdge p) 2-k 1*p.eps)+Real.sqrt τ*(Real.sqrt τ)⁻¹:=by ring
    _=_:=by rw [Real.sq_sqrt ht.le,mul_inv_cancel₀ hs,add_comm]

/-- Exact C half-square injectivity on the original retained positive region,
including true nonzero H boundary. The guard equals 1 at τ=0. -/
theorem cReducedSquare_injective (p:PrefixParams) (hD:p.D0_drop≠0)
    {τ τ':ℝ} (ht:0≤τ) (ht':0≤τ') (k k':Fin 3→ℝ)
    (hk:0<k 0) (hk':0<k' 0) (hreg:cHalfGuard p τ k≠0)
    (hEq:cReducedSquare p τ k-cReducedSquare p τ' k'∈V_sub p) :
    τ=τ' ∧ k=k' := by
  let W:=V_sub p
  have hsval (x:ℝ):C x*S_poly∈W:=by rw [←poly_smul];exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2,rfl⟩)
  by_cases h0:τ=0
  · by_cases h0':τ'=0
    · have hR: X*lowN p (2*(k 0-k' 0)) (eplusPoly (2*(k 1-k' 1)) (2*(k 2-k' 2)) 0)∈W:=by
        convert hEq using 1;rw [h0,h0'];unfold cReducedSquare
        unfold cChartK lowN eplusPoly
        simp only [map_sub,map_mul,map_zero,zero_mul,add_zero];ring
      have hForm:X*lowN p (2*(k 0-k' 0)) (eplusPoly (2*(k 1-k' 1)) (2*(k 2-k' 2)) 0)=
        X*(C (2*(k 0-k' 0))*H_drop p+C (2*(k 1-k' 1))*Q_poly+C (2*(k 2-k' 2))*S_poly):=by
        unfold lowN eplusPoly;simp [add_assoc]
      rw [hForm] at hR
      obtain ⟨ha,hb,hc⟩:=cEdge_X_mul_complement_injective p hR
      refine ⟨h0.trans h0'.symm,?_⟩
      funext i;fin_cases i
      · change k 0=k' 0;linarith only [ha]
      · change k 1=k' 1;linarith only [hb]
      · change k 2=k' 2;linarith only [hc]
    · have htpos:0<τ':=lt_of_le_of_ne ht' (Ne.symm h0')
      have he:=Submodule.sub_mem W (Submodule.neg_mem _ hEq) (Submodule.neg_mem _ (hsval τ'⁻¹))
      have hf:cFiniteHalfN p τ' k'^2-X*lowN p (2*k 0) (eplusPoly (2*k 1) (2*k 2) 0)∈W:=by
        convert he using 1
        rw [cFiniteHalfN_square p k' htpos,←cChartK_scale2,h0];unfold cReducedSquare
        simp only [map_zero,zero_mul,add_zero];ring
      rw [cFiniteHalfN_low] at hf
      exact (cEdge_Xend_no_finite p ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩)
        ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩) (show 2*k 0≠0 by positivity) hf).elim
  · have htpos:0<τ:=lt_of_le_of_ne ht (Ne.symm h0)
    by_cases h0':τ'=0
    · have he:=Submodule.add_mem W hEq (hsval τ⁻¹)
      have hf:cFiniteHalfN p τ k^2-X*lowN p (2*k' 0) (eplusPoly (2*k' 1) (2*k' 2) 0)∈W:=by
        convert he using 1
        rw [cFiniteHalfN_square p k htpos,←cChartK_scale2,h0'];unfold cReducedSquare
        simp only [map_zero,zero_mul,add_zero];ring
      rw [cFiniteHalfN_low] at hf
      exact (cEdge_Xend_no_finite p ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩)
        ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩) (show 2*k' 0≠0 by positivity) hf).elim
    · have htpos':0<τ':=lt_of_le_of_ne ht' (Ne.symm h0')
      let s:=Real.sqrt τ
      let s':=Real.sqrt τ'
      have hs:0<s:=Real.sqrt_pos.2 htpos
      have hs':0<s':=Real.sqrt_pos.2 htpos'
      have hsq:cFiniteHalfN p τ k^2-cFiniteHalfN p τ' k'^2∈W:=by
        have h:=Submodule.add_mem W hEq (Submodule.sub_mem _ (hsval τ⁻¹) (hsval τ'⁻¹))
        convert h using 1
        rw [cFiniteHalfN_square p k htpos,cFiniteHalfN_square p k' htpos'];ring
      have hguard:cGuard2 p (s*k 0) (s⁻¹-s*k 1*p.eps)≠0 := by
        intro hh
        apply hreg
        rw [←cHalfGuard_scaled p k htpos]
        change s*cGuard2 p (s*k 0) (s⁻¹-s*k 1*p.eps)=0
        rw [hh,mul_zero]
      obtain ⟨hj,hkq,hl,hm⟩:=cSquare_unique_positive p hD
        (show 0<s*k 0 by positivity) (show 0≤s'*k' 0 by positivity)
        (Or.inr hguard) hsq
      have hi:s'⁻¹=s⁻¹:=by linarith [congrArg (fun r:ℝ=>r*p.eps) hkq]
      have hss:s'=s:=inv_injective hi
      have hτ:τ'=τ:=by
        have hs2:=congrArg (fun r:ℝ=>r^2) hss
        change Real.sqrt τ'^2=Real.sqrt τ^2 at hs2
        rwa [Real.sq_sqrt htpos'.le,Real.sq_sqrt htpos.le] at hs2
      change s'*k' 0=s*k 0 at hj
      change s'*k' 1=s*k 1 at hkq
      change s'*(k' 2-k' 1*p.delta)=s*(k 2-k 1*p.delta) at hl
      rw [hss] at hj hkq hl
      have hkq':k' 1=k 1:=mul_left_cancel₀ hs.ne' hkq
      rw [hkq'] at hl
      have hkl: k' 2=k 2:=by
        have hh:=mul_left_cancel₀ hs.ne' hl
        linarith
      refine ⟨hτ.symm,?_⟩
      funext i;fin_cases i
      · change k 0=k' 0;exact (mul_left_cancel₀ hs.ne' hj).symm
      · change k 1=k' 1;exact hkq'.symm
      · change k 2=k' 2;exact hkl.symm

#print axioms cReducedSquare_injective
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart6
