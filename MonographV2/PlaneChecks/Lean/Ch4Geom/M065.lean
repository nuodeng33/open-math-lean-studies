module
public import Ch4Geom.M064
public import Ch4Geom.M038
public import Ch4Geom.M002
public import Ch4Geom.M063
public import Ch4Geom.M024
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Tactic.NormNum
public import Ch4Geom.M032
public import Ch4Geom.M052
public import Ch4Geom.M020

-- Source ActualCGuardedHalfImage
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Metric Filter Topology Polynomial Matrix
noncomputable section
set_option maxHeartbeats 1000000

def cActualHalfOpenGuard (w:CCompleteCoordComponents) : Prop :=
  let p:=prefixCoords w.2.1
  p.D0_drop≠0 ∧ 0<w.2.2.2.2.1 0 ∧
    cHalfGuard p w.2.2.2.1 w.2.2.2.2.1≠0 ∧
    K_drop p (eplusPoly (w.2.2.2.2.2.1 0) (w.2.2.2.2.2.1 1) (w.2.2.2.2.2.1 2))≠0

theorem cActualHalfOpenGuard_open : IsOpen {w|cActualHalfOpenGuard w} := by
  apply isOpen_iff_mem_nhds.mpr
  intro w hw
  let p:=fun w:CCompleteCoordComponents=>prefixCoords w.2.1
  let D:=fun w:CCompleteCoordComponents=>(p w).D0_drop
  let J:=fun w:CCompleteCoordComponents=>J_mat (p w) (p w).delta (p w).eps
  let B:=fun w:CCompleteCoordComponents=>cBasis (p w)
  let V:=fun w:CCompleteCoordComponents=>B0_cEdge (p w)
  have hD:Continuous D:=by unfold D p PrefixParams.D0_drop PrefixParams.D_guard PrefixParams.delta PrefixParams.eps prefixCoords;fun_prop
  have hJ:Continuous J:=by
    apply continuous_matrix; intro i j
    fin_cases i<;>fin_cases j<;>simp [J,p,J_mat,prefixCoords,PrefixParams.delta,PrefixParams.eps]<;>fun_prop
  have hB:Continuous B:=by
    apply continuous_matrix;intro i j
    fin_cases i<;>fin_cases j<;>
      simp [B,cBasis,A_cEdge,C1_cEdge,C2_cEdge,J_mat,p,prefixCoords,PrefixParams.delta,PrefixParams.eps]<;>fun_prop
  have hV:Continuous V:=by
    apply continuous_pi;intro i
    fin_cases i<;> simp [V,cActualB0_formula,p,prefixCoords,PrefixParams.delta,PrefixParams.eps]<;>fun_prop
  have hbdet:(B w).det≠0:=by
    unfold B cBasis
    rw [det_cEdge_basis]
    exact neg_ne_zero.mpr hw.1
  have hI:ContinuousAt (fun t=>(B t)⁻¹) w:=by
    apply ContinuousAt.comp (continuousAt_matrix_inv _ ?_) hB.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hbdet
  have hcoord:ContinuousAt (fun t=>cCoord (p t) (V t)) w:=by
    apply continuousAt_pi.mpr;intro i
    change ContinuousAt (fun t=>∑ j:Fin 3,(B t)⁻¹ i j*V t j) w
    have hh (j:Fin 3):ContinuousAt (fun t=>(B t)⁻¹ i j*V t j) w:=
      ((continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp hI)).mul
      ((continuous_apply j).continuousAt.comp hV.continuousAt)
    simp only [Fin.sum_univ_three]
    exact ((hh 0).add (hh 1)).add (hh 2)
  have hcoord2:ContinuousAt (fun t=>cCoord (p t) (V t) 2) w:=(continuous_apply 2).continuousAt.comp hcoord
  have hG:ContinuousAt (fun t:CCompleteCoordComponents=>cHalfGuard (p t) t.2.2.2.1 t.2.2.2.2.1) w:=by
    unfold cHalfGuard
    change ContinuousAt (fun t=>1+t.2.2.2.1*(t.2.2.2.2.1 0*cCoord (p t) (V t) 2-t.2.2.2.2.1 1*(p t).eps)) w
    unfold p prefixCoords PrefixParams.eps
    fun_prop
  have hK:ContinuousAt (fun t:CCompleteCoordComponents=>K_drop (p t)
    (eplusPoly (t.2.2.2.2.2.1 0) (t.2.2.2.2.2.1 1) (t.2.2.2.2.2.1 2))) w:=by
    have he:(fun t:CCompleteCoordComponents=>K_drop (p t)
      (eplusPoly (t.2.2.2.2.2.1 0) (t.2.2.2.2.2.1 1) (t.2.2.2.2.2.1 2)))=
      (fun t=>V t+J t*ᵥ t.2.2.2.2.2.1):=by
      funext t;unfold V J B0_cEdge
      rw [K_affine_exact]
    rw [he]
    apply continuousAt_pi.mpr;intro i
    change ContinuousAt (fun t=>V t i+∑ j:Fin 3,J t i j*t.2.2.2.2.2.1 j) w
    simp only [Fin.sum_univ_three]
    fun_prop
  have hpos:Continuous (fun t:CCompleteCoordComponents=>t.2.2.2.2.1 0):=by fun_prop
  filter_upwards [hD.continuousAt.eventually_ne hw.1,
    (continuousAt_const : ContinuousAt (fun _ : CCompleteCoordComponents=>(0:ℝ)) w).eventually_lt hpos.continuousAt hw.2.1,
    hG.eventually_ne hw.2.2.1,hK.eventually_ne hw.2.2.2] with t hD' hp' hG' hK'
  exact ⟨hD',hp',hG',hK'⟩

theorem cActualGuardedRelativeHalfImage (u0:Fin 25→ℝ) (v:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ)
    (hD:(bCenteredPrefix u0).D0_drop≠0)
    (hχ:2*(bCenteredPrefix u0).chi≠(bCenteredPrefix u0).h*(bCenteredPrefix u0).B)
    (hK:K_drop (bCenteredPrefix u0) (cHalfW u0 b)≠0) :
    let P0:=cHalfProj u0 v cEdgeK a b 0
    let x0:=cHalfCoordCenter u0 v a b
    ∃ r>0,∃ δ>0,
      let H:=closedBall x0 r∩{w|0≤w.2.2.2.1}
      H⊆{w:CCompleteCoordComponents |
        let p:=prefixCoords w.2.1
        p.D0_drop≠0 ∧ 0≤w.2.2.2.1 ∧ 0<w.2.2.2.2.1 0 ∧
        cHalfGuard p w.2.2.2.1 w.2.2.2.2.1≠0 ∧
        K_drop p (eplusPoly (w.2.2.2.2.2.1 0) (w.2.2.2.2.2.1 1) (w.2.2.2.2.2.1 2))≠0} ∧
      OmegaC∩ball P0 δ=(cHalfForward '' H)∩ball P0 δ ∧
      Nonempty (H ≃ₜ (cHalfForward '' H)) := by
  intro P0 x0
  have hOpen:cActualHalfOpenGuard x0:=by
    unfold x0 cHalfCoordCenter cBoundAdjust cHalfCanonicalCenter cActualHalfOpenGuard
    dsimp only
    rw [cHalf_prefix_readback u0 v cEdgeK a b]
    refine ⟨hD,by norm_num,by simp [cHalfGuard],?_⟩
    change K_drop (bCenteredPrefix u0) (cTermWPoly (cProjectorTermInput P0))≠0
    rw [cHalfTermW_readback u0 v cEdgeK a b]
    exact hK
  have hN:{w|cActualHalfOpenGuard w}∈𝓝 x0:=cActualHalfOpenGuard_open.mem_nhds hOpen
  obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp hN
  let H:=closedBall x0 (r/2)∩{w:CCompleteCoordComponents|0≤w.2.2.2.1}
  have hFull:H⊆{w:CCompleteCoordComponents |
      let p:=prefixCoords w.2.1
      p.D0_drop≠0 ∧ 0≤w.2.2.2.1 ∧ 0<w.2.2.2.2.1 0 ∧
      cHalfGuard p w.2.2.2.1 w.2.2.2.2.1≠0 ∧
      K_drop p (eplusPoly (w.2.2.2.2.2.1 0) (w.2.2.2.2.2.1 1) (w.2.2.2.2.2.1 2))≠0}:=by
    intro w hw
    have ho:cActualHalfOpenGuard w:=hball (show dist w x0<r from
      lt_of_le_of_lt hw.1 (by linarith))
    exact ⟨ho.1,hw.2,ho.2.1,ho.2.2.1,ho.2.2.2⟩
  have hGuard:H⊆{w|(prefixCoords w.2.1).D0_drop≠0}:=fun w hw=>(hFull hw).1
  have hclosed:IsClosed {w:CCompleteCoordComponents|0≤w.2.2.2.1}:=isClosed_le continuous_const (by fun_prop)
  have hcompact:IsCompact H:= (isCompact_closedBall _ _).inter_right hclosed
  have hreal:cHalfForward '' H⊆closure ActualSpacesC:=by
    rintro _ ⟨w,hw,rfl⟩
    exact cHalfForward_nonneg_real w (hGuard hw) hw.2
  have hseq:∀ y:ℕ→Mat33,(∀ n,y n∈ActualSpacesC)→Tendsto y atTop (𝓝 P0)→
      ∀ᶠ n in atTop,y n∈cHalfForward '' H:=by
    intro y hy hyT
    have hR:∀ n,∃ u:Fin 25→ℝ,normProj25 .product24 u=y n:=by
      intro n;have h:=hy n;rw [cActualSpaces_eq_normProj_range] at h;exact h
    choose u hu using hR
    have hP:Tendsto (fun n=>normProj25 .product24 (u n)) atTop (𝓝 P0):=hyT.congr fun n=>(hu n).symm
    have hCoord:=cCompleteRawCoords_components u0 v a b hD hχ hK hP
    have ht:=cCompleteBoundCoords_limit u0 v a b hD hχ hK hP
    have hclose:=Metric.tendsto_nhds.mp ht (r/2) (by linarith)
    have hguards:=(cActualHalf_terminal_limit u0 v cEdgeK a b hD hK hP).1
    have hne:(![1,bCenteredH4 u0,bCenteredH2 u0]:Fin 3→ℝ)≠0:=by intro hh;have he:=congrFun hh 0;norm_num at he
    have hc:=scale_nonzero_eventually hCoord.2.2.2.2.1 hne
    filter_upwards [hclose,hguards,hc] with n hn hreg hc
    refine ⟨cCompleteBoundCoords (u n),⟨le_of_lt hn,?_⟩,?_⟩
    · change 0≤(cActualNCoords (u n) 3)⁻¹^2;exact sq_nonneg _
    · rw [cHalfForward_recovers_raw _ hreg.1 hreg.2 hc,hu]
  obtain ⟨δ,hδ,he⟩:=local_half_image_of_seq ActualSpacesC H cHalfForward P0 hcompact
    (cHalfForward_contOn.mono hGuard) hreal hseq
  refine ⟨r/2,by linarith,δ,hδ,hFull,he,?_⟩
  exact local_half_image_homeomorphic hcompact (cHalfForward_contOn.mono hGuard)
    (cHalfForward_injOn.mono hFull)

#print axioms cActualGuardedRelativeHalfImage
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source ActualACGuardedUnion
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial Metric Matrix
noncomputable section
set_option maxHeartbeats 1000000

/-- Ordinary pivot of the actual centered frame survives the real
affine restoration of its free center, by original monic triangularity. -/
theorem acShiftedFrame_pivot_nonzero (s:Rank32.Shape) (t:ℝ) (p:PrefixParams) (M Y:ℝ[X])
    (hD:p.D0_drop≠0) (hd:12<wirePivotDeg s 6) (hd32:wirePivotDeg s 6<32)
    (hM:HasCap (wirePivotDeg s 6) M) (hm:M.coeff (wirePivotDeg s 6)=1)
    (hY:HasCap 32 Y) (hy:Y.coeff 32=1) :
    (pivotBlock8 (shapePiv8 s) (affineSpaceProj (-t) (acCenteredProj p M Y))).det≠0 := by
  let G:=acCenteredFrame p M Y
  let H:Fin 8→E32:=(shiftVecLin (-t)) ∘ G
  have hG:LinearIndependent ℝ G:=acCenteredFrame_independent _ _ _ hD hd hd32 hM hm hy
  have hH:LinearIndependent ℝ H:=hG.map' (shiftVecLin (-t)) (LinearMap.ker_eq_bot.mpr (shiftVecLin_inj _))
  have he:affineSpaceProj (-t) (acCenteredProj p M Y)=projOfFrame (gramSchmidt8 H):=
    affineSpaceProj_basis _ G hG
  obtain ⟨hFr,hspan⟩:=span_gramSchmidt8 hH
  have hfix:∀ i,matVec33 (projOfFrame (gramSchmidt8 H)) (H i)=H i:=by
    intro i
    rw [←mem_subspaceOfProj_iff,subspaceOfProj_projOfFrame hFr,hspan]
    exact Submodule.subset_span ⟨i,rfl⟩
  have terms (i:Fin 8) : ∃ P:ℝ[X], G i=polyToE32 P ∧
      HasCap (wirePivotDeg s i) P ∧ P.coeff (wirePivotDeg s i)=1 := by
    have one0 : (1:ℝ[X]).coeff 0=1 := by simp
    have x1 : (X:ℝ[X]).coeff 1=1 := by simp
    have sq : S_poly.coeff 2=1 := by simp [S_poly]
    have qq : Q_poly.coeff 4=1 := by simp [Q_poly]
    cases s <;> fin_cases i <;> first
      | exact ⟨1,rfl,hasCap_one,one0⟩
      | exact ⟨X,rfl,hasCap_X,x1⟩
      | exact ⟨S_poly,rfl,hasCap_S,sq⟩
      | exact ⟨Q_poly,rfl,hasCap_Q,qq⟩
      | exact ⟨H_drop p,rfl,hasCap_H p,coeff_H_8 p⟩
      | exact ⟨T_drop p,rfl,hasCap_T p,coeff_T_12 p⟩
      | exact ⟨M,rfl,hM,hm⟩
      | exact ⟨Y,rfl,hY,hy⟩
  have entry (i:Fin 8) : H i (shapePiv8 s i)=1 ∧
      ∀ j:Fin 8, i < j → H i (shapePiv8 s j)=0 := by
    obtain ⟨P,r,hc,hp⟩:=terms i
    have hc32:=hasCap_mono ((wirePolyBasis35_triangular s 0).2.1 i) hc
    have heq : H i=polyToE32 (P.comp (X+C (-t))) := by
      change shiftVec32 (-t) (G i)=_
      rw [r,shiftVec32_poly _ hc32]
    rw [heq]
    exact ⟨shiftPoly_monicTop hc hp (-t),fun j h =>
      (shiftPoly_cap hc (-t)) _ ((wirePolyBasis35_triangular s 0).1 h)⟩
  rw [he]
  apply pivotBlock8_det_ne_of_basis _ ⟨_,hFr,rfl⟩ hfix
  have ht:(pivotEvalBasis8 (shapePiv8 s) H).IsUpperTriangular:=by
    intro i j hij;exact (entry j).2 i hij
  rw [Matrix.det_of_isUpperTriangular ht]
  change (∏ i:Fin 8,H i (shapePiv8 s i))≠0
  have hone:(∏ i:Fin 8,H i (shapePiv8 s i))=1:=by
    apply Finset.prod_eq_one
    intro i _
    exact (entry i).1
  rw [hone]
  exact one_ne_zero

/-- Every guarded original A compactified half-chart point, including
its boundary, is absent from both competing closed histories. -/
theorem aHalfForward_exclusive (w:ACompleteCoordComponents) (hg:aActualHalfGuard w) :
    aHalfForward w∉OmegaB ∧ aHalfForward w∉OmegaC := by
  rcases w with ⟨t,z,f,m,τ,k⟩
  dsimp [aActualHalfGuard] at hg
  let p:=prefixCoords z
  let u:=aChartLift z f
  let v:=acChartLower5 u m
  let K:=acChartLower5 u (![k 0,k 1,k 2,k 3,0]:Fin 5→ℝ)
  let P:=aHalfProj u v K τ
  have h0:u 0=0:=rfl
  have hp:centeredPrefixOfNorm u=p:=aChartLift_prefix z f hg.1
  have hD:(centeredPrefixOfNorm u).D0_drop≠0:=by rw [hp];exact hg.1
  have hω:(centeredPrefixOfNorm u).h+u 10-(centeredPrefixOfNorm u).d0≠0:=by rw [hp];exact hg.2.1
  have hDab:(centeredPrefixOfNorm u).D_guard (u 10) (u 9)≠0:=by rw [hp];exact hg.2.2.1
  have hG:P∈Gr8:=(aHalfProj_span u v K τ).1
  have hB:P∉OmegaB:=by
    intro h
    obtain ⟨Q,hQ,hlim⟩:=mem_closure_iff_seq_limit.mp h
    choose n hn using fun i=>actualSpaces_subset_range_normProj25 .product20 (hQ i)
    exact centered_A_half_no_higher u v K τ h0 hD hω hDab .product20 (by decide) n
      (hlim.congr fun i=>(hn i).symm)
  have hC:P∉OmegaC:=by
    intro h
    obtain ⟨Q,hQ,hlim⟩:=mem_closure_iff_seq_limit.mp h
    choose n hn using fun i=>actualSpaces_subset_range_normProj25 .product24 (hQ i)
    exact centered_A_half_no_higher u v K τ h0 hD hω hDab .product24 (by decide) n
      (hlim.congr fun i=>(hn i).symm)
  have hsplit:aHalfForward (t,z,f,m,τ,k)=affineSpaceProj (-t) P:=by
    unfold aHalfForward P
    rw [aChartLift_centered_forward z f m τ k hg.1]
  obtain ⟨hM,hm⟩:=aChartFifth_top z f
  obtain ⟨hY,hy⟩:=aChartY_top z f m τ k
  have hdp:(pivotBlock8 (shapePiv8 .square16) (affineSpaceProj (-t) P)).det≠0:=by
    rw [←show acCenteredProj p (aChartFifth z f) (aChartY z f m τ k)=P from aChartLift_centered_forward z f m τ k hg.1]
    exact acShiftedFrame_pivot_nonzero .square16 t p _ _ hg.1 (by decide) (by decide) hM hm hY hy
  rw [hsplit]
  constructor
  · intro h
    have hh:=affineSpaceProj_OmegaB t (shapePiv8 .square16) h (affineSpaceProj_Gr8 _ hG) hdp
    have hinv:affineSpaceProj t (affineSpaceProj (-t) P)=P:=by simpa only [neg_neg] using affineSpaceProj_inverse (-t) hG
    rw [hinv] at hh
    exact hB hh
  · intro h
    have hh:=affineSpaceProj_OmegaC t (shapePiv8 .square16) h (affineSpaceProj_Gr8 _ hG) hdp
    have hinv:affineSpaceProj t (affineSpaceProj (-t) P)=P:=by simpa only [neg_neg] using affineSpaceProj_inverse (-t) hG
    rw [hinv] at hh
    exact hC hh

/-- Actual compact union near the A free boundary is the original A half-image;
no competing family can supply the other half. -/
theorem actualA_union_free_half (u0:Fin 25→ℝ) (v:Fin 5→ℝ)
    (hω:(bCenteredPrefix u0).h+aShiftA u0-(bCenteredPrefix u0).d0≠0)
    (hD:(bCenteredPrefix u0).D_guard (aShiftA u0) (aShiftB u0)≠0)
    (hD0:(bCenteredPrefix u0).D0_drop≠0)
    (hχ:2*(bCenteredPrefix u0).chi≠(bCenteredPrefix u0).h*(bCenteredPrefix u0).B) :
    let e:=aHalfProj u0 v (aEdgeK u0) 0
    let x0:=aHalfCoordCenter u0 v
    ∃ r>0,∃ δ>0,
      let H:=closedBall x0 r∩{w|0≤w.2.2.2.2.1}
      OmegaUnion∩ball e δ=(aHalfForward '' H)∩ball e δ ∧
      Nonempty (H ≃ₜ (aHalfForward '' H)) := by
  intro e x0
  obtain ⟨r,hr,δ,hδ,hg,hImage,hHomeo⟩:=aActualGuardedRelativeHalfImage u0 v hω hD hD0 hχ
  let H:=closedBall x0 r∩{w:ACompleteCoordComponents|0≤w.2.2.2.2.1}
  have he:e∈OmegaA∩ball e δ:=⟨aHalfProj_boundary_mem_OmegaA _ _ _,mem_ball_self hδ⟩
  rw [hImage] at he
  obtain ⟨w,hw,heq⟩:=he.1
  have hex:=aHalfForward_exclusive w (hg hw)
  rw [heq] at hex
  have hclosed:IsClosed (OmegaB∪OmegaC):=isClosed_closure.union isClosed_closure
  have hne:e∈(OmegaB∪OmegaC)ᶜ:=by intro h;rcases h with h|h;exact hex.1 h;exact hex.2 h
  obtain ⟨ε,hε,hsub⟩:=Metric.mem_nhds_iff.mp (hclosed.isOpen_compl.mem_nhds hne)
  let d:=min δ ε
  have hd:0<d:=lt_min hδ hε
  refine ⟨r,hr,d,hd,?_,hHomeo⟩
  ext P
  have hdδ:ball e d⊆ball e δ:=ball_subset_ball (min_le_left _ _)
  have hdε:ball e d⊆ball e ε:=ball_subset_ball (min_le_right _ _)
  constructor
  · rintro ⟨hP,hb⟩
    have ha:P∈OmegaA:=by
      rcases hP with (ha|hb')|hc
      · exact ha
      · exact False.elim (hsub (hdε hb) (Or.inl hb'))
      · exact False.elim (hsub (hdε hb) (Or.inr hc))
    have hh: P∈OmegaA∩ball e δ:=⟨ha,hdδ hb⟩
    rw [hImage] at hh
    exact ⟨hh.1,hb⟩
  · rintro ⟨hP,hb⟩
    have hh:P∈(aHalfForward '' H)∩ball e δ:=⟨hP,hdδ hb⟩
    rw [←hImage] at hh
    exact ⟨Or.inl (Or.inl hh.1),hb⟩

/-- The original C ordinary boundary likewise excludes both lower histories. -/
theorem actualC_union_free_half (u0:Fin 25→ℝ) (v:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ)
    (hD:(bCenteredPrefix u0).D0_drop≠0)
    (hχ:2*(bCenteredPrefix u0).chi≠(bCenteredPrefix u0).h*(bCenteredPrefix u0).B)
    (hK:K_drop (bCenteredPrefix u0) (cHalfW u0 b)≠0) :
    let e:=cHalfProj u0 v cEdgeK a b 0
    let x0:=cHalfCoordCenter u0 v a b
    ∃ r>0,∃ δ>0,
      let H:=closedBall x0 r∩{w|0≤w.2.2.2.1}
      OmegaUnion∩ball e δ=(cHalfForward '' H)∩ball e δ ∧
      Nonempty (H ≃ₜ (cHalfForward '' H)) := by
  intro e x0
  obtain ⟨r,hr,δ,hδ,hg,hImage,hHomeo⟩:=cActualGuardedRelativeHalfImage u0 v a b hD hχ hK
  let H:=closedBall x0 r∩{w:CCompleteCoordComponents|0≤w.2.2.2.1}
  obtain ⟨he,hDrop,hA,hB⟩:=cHalfBoundary_exclusive u0 v cEdgeK a b
  have hclosed:IsClosed (OmegaA∪OmegaB):=isClosed_closure.union isClosed_closure
  have hne:e∈(OmegaA∪OmegaB)ᶜ:=by intro h;rcases h with h|h;exact hA h;exact hB h
  obtain ⟨ε,hε,hsub⟩:=Metric.mem_nhds_iff.mp (hclosed.isOpen_compl.mem_nhds hne)
  let d:=min δ ε
  have hd:0<d:=lt_min hδ hε
  refine ⟨r,hr,d,hd,?_,hHomeo⟩
  ext P
  have hdδ:ball e d⊆ball e δ:=ball_subset_ball (min_le_left _ _)
  have hdε:ball e d⊆ball e ε:=ball_subset_ball (min_le_right _ _)
  constructor
  · rintro ⟨hP,hb⟩
    have hc:P∈OmegaC:=by
      rcases hP with (ha|hb')|hc
      · exact False.elim (hsub (hdε hb) (Or.inl ha))
      · exact False.elim (hsub (hdε hb) (Or.inr hb'))
      · exact hc
    have hh:P∈OmegaC∩ball e δ:=⟨hc,hdδ hb⟩
    rw [hImage] at hh
    exact ⟨hh.1,hb⟩
  · rintro ⟨hP,hb⟩
    have hh:P∈(cHalfForward '' H)∩ball e δ:=⟨hP,hdδ hb⟩
    rw [←hImage] at hh
    exact ⟨Or.inr hh.1,hb⟩

#print axioms actualA_union_free_half
#print axioms actualC_union_free_half
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source ACOpenGuardPolynomial
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
noncomputable section
set_option maxHeartbeats 600000

/-- One exact polynomial product of all original actual relative A edge
guards, evaluated in the genuine centered coordinate system, not raw u0=0. -/
def aOpenGuardProduct {R:Type*} [CommRing R] [Algebra ℚ R] (u:Fin 25→R) : R :=
  let t:=algebraMap ℚ R (-1/4)*u 0
  let h:=u 1-12*t^2
  let B:=2*u 1*t+u 2-16*t^3
  let χ:= -20*u 1*t^3-6*u 2*t^2+u 3+96*t^5
  let δ:=u 5-6*t^2
  let ε:=u 4+2*u 5*t-8*t^3
  let a:=u 10-6*t^2
  let b:=u 9+2*u 10*t-8*t^3
  (χ-h*ε-B*δ+2*δ*ε)*(2*χ-h*B)*(a-δ)*(χ-h*b-B*a+2*a*b)

/-- Original C open guard product: D0, chi condition, and first nonzero K
coordinate of actual terminal multiplier W, specialized to the unchanged
raw slots 17..19. All are real polynomial functions of the raw gate slots. -/
def cOpenGuardProduct {R:Type*} [CommRing R] [Algebra ℚ R] (u:Fin 25→R) : R :=
  let t:=algebraMap ℚ R (-1/4)*u 0
  let h:=u 1-12*t^2
  let B:=2*u 1*t+u 2-16*t^3
  let χ:= -20*u 1*t^3-6*u 2*t^2+u 3+96*t^5
  let δ:=u 5-6*t^2
  let ε:=u 4+2*u 5*t-8*t^3
  let L0:=u 4*t+u 5*t^2-3*t^4
  let H4:= -5*u 1*t^2+u 2*t+30*t^4
  let H2:= -25*u 1*t^4-14*u 2*t^3+3*u 3*t+100*t^6
  let R4:=H4+u 8
  let R2:=H2+u 7-6*u 8*t^2
  let T8:=R4+δ*h+L0
  let t6:=R2+δ*R4+ε*B+L0*h-T8*h
  let wQ:=H4+u 19
  let wS:=H2+u 18-6*u 19*t^2
  let K0:=B*ε-t6-h^2*δ+(δ-h)*wQ+wS
  (χ-h*ε-B*δ+2*δ*ε)*(2*χ-h*B)*K0

theorem aOpenGuardProduct_eval {R S:Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (f:R→ₐ[ℚ] S) (u:Fin 25→R) :
    f (aOpenGuardProduct u)=aOpenGuardProduct (f ∘ u) := by
  simp [aOpenGuardProduct,map_ofNat]
theorem cOpenGuardProduct_eval {R S:Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (f:R→ₐ[ℚ] S) (u:Fin 25→R) :
    f (cOpenGuardProduct u)=cOpenGuardProduct (f ∘ u) := by
  simp [cOpenGuardProduct,map_ofNat]

theorem aOpenGuardProduct_generic (u:Fin 25→ℝ) (hi:AlgebraicIndependent ℚ u) :
    aOpenGuardProduct u≠0 := by
  let f:=aOpenGuardProduct (MvPolynomial.X : Fin 25→MvPolynomial (Fin 25) ℚ)
  have hf:f≠0 := by
    intro hz
    let w:Fin 25→ℚ:=fun i=>if i=3 ∨ i=10 then 1 else 0
    have h:=congrArg (MvPolynomial.aeval w) hz
    rw [map_zero] at h
    unfold f at h
    rw [aOpenGuardProduct_eval] at h
    have he : (MvPolynomial.aeval w : MvPolynomial (Fin 25) ℚ→ₐ[ℚ] ℚ) ∘ MvPolynomial.X=w :=
      funext fun i=>MvPolynomial.aeval_X _ _
    rw [he] at h
    norm_num [aOpenGuardProduct,w] at h
  have hg:aOpenGuardProduct u≠0 := by
    intro hz
    have he : (MvPolynomial.aeval u : MvPolynomial (Fin 25) ℚ→ₐ[ℚ] ℝ) ∘ MvPolynomial.X=u :=
      funext fun i=>MvPolynomial.aeval_X _ _
    have h : MvPolynomial.aeval u f=0 := by unfold f; rw [aOpenGuardProduct_eval,he,hz]
    exact hf ((algebraicIndependent_iff_injective_aeval.mp hi) (h.trans (map_zero _).symm))
  exact hg

theorem cOpenGuardProduct_generic (u:Fin 25→ℝ) (hi:AlgebraicIndependent ℚ u) :
    cOpenGuardProduct u≠0 := by
  let f:=cOpenGuardProduct (MvPolynomial.X : Fin 25→MvPolynomial (Fin 25) ℚ)
  have hf:f≠0 := by
    intro hz
    let w:Fin 25→ℚ:=fun i=>if i=3 ∨ i=18 then 1 else 0
    have h:=congrArg (MvPolynomial.aeval w) hz
    rw [map_zero] at h
    unfold f at h
    rw [cOpenGuardProduct_eval] at h
    have he : (MvPolynomial.aeval w : MvPolynomial (Fin 25) ℚ→ₐ[ℚ] ℚ) ∘ MvPolynomial.X=w :=
      funext fun i=>MvPolynomial.aeval_X _ _
    rw [he] at h
    norm_num [cOpenGuardProduct,w] at h
  have hg:cOpenGuardProduct u≠0 := by
    intro hz
    have he : (MvPolynomial.aeval u : MvPolynomial (Fin 25) ℚ→ₐ[ℚ] ℝ) ∘ MvPolynomial.X=u :=
      funext fun i=>MvPolynomial.aeval_X _ _
    have h : MvPolynomial.aeval u f=0 := by unfold f; rw [cOpenGuardProduct_eval,he,hz]
    exact hf ((algebraicIndependent_iff_injective_aeval.mp hi) (h.trans (map_zero _).symm))
  exact hg

#print axioms aOpenGuardProduct_generic
#print axioms cOpenGuardProduct_generic
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source ActualCGenericPathEntry
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial
noncomputable section
set_option maxHeartbeats 600000

def cRawMean (u:Fin 25→ℝ) : Fin 4→ℝ :=
  fun i=>(u (9+i.castLE (by decide : 4≤25))+u (13+i.castLE (by decide : 4≤25)))/2
def cRawDiff (u:Fin 25→ℝ) : Fin 4→ℝ :=
  fun i=>(u (9+i.castLE (by decide : 4≤25))-u (13+i.castLE (by decide : 4≤25)))/2
def cRawDiffCoords (u:Fin 25→ℝ) (sgn:ℝ) : CEdgeCoords :=
  let n:=fun i=>sgn*cRawDiff u i
  (n 3,n 2,n 1-(centeredPrefixOfNorm u).delta*n 2,
    n 0-(centeredPrefixOfNorm u).eps*n 2)

def cRawFinalA (u:Fin 25→ℝ) : Fin 5→ℝ := ![u 20,u 21,u 22,u 23,u 24]
def cRawFinalB (u:Fin 25→ℝ) : Fin 3→ℝ := ![u 17,u 18,u 19]

def cRawSwap (u:Fin 25→ℝ):Fin 25→ℝ :=
  ![u 0,u 1,u 2,u 3,u 4,u 5,u 6,u 7,u 8,
    u 13,u 14,u 15,u 16,u 9,u 10,u 11,u 12,
    u 17,u 18,u 19,u 20,u 21,u 22,u 23,u 24]

theorem cRawDiffCoeffs_exact (u:Fin 25→ℝ) (sgn:ℝ):
    cEdgeNormCoeffs (centeredPrefixOfNorm u) (cRawDiffCoords u sgn)=sgn • cRawDiff u := by
  funext i
  fin_cases i <;> simp [cEdgeNormCoeffs,cRawDiffCoords]

theorem cRawEdgeNorm_plus (u:Fin 25→ℝ):
    cEdgeNorm u (cRawMean u) (cRawFinalB u) (cRawDiffCoords u 1) (cRawFinalA u)=u := by
  simp only [cEdgeNorm,cRawDiffCoeffs_exact,one_smul]
  funext i
  fin_cases i <;> simp [cRawMean,cRawDiff,cRawFinalA,cRawFinalB] <;> ring

theorem cRawEdgeNorm_minus (u:Fin 25→ℝ):
    cEdgeNorm u (cRawMean u) (cRawFinalB u) (cRawDiffCoords u (-1)) (cRawFinalA u)=cRawSwap u := by
  simp only [cEdgeNorm,cRawDiffCoeffs_exact,neg_smul,one_smul]
  funext i
  fin_cases i <;> simp [cRawSwap,cRawMean,cRawDiff,cRawFinalA,cRawFinalB] <;> ring

/-- The 24-degree product swaps its two identical-prefix factors, and the final
32-degree product depends on the unchanged 24-degree result. No coefficient
expansion of the full physical projector is necessary. -/
theorem cRawSwap_polyBasis (u:Fin 25→ℝ):
    normPolyBasis25 .product24 (cRawSwap u)=normPolyBasis25 .product24 u := by
  let kp : Fin 4→ℝ := fun i=>cRawDiff u i-(if i=0 then 1 else 0)
  let km : Fin 4→ℝ := fun i=> -cRawDiff u i-(if i=0 then 1 else 0)
  let aa : Fin 5→ℝ := fun i=>cRawFinalA u i-(if i=1 then 1 else 0)
  have hp:cNcoeff kp 1=cRawDiff u:=by
    funext i
    simp [cNcoeff,kp]
  have hm:cNcoeff km 1= -cRawDiff u:=by
    funext i
    simp [cNcoeff,km]
  have ep:cHalfNorm u (cRawMean u) kp aa (cRawFinalB u) 1=u:=by
    unfold cHalfNorm
    rw [hp]
    funext i
    fin_cases i <;> simp [cRawMean,cRawDiff,aa,cRawFinalA,cRawFinalB] <;> ring
  have em:cHalfNorm u (cRawMean u) km aa (cRawFinalB u) 1=cRawSwap u:=by
    unfold cHalfNorm
    rw [hm]
    funext i
    fin_cases i <;> simp [cRawSwap,cRawMean,cRawDiff,aa,cRawFinalA,cRawFinalB] <;> ring
  have h5 : normPolyBasis25 .product24 (cHalfNorm u (cRawMean u) km aa (cRawFinalB u) 1) 6 =
      normPolyBasis25 .product24 (cHalfNorm u (cRawMean u) kp aa (cRawFinalB u) 1) 6 := by
    rw [cHalfNorm_fifth,cHalfNorm_fifth,hm,hp,←sub_eq_add_neg,sub_neg_eq_add,mul_comm]
  have hP : cHalfP u (cRawMean u) km 1=cHalfP u (cRawMean u) kp 1 := by
    rw [cHalfP_mod_actual u (cRawMean u) km aa (cRawFinalB u) (by norm_num),
        cHalfP_mod_actual u (cRawMean u) kp aa (cRawFinalB u) (by norm_num),h5]
  have h6 : normPolyBasis25 .product24 (cHalfNorm u (cRawMean u) km aa (cRawFinalB u) 1) 7 =
      normPolyBasis25 .product24 (cHalfNorm u (cRawMean u) kp aa (cRawFinalB u) 1) 7 := by
    rw [cHalfNorm_last u (cRawMean u) km aa (cRawFinalB u) (by norm_num),
        cHalfNorm_last u (cRawMean u) kp aa (cRawFinalB u) (by norm_num)]
    unfold cHalfZ
    rw [hP]
  funext i
  by_cases h:i.val<6
  · exact (congrArg (fun w=>normPolyBasis25 .product24 w i) em).symm.trans
      (cHalfNorm_first6 u (cRawMean u) km aa (cRawFinalB u) 1 i h)
  · have hi:i=6∨i=7:=by
      have hlt:=i.isLt
      rcases (show i.val=6∨i.val=7 by omega) with h'|h'
      · exact Or.inl (Fin.ext h')
      · exact Or.inr (Fin.ext h')
    rcases hi with rfl|rfl
    · exact ((congrArg (fun w=>normPolyBasis25 .product24 w 6) em).symm.trans h5).trans
        (congrArg (fun w=>normPolyBasis25 .product24 w 6) ep)
    · exact ((congrArg (fun w=>normPolyBasis25 .product24 w 7) em).symm.trans h6).trans
        (congrArg (fun w=>normPolyBasis25 .product24 w 7) ep)

theorem cRawSwap_proj (u:Fin 25→ℝ):normProj25 .product24 (cRawSwap u)=normProj25 .product24 u := by
  have he:normBasis25 .product24 (cRawSwap u)=normBasis25 .product24 u:=by
    funext i
    exact congrArg polyToE32 (congrFun (cRawSwap_polyBasis u) i)
  unfold normProj25
  rw [he]

theorem cRawDiffProj (u:Fin 25→ℝ) (sgn:ℝ) (hs:sgn=1∨sgn= -1) :
    cEdgeProj u (cRawMean u) (cRawFinalB u) (cRawDiffCoords u sgn,cRawFinalA u)=
      normProj25 .product24 u := by
  unfold cEdgeProj
  rcases hs with rfl|rfl
  · rw [cRawEdgeNorm_plus]
  · rw [cRawEdgeNorm_minus,cRawSwap_proj]

theorem cRawD0_generic (u:Fin 25→ℝ) (hi:AlgebraicIndependent ℚ u) :
    (centeredPrefixOfNorm u).D0_drop≠0 := by
  let f : MvPolynomial (Fin 25) ℚ := MvPolynomial.X 3-
    MvPolynomial.X 1*MvPolynomial.X 4-MvPolynomial.X 2*MvPolynomial.X 5+
    2*MvPolynomial.X 5*MvPolynomial.X 4
  have hf:f≠0 := by
    intro hz
    have he:=congrArg (MvPolynomial.aeval (fun i:Fin 25=>if i=3 then (1:ℚ) else 0)) hz
    norm_num [f] at he
  intro hz
  have he : MvPolynomial.aeval u f=0 := by
    simp only [f,map_add,map_mul,map_sub,MvPolynomial.aeval_X,map_ofNat]
    unfold centeredPrefixOfNorm PrefixParams.D0_drop PrefixParams.D_guard PrefixParams.delta PrefixParams.eps at hz
    linear_combination hz
  exact hf ((algebraicIndependent_iff_injective_aeval.mp hi) (he.trans (map_zero _).symm))

theorem cGenericActualInRetainedFiber (u:Fin 25→ℝ) (hi:AlgebraicIndependent ℚ u) :
    normProj25 .product24 u∈cActualRetainedFiber u (cRawMean u) (cRawFinalB u) := by
  let p:=centeredPrefixOfNorm u
  have hD:p.D0_drop≠0:=cRawD0_generic u hi
  have hne:u 12≠u 16:=(hi.injective).ne (by decide)
  let sgn:ℝ:=if u 16<u 12 then 1 else -1
  have hs:sgn=1∨sgn= -1:=by unfold sgn;split_ifs <;> simp
  have hsn:sgn≠0:=by rcases hs with h|h <;> rw [h] <;> norm_num
  let z:=cRawDiffCoords u sgn
  have hj:0<z.1:=by
    change 0<sgn*((u 12-u 16)/2)
    unfold sgn
    split_ifs with h
    · linarith only [h]
    · have hh:u 12<u 16:=lt_of_le_of_ne (le_of_not_gt h) hne
      linarith only [hh]
  have hclr:=cCoord1_cleared p hD
  dsimp only at hclr
  rw [cActualB0_formula] at hclr
  have hguard:cGuard1 p z.1 z.2.2.1≠0:=by
    intro hz
    have hnum : sgn*cRawGuardNum u=0 := by
      unfold cGuard1 at hz
      unfold z cRawDiffCoords cRawDiff at hz
      dsimp only at hz
      -- Multiplying the exact guard by the determinant clears its sole denominator.
      have hmul := congrArg (fun r:ℝ=>2*(-p.D0_drop)*r) hz
      unfold cRawGuardNum
      simp only [mul_zero] at hmul
      rw [cActualB0_formula] at hmul
      -- Rewrite the original centered prefix into its literal register coefficients.
      dsimp [p,centeredPrefixOfNorm,centeredT8,PrefixParams.delta,PrefixParams.eps,
        PrefixParams.D0_drop,PrefixParams.D_guard] at hclr hmul ⊢
      linear_combination hmul - 2*(sgn*((u 12-u 16)/2))*hclr
    exact (mul_ne_zero hsn (cRawGuardNum_generic u hi)) hnum
  refine ⟨(z,cRawFinalA u),⟨⟨hj,Or.inl hguard⟩,Set.mem_univ _⟩,?_⟩
  exact cRawDiffProj u sgn hs

theorem cGenericActualZeroPath (u:Fin 25→ℝ) {p:E32}
    (hi:AlgebraicIndependent ℚ p) (hfix:matVec33 (normProj25 .product24 u) p=p) :
    JoinedIn (OmegaUnion \ Gr8Pi31) (normProj25 .product24 u)
      (cHalfProj u (cRawMean u) cEdgeK (cRawFinalA u) (cRawFinalB u) 0) :=
  actualCPath_offDrop u (cRawMean u) (cRawFinalA u) (cRawFinalB u)
    (cGenericActualInRetainedFiber u (norm_params_independent_of_fix .product24 u hi hfix))

#print axioms cRawDiffProj
#print axioms cRawD0_generic
#print axioms cGenericActualZeroPath
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

-- Source ActualACOpenGuards
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Matrix
noncomputable section
set_option maxHeartbeats 600000

/-- Exact generic A edge guards, including arbitrary free center. -/
theorem actualA_open_guards (u:Fin 25→ℝ) (hi:AlgebraicIndependent ℚ u) :
    let p:=bCenteredPrefix u
    p.D0_drop≠0 ∧ 2*p.chi≠p.h*p.B ∧
      p.h+aShiftA u-p.d0≠0 ∧ p.D_guard (aShiftA u) (aShiftB u)≠0 := by
  have hg:=aOpenGuardProduct_generic u hi
  intro p
  have he:aOpenGuardProduct u=p.D0_drop*(2*p.chi-p.h*p.B)*(p.h+aShiftA u-p.d0)*p.D_guard (aShiftA u) (aShiftB u) := by
    unfold aOpenGuardProduct p
    simp [bCenteredPrefix,PrefixParams.D0_drop,PrefixParams.D_guard,PrefixParams.delta,PrefixParams.eps,
      bCenteredH,bCenteredB,bCenteredChi,bCenterDelta,bCenterEps,aShiftA,aShiftB,bCenter]
    ring
  rw [he] at hg
  repeat rw [mul_ne_zero_iff] at hg
  exact ⟨hg.1.1.1,sub_ne_zero.mp hg.1.1.2,hg.1.2,hg.2⟩

/-- The same polynomial witness method yields the literal C edge open guards. -/
theorem actualC_open_guards (u:Fin 25→ℝ) (hi:AlgebraicIndependent ℚ u) :
    let p:=bCenteredPrefix u
    p.D0_drop≠0 ∧ 2*p.chi≠p.h*p.B ∧ K_drop p (cHalfW u (cRawFinalB u))≠0 := by
  have hg:=cOpenGuardProduct_generic u hi
  intro p
  have he:cOpenGuardProduct u=p.D0_drop*(2*p.chi-p.h*p.B)*(K_drop p (cHalfW u (cRawFinalB u)) 0) := by
    let b:=cRawFinalB u
    let w:Fin 3→ℝ:=![bCenteredH4 u+b 2,bCenteredH2 u+b 1-6*b 2*bCenter u^2,
      bCenteredH1 u+b 0+2*b 1*bCenter u-8*b 2*bCenter u^3]
    have hK:K_drop p (cHalfW u b)=B0_cEdge p+(J_mat p p.delta p.eps)*ᵥw:=
      K_affine_exact p w
    change cOpenGuardProduct u=p.D0_drop*(2*p.chi-p.h*p.B)*(K_drop p (cHalfW u b) 0)
    rw [hK]
    rw [cActualB0_formula]
    unfold cOpenGuardProduct p w b
    simp [bCenteredPrefix,PrefixParams.D0_drop,PrefixParams.D_guard,PrefixParams.delta,PrefixParams.eps,
      bCenteredH,bCenteredB,bCenteredChi,bCenterDelta,bCenterEps,bCenterL0,bCenterR4,bCenterR2,bCenterT8,
      bCenteredH4,bCenteredH2,bCenter,cRawFinalB,J_mat]
    ring
  rw [he] at hg
  repeat rw [mul_ne_zero_iff] at hg
  exact ⟨hg.1.1,sub_ne_zero.mp hg.1.2,fun hz=>hg.2 (congrFun hz 0)⟩

#print axioms actualA_open_guards
#print axioms actualC_open_guards
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5

-- Source CTrueCenteredFiberGuardPolynomial
section PhysicalPart6
@[expose] public section
namespace MultiplicationBudget.DropUnion
noncomputable section
set_option maxHeartbeats 600000

/-- C retained terminal-difference first guard numerator in the original
true centered basis (arbitrary free center), multiplied by 2 and the
original determinant D. At t=0 this is the former centered numerator;
no new genericity assumption. -/
def cTrueCenteredGuardNum {R:Type*} [CommRing R] [Algebra ℚ R] (u:Fin 25→R) : R :=
  let t:=algebraMap ℚ R (-1/4)*u 0
  let h:=u 1-12*t^2
  let B:=2*u 1*t+u 2-16*t^3
  let χ:= -20*u 1*t^3-6*u 2*t^2+u 3+96*t^5
  let δ:=u 5-6*t^2
  let ε:=u 4+2*u 5*t-8*t^3
  let L0:=u 4*t+u 5*t^2-3*t^4
  let H4:= -5*u 1*t^2+u 2*t+30*t^4
  let H2:= -25*u 1*t^4-14*u 2*t^3+3*u 3*t+100*t^6
  let H1:= -14*u 1*t^5-11*u 2*t^4+3*u 3*t^2+48*t^7
  let R4:=H4+u 8
  let R2:=H2+u 7-6*u 8*t^2
  let R1:=H1+u 6+2*u 7*t-8*u 8*t^3
  let T8:=R4+δ*h+L0
  let t6:=R2+δ*R4+ε*B+L0*h-T8*h
  let t5:=R1+ε*R4+δ*χ+L0*B-T8*B
  let t3:=δ*R1+ε*R2+L0*χ-T8*χ
  let a:=2*δ-h; let b:=2*ε-B; let c:=-χ+2*δ*ε
  let D:=c-ε*a-δ*b
  let V0:=B*ε-t6-h^2*δ
  let V1:=χ*δ-t5-h*δ*B
  let V2:=-t3-h*δ*χ
  let j:=u 12-u 16
  let q:=u 11-u 15+j*H4
  let l:=u 10-u 14-6*(u 11-u 15)*t^2+j*H2-δ*q
  D*l+j*(D*V0-a*(V2-ε*V0-δ*V1))

theorem cTrueCenteredGuardNum_eval {R S:Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (f:R→ₐ[ℚ] S) (u:Fin 25→R) :
    f (cTrueCenteredGuardNum u)=cTrueCenteredGuardNum (f ∘ u) := by
  simp [cTrueCenteredGuardNum,map_ofNat]

theorem cTrueCenteredGuardNum_generic (u:Fin 25→ℝ) (hi:AlgebraicIndependent ℚ u) :
    cTrueCenteredGuardNum u≠0 := by
  let f:=cTrueCenteredGuardNum (MvPolynomial.X : Fin 25→MvPolynomial (Fin 25) ℚ)
  have hf:f≠0:=by
    intro hz
    let w:Fin 25→ℚ:=fun i=>if i=3 ∨ i=10 then 1 else 0
    have h:=congrArg (MvPolynomial.aeval w) hz
    rw [map_zero] at h
    unfold f at h
    rw [cTrueCenteredGuardNum_eval] at h
    have he:(MvPolynomial.aeval w : MvPolynomial (Fin 25) ℚ→ₐ[ℚ] ℚ) ∘ MvPolynomial.X=w:=
      funext fun i=>MvPolynomial.aeval_X _ _
    rw [he] at h
    norm_num [cTrueCenteredGuardNum,w] at h
  intro hz
  have he:(MvPolynomial.aeval u : MvPolynomial (Fin 25) ℚ→ₐ[ℚ] ℝ) ∘ MvPolynomial.X=u:=
    funext fun i=>MvPolynomial.aeval_X _ _
  have h:MvPolynomial.aeval u f=0:=by unfold f;rw [cTrueCenteredGuardNum_eval,he,hz]
  exact hf ((algebraicIndependent_iff_injective_aeval.mp hi) (h.trans (map_zero _).symm))

#print axioms cTrueCenteredGuardNum_generic
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart6
