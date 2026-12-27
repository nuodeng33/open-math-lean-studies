module
public import Ch4Geom.M042
public import Ch4Geom.M022
public import Ch4Geom.M027
public import Ch4Geom.M016
public import Ch4Geom.M039
public import Ch4Geom.M005

-- Source ActualZeroRelocationContinuousPatch
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Metric Topology
noncomputable section


/-- Exact affine-germ-preserving relocation in a genuine chart ball of the actual union. Here the
chart and its fibre trivialization must be constructed from the original
relative chart; the conclusion is an explicit modified physical section,
not existence of a global section from an assumed Euler class. -/
theorem relocate_actual_union_continuous_patch
    (w : FlatActualUnionPoint→E32) (hw : Continuous w)
    (hperp : ∀ P,matVec33 P.val (w P)=0)
    (hD : ∀ P, P.val∈Gr8Pi31→w P=e32)
    (x y : FlatLocal25) {r : ℝ} (hr:0<r) (hxy:‖x-y‖<r/2)
    (P : FlatLocal25→FlatActualUnionPoint) (ψ : FlatActualUnionPoint→FlatLocal25)
    (T : Set FlatActualUnionPoint) (hT : T=P '' closedBall y r) (hclosed:IsClosed T)
    (hψ:ContinuousOn ψ T) (hleft:∀ z∈closedBall y r,ψ (P z)=z)
    (hboundary:∀ R∈frontier T, ‖ψ R-y‖=r)
    (hdrop:∀ R∈T,R.val∉Gr8Pi31)
    (v : FlatLocal25→FlatLocal25) (hv : ContinuousOn v (closedBall y r))
    (hV : ∀ z∈closedBall y r,v z=0↔z=x)
    (decode : FlatLocal25×FlatLocal25→E32)
    (hd : ContinuousOn decode {p | p.1∈closedBall y r})
    (hdp : ∀ z∈closedBall y r,∀ k,matVec33 (P z).val (decode (z,k))=0)
    (hdz : ∀ z∈closedBall y r,∀ k,decode (z,k)=0↔k=0)
    (he : ∀ z∈closedBall y r,decode (z,v z)=w (P z)) :
    ∃ w' : FlatActualUnionPoint→E32, Continuous w' ∧
      (∀ R,matVec33 R.val (w' R)=0) ∧
      (∀ R,R.val∈Gr8Pi31→w' R=e32) ∧
      (∀ R∉T,w' R=w R) ∧
      (∀ R∈T,w' R=0↔R=P y) := by
  classical
  let g := v ∘ flatZeroRelocate x y r
  have hg : ContinuousOn g (closedBall y r) := hv.comp
    (flatZeroRelocate_continuous x y r).continuousOn (flatZeroRelocate_map_ball x y hr hxy)
  have hgb (z : FlatLocal25) (hz:r≤‖z-y‖) : g z=v z := by
    change v (flatZeroRelocate x y r z)=v z
    rw [flatZeroRelocate_boundary x y z hr hz]
  have hgz (z : FlatLocal25) (hz:z∈closedBall y r) : g z=0↔z=y :=
    (hV _ (flatZeroRelocate_map_ball x y hr hxy hz)).trans
      (flatZeroRelocate_unique_preimage x y _ hr hxy)
  have hm : MapsTo ψ T (closedBall y r) := by
    intro R hR
    rw [hT] at hR
    obtain ⟨z,hz,rfl⟩:=hR
    rwa [hleft z hz]
  have hright : ∀ R∈T,P (ψ R)=R := by
    intro R hR
    rw [hT] at hR
    obtain ⟨z,hz,rfl⟩:=hR
    rw [hleft z hz]
  let p : FlatActualUnionPoint→FlatLocal25×FlatLocal25 := fun R=>(ψ R,g (ψ R))
  let u : FlatActualUnionPoint→E32 := decode ∘ p
  have hu : ContinuousOn u T := hd.comp (hψ.prodMk (hg.comp hψ hm)) (fun R hR=>hm hR)
  have hfront : EqOn u w (frontier T) := by
    intro R hR
    have hRT : R∈T := by
      have h := frontier_subset_closure hR
      rwa [hclosed.closure_eq] at h
    change decode (ψ R,g (ψ R))=w R
    rw [hgb _ (hboundary R hR).symm.le,he _ (hm hRT),hright R hRT]
  let w' := T.piecewise u w
  have hw' : Continuous w' := by
    rw [←continuousOn_univ]
    apply ContinuousOn.piecewise
    · intro R hR; exact hfront hR.2
    · rw [hclosed.closure_eq]
      exact hu.mono inter_subset_right
    · exact hw.continuousOn
  refine ⟨w',hw',?_,?_,?_,?_⟩
  · intro R
    by_cases hR:R∈T
    · rw [show w' R=u R from piecewise_eq_of_mem T u w hR]
      change matVec33 R.val (decode (ψ R,g (ψ R)))=0
      exact (congrArg (fun Q:FlatActualUnionPoint =>
        matVec33 Q.val (decode (ψ R,g (ψ R)))) (hright R hR).symm).trans
        (hdp _ (hm hR) _)
    · simpa [w',piecewise_eq_of_notMem T u w hR] using hperp R
  · intro R hR
    have hn:R∉T := fun h=>hdrop R h hR
    rw [show w' R=w R from piecewise_eq_of_notMem T u w hn]
    exact hD R hR
  · intro R hR
    exact piecewise_eq_of_notMem T u w hR
  · intro R hR
    rw [show w' R=u R from piecewise_eq_of_mem T u w hR]
    change decode (ψ R,g (ψ R))=0↔R=P y
    rw [hdz _ (hm hR),hgz _ (hm hR)]
    constructor
    · intro h; rw [←hright R hR,h]
    · rintro rfl
      exact hleft y (by rw [mem_closedBall]; simp [hr.le])

#print axioms relocate_actual_union_continuous_patch
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source BDivisorClosedLimit
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Filter Topology
noncomputable section
set_option maxHeartbeats 500000

def divisorPerturb (p:PrefixParams) (t:ℝ) : PrefixParams := {p with chi:=p.chi+t}
theorem divisorPerturb_zero (p:PrefixParams):divisorPerturb p 0=p:=by
  cases p; simp [divisorPerturb]
theorem divisorPerturb_D0 (p:PrefixParams) (t:ℝ) :
    (divisorPerturb p t).D0_drop=p.D0_drop+t:=by
  unfold divisorPerturb PrefixParams.D0_drop PrefixParams.D_guard PrefixParams.delta PrefixParams.eps
  ring

open StructureCompetition.RealProjection StructureCompetition.SemiGeometry in
theorem divisorFiniteBasis_perturb_continuous (p:PrefixParams) (ρ a s x:ℝ) (l:Fin 3→ℝ)
    (u:Fin 5→ℝ) (w:Fin 4→ℝ) :
    Continuous (fun t:ℝ=>divisorFiniteBasis (divisorPerturb p t) ρ a s x l u w) := by
  have hid:IsPoly (fun t:ℝ=>t):=(PMap.linear (LinearMap.id:ℝ→ₗ[ℝ] ℝ)).scalar
  have hH:IsPolyRows (fun t:ℝ=>H_drop (divisorPerturb p t)):=by
    have h:(fun t:ℝ=>H_drop (divisorPerturb p t))=(fun t=>H_drop p+C t*X^3):=by
      funext t; unfold H_drop divisorPerturb; simp only [map_add];ring
    rw [h]
    exact isPolyRows_add (isPolyRows_const _) (isPolyRows_mul (isPolyRows_C hid) (isPolyRows_const _))
  have hT:IsPolyRows (fun t:ℝ=>T_drop (divisorPerturb p t)):=by
    have h:(fun t:ℝ=>T_drop (divisorPerturb p t))=(fun t=>T_drop p+C t*X^7):=by
      funext t; unfold T_drop divisorPerturb PrefixParams.g PrefixParams.delta PrefixParams.eps
      simp only [map_add];ring
    rw [h]
    exact isPolyRows_add (isPolyRows_const _) (isPolyRows_mul (isPolyRows_C hid) (isPolyRows_const _))
  have hM:IsPolyRows (fun t:ℝ=>genFiniteM (divisorPerturb p t) ρ a s x l):=by
    unfold genFiniteM M_B_poly
    exact isPolyRows_mul (isPolyRows_add (isPolyRows_add hT (isPolyRows_mul (isPolyRows_const _) hH))
      (isPolyRows_const _)) (isPolyRows_add hH (isPolyRows_const _))
  have hU:IsPolyRows (fun t:ℝ=>genSeamU (divisorPerturb p t) u):=by
    unfold genSeamU
    exact isPolyRows_add (isPolyRows_add (isPolyRows_mul (isPolyRows_const _) hT)
      (isPolyRows_mul (isPolyRows_const _) hH)) (isPolyRows_const _)
  have hW:IsPolyRows (fun t:ℝ=>genSeamW (divisorPerturb p t) w):=by
    unfold genSeamW
    exact isPolyRows_add (isPolyRows_mul (isPolyRows_const _) hH) (isPolyRows_const _)
  have hZ:IsPolyRows (fun t:ℝ=>divisorFiniteZ (divisorPerturb p t) ρ a s x l u w):=by
    unfold divisorFiniteZ
    exact isPolyRows_mul (isPolyRows_add hM hU) (isPolyRows_add hT hW)
  apply continuous_pi
  intro i
  apply pmap_continuous
  apply pmap_polyToE32_of_isPolyRows
  fin_cases i
  · exact isPolyRows_const _
  · exact isPolyRows_const _
  · exact isPolyRows_const _
  · exact isPolyRows_const _
  · exact hH
  · exact hT
  · exact hM
  · exact hZ

theorem divisorFiniteProj_perturb_continuous (p:PrefixParams) (ρ a s x:ℝ) (l:Fin 3→ℝ)
    (u:Fin 5→ℝ) (w:Fin 4→ℝ) :
    Continuous (fun t:ℝ=>divisorFiniteProj (divisorPerturb p t) ρ a s x l u w) := by
  let S:Set (Fin 8→E32):=Set.range (fun t:ℝ=>divisorFiniteBasis (divisorPerturb p t) ρ a s x l u w)
  have hi:∀ G∈S,LinearIndependent ℝ G:=fun G ⟨t,ht⟩=>ht ▸ divisorFiniteBasis_independent _ _ _ _ _ _ _ _
  exact (cont_projOfFrame.continuousOn.comp (contOn_gramSchmidt8 hi) (mapsTo_univ _ _)).comp_continuous
    (divisorFiniteBasis_perturb_continuous p ρ a s x l u w) (fun t=>⟨t,rfl⟩)

/-- DROP-B §1: exact polynomial family, including the entire genuine
fourth-gate divisor, belongs to the closure of actual B spaces. No claim
of an open chart at arbitrary divisor parameters is made here. -/
theorem divisorFiniteProj_closure (p:PrefixParams) (ρ a s x:ℝ) (l:Fin 3→ℝ)
    (u:Fin 5→ℝ) (w:Fin 4→ℝ) :
    divisorFiniteProj p ρ a s x l u w∈OmegaB := by
  by_cases hD:p.D0_drop=0
  · have hc:ContinuousAt (fun t:ℝ=>divisorFiniteProj (divisorPerturb p t) ρ a s x l u w) 0:=
      (divisorFiniteProj_perturb_continuous p ρ a s x l u w).continuousAt
    have hfr:∃ᶠ t in 𝓝 (0:ℝ),divisorFiniteProj (divisorPerturb p t) ρ a s x l u w∈ActualSpacesB:=by
      have hnt:(𝓝[≠] (0:ℝ)).NeBot:=inferInstance
      have he:∀ᶠ t in 𝓝[≠] (0:ℝ),divisorFiniteProj (divisorPerturb p t) ρ a s x l u w∈ActualSpacesB:=by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact divisorFiniteProj_actual _ (by rw [divisorPerturb_D0,hD,zero_add];exact ht) _ _ _ _ _ _ _
      exact he.frequently.filter_mono nhdsWithin_le_nhds
    have h:=mem_closure_of_frequently_of_tendsto hfr hc
    change divisorFiniteProj p ρ a s x l u w∈closure ActualSpacesB
    simpa only [divisorPerturb_zero] using h
  · exact subset_closure (divisorFiniteProj_actual p hD ρ a s x l u w)

#print axioms divisorFiniteProj_closure
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source BDivisorClosedPrefixRead
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Filter Topology Matrix
noncomputable section
set_option maxHeartbeats 900000

/-- The real prefix coordinates of the complete literal B polynomial family.
This first proof uses the ordinary true normalization, not a replacement
fifth-factor parametrization. -/
theorem divisorFinite_prefix_off (p:PrefixParams) (hD:p.D0_drop≠0)
    (ρ a s x:ℝ) (l:Fin 3→ℝ) (u:Fin 5→ℝ) (w:Fin 4→ℝ):
    bProjectorCenter (divisorFiniteProj p ρ a s x l u w)=0 ∧
    bProjectorPrefixCoords (divisorFiniteProj p ρ a s x l u w)=![p.h,p.B,p.chi,p.d0,p.f,p.t6,p.t5,p.t3] := by
  let P:=divisorFiniteProj p ρ a s x l u w
  let G:=divisorFiniteBasis p ρ a s x l u w
  let b:=genBPrefix p
  have hfix (i:Fin 8) (hi:i.val<6):
      matVec33 P (normBasis25 .product20 b i)=normBasis25 .product20 b i:=by
    have hm:normBasis25 .product20 b i∈normVecPrefix6 .product20 b:=by
      rw [normVecPrefix6_eq]
      exact Submodule.subset_span ⟨i,hi,rfl⟩
    unfold normVecPrefix6 at hm
    rw [centered_normPrefix_eq _ _ (genBPrefix_centered p),genBPrefix_inverse p hD,
      ←divisorFinite_prefixSpan p ρ a s x l u w] at hm
    rw [←mem_subspaceOfProj_iff]
    have hs:firstBasisSpan8 G 6≤subspaceOfProj P:=by
      unfold firstBasisSpan8
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      change G j∈subspaceOfProj P
      rw [mem_subspaceOfProj_iff]
      exact (divisorFiniteProj_fixes p ρ a s x l u w).2 j
    exact hs hm
  have hP:P∈Gr8:=(divisorFiniteProj_fixes p ρ a s x l u w).1
  have hPiv:(pivotBlock8 (shapePiv8 .product20) P).det≠0:=
    divisorFiniteProj_pivotDet p ρ a s x l u w
  have hdiff:=bBoundary_lower_diff b hP hPiv hfix
  constructor
  · rw [bProjectorCenter_cross P b hdiff,bCentered_shift_zero _ (genBPrefix_centered p)]
  · have he:=bProjectorPrefixCoords_cross P b hdiff
    rw [bCenteredPrefix_zero _ (genBPrefix_centered p),genBPrefix_inverse p hD] at he
    funext j;fin_cases j
    · exact congrArg PrefixParams.h he
    · exact congrArg PrefixParams.B he
    · exact congrArg PrefixParams.chi he
    · exact congrArg PrefixParams.d0 he
    · exact congrArg PrefixParams.f he
    · exact congrArg PrefixParams.t6 he
    · exact congrArg PrefixParams.t5 he
    · exact congrArg PrefixParams.t3 he

/-- Exact prefix readout remains valid on the actual D0=0 family.
Use actual chi+t perturbations and the original projector readout
continuity; no artificial extension of the observed coordinates. -/
theorem divisorFinite_prefix_readout (p:PrefixParams)
    (ρ a s x:ℝ) (l:Fin 3→ℝ) (u:Fin 5→ℝ) (w:Fin 4→ℝ):
    bProjectorCenter (divisorFiniteProj p ρ a s x l u w)=0 ∧
    bProjectorPrefixCoords (divisorFiniteProj p ρ a s x l u w)=![p.h,p.B,p.chi,p.d0,p.f,p.t6,p.t5,p.t3] := by
  by_cases hD:p.D0_drop=0
  · let F:ℝ→Mat33:=fun t=>divisorFiniteProj (divisorPerturb p t) ρ a s x l u w
    have hF:Continuous F:=divisorFiniteProj_perturb_continuous p ρ a s x l u w
    have hF0:F 0=divisorFiniteProj p ρ a s x l u w:=by
      dsimp [F];rw [divisorPerturb_zero]
    have hPiv:(pivotBlock8 (shapePiv8 .product20) (F 0)).det≠0:=by
      rw [hF0];exact divisorFiniteProj_pivotDet p ρ a s x l u w
    have hc:ContinuousAt (fun t=>bProjectorCenter (F t)) 0:=
      (bProjectorCenter_continuousAt hPiv).comp hF.continuousAt
    have hp:ContinuousAt (fun t=>bProjectorPrefixCoords (F t)) 0:=
      (bProjectorPrefixCoords_continuousAt hPiv).comp hF.continuousAt
    let J:ℝ→Fin 8→ℝ:=fun t=>![p.h,p.B,p.chi+t,p.d0,p.f,p.t6,p.t5,p.t3]
    have hJ:Continuous J:=by
      apply continuous_pi;intro i;fin_cases i <;> change Continuous (fun t:ℝ=>J t _) <;> dsimp [J] <;> fun_prop
    have he:∀ᶠ t in 𝓝[≠] (0:ℝ),
        bProjectorCenter (F t)=0 ∧ bProjectorPrefixCoords (F t)=J t:=by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hn:(divisorPerturb p t).D0_drop≠0:=by rw [divisorPerturb_D0,hD,zero_add];exact ht
      exact divisorFinite_prefix_off (divisorPerturb p t) hn ρ a s x l u w
    have hnt:(𝓝[≠] (0:ℝ)).NeBot:=inferInstance
    have htC:Tendsto (fun t=>bProjectorCenter (F t)) (𝓝[≠] (0:ℝ)) (𝓝 (0:ℝ)):=
      (tendsto_const_nhds (x:=0)).congr' (he.mono fun _ h=>h.1.symm)
    have htP:Tendsto (fun t=>bProjectorPrefixCoords (F t)) (𝓝[≠] (0:ℝ)) (𝓝 (J 0)):=
      (hJ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (he.mono fun _ h=>h.2.symm)
    have hc':bProjectorCenter (F 0)=0:=
      tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) htC
    have hp':bProjectorPrefixCoords (F 0)=J 0:=
      tendsto_nhds_unique (hp.tendsto.mono_left nhdsWithin_le_nhds) htP
    rw [hF0] at hc' hp'
    exact ⟨hc',by simpa [J] using hp'⟩
  · exact divisorFinite_prefix_off p hD ρ a s x l u w

#print axioms divisorFinite_prefix_readout
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source BDivisorClosedCanonical
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxHeartbeats 1000000

/-- The exact actual finite polynomial frame's canonical fifth, valid
across D0=0 since only ordinary output pivots are inverted. -/
theorem divisorFinite_original_fifth (p:PrefixParams) (ρ a s x:ℝ) (l:Fin 3→ℝ) (u:Fin 5→ℝ) (w:Fin 4→ℝ) :
    ∃ q∈V_sub p,pivotReadBasis8 (shapePiv8 .product20) (divisorFiniteProj p ρ a s x l u w) 6=
      polyToE32 (genFiniteM p ρ a s x l+q) := by
  let G := divisorFiniteBasis p ρ a s x l u w
  let P := divisorFiniteProj p ρ a s x l u w
  let d := shapePiv8 .product20
  let B := pivotReadBasis8 d P
  have hP := (divisorFiniteProj_fixes p ρ a s x l u w).1
  have hf := (divisorFiniteProj_fixes p ρ a s x l u w).2
  have hd := divisorFiniteProj_pivotDet p ρ a s x l u w
  have hrec := pivotReadBasis8_reconstruct d hP hd (hf 6)
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc] at hrec
  let S := ∑ i : Fin 6,G 6 (d i.castSucc.castSucc) • B i.castSucc.castSucc
  change G 6=S+G 6 (d 6) • B 6+G 6 (d 7) • B 7 at hrec
  have h6 : G 6 (d 6)=1 := (divisorFiniteBasis_triangular p ρ a s x l u w 6).2
  have h7 : G 6 (d 7)=0 := (divisorFiniteBasis_triangular p ρ a s x l u w 6).1 _ (by decide)
  rw [h6,h7,one_smul,zero_smul,add_zero] at hrec
  have he : B 6=G 6-S := by rw [hrec]; abel
  have hS : S∈firstBasisSpan8 B 6 := Submodule.sum_mem _ fun i _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.castSucc.castSucc,i.isLt,rfl⟩)
  have hspan : firstBasisSpan8 G 6=firstBasisSpan8 B 6 := by
    apply pivot_prefix_span_recovered d hP hd
    · exact fun j _=>hf j
    · exact fun j _=>(divisorFiniteBasis_triangular p ρ a s x l u w j).2
    · exact fun j i _ hji=>(divisorFiniteBasis_triangular p ρ a s x l u w j).1 _ ((wirePolyBasis35_triangular .product20 0).1 hji)
  rw [←hspan,divisorFinite_prefixSpan p ρ a s x l u w] at hS
  obtain ⟨r,hr,heq⟩ := hS
  refine ⟨-r,Submodule.neg_mem _ hr,?_⟩
  change B 6=polyToE32 (genFiniteM p ρ a s x l + -r)
  rw [he,←heq,map_add,map_neg]
  rfl

/-- Same actual ordinary pivot operation for the degree-32 column.
Both old-space shifts are explicit; no D0 inverse is used. -/
theorem divisorFinite_original_sixth (p:PrefixParams) (ρ a s x:ℝ) (l:Fin 3→ℝ) (u:Fin 5→ℝ) (w:Fin 4→ℝ) :
    ∃ c:ℝ,∃ q∈V_sub p,pivotReadBasis8 (shapePiv8 .product20) (divisorFiniteProj p ρ a s x l u w) 7=
      polyToE32 (divisorFiniteZ p ρ a s x l u w+C c*genFiniteM p ρ a s x l+q) := by
  let G := divisorFiniteBasis p ρ a s x l u w
  let P := divisorFiniteProj p ρ a s x l u w
  let d := shapePiv8 .product20
  let B := pivotReadBasis8 d P
  have hP := (divisorFiniteProj_fixes p ρ a s x l u w).1
  have hf := (divisorFiniteProj_fixes p ρ a s x l u w).2
  have hd := divisorFiniteProj_pivotDet p ρ a s x l u w
  have hrec := pivotReadBasis8_reconstruct d hP hd (hf 7)
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc] at hrec
  let S := ∑ i:Fin 6,G 7 (d i.castSucc.castSucc) • B i.castSucc.castSucc
  let c := G 7 (d 6)
  change G 7=S+c • B 6+G 7 (d 7) • B 7 at hrec
  have h7 : G 7 (d 7)=1 := (divisorFiniteBasis_triangular p ρ a s x l u w 7).2
  rw [h7,one_smul] at hrec
  have he : B 7=G 7-S-c • B 6 := by rw [hrec]; abel
  have hS : S∈firstBasisSpan8 B 6 := Submodule.sum_mem _ fun i _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.castSucc.castSucc,i.isLt,rfl⟩)
  have hspan : firstBasisSpan8 G 6=firstBasisSpan8 B 6 := by
    apply pivot_prefix_span_recovered d hP hd
    · exact fun j _=>hf j
    · exact fun j _=>(divisorFiniteBasis_triangular p ρ a s x l u w j).2
    · exact fun j i _ hji=>(divisorFiniteBasis_triangular p ρ a s x l u w j).1 _ ((wirePolyBasis35_triangular .product20 0).1 hji)
  rw [←hspan,divisorFinite_prefixSpan p ρ a s x l u w] at hS
  obtain ⟨r,hr,heq⟩ := hS
  obtain ⟨q,hq,hM⟩ := divisorFinite_original_fifth p ρ a s x l u w
  change B 6=polyToE32 (genFiniteM p ρ a s x l+q) at hM
  refine ⟨-c,-r-c • q,Submodule.sub_mem _ (Submodule.neg_mem _ hr) (Submodule.smul_mem _ _ hq),?_⟩
  change B 7=polyToE32 (divisorFiniteZ p ρ a s x l u w+C (-c)*genFiniteM p ρ a s x l+(-r-c • q))
  rw [he,←heq,hM,←map_smul]
  change polyToE32 (divisorFiniteZ p ρ a s x l u w)-polyToE32 r-polyToE32 (c • (genFiniteM p ρ a s x l+q))=_
  rw [←map_sub,←map_sub]
  congr 1
  simp only [smul_eq_C_mul,map_neg]
  ring

#print axioms divisorFinite_original_fifth
#print axioms divisorFinite_original_sixth
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

-- Source BDivisorFifthRead
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix
noncomputable section
set_option maxHeartbeats 1000000

/-- No division by D0: original DROP-B §2 moving coordinates. -/
def bDivisorLprime (p:PrefixParams) (P:ℝ[X]) : ℝ[X] :=
  let l:=genSeamHighLprime p P
  eplusPoly (l 0) (l 1) (l 2)

def bDivisorTail (p:PrefixParams) (P:ℝ[X]) : ℝ[X] :=
  let R:=P-T_drop p*H_drop p-T_drop p*bDivisorLprime p P
  R-C (R.coeff 12)*T_drop p

def bDivisorW0 (p:PrefixParams) (P:ℝ[X]):ℝ[X] :=
  let R:=bDivisorTail p P
  eplusPoly 0 (R.coeff 10) (R.coeff 9)

def bDivisorResidualRead (p:PrefixParams) (P:ℝ[X]):Fin 3→ℝ :=
  pi8653 p (bDivisorTail p P-H_drop p*bDivisorW0 p P-bDivisorW0 p P*bDivisorLprime p P)

/-- Exact original divisor identity is reused, not re-derived numerically.
This readout is invariant under all old V additions including the
coefficient of T, and never divides by the determinant D0. -/
theorem bDivisorFifthRead_exact (p:PrefixParams)
    (ρ c lQ lS lX wS wX:ℝ) (q:ℝ[X]) (hq:q∈V_sub p) :
    let Lp:=eplusPoly lQ lS lX
    let L:=Lp-C ρ*K0_drop p
    let W0:=eplusPoly 0 wS wX
    let ψ:=W0+C ρ*(W1_drop p-Lp)+C (ρ^2)*K0_drop p+C c*L0_drop p
    let P:=M_B_poly p ρ ψ L+q
    bDivisorLprime p P=Lp ∧ bDivisorW0 p P=W0 ∧
    bDivisorResidualRead p P=
      c • K_drop p Lp+(c*ρ) • ![0,0,p.D0_drop]-
        (ρ^3) • pi8653 p (K0_drop p^2)+(ρ^2) • divisorQ2 p lQ lS lX+
        ρ • (divisorQ1Base p lQ lS lX-
          (J_mat p (p.h-p.delta) (p.B-p.eps)).mulVec ![0,wS,wX]) := by
  intro Lp L W0 ψ P
  let t:=c+p.delta^2*ρ
  let R:=M_B_poly p ρ ψ L-(T_drop p*H_drop p+T_drop p*Lp+C t*T_drop p+
    H_drop p*W0+W0*Lp)
  have hR : HasCap 11 R ∧ R.coeff 11=ρ*p.D0_drop ∧ R.coeff 10=0 ∧ R.coeff 9=0 ∧
      pi8653 p R=
        c • K_drop p Lp+(c*ρ) • ![0,0,p.D0_drop]-
          (ρ^3) • pi8653 p (K0_drop p^2)+(ρ^2) • divisorQ2 p lQ lS lX+
          ρ • (divisorQ1Base p lQ lS lX-
            (J_mat p (p.h-p.delta) (p.B-p.eps)).mulVec ![0,wS,wX]) := by
    have hh:=divisor_cubic_residual_identity p ρ c lQ lS lX wS wX
    dsimp only at hh
    have he: W0=C wS*S_poly+C wX*X:=by simp [W0,eplusPoly]
    have ht:c+(p.d0 ^ 2*ρ - 2*p.d0*p.h*ρ + p.h ^ 2*ρ)=t:=by
      unfold t PrefixParams.delta; ring
    -- Cancel the original paired W1 corrections in the displayed identity.
    have hcancel: H_drop p*(W0+C ρ*W1_drop p)+
        C (p.B ^ 2*ρ - 2*p.B*p.f*ρ - p.d0 ^ 3*ρ + 2*p.d0 ^ 2*p.h*ρ - p.d0*p.h ^ 2*ρ + p.f ^ 2*ρ - ρ*p.t6)*(H_drop p*S_poly)+
        C (p.B*p.d0 ^ 2*ρ - 4*p.B*p.d0*p.h*ρ + 4*p.B*p.h ^ 2*ρ + p.chi*p.d0*ρ - p.d0 ^ 2*p.f*ρ + 3*p.d0*p.f*p.h*ρ - 3*p.f*p.h ^ 2*ρ - ρ*p.t5)*(H_drop p*X)=
        H_drop p*W0 := by
      unfold W1_drop
      simp only [map_add,map_sub,map_neg,map_mul,map_pow,map_ofNat]
      ring
    -- The expanded original let-bound residual is definitionally this same
    -- expression after W0 and t substitution.
    rw [←he,ht] at hh
    have heR : M_B_poly p ρ ψ L -
        (T_drop p*H_drop p+T_drop p*Lp+C t*T_drop p+
          H_drop p*(W0+C ρ*W1_drop p)+
          C (p.B ^ 2*ρ - 2*p.B*p.f*ρ - p.d0 ^ 3*ρ + 2*p.d0 ^ 2*p.h*ρ - p.d0*p.h ^ 2*ρ + p.f ^ 2*ρ - ρ*p.t6)*(H_drop p*S_poly)+
          C (p.B*p.d0 ^ 2*ρ - 4*p.B*p.d0*p.h*ρ + 4*p.B*p.h ^ 2*ρ + p.chi*p.d0*ρ - p.d0 ^ 2*p.f*ρ + 3*p.d0*p.f*p.h*ρ - 3*p.f*p.h ^ 2*ρ - ρ*p.t5)*(H_drop p*X)+W0*Lp)=R := by
      unfold R
      rw [show T_drop p*H_drop p+T_drop p*Lp+C t*T_drop p+
          H_drop p*(W0+C ρ*W1_drop p)+
          C (p.B ^ 2*ρ - 2*p.B*p.f*ρ - p.d0 ^ 3*ρ + 2*p.d0 ^ 2*p.h*ρ - p.d0*p.h ^ 2*ρ + p.f ^ 2*ρ - ρ*p.t6)*(H_drop p*S_poly)+
          C (p.B*p.d0 ^ 2*ρ - 4*p.B*p.d0*p.h*ρ + 4*p.B*p.h ^ 2*ρ + p.chi*p.d0*ρ - p.d0 ^ 2*p.f*ρ + 3*p.d0*p.f*p.h*ρ - 3*p.f*p.h ^ 2*ρ - ρ*p.t5)*(H_drop p*X)+W0*Lp=
          T_drop p*H_drop p+T_drop p*Lp+C t*T_drop p+(
          H_drop p*(W0+C ρ*W1_drop p)+
          C (p.B ^ 2*ρ - 2*p.B*p.f*ρ - p.d0 ^ 3*ρ + 2*p.d0 ^ 2*p.h*ρ - p.d0*p.h ^ 2*ρ + p.f ^ 2*ρ - ρ*p.t6)*(H_drop p*S_poly)+
          C (p.B*p.d0 ^ 2*ρ - 4*p.B*p.d0*p.h*ρ + 4*p.B*p.h ^ 2*ρ + p.chi*p.d0*ρ - p.d0 ^ 2*p.f*ρ + 3*p.d0*p.f*p.h*ρ - 3*p.f*p.h ^ 2*ρ - ρ*p.t5)*(H_drop p*X))+W0*Lp by abel,hcancel]
    change HasCap 11 _ ∧ _ at hh
    rw [heR] at hh
    exact hh
  have hWcap:HasCap 2 W0:=by
    unfold W0 eplusPoly
    simp only [map_zero,zero_mul,zero_add]
    exact hasCap_add (hasCap_C_mul _ hasCap_S) (hasCap_mono (by decide) (hasCap_C_mul _ hasCap_X))
  have hWprod:HasCap 10 (H_drop p*W0):=hasCap_mul (hasCap_H p) hWcap
  have hWL:HasCap 6 (W0*Lp):=hasCap_mul hWcap (hasCap_eplus _ _ _)
  let E:=C t*T_drop p+H_drop p*W0+W0*Lp+R+q
  have hE:HasCap 12 E:=hasCap_add (hasCap_add (hasCap_add (hasCap_add
    (hasCap_C_mul _ (hasCap_T p)) (hasCap_mono (by decide) hWprod))
    (hasCap_mono (by decide) hWL)) (hasCap_mono (by decide) hR.1)) (mem_V_sub_props p hq).1
  have hsplit:P-T_drop p*H_drop p=T_drop p*Lp+E:=by unfold P E R;ring
  obtain ⟨h16,h14,h13⟩:=T_eplus_high p lQ lS lX
  have hLp:genSeamHighLprime p P=![lQ,lS,lX]:=by
    unfold genSeamHighLprime
    rw [hsplit]
    change ![(T_drop p*Lp+E).coeff 16,_,_]=_
    simp only [coeff_add,hE _ (by decide : 12<16),hE _ (by decide : 12<14),hE _ (by decide : 12<13),add_zero]
    change ![(T_drop p*eplusPoly lQ lS lX).coeff 16,_,_]=_
    rw [h16,h14,h13]
    ext i; fin_cases i <;> simp
  have hLread:bDivisorLprime p P=Lp:=by unfold bDivisorLprime;rw [hLp];rfl
  let q':=q-C (q.coeff 12)*T_drop p
  have hq'mem:q'∈V_sub p:=by
    unfold q'
    rw [←smul_eq_C_mul]
    exact Submodule.sub_mem _ hq (Submodule.smul_mem _ _ (Submodule.subset_span ⟨5,rfl⟩))
  have hq'12:q'.coeff 12=0:=by unfold q';rw [coeff_sub,coeff_C_mul,coeff_T_12,mul_one,sub_self]
  have hq'prop:=(mem_V_sub_props p hq'mem).2.2 hq'12
  have hE12:E.coeff 12=t+q.coeff 12:=by
    unfold E
    rw [coeff_add,coeff_add,coeff_add,coeff_add,coeff_C_mul,coeff_T_12,mul_one,
      hWprod 12 (by decide),hWL 12 (by decide),hR.1 12 (by decide)]
    ring
  have htail:bDivisorTail p P=H_drop p*W0+W0*Lp+R+q':=by
    unfold bDivisorTail
    rw [hLread,hsplit,show T_drop p*Lp+E-T_drop p*Lp=E by abel]
    change E-C (E.coeff 12)*T_drop p=_
    rw [hE12]
    unfold E q' t
    simp only [map_add]
    ring
  have hWh:H_drop p*W0=C wS*(H_drop p*X^2)+C wX*(H_drop p*X):=by
    unfold W0 eplusPoly S_poly; simp only [map_zero,zero_mul,zero_add]; ring
  have hW10:(H_drop p*W0).coeff 10=wS:=by
    rw [hWh,coeff_add,coeff_C_mul,coeff_C_mul,coeff_mul_X_pow',coeff_mul_X,
      coeff_H_8,hasCap_H p 9 (by decide)]
    norm_num
  have hW9:(H_drop p*W0).coeff 9=wX:=by
    rw [hWh,coeff_add,coeff_C_mul,coeff_C_mul,coeff_mul_X_pow',coeff_mul_X,
      coeff_H_7,coeff_H_8]
    norm_num
  have hWread:bDivisorW0 p P=W0:=by
    unfold bDivisorW0
    rw [htail]
    simp only [coeff_add,hW10,hW9,hWL 10 (by decide),hWL 9 (by decide),
      hR.2.2.1,hR.2.2.2.1,hq'prop.1,hq'prop.2.1,add_zero]
    rfl
  refine ⟨hLread,hWread,?_⟩
  unfold bDivisorResidualRead
  rw [htail,hWread,hLread,show H_drop p*W0+W0*Lp+R+q'-H_drop p*W0-W0*Lp=R+q' by abel,map_add,hq'prop.2.2.2,add_zero]
  exact hR.2.2.2.2

#print axioms bDivisorFifthRead_exact
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5

-- Source BDivisorObservedFifth
section PhysicalPart6
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Set Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 500000

abbrev DivisorFifthInput := (Fin 8→ℝ)×E32
private def RRows (z : DivisorFifthInput) (F : DivisorFifthInput→ℝ[X]) : Prop :=
    ∀ n : ℕ, ContinuousAt (fun t=>(F t).coeff n) z
private theorem rnConst (z : DivisorFifthInput) (P : ℝ[X]) : RRows z (fun _=>P) :=
  fun _=>continuousAt_const
private theorem rnC {z : DivisorFifthInput} {f : DivisorFifthInput→ℝ} (hf : ContinuousAt f z) :
    RRows z (fun t=>C (f t)) := by
  intro n
  cases n with
  | zero => simpa only [coeff_C_zero] using hf
  | succ n => simpa only [coeff_C_succ] using (continuousAt_const : ContinuousAt (fun _ : DivisorFifthInput=>(0:ℝ)) z)
private theorem rnAdd {z : DivisorFifthInput} {F G : DivisorFifthInput→ℝ[X]} (hF : RRows z F) (hG : RRows z G) :
    RRows z (fun t=>F t+G t) := by intro n; simp only [coeff_add]; exact (hF n).add (hG n)
private theorem rnSub {z : DivisorFifthInput} {F G : DivisorFifthInput→ℝ[X]} (hF : RRows z F) (hG : RRows z G) :
    RRows z (fun t=>F t-G t) := by intro n; simp only [coeff_sub]; exact (hF n).sub (hG n)
private theorem rnMul {z : DivisorFifthInput} {F G : DivisorFifthInput→ℝ[X]} (hF : RRows z F) (hG : RRows z G) :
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

private theorem rnH (z : DivisorFifthInput) : RRows z (fun t=>H_drop (prefixCoords t.1)) := by
  intro n
  by_cases hn:n<33
  · exact ((continuous_apply (⟨n,hn⟩:Fin 33)).comp (continuous_centeredHVec.comp continuous_fst)).continuousAt
  · have he : (fun t:DivisorFifthInput=>(H_drop (prefixCoords t.1)).coeff n)=fun _=>0 := by funext t; exact hasCap_H _ n (by omega)
    rw [he]; exact continuousAt_const
private theorem rnT (z : DivisorFifthInput) : RRows z (fun t=>T_drop (prefixCoords t.1)) := by
  intro n
  by_cases hn:n<33
  · exact ((continuous_apply (⟨n,hn⟩:Fin 33)).comp (continuous_centeredTVec.comp continuous_fst)).continuousAt
  · have he : (fun t:DivisorFifthInput=>(T_drop (prefixCoords t.1)).coeff n)=fun _=>0 := by funext t; exact hasCap_T _ n (by omega)
    rw [he]; exact continuousAt_const
private theorem rnP (z : DivisorFifthInput) : RRows z (fun t=>vecPoly32 t.2) := by
  intro n
  by_cases hn:n<33
  · have he : (fun t:DivisorFifthInput=>(vecPoly32 t.2).coeff n)=fun t=>t.2 ⟨n,hn⟩ := by funext t; exact vecPoly32_coeff t.2 ⟨n,hn⟩
    rw [he]; exact ((continuous_apply _).comp continuous_snd).continuousAt
  · have he : (fun t:DivisorFifthInput=>(vecPoly32 t.2).coeff n)=fun _=>0 := by funext t; exact vecPoly32_cap _ n (by omega)
    rw [he]; exact continuousAt_const
private theorem rnE {z : DivisorFifthInput} {a b c : DivisorFifthInput→ℝ}
    (ha : ContinuousAt a z) (hb : ContinuousAt b z) (hc : ContinuousAt c z) :
    RRows z (fun t=>eplusPoly (a t) (b t) (c t)) :=
  rnAdd (rnAdd (rnMul (rnC ha) (rnConst z Q_poly)) (rnMul (rnC hb) (rnConst z S_poly)))
    (rnMul (rnC hc) (rnConst z X))


/-- These are the actual observed high, middle and residual coordinates in
DROP-B §2. The whole observation is continuous even at D0=0. -/
def divisorObsL (z:DivisorFifthInput) : Fin 3→ℝ :=
  genSeamHighLprime (prefixCoords z.1) (vecPoly32 z.2)
def divisorObsW (z:DivisorFifthInput) : Fin 2→ℝ :=
  ![(bDivisorTail (prefixCoords z.1) (vecPoly32 z.2)).coeff 10,
    (bDivisorTail (prefixCoords z.1) (vecPoly32 z.2)).coeff 9]
def divisorObsResidual (z:DivisorFifthInput) : Fin 3→ℝ :=
  bDivisorResidualRead (prefixCoords z.1) (vecPoly32 z.2)
def divisorObsK (z:DivisorFifthInput) : Fin 3→ℝ :=
  K_drop (prefixCoords z.1) (bDivisorLprime (prefixCoords z.1) (vecPoly32 z.2))

theorem divisorObs_continuousAt (z:DivisorFifthInput) :
    ContinuousAt divisorObsL z ∧ ContinuousAt divisorObsW z ∧
      ContinuousAt divisorObsResidual z ∧ ContinuousAt divisorObsK z := by
  let p:=fun t:DivisorFifthInput=>prefixCoords t.1
  let P:=fun t:DivisorFifthInput=>vecPoly32 t.2
  let R:=fun t=>P t-T_drop (p t)*H_drop (p t)
  have hR:RRows z R:=rnSub (rnP z) (rnMul (rnT z) (rnH z))
  have hcoord (i:Fin 8):ContinuousAt (fun t:DivisorFifthInput=>t.1 i) z:=
    ((continuous_apply i).comp continuous_fst).continuousAt
  have hlp:ContinuousAt divisorObsL z:=by
    apply continuousAt_pi.mpr;intro i;fin_cases i
    · exact hR 16
    · exact (hR 14).sub ((hcoord 3).mul (hR 16))
    · exact (hR 13).sub ((hcoord 4).mul (hR 16))
  have hlpc (i:Fin 3):ContinuousAt (fun t=>divisorObsL t i) z:=
    (continuous_apply i).continuousAt.comp hlp
  have hLp:RRows z (fun t=>bDivisorLprime (p t) (P t)):=
    rnE (hlpc 0) (hlpc 1) (hlpc 2)
  have hSub:=rnSub hR (rnMul (rnT z) hLp)
  have hTail:RRows z (fun t=>bDivisorTail (p t) (P t)):=
    rnSub hSub (rnMul (rnC (hSub 12)) (rnT z))
  have hw:ContinuousAt divisorObsW z:=by
    apply continuousAt_pi.mpr;intro i;fin_cases i
    · exact hTail 10
    · exact hTail 9
  have hW0:RRows z (fun t=>bDivisorW0 (p t) (P t)):=
    rnE (continuousAt_const : ContinuousAt (fun _ : DivisorFifthInput=>(0:ℝ)) z)
      (hTail 10) (hTail 9)
  have hFinal:=rnSub (rnSub hTail (rnMul (rnH z) hW0)) (rnMul hW0 hLp)
  have hRes:ContinuousAt divisorObsResidual z:=by
    apply continuousAt_pi.mpr;intro i
    unfold divisorObsResidual bDivisorResidualRead
    simp only [pi8653_apply]
    exact (hFinal (![6,5,3] i)).sub ((hFinal 8).mul (rnH z (![6,5,3] i)))
  have hδ:ContinuousAt (fun t:DivisorFifthInput=>(p t).delta) z:=by
    unfold p prefixCoords PrefixParams.delta;fun_prop
  have hε:ContinuousAt (fun t:DivisorFifthInput=>(p t).eps) z:=by
    unfold p prefixCoords PrefixParams.eps;fun_prop
  have hL0:RRows z (fun t=>L0_drop (p t)):=by
    unfold L0_drop
    exact rnAdd (rnAdd (rnConst z Q_poly) (rnMul (rnC hδ) (rnConst z S_poly)))
      (rnMul (rnC hε) (rnConst z X))
  have hKpoly:=rnSub (rnMul (rnAdd (rnH z) hLp) hL0) (rnT z)
  have hK:ContinuousAt divisorObsK z:=by
    apply continuousAt_pi.mpr;intro i
    unfold divisorObsK K_drop
    simp only [pi8653_apply]
    exact (hKpoly (![6,5,3] i)).sub ((hKpoly 8).mul (rnH z (![6,5,3] i)))
  exact ⟨hlp,hw,hRes,hK⟩

#print axioms divisorObs_continuousAt
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart6

-- Source BDivisorActualFifthCoords
section PhysicalPart7
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix
noncomputable section
set_option maxHeartbeats 500000

def divisorLPrimeCoords (p:PrefixParams) (ρ:ℝ) (l:Fin 3→ℝ) : Fin 3→ℝ :=
  ![l 0+ρ,l 1+ρ*(p.h-p.delta),l 2+ρ*(p.B-p.eps)]
def divisorC (ρ a:ℝ) (l:Fin 3→ℝ) : ℝ := a+ρ*l 0
def divisorW0S (p:PrefixParams) (ρ a s:ℝ) (l:Fin 3→ℝ) : ℝ :=
  s+ρ*l 1-ρ*(W1_drop p).coeff 2-divisorC ρ a l*p.delta
def divisorW0X (p:PrefixParams) (ρ a x:ℝ) (l:Fin 3→ℝ) : ℝ :=
  x+ρ*l 2-ρ*(W1_drop p).coeff 1-divisorC ρ a l*p.eps

theorem divisorW1_coeffs (p:PrefixParams) :
    W1_drop p=eplusPoly 0 ((W1_drop p).coeff 2) ((W1_drop p).coeff 1) := by
  obtain ⟨a,b,h⟩:∃ a b:ℝ,W1_drop p=C a*X^2+C b*X:=by
    unfold W1_drop S_poly
    exact ⟨_,_,rfl⟩
  have h2:(C a*X^2+C b*X).coeff 2=a:=by
    rw [coeff_add,coeff_C_mul,coeff_C_mul]
    norm_num [coeff_X_pow,coeff_X]
  have h1:(C a*X^2+C b*X).coeff 1=b:=by
    rw [coeff_add,coeff_C_mul,coeff_C_mul]
    norm_num [coeff_X_pow,coeff_X]
  rw [h,h2,h1]
  simp [eplusPoly,S_poly]

/-- The actual transformation of all original fifth-factor parameters to
the moving divisor coordinates. It neither divides by D0 nor assumes
the fourth-gate determinant nonzero. -/
theorem divisorCoords_exact (p:PrefixParams) (ρ a s x:ℝ) (l:Fin 3→ℝ):
    let lp:=divisorLPrimeCoords p ρ l
    let c:=divisorC ρ a l
    let Lp:=eplusPoly (lp 0) (lp 1) (lp 2)
    let W0:=eplusPoly 0 (divisorW0S p ρ a s l) (divisorW0X p ρ a x l)
    Lp-C ρ*K0_drop p=eplusPoly (l 0) (l 1) (l 2) ∧
      W0+C ρ*(W1_drop p-Lp)+C (ρ^2)*K0_drop p+C c*L0_drop p=eplusPoly a s x := by
  intro lp c Lp W0
  have hL:Lp=eplusPoly (l 0) (l 1) (l 2)+C ρ*K0_drop p:=by
    change eplusPoly (l 0+ρ) (l 1+ρ*(p.h-p.delta)) (l 2+ρ*(p.B-p.eps))=_
    unfold eplusPoly K0_drop
    simp only [map_add,map_mul]
    ring
  refine ⟨by rw [hL];abel,?_⟩
  rw [hL]
  nth_rewrite 1 [divisorW1_coeffs p]
  unfold W0 divisorW0S divisorW0X c divisorC eplusPoly K0_drop L0_drop
  simp only [map_add,map_sub,map_mul,map_pow,map_zero,zero_mul,zero_add]
  ring

/-- Actual arbitrary finite fifth program, not just an artificially
selected (ρ,c,L′,W₀) input, has the exact D0-free observed residual. -/
theorem divisorActualFifth_read (p:PrefixParams) (ρ a s x:ℝ) (l:Fin 3→ℝ)
    (q:ℝ[X]) (hq:q∈V_sub p):
    let lp:=divisorLPrimeCoords p ρ l
    let c:=divisorC ρ a l
    let wS:=divisorW0S p ρ a s l
    let wX:=divisorW0X p ρ a x l
    let Lp:=eplusPoly (lp 0) (lp 1) (lp 2)
    let P:=M_B_poly p ρ (eplusPoly a s x) (eplusPoly (l 0) (l 1) (l 2))+q
    bDivisorLprime p P=Lp ∧
      bDivisorW0 p P=eplusPoly 0 wS wX ∧
      bDivisorResidualRead p P=
        c • K_drop p Lp+(c*ρ) • ![0,0,p.D0_drop]-
          (ρ^3) • pi8653 p (K0_drop p^2)+(ρ^2) • divisorQ2 p (lp 0) (lp 1) (lp 2)+
          ρ • (divisorQ1Base p (lp 0) (lp 1) (lp 2)-
              (J_mat p (p.h-p.delta) (p.B-p.eps)).mulVec ![0,wS,wX]) := by
  intro lp c wS wX Lp P
  obtain ⟨hL,hψ⟩:=divisorCoords_exact p ρ a s x l
  have he:=bDivisorFifthRead_exact p ρ c (lp 0) (lp 1) (lp 2) wS wX q hq
  dsimp only at he
  change Lp-C ρ*K0_drop p=eplusPoly (l 0) (l 1) (l 2) at hL
  change eplusPoly 0 wS wX+C ρ*(W1_drop p-Lp)+C (ρ^2)*K0_drop p+C c*L0_drop p=eplusPoly a s x at hψ
  rw [hL,hψ] at he
  exact he

#print axioms divisorActualFifth_read
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart7
