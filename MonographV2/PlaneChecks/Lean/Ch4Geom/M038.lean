module
public import Ch4Geom.M037
public import Ch4Geom.M034
public import Ch4Geom.M030
public import Ch4Geom.M033
public import DropUnion.ActualPivotRecovery
public import Ch4Geom.M036
public import Ch4Geom.M003
public import Ch4Geom.M002
public import Ch4Geom.M022
public import Ch4Geom.M035

-- Source DropUnion.ActualBoundaryAccessibility
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
/-- Exact equivalence with the original polynomial exception, not merely a sufficient
coordinate guard. -/
theorem aEdgePositive_guard_exact (a b ω pQ pS pX q cQ j cS cX:ℝ) :
  (q,cQ,j,cS,cX)∈aEdgeRetainedPositive a b ω pQ pS pX ↔
    0<q ∧ ¬(j=q*ω ∧ ∃ t:ℝ,
      eplusPoly cQ cS cX=C q*eplusPoly pQ pS pX+C t*monicQuartic a b) := by
  have he : (∃ t:ℝ,eplusPoly cQ cS cX=C q*eplusPoly pQ pS pX+C t*monicQuartic a b) ↔
      cS-q*pS-(cQ-q*pQ)*a=0 ∧ cX-q*pX-(cQ-q*pQ)*b=0 := by
    constructor
    · rintro ⟨t,h⟩
      have h4 := congrArg (fun P:ℝ[X]=>P.coeff 4) h
      have h2 := congrArg (fun P:ℝ[X]=>P.coeff 2) h
      have h1 := congrArg (fun P:ℝ[X]=>P.coeff 1) h
      simp only [eplusPoly,monicQuartic,Q_poly,S_poly,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X] at h4 h2 h1
      norm_num at h4 h2 h1
      rw [h4,h2,h1]
      constructor <;> ring
    · rintro ⟨hs,hx⟩
      refine ⟨cQ-q*pQ,?_⟩
      have hS:cS=q*pS+(cQ-q*pQ)*a := by linarith
      have hX:cX=q*pX+(cQ-q*pQ)*b := by linarith
      rw [hS,hX]
      unfold eplusPoly monicQuartic
      simp only [map_add,map_sub,map_mul]
      ring
  change (0<q ∧ (j-q*ω≠0 ∨ cS-q*pS-(cQ-q*pQ)*a≠0 ∨ cX-q*pX-(cQ-q*pQ)*b≠0)) ↔ _
  rw [he]
  simp only [sub_ne_zero,sub_eq_zero]
  tauto

/-- The actual A regular fiber closure contains its X-end, reachable by paths from
every regular point; the limiting point itself need not be a finite square. -/
theorem aActualEdge_accessible (u:Fin 25→ℝ) (v:Fin 5→ℝ)
    {P:Mat33} (hP:P∈aActualRetainedFiber u v) :
    aHalfProj u v (aEdgeK u) 0 ∈ closure (pathComponentIn (aActualRetainedFiber u v) P) := by
  have ht : (0:ℝ)∈closure (Set.Ioi 0) := by rw [closure_Ioi]; exact le_rfl
  have hi : Set.MapsTo (aHalfProj u v (aEdgeK u)) (Set.Ioi 0)
      (pathComponentIn (aActualRetainedFiber u v) P) :=
    fun τ hτ=>aActualEdge_joined u v hP hτ
  exact closure_mono hi.image_subset (image_closure_subset_closure_image
    (continuous_aHalfProj u v (aEdgeK u)) ⟨0,ht,rfl⟩)

/-- A sufficiently small positive family in the same actual C path component reaches
the true compactified C boundary. No artificial neighborhood or square-end premise. -/
theorem cActualEdge_accessible (u:Fin 25→ℝ) (v:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ)
    {P:Mat33} (hP:P∈cActualRetainedFiber u v b) :
    cHalfProj u v cEdgeK a b 0∈closure (pathComponentIn (cActualRetainedFiber u v b) P) := by
  let d := (|cCoord (centeredPrefixOfNorm u) (B0_cEdge (centeredPrefixOfNorm u)) 2|+1)⁻¹
  have hd:0<d := by dsimp [d]; positivity
  have ht : (0:ℝ)∈closure (Set.Ioo 0 d) := by rw [closure_Ioo hd.ne]; exact ⟨le_rfl,hd.le⟩
  have hi : Set.MapsTo (cHalfProj u v cEdgeK a b) (Set.Ioo 0 d)
      (pathComponentIn (cActualRetainedFiber u v b) P) :=
    fun τ hτ=>cActualEdge_joined u v a b hP hτ.1 hτ.2
  exact closure_mono hi.image_subset (image_closure_subset_closure_image
    (continuous_cHalfProj u v cEdgeK a b) ⟨0,ht,rfl⟩)

#print axioms aEdgePositive_guard_exact
#print axioms aActualEdge_accessible
#print axioms cActualEdge_accessible
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source DropUnion.ACenteredHalfExclusion
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

/-- The canonical fifth column of the actual half-space center equals the original
fifth product modulo the actual first six original generators. -/
theorem aHalfCanonFifth (u:Fin 25→ℝ) (v k:Fin 5→ℝ) (τ:ℝ) :
    ∃ w∈normPrefixPoly6 .square16 u,
      pivotReadBasis8 (shapePiv8 .square16) (aHalfProj u v k τ) 6=
      polyToE32 (normPolyBasis25 .square16 u 6+w) := by
  let P := aHalfProj u v k τ
  let B := pivotReadBasis8 (shapePiv8 .square16) P
  let G := normBasis25 .square16 u
  have hd := aHalfProj_pivot u v k τ
  have hP := (aHalfProj_span u v k τ).1
  have hf := aHalfProj_prefix_fixes u v k τ 6 (by decide)
  have hrec := pivotReadBasis8_reconstruct (shapePiv8 .square16) hP hd hf
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc] at hrec
  let S := ∑ i : Fin 6,G 6 (shapePiv8 .square16 i.castSucc.castSucc) • B i.castSucc.castSucc
  change G 6=S+G 6 (shapePiv8 .square16 6) • B 6+G 6 (shapePiv8 .square16 7) • B 7 at hrec
  have h6 : G 6 (shapePiv8 .square16 6)=1 := (normPolyBasis25_triangular .square16 u 6).2
  have h7 : G 6 (shapePiv8 .square16 7)=0 := normBasis25_zero32 .square16 u 6 (by decide)
  rw [h6,h7,one_smul,zero_smul,add_zero] at hrec
  have hy : B 6=G 6-S := by rw [hrec]; abel
  have hS : S∈firstBasisSpan8 B 6 :=
    Submodule.sum_mem _ fun i _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.castSucc.castSucc,i.isLt,rfl⟩)
  have hs := ordinary_boundary_prefix_recovery .square16 u hP hd
    (fun i hi=>aHalfProj_prefix_fixes u v k τ i (by omega)) (r:=6) (by decide)
  rw [←hs,←normVecPrefix6_eq] at hS
  obtain ⟨r,hr,hrep⟩ := hS
  refine ⟨-r,Submodule.neg_mem _ hr,?_⟩
  change B 6=_
  rw [hy,←hrep,map_add,map_neg]
  rfl

theorem aHalfCanonFifth_cap (u:Fin 25→ℝ) (v k:Fin 5→ℝ) (τ:ℝ) :
    vecCap 16 (pivotReadBasis8 (shapePiv8 .square16) (aHalfProj u v k τ) 6) := by
  obtain ⟨w,hw,he⟩ := aHalfCanonFifth u v k τ
  rw [he]
  exact vecCap_polyToE32 (hasCap_add (normPolyBasis25_triangular .square16 u 6).1
    (hasCap_mono (by decide) (normPrefixPoly6_cap12 .square16 u hw)))

theorem aHalfProj_not_drop (u:Fin 25→ℝ) (v k:Fin 5→ℝ) (τ:ℝ) :
    aHalfProj u v k τ∉Gr8Pi31 := by
  intro h
  obtain ⟨hp,hzero⟩ := (mem_Gr8Pi31_iff_matVec33_e32 _).mp h
  have hf := aHalfProj_fixes u v k τ 7
  have hsym : matTr33 (aHalfProj u v k τ)=aHalfProj u v k τ := by
    obtain ⟨F,hF,hEq⟩ := hp
    rw [←hEq]; exact projOfFrame_symm F
  have hdot := dot33_matVec33_symm hsym (aHalfG u v k τ 7) e32
  rw [hf,hzero,dot33_e32_right] at hdot
  have h0 : dot33 (aHalfG u v k τ 7) 0=0 := by simp [dot33]
  rw [h0] at hdot
  simp only [aHalfG,eq_self,ite_true] at hdot
  change (aHalfY u v k τ).coeff 32=0 at hdot
  rw [(aHalfY_cap_monic u v k τ).2] at hdot
  norm_num at hdot

/-- Original centered A half-space center: physical rank and multiplication injection
derived from the same explicit original guards, now with actual boundary projector. -/
theorem centered_A_half_no_higher (u0:Fin 25→ℝ) (v k:Fin 5→ℝ) (τ:ℝ) (hu:u0 0=0)
    (hD:(centeredPrefixOfNorm u0).D0_drop≠0)
    (hOm:(centeredPrefixOfNorm u0).h+u0 10-(centeredPrefixOfNorm u0).d0≠0)
    (hDab:(centeredPrefixOfNorm u0).D_guard (u0 10) (u0 9)≠0)
    (t:Rank32.Shape) (ht:t≠.square16) (u:ℕ→Fin 25→ℝ)
    (hlim:Tendsto (fun i=>normProj25 t (u i)) atTop (𝓝 (aHalfProj u0 v k τ))) : False := by
  let p := centeredPrefixOfNorm u0
  let a := u0 10
  let b := u0 9
  let ω := centeredAomega u0
  let P := centeredAshift u0
  have hV := centered_normPrefix_eq .square16 u0 hu
  have hP : P∈EPlus_sub := (mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  obtain ⟨w,hw,hM⟩ := aHalfCanonFifth u0 v k τ
  rw [hV] at hw
  rw [centered_A_fifth_identity u0 hu] at hM
  apply actual_rank17_no_higher_approach_boundary .square16 t u0 (aHalfProj_span u0 v k τ).1
    (aHalfProj_pivot u0 v k τ) (fun i hi=>aHalfProj_prefix_fixes u0 v k τ i (by omega))
    (aHalfCanonFifth_cap u0 v k τ) ht (by cases t <;> first | contradiction | decide)
    (actual_centered_rank17 .square16 u0 p hV hD) _ u hlim
  intro x hx hx0 hmul
  have hpre : x∈normVecPrefix6 .square16 u0 := by
    rw [normVecPrefix6_eq]
    apply (show firstBasisSpan8 (normBasis25 .square16 u0) (if t=.product20 then 6 else 5)≤
      firstBasisSpan8 (normBasis25 .square16 u0) 6 from Submodule.span_mono ?_) hx
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨i,by split at hi <;> omega,rfl⟩
  unfold normVecPrefix6 at hpre
  rw [hV] at hpre
  obtain ⟨z,hz,rfl⟩ := hpre
  change z.coeff 0=0 at hx0
  have hzPlus := centered_V_const0_memPlus p hz hx0
  rw [hM,vecProd32_poly _ z
    (hasCap_mono (by decide) (hasCap_add (M_A_cap16 p a b ω hP)
      (hasCap_mono (by decide) (mem_V_sub_props p hw).1)))
    (hasCap_mono (by decide) (mem_V_sub_props p hz).1)] at hmul
  unfold normVecProd6 at hmul
  rw [normProd_eq_centered .square16 u0 p hV] at hmul
  obtain ⟨q,hq,hqEq⟩ := hmul
  have he := polyToE32_inj_cap32 (hasCap_mono (by decide) (V2_cap24 p hq))
    (hasCap_mono (by decide) (hasCap_mul
      (hasCap_add (M_A_cap16 p a b ω hP) (hasCap_mono (by decide) (mem_V_sub_props p hw).1))
      (mem_V_sub_props p hz).1)) hqEq
  rw [he,add_mul] at hq
  have hm := Submodule.sub_mem _ hq (aV_mul_mem_V2 p hw hz)
  rw [add_sub_cancel_right] at hm
  rw [A_mul_mod_V2_injective p hP hOm hDab hzPlus hm,map_zero]

/-- The actual original centered A half-space boundary point is in OmegaA, outside D,
and neither actual B nor C supplies a competing closure point. -/
theorem centered_A_half_boundary_exclusive (u0:Fin 25→ℝ) (v k:Fin 5→ℝ) (hu:u0 0=0)
    (hD:(centeredPrefixOfNorm u0).D0_drop≠0)
    (hOm:(centeredPrefixOfNorm u0).h+u0 10-(centeredPrefixOfNorm u0).d0≠0)
    (hDab:(centeredPrefixOfNorm u0).D_guard (u0 10) (u0 9)≠0) :
    aHalfProj u0 v k 0∈OmegaA ∧ aHalfProj u0 v k 0∉Gr8Pi31 ∧
      aHalfProj u0 v k 0∉OmegaB ∧ aHalfProj u0 v k 0∉OmegaC := by
  refine ⟨aHalfProj_boundary_mem_OmegaA u0 v k,aHalfProj_not_drop u0 v k 0,?_,?_⟩
  · intro h
    obtain ⟨P,hP,ht⟩ := mem_closure_iff_seq_limit.mp h
    choose u hu' using fun i=>actualSpaces_subset_range_normProj25 .product20 (hP i)
    have ht' : Tendsto (fun i=>normProj25 .product20 (u i)) atTop (𝓝 (aHalfProj u0 v k 0)) := by
      exact ht.congr' (Eventually.of_forall fun i=>(hu' i).symm)
    exact centered_A_half_no_higher u0 v k 0 hu hD hOm hDab .product20 (by decide) u ht'
  · intro h
    obtain ⟨P,hP,ht⟩ := mem_closure_iff_seq_limit.mp h
    choose u hu' using fun i=>actualSpaces_subset_range_normProj25 .product24 (hP i)
    have ht' : Tendsto (fun i=>normProj25 .product24 (u i)) atTop (𝓝 (aHalfProj u0 v k 0)) := by
      exact ht.congr' (Eventually.of_forall fun i=>(hu' i).symm)
    exact centered_A_half_no_higher u0 v k 0 hu hD hOm hDab .product24 (by decide) u ht'

#print axioms centered_A_half_boundary_exclusive
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source ActualFreeEdgePath
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

/-- Upgrade the original A accessibility result from membership in the closure
of a path component to a genuine actual path ending on the free edge. -/
theorem aActualPathToFreeEdge (u:Fin 25→ℝ) (v:Fin 5→ℝ)
    {P:Mat33} (hP:P∈aActualRetainedFiber u v) :
    let e:=aHalfProj u v (aEdgeK u) 0
    e∈OmegaA ∧ e∉Gr8Pi31 ∧
      JoinedIn (aActualRetainedFiber u v ∪ {e}) P e := by
  intro e
  have hstart := aActualEdge_joined u v hP (show 0<(1:ℝ) by norm_num)
  have hfirst : JoinedIn (aActualRetainedFiber u v ∪ {e}) P (aHalfProj u v (aEdgeK u) 1) :=
    hstart.mono subset_union_left
  let f : ℝ→Mat33 := fun t=>aHalfProj u v (aEdgeK u) (1-t)
  have hc : Continuous f := (continuous_aHalfProj u v (aEdgeK u)).comp (continuous_const.sub continuous_id)
  have hf0:f 0=aHalfProj u v (aEdgeK u) 1 := by simp [f]
  have hf1:f 1=e := by simp [f,e]
  have hmap : f '' Set.Icc (0:ℝ) 1⊆aActualRetainedFiber u v ∪ {e} := by
    rintro R ⟨t,ht,rfl⟩
    rcases eq_or_lt_of_le ht.2 with he|he
    · subst t
      exact Or.inr (Set.mem_singleton_iff.mpr hf1)
    · exact Or.inl (aActualEdge_joined u v hP (sub_pos.mpr he)).target_mem
  exact ⟨aHalfProj_boundary_mem_OmegaA u v _,aHalfProj_not_drop u v _ 0,
    hfirst.trans (JoinedIn.ofLine hc.continuousOn hf0 hf1 hmap)⟩

/-- Genuine C path ending on the chosen X half-edge, through the true retained
fiber at every positive parameter. The small endpoint parameter is the
original explicit guard, not a new assumption. -/
theorem cActualPathToFreeEdge (u:Fin 25→ℝ) (v:Fin 4→ℝ)
    (a:Fin 5→ℝ) (b:Fin 3→ℝ) {P:Mat33} (hP:P∈cActualRetainedFiber u v b) :
    let e:=cHalfProj u v cEdgeK a b 0
    e∈OmegaC ∧ e∉Gr8Pi31 ∧
      JoinedIn (cActualRetainedFiber u v b ∪ {e}) P e := by
  intro e
  let d:ℝ := (|cCoord (centeredPrefixOfNorm u) (B0_cEdge (centeredPrefixOfNorm u)) 2|+1)⁻¹
  have hd:0<d:=by dsimp [d]; positivity
  have hhalf:0<d/2:=by positivity
  have hlt:d/2<d:=by linarith
  have hfirst : JoinedIn (cActualRetainedFiber u v b ∪ {e}) P (cHalfProj u v cEdgeK a b (d/2)) :=
    (cActualEdge_joined u v a b hP hhalf hlt).mono subset_union_left
  let f : ℝ→Mat33:=fun t=>cHalfProj u v cEdgeK a b ((d/2)*(1-t))
  have hc:Continuous f:=(continuous_cHalfProj u v cEdgeK a b).comp
    (continuous_const.mul (continuous_const.sub continuous_id))
  have hf0:f 0=cHalfProj u v cEdgeK a b (d/2):=by simp [f]
  have hf1:f 1=e:=by simp [f,e]
  have hmap:f '' Set.Icc (0:ℝ) 1⊆cActualRetainedFiber u v b ∪ {e}:=by
    rintro R ⟨t,ht,rfl⟩
    rcases eq_or_lt_of_le ht.2 with he|he
    · subst t
      exact Or.inr (Set.mem_singleton_iff.mpr hf1)
    · have hp:0<(d/2)*(1-t):=mul_pos hhalf (sub_pos.mpr he)
      have hh:(d/2)*(1-t)<d:=by
        have hh:1-t≤1:=by linarith [ht.1]
        have hmul:=mul_le_mul_of_nonneg_left hh hhalf.le
        rw [mul_one] at hmul
        exact hmul.trans_lt hlt
      exact Or.inl (cActualEdge_joined u v a b hP hp hh).target_mem
  exact ⟨cHalfProj_boundary_mem_OmegaC u v _ a b,cHalfProj_not_drop u v _ a b 0,
    hfirst.trans (JoinedIn.ofLine hc.continuousOn hf0 hf1 hmap)⟩

/-- Every actual normalized full-degree endpoint is off the true degree-drop locus. -/
theorem actualNorm_not_drop (s : Rank32.Shape) (u : Fin 25→ℝ) : normProj25 s u∉Gr8Pi31 := by
  intro h
  let P:=normProj25 s u
  have hfix := (normProj25_frame_fixes s u).2 (7:Fin 8)
  have hzero := ((mem_Gr8Pi31_iff_matVec33_e32 P).mp h).2
  have hs : matTr33 P=P := by
    obtain ⟨F,hF,hP⟩ := (normProj25_frame_fixes s u).1
    change matTr33 (normProj25 s u)=normProj25 s u
    rw [←hP]
    exact projOfFrame_symm _
  have hh : dot33 (matVec33 P e32) (normBasis25 s u 7)=1 := by
    rw [dot33_matVec33_symm hs,hfix,e32,dot33_ebasis_left]
    cases s <;> exact (normPolyBasis25_triangular _ u 7).2
  rw [hzero] at hh
  simp [dot33] at hh

theorem actualAPath_offDrop (u:Fin 25→ℝ) (v:Fin 5→ℝ)
    {P:Mat33} (hP:P∈aActualRetainedFiber u v) :
    JoinedIn (OmegaUnion \ Gr8Pi31) P (aHalfProj u v (aEdgeK u) 0) := by
  obtain ⟨he,hD,hp⟩:=aActualPathToFreeEdge u v hP
  apply hp.mono
  intro R hR
  rcases hR with hR|hR
  · obtain ⟨z,hz,rfl⟩:=hR
    exact ⟨Or.inl (Or.inl (subset_closure (aNormProj_actual _))),actualNorm_not_drop _ _⟩
  · rw [Set.mem_singleton_iff.mp hR]
    exact ⟨Or.inl (Or.inl he),hD⟩

theorem actualCPath_offDrop (u:Fin 25→ℝ) (v:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ)
    {P:Mat33} (hP:P∈cActualRetainedFiber u v b) :
    JoinedIn (OmegaUnion \ Gr8Pi31) P (cHalfProj u v cEdgeK a b 0) := by
  obtain ⟨he,hD,hp⟩:=cActualPathToFreeEdge u v a b hP
  apply hp.mono
  intro R hR
  rcases hR with hR|hR
  · obtain ⟨z,hz,rfl⟩:=hR
    exact ⟨Or.inr (subset_closure (cNormProj_actual _)),actualNorm_not_drop _ _⟩
  · rw [Set.mem_singleton_iff.mp hR]
    exact ⟨Or.inr he,hD⟩

#print axioms aActualPathToFreeEdge
#print axioms cActualPathToFreeEdge
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source ActualARawDiffCoords
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial
noncomputable section
set_option maxHeartbeats 600000

def aRawMean (u:Fin 25→ℝ) : Fin 5→ℝ := fun i=>(u (15+i.castLE (by decide : 5≤25))+u (20+i.castLE (by decide : 5≤25)))/2
def aRawDiff (u:Fin 25→ℝ) : Fin 5→ℝ := fun i=>(u (15+i.castLE (by decide : 5≤25))-u (20+i.castLE (by decide : 5≤25)))/2

def aRawDiffCoords (u:Fin 25→ℝ) (sgn:ℝ) : AEdgeCoords :=
  let n:=fun i=>sgn*aRawDiff u i
  (n 4,n 2+n 4*centeredT4 u,n 3+n 4*centeredT8 u,n 1+n 4*centeredT2 u,n 0)

/-- Exact raw recovery of both original operands; no expansion of the gate
polynomials is involved. -/
def aRawSwap (u:Fin 25→ℝ):Fin 25→ℝ :=
  ![u 0,u 1,u 2,u 3,u 4,u 5,u 6,u 7,u 8,u 9,u 10,u 11,u 12,u 13,u 14,
    u 20,u 21,u 22,u 23,u 24,u 15,u 16,u 17,u 18,u 19]

theorem aRawDiffCoeffs_exact (u:Fin 25→ℝ) (sgn:ℝ):
    aEdgeNormCoeffs u (aRawDiffCoords u sgn)=sgn • aRawDiff u := by
  funext i
  fin_cases i <;> simp [aEdgeNormCoeffs,aRawDiffCoords]

theorem aRawEdgeNorm_plus (u:Fin 25→ℝ):
    aEdgeNorm u (aRawMean u) (aRawDiffCoords u 1)=u := by
  simp only [aEdgeNorm,aRawDiffCoeffs_exact,one_smul]
  funext i
  fin_cases i <;> simp [aRawMean,aRawDiff] <;> ring

theorem aRawEdgeNorm_minus (u:Fin 25→ℝ):
    aEdgeNorm u (aRawMean u) (aRawDiffCoords u (-1))=aRawSwap u := by
  simp only [aEdgeNorm,aRawDiffCoeffs_exact,neg_smul,one_smul]
  funext i
  fin_cases i <;> simp [aRawSwap,aRawMean,aRawDiff] <;> ring

#print axioms aRawEdgeNorm_plus
#print axioms aRawEdgeNorm_minus

end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

-- Source ActualARawSwapProj
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial
noncomputable section
set_option maxHeartbeats 600000

/-- The first seven original monic basis elements are definitionally unchanged;
only the two final degree-sixteen operands are exchanged. -/
theorem aRawSwap_polyBasis (u:Fin 25→ℝ):
    normPolyBasis25 .square16 (aRawSwap u)=normPolyBasis25 .square16 u := by
  let kp : Fin 5→ℝ := fun i=>aRawDiff u i-(if i=0 then 1 else 0)
  let km : Fin 5→ℝ := fun i=> -aRawDiff u i-(if i=0 then 1 else 0)
  have hp:aNcoeff kp 1=aRawDiff u:=by
    funext i
    simp [aNcoeff,kp]
  have hm:aNcoeff km 1= -aRawDiff u:=by
    funext i
    simp [aNcoeff,km]
  have ep:aHalfNorm u (aRawMean u) kp 1=u:=by
    calc
      _ = aEdgeNorm u (aRawMean u) (aRawDiffCoords u 1) := by
        unfold aHalfNorm aEdgeNorm
        rw [hp,aRawDiffCoeffs_exact,one_smul]
      _ = u := aRawEdgeNorm_plus u
  have em:aHalfNorm u (aRawMean u) km 1=aRawSwap u:=by
    calc
      _ = aEdgeNorm u (aRawMean u) (aRawDiffCoords u (-1)) := by
        unfold aHalfNorm aEdgeNorm
        rw [hm,aRawDiffCoeffs_exact,neg_smul,one_smul]
      _ = aRawSwap u := aRawEdgeNorm_minus u
  funext i
  by_cases h:i.val<7
  · exact (congrArg (fun w=>normPolyBasis25 .square16 w i) em).symm.trans
      (aHalfNorm_first7 u (aRawMean u) km 1 i h)
  · have hi:i=7:=Fin.ext (by omega)
    subst i
    calc
      _ = normPolyBasis25 .square16 (aHalfNorm u (aRawMean u) km 1) 7 :=
        congrArg (fun w=>normPolyBasis25 .square16 w 7) em.symm
      _ = normPolyBasis25 .square16 (aHalfNorm u (aRawMean u) kp 1) 7 := by
        rw [aHalfNorm_last,aHalfNorm_last,hm,hp,←sub_eq_add_neg,sub_neg_eq_add,mul_comm]
      _ = _ := congrArg (fun w=>normPolyBasis25 .square16 w 7) ep

theorem aRawSwap_proj (u:Fin 25→ℝ):normProj25 .square16 (aRawSwap u)=normProj25 .square16 u := by
  have he:normBasis25 .square16 (aRawSwap u)=normBasis25 .square16 u:=by
    funext i
    exact congrArg polyToE32 (congrFun (aRawSwap_polyBasis u) i)
  unfold normProj25
  rw [he]

/-- The actual last two operands of generic A are allowed to be exchanged;
the mean remains fixed and the difference has the sign representative with q>0. -/
theorem aRawDiffProj (u:Fin 25→ℝ) (sgn:ℝ) (hs:sgn=1∨sgn= -1) :
    aEdgeProj u (aRawMean u) (aRawDiffCoords u sgn)=normProj25 .square16 u := by
  unfold aEdgeProj
  rcases hs with rfl|rfl
  · rw [aRawEdgeNorm_plus]
  · rw [aRawEdgeNorm_minus,aRawSwap_proj]

#print axioms aRawDiffProj
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5

-- Source ActualAGenericPathEntry
section PhysicalPart6
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial
noncomputable section
set_option maxHeartbeats 600000

theorem aGenericActualInRetainedFiber (u : Fin 25→ℝ) (hi:AlgebraicIndependent ℚ u) :
    normProj25 .square16 u∈aActualRetainedFiber u (aRawMean u) := by
  obtain ⟨hne,hres⟩:=aRawGuard_generic u hi
  let sgn:ℝ:=if u 24<u 19 then 1 else -1
  have hs:sgn=1∨sgn= -1 := by unfold sgn; split_ifs <;> simp
  let z:=aRawDiffCoords u sgn
  have hq:0<z.1 := by
    change 0<sgn*((u 19-u 24)/2)
    unfold sgn
    split_ifs with h
    · linarith only [h]
    · have hh:u 19<u 24:=lt_of_le_of_ne (le_of_not_gt h) hne
      linarith only [hh]
  have hj:z.2.2.1-z.1*centeredAomega u≠0 := by
    change sgn*((u 18-u 23)/2)+sgn*((u 19-u 24)/2)*centeredT8 u-
      sgn*((u 19-u 24)/2)*centeredAomega u≠0
    unfold centeredAomega
    have h : sgn*((u 18-u 23)/2)+sgn*((u 19-u 24)/2)*centeredT8 u-
      sgn*((u 19-u 24)/2)*(centeredT8 u+u 14)=
      sgn*(u 18-u 23-(u 19-u 24)*u 14)/2:=by ring
    rw [h]
    have hsn:sgn≠0:=by rcases hs with h|h <;> rw [h] <;> norm_num
    exact div_ne_zero (mul_ne_zero hsn hres) (by norm_num)
  refine ⟨z,Or.inl ⟨hq,Or.inl hj⟩,?_⟩
  exact aRawDiffProj u sgn hs

theorem aGenericActualZeroPath (u:Fin 25→ℝ) {p:E32}
    (hi:AlgebraicIndependent ℚ p) (hfix:matVec33 (normProj25 .square16 u) p=p) :
    JoinedIn (OmegaUnion \ Gr8Pi31) (normProj25 .square16 u)
      (aHalfProj u (aRawMean u) (aEdgeK u) 0) :=
  actualAPath_offDrop u (aRawMean u) (aGenericActualInRetainedFiber u
    (norm_params_independent_of_fix .square16 u hi hfix))

#print axioms aRawDiffProj
#print axioms aRawGuard_generic
#print axioms aGenericActualZeroPath
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart6

-- Source ActualCGenericGuard
section PhysicalPart7
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Matrix
noncomputable section
set_option maxHeartbeats 600000

/-- The actual C cubic low vector, in the original three-coordinate quotient. -/
theorem cActualB0_formula (p:PrefixParams) :
    B0_cEdge p=![p.B*p.eps-p.t6-p.h^2*p.delta,
      p.chi*p.delta-p.t5-p.h*p.delta*p.B,-p.t3-p.h*p.delta*p.chi] := by
  have h : H_drop p * L0_drop p - T_drop p =
    C (p.h*p.delta)*X^8+C (p.B*p.eps-p.t6)*X^6+
    C (p.chi*p.delta-p.t5)*X^5+C (p.chi*p.eps)*X^4+C (-p.t3)*X^3 := by
    unfold H_drop T_drop L0_drop Q_poly S_poly PrefixParams.g PrefixParams.delta PrefixParams.eps
    simp only [map_add,map_sub,map_neg,map_mul]
    ring
  rw [B0_cEdge,h]
  ext i; fin_cases i <;> rw [pi8653_apply] <;>
    simp only [H_drop,
      Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow] <;>
    norm_num; ring

/-- Cramer's numerator for coordinate 1, with the true D0 denominator.
The proof uses the existing exact basis rather than assuming a rational guard. -/
theorem cCoord1_cleared (p:PrefixParams) (hD:p.D0_drop≠0) :
    let a:=2*p.delta-p.h
    let b:=2*p.eps-p.B
    let c:=-p.chi+2*p.delta*p.eps
    let D:=c-p.eps*a-p.delta*b
    let V:=B0_cEdge p
    D*cCoord p V 1=D*V 0-a*(V 2-p.eps*V 0-p.delta*V 1) := by
  intro a b c D V
  let q:=cCoord p V
  have hinv : cBasis p * (cBasis p)⁻¹=1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (by
    rw [cBasis,det_cEdge_basis];exact neg_ne_zero.mpr hD))
  have hq : cBasis p *ᵥ q=V := by unfold q cCoord; rw [Matrix.mulVec_mulVec,hinv,Matrix.one_mulVec]
  have hq' : cBasis p *ᵥ ![q 0,q 1,q 2]=V := by
    rw [show (![q 0,q 1,q 2]:Fin 3→ℝ)=q by ext i;fin_cases i <;> rfl]
    exact hq
  rw [cBasis_mulVec] at hq'
  have h0:=congrFun hq' 0
  have h1:=congrFun hq' 1
  have h2:=congrFun hq' 2
  simp [A_cEdge,C1_cEdge,C2_cEdge,J_mat] at h0 h1 h2
  have e0:a*q 0+q 1=V 0:=by dsimp [a]; linear_combination h0
  have e1:b*q 0+q 2=V 1:=by dsimp [b]; linear_combination h1
  have e2:c*q 0+p.eps*q 1+p.delta*q 2=V 2:=by dsimp [c]; linear_combination h2
  change D*q 1=D*V 0-a*(V 2-p.eps*V 0-p.delta*V 1)
  unfold D
  linear_combination (c-p.eps*a-p.delta*b)*e0-a*(e2-p.eps*e0-p.delta*e1)

#print axioms cActualB0_formula
#print axioms cCoord1_cleared
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart7

-- Source BCenteredTailGuards
section PhysicalPart8
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Matrix
noncomputable section
set_option maxHeartbeats 600000

/-- Literal nonzero polynomials in the centered 24-variable tail. Both
have a one-coordinate integer witness, no generic guard assumption. -/
def bTailD {R:Type*} [CommRing R] (x:Fin 24→R):R :=
  x 2-x 0*x 3-x 1*x 4+2*x 4*x 3
def bTailK0 {R:Type*} [CommRing R] (x:Fin 24→R):R :=
  (x 0-x 4)*(x 7-x 10)-x 6+x 9

theorem bTailD_generic (x:Fin 24→ℝ) (hi:AlgebraicIndependent ℚ x):bTailD x≠0:=by
  let f:=bTailD (MvPolynomial.X : Fin 24→MvPolynomial (Fin 24) ℚ)
  have hf:f≠0:=by
    intro hz
    let w:Fin 24→ℚ:=fun j=>if j=2 then 1 else 0
    have h:=congrArg (MvPolynomial.aeval w) hz
    norm_num [f,bTailD,w] at h
  intro hz
  have h:MvPolynomial.aeval x f=0:=by
    simpa only [f,bTailD,map_sub,map_add,map_mul,map_ofNat,MvPolynomial.aeval_X] using hz
  exact hf ((algebraicIndependent_iff_injective_aeval.mp hi) (h.trans (map_zero _).symm))

theorem bTailK0_generic (x:Fin 24→ℝ) (hi:AlgebraicIndependent ℚ x):bTailK0 x≠0:=by
  let f:=bTailK0 (MvPolynomial.X : Fin 24→MvPolynomial (Fin 24) ℚ)
  have hf:f≠0:=by
    intro hz
    let w:Fin 24→ℚ:=fun j=>if j=6 then 1 else 0
    have h:=congrArg (MvPolynomial.aeval w) hz
    norm_num [f,bTailK0,w] at h
  intro hz
  have h:MvPolynomial.aeval x f=0:=by
    simpa only [f,bTailK0,map_sub,map_add,map_mul,MvPolynomial.aeval_X] using hz
  exact hf ((algebraicIndependent_iff_injective_aeval.mp hi) (h.trans (map_zero _).symm))

/-- Exact original B finite guards in genuine centered raw coordinates.
The `W−Y` guard already follows from the H coefficient in original slots 19 and 15. -/
theorem bCenteredTail_guards (n:Fin 25→ℝ)
    (hi:AlgebraicIndependent ℚ (fun j:Fin 24=>n j.succ)):
    let p:=centeredPrefixOfNorm n
    p.D0_drop≠0 ∧ K_drop p (centeredBL n)≠0 ∧
      genSeamW p (centeredB_Wcoeff n)≠C (centeredBRho n)*H_drop p+centeredBPsi n:=by
  intro p
  have hd:=bTailD_generic (fun j:Fin 24=>n j.succ) hi
  have he:bTailD (fun j:Fin 24=>n j.succ)=p.D0_drop:=by
    change n 3-n 1*n 4-n 2*n 5+2*n 5*n 4=_
    unfold p centeredPrefixOfNorm PrefixParams.D0_drop PrefixParams.D_guard PrefixParams.delta PrefixParams.eps
    ring
  rw [he] at hd
  have hk:=bTailK0_generic (fun j:Fin 24=>n j.succ) hi
  have hK0:K_drop p (centeredBL n) 0=bTailK0 (fun j:Fin 24=>n j.succ):=by
    let x:Fin 3→ℝ:=![n 11,n 10,n 9]
    have hK:K_drop p (centeredBL n)=B0_cEdge p+(J_mat p p.delta p.eps)*ᵥx:=K_affine_exact p x
    rw [hK,cActualB0_formula]
    change _=(n 1-n 5)*(n 8-n 11)-n 7+n 10
    simp [p,centeredPrefixOfNorm,centeredT8,PrefixParams.delta,PrefixParams.eps,J_mat,x]
    ring
  refine ⟨hd,fun h=>hk (hK0.symm.trans (congrFun h 0)),?_⟩
  intro he
  have hc:=congrArg (fun P:ℝ[X]=>P.coeff 8) he
  have hL:((eplusPoly ((centeredB_Wcoeff n) 2) ((centeredB_Wcoeff n) 1) ((centeredB_Wcoeff n) 0))).coeff 8=0:=
    hasCap_eplus _ _ _ 8 (by decide)
  have hR:(centeredBPsi n).coeff 8=0:=hasCap_eplus _ _ _ 8 (by decide)
  rw [genSeamW,coeff_add,coeff_C_mul,coeff_H_8,hL,mul_one,add_zero,
      coeff_add,coeff_C_mul,coeff_H_8,hR,mul_one,add_zero] at hc
  change n 19+centeredT8 n=centeredT8 n+n 15 at hc
  have hne:n 19≠n 15:=hi.injective.ne (by decide : (18:Fin 24)≠14)
  apply hne
  linarith only [hc]

#print axioms bCenteredTail_guards
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart8

-- Source BGenericIncidentRegularReturn
section PhysicalPart9
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxHeartbeats 1000000

/-- Free-centering extension of the actual regular relative B charts. -/
def bFullRegularReturn : Set Mat33 :=
  {P|∃ t:ℝ,∃ Q∈bCenteredRegularReturn,affineSpaceProj t Q=P}

theorem bCenteredRegularReturn_shift_joined (t:ℝ) {P Q:Mat33}
    (h:JoinedIn bCenteredRegularReturn P Q) :
    JoinedIn bFullRegularReturn (affineSpaceProj t P) (affineSpaceProj t Q) := by
  have hc:ContinuousOn (affineSpaceProj t) bCenteredRegularReturn:=
    (affineSpaceProj_continuousOn t (shapePiv8 .product20)).mono
      (fun R hR=>⟨OmegaB_subset_Gr8 hR.1.1.1,hR.1.1.2⟩)
  exact (h.map hc).mono (by rintro _ ⟨R,hR,rfl⟩;exact ⟨t,R,hR,rfl⟩)

/-- All algebraically generic actual B incident points reach the genuine
relative regular reversing seam and return inside the actual chart locus,
with the original free-centering parameter restored. -/
theorem bGenericIncident_regular_return (u:Fin 25→ℝ) {p:E32}
    (hi:AlgebraicIndependent ℚ p)
    (hfix:matVec33 (normProj25 .product20 u) p=p) :
    ∃ t:ℝ,∃ q:PrefixParams,∃ r>0,
      let v:Fin 3→ℝ:=![0,0,1]
      let P0:=affineSpaceProj (-t) (genSeamProj q 0 0 0 (-r) v 0 0)
      let P1:=affineSpaceProj (-t) (genSeamProj q 0 0 0 r v 0 0)
      q.D0_drop≠0 ∧
      JoinedIn bFullRegularReturn (normProj25 .product20 u) P0 ∧
      JoinedIn bFullRegularReturn P0 P1 ∧ JoinedIn bFullRegularReturn P1 P0 := by
  let P:=normProj25 .product20 u
  let t:=bCenter u
  let Q:=affineSpaceProj t P
  have hPord:P∈BOrdinary:=⟨subset_closure (bNormProj_actual u),actual_norm_pivot_det .product20 u⟩
  have hQa:Q∈ActualSpacesB:=affineSpaceProj_actual_B t (bNormProj_actual u)
  obtain ⟨n,hn⟩:=actualSpaces_subset_range_normProj25 .product20 hQa
  have hn0:n 0=0:=by
    have he:bCenter n=0:=by
      rw [←bProjectorCenter_actual,hn]
      change bProjectorCenter (affineSpaceProj t P)=0
      rw [bProjectorCenter_affine t hPord]
      change bProjectorCenter (normProj25 .product20 u)-t=0
      rw [bProjectorCenter_actual]
      exact sub_self _
    unfold bCenter at he
    linarith
  have hBack:affineSpaceProj (-t) (normProj25 .product20 n)=P:=by
    rw [hn]
    exact affineSpaceProj_inverse t (OmegaB_subset_Gr8 hPord.1)
  have hfix':matVec33 (affineSpaceProj (-t) (normProj25 .product20 n)) p=p:=by
    rw [hBack]
    exact hfix
  have hInd:=bShiftedCenteredTail_independent t n hn0 hi hfix'
  obtain ⟨hD,hK,hWY⟩:=bCenteredTail_guards n hInd
  let q:=centeredPrefixOfNorm n
  obtain ⟨r,hr,hreach,hforward,hreturn⟩:=bGuardedCentered_regular_return n hn0 hD hK hWY
  refine ⟨t,q,r,hr,hD,?_,?_,?_⟩
  · have h:=bCenteredRegularReturn_shift_joined (-t) hreach
    rw [hBack] at h
    exact h
  · exact bCenteredRegularReturn_shift_joined (-t) hforward
  · exact bCenteredRegularReturn_shift_joined (-t) hreturn

#print axioms bGenericIncident_regular_return
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart9
