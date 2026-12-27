module
public import Ch4Geom.M065
public import Ch4Geom.M028
public import Ch4Geom.M063
public import Ch4Geom.M064
public import Ch4Geom.M060
public import Ch4Geom.M042

-- Source ActualCTrueCenteredFiberPath
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxHeartbeats 1000000

/-- The actual C finite retained coordinates use the true centered prefix,
not centeredPrefixOfNorm applied to uncentered raw registers. -/
def cTrueRawDiffCoords (u:Fin 25→ℝ) (sgn:ℝ) : CEdgeCoords :=
  let p:=bCenteredPrefix u
  (sgn*cDiffJ u,sgn*cDiffQ u,
    sgn*(cDiffS u-p.delta*cDiffQ u),sgn*(cDiffX u-p.eps*cDiffQ u))

/-- Triangular exact inverse to the actual free-center difference readout.
The mean and terminal b slots remain fixed; only the two original fifth
factors are varied in their genuine retained finite coordinate space. -/
def cTrueRawDifference (u:Fin 25→ℝ) (z:CEdgeCoords) : Fin 4→ℝ :=
  let p:=bCenteredPrefix u
  let j:=z.1
  let q:=z.2.1-j*bCenteredH4 u
  let s:=z.2.2.1+p.delta*z.2.1-j*bCenteredH2 u+6*q*bCenter u^2
  let x:=z.2.2.2+p.eps*z.2.1-j*bCenteredH1 u-2*s*bCenter u+8*q*bCenter u^3
  ![x,s,q,j]

def cTrueEdgeNorm (u:Fin 25→ℝ) (v:Fin 4→ℝ) (b:Fin 3→ℝ) (z:CEdgeCoords) (a:Fin 5→ℝ) : Fin 25→ℝ :=
  let d:=cTrueRawDifference u z
  ![u 0,u 1,u 2,u 3,u 4,u 5,u 6,u 7,u 8,
    v 0+d 0,v 1+d 1,v 2+d 2,v 3+d 3,
    v 0-d 0,v 1-d 1,v 2-d 2,v 3-d 3,b 0,b 1,b 2,a 0,a 1,a 2,a 3,a 4]

def cTrueEdgeProj (u:Fin 25→ℝ) (v:Fin 4→ℝ) (b:Fin 3→ℝ) (r:CEdgeCoords×(Fin 5→ℝ)) : Mat33 :=
  normProj25 .product24 (cTrueEdgeNorm u v b r.1 r.2)
def cTrueActualRetainedFiber (u:Fin 25→ℝ) (v:Fin 4→ℝ) (b:Fin 3→ℝ) : Set Mat33 :=
  cTrueEdgeProj u v b '' (cEdgeRetained (bCenteredPrefix u) ×ˢ Set.univ)

theorem cTrueEdgeNorm_coords (u:Fin 25→ℝ) (v:Fin 4→ℝ) (b:Fin 3→ℝ)
    (z:CEdgeCoords) (a:Fin 5→ℝ) :
    cTrueRawDiffCoords (cTrueEdgeNorm u v b z a) 1=z := by
  let n:=cTrueEdgeNorm u v b z a
  let d:=cTrueRawDifference u z
  have hp:bCenteredPrefix n=bCenteredPrefix u:=rfl
  have hJ:cDiffJ n=z.1:=by
    change ((bCenterT8 u+(v 3+d 3))-(bCenterT8 u+(v 3-d 3)))/2=_
    change ((bCenterT8 u+(v 3+z.1))-(bCenterT8 u+(v 3-z.1)))/2=_
    ring
  have hQ:cDiffQ n=z.2.1:=by
    change ((bCenterT4 u+(v 2+d 2)+(v 3+d 3)*bCenteredH4 u)-
      (bCenterT4 u+(v 2-d 2)+(v 3-d 3)*bCenteredH4 u))/2=_
    unfold d cTrueRawDifference
    norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]; ring
  have hS:cDiffS n=z.2.2.1+(bCenteredPrefix u).delta*z.2.1:=by
    change ((bCenterT2 u+(v 1+d 1)-6*(v 2+d 2)*bCenter u^2+(v 3+d 3)*bCenteredH2 u)-
      (bCenterT2 u+(v 1-d 1)-6*(v 2-d 2)*bCenter u^2+(v 3-d 3)*bCenteredH2 u))/2=_
    unfold d cTrueRawDifference
    norm_num [Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]; ring
  have hX:cDiffX n=z.2.2.2+(bCenteredPrefix u).eps*z.2.1:=by
    change ((bCenterT1 u+(v 0+d 0)+2*(v 1+d 1)*bCenter u-8*(v 2+d 2)*bCenter u^3+(v 3+d 3)*bCenteredH1 u)-
      (bCenterT1 u+(v 0-d 0)+2*(v 1-d 1)*bCenter u-8*(v 2-d 2)*bCenter u^3+(v 3-d 3)*bCenteredH1 u))/2=_
    unfold d cTrueRawDifference
    norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]; ring
  unfold cTrueRawDiffCoords
  change (1*cDiffJ n,1*cDiffQ n,1*(cDiffS n-(bCenteredPrefix n).delta*cDiffQ n),
      1*(cDiffX n-(bCenteredPrefix n).eps*cDiffQ n))=z
  rw [hJ,hQ,hS,hX,hp]
  simp

theorem cTrueEdgeProj_continuous (u:Fin 25→ℝ) (v:Fin 4→ℝ) (b:Fin 3→ℝ) :
    Continuous (cTrueEdgeProj u v b) := by
  apply (continuous_normProj25 .product24).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp [cTrueEdgeNorm,cTrueRawDifference] <;> fun_prop

theorem cTrueActualRetainedFiber_connected (u:Fin 25→ℝ) (v:Fin 4→ℝ) (b:Fin 3→ℝ) :
    IsPathConnected (cTrueActualRetainedFiber u v b) :=
  ((cEdgeRetained_pathConnected _).prod isPathConnected_univ).image (cTrueEdgeProj_continuous u v b)

theorem cTrueRawDifference_inverse (u:Fin 25→ℝ) (sgn:ℝ) :
    cTrueRawDifference u (cTrueRawDiffCoords u sgn)=sgn • cRawDiff u := by
  funext i
  fin_cases i <;> simp [cTrueRawDifference,cTrueRawDiffCoords,cRawDiff,cDiffJ,cDiffQ,cDiffS,cDiffX,
    cShiftJ,cShiftQ,cShiftS,cShiftX,cLeftCoeff,cRightCoeff] <;> ring

theorem cTrueRawDiffProj (u:Fin 25→ℝ) (sgn:ℝ) (hs:sgn=1∨sgn= -1) :
    cTrueEdgeProj u (cRawMean u) (cRawFinalB u) (cTrueRawDiffCoords u sgn,cRawFinalA u)=
      normProj25 .product24 u := by
  have hn:cTrueEdgeNorm u (cRawMean u) (cRawFinalB u) (cTrueRawDiffCoords u sgn) (cRawFinalA u)=
      cEdgeNorm u (cRawMean u) (cRawFinalB u) (cRawDiffCoords u sgn) (cRawFinalA u):=by
    unfold cTrueEdgeNorm cEdgeNorm
    rw [cTrueRawDifference_inverse,cRawDiffCoeffs_exact]
  unfold cTrueEdgeProj
  rw [hn]
  exact cRawDiffProj u sgn hs

/-- Exact Cramer numerator equality for true free-centered C guard, before
any genericity is used. Thus no polynomial guard is changed by centering. -/
theorem cTrueCenteredGuardNum_exact (u:Fin 25→ℝ)
    (hD:(bCenteredPrefix u).D0_drop≠0) :
    cTrueCenteredGuardNum u=2*(-(bCenteredPrefix u).D0_drop)*
      cGuard1 (bCenteredPrefix u) (cDiffJ u) (cDiffS u-(bCenteredPrefix u).delta*cDiffQ u) := by
  let p:=bCenteredPrefix u
  let D:=(-p.chi+2*p.delta*p.eps)-p.eps*(2*p.delta-p.h)-p.delta*(2*p.eps-p.B)
  let V:=B0_cEdge p
  let j:=cDiffJ u
  let l:=cDiffS u-p.delta*cDiffQ u
  have hclr:D*cCoord p V 1=D*V 0-(2*p.delta-p.h)*(V 2-p.eps*V 0-p.delta*V 1):=
    cCoord1_cleared p hD
  have hD':-(bCenteredPrefix u).D0_drop=D:=by
    change -p.D0_drop=D
    unfold PrefixParams.D0_drop PrefixParams.D_guard D
    ring
  have he:cTrueCenteredGuardNum u=2*D*l+2*j*(D*V 0-(2*p.delta-p.h)*(V 2-p.eps*V 0-p.delta*V 1)):=by
    unfold D V j l
    rw [cActualB0_formula]
    norm_num [cTrueCenteredGuardNum,cDiffJ,cDiffQ,cDiffS,cShiftJ,cShiftQ,cShiftS,cLeftCoeff,cRightCoeff,
      p,bCenteredPrefix,PrefixParams.delta,PrefixParams.eps,bCenteredH,bCenteredB,bCenteredChi,
      bCenterDelta,bCenterEps,bCenterL0,bCenterR4,bCenterR2,bCenterR1,bCenterT8,bCenteredH4,bCenteredH2,bCenteredH1,bCenter]
    ring
  rw [he,hD']
  change _=2*D*(j*cCoord p V 1+l)
  rw [←hclr]
  ring

theorem cGenericTrueActualInRetainedFiber (u:Fin 25→ℝ) (hi:AlgebraicIndependent ℚ u) :
    normProj25 .product24 u∈cTrueActualRetainedFiber u (cRawMean u) (cRawFinalB u) := by
  obtain ⟨hD,_,_⟩:=actualC_open_guards u hi
  have hguard:cGuard1 (bCenteredPrefix u) (cDiffJ u)
      (cDiffS u-(bCenteredPrefix u).delta*cDiffQ u)≠0:=by
    intro hz
    exact cTrueCenteredGuardNum_generic u hi (by rw [cTrueCenteredGuardNum_exact u hD,hz,mul_zero])
  have hne:u 12≠u 16:=hi.injective.ne (by decide)
  let sgn:ℝ:=if u 16<u 12 then 1 else -1
  have hs:sgn=1∨sgn= -1:=by unfold sgn;split_ifs<;>simp
  have hsn:sgn≠0:=by rcases hs with h|h <;> rw [h] <;> norm_num
  let z:=cTrueRawDiffCoords u sgn
  have hj:0<z.1:=by
    change 0<sgn*cDiffJ u
    have he:cDiffJ u=(u 12-u 16)/2:=by unfold cDiffJ cShiftJ cLeftCoeff cRightCoeff;simp
    rw [he]
    unfold sgn
    split_ifs with h
    · linarith
    · have hh:u 12<u 16:=lt_of_le_of_ne (le_of_not_gt h) hne
      linarith
  have hg:cGuard1 (bCenteredPrefix u) z.1 z.2.2.1≠0:=by
    have he:cGuard1 (bCenteredPrefix u) z.1 z.2.2.1=
      sgn*cGuard1 (bCenteredPrefix u) (cDiffJ u) (cDiffS u-(bCenteredPrefix u).delta*cDiffQ u):=by
      unfold z cTrueRawDiffCoords cGuard1;ring
    rw [he];exact mul_ne_zero hsn hguard
  exact ⟨(z,cRawFinalA u),⟨⟨hj,Or.inl hg⟩,Set.mem_univ _⟩,cTrueRawDiffProj u sgn hs⟩

/-- Actual X-end of the original C half-chart when expressed in the
true free-centered retained fiber. The first guard is not needed at the
end: the second has a strictly dominating 1/√τ term. -/
def cTrueEdgeXEnd (u:Fin 25→ℝ) (τ:ℝ) : CEdgeCoords :=
  let p:=bCenteredPrefix u
  let s:=Real.sqrt τ
  (s,s*bCenteredH4 u,s*(bCenteredH2 u-p.delta*bCenteredH4 u),
    s⁻¹+s*(bCenteredH1 u-p.eps*bCenteredH4 u))

def cTrueEdgeRadius (u:Fin 25→ℝ) : ℝ :=
  let p:=bCenteredPrefix u
  (|cCoord p (B0_cEdge p) 2+bCenteredH1 u-p.eps*bCenteredH4 u|+1)⁻¹

theorem cTrueEdgeRadius_pos (u:Fin 25→ℝ) : 0<cTrueEdgeRadius u:=by
  unfold cTrueEdgeRadius; positivity

lemma cTrueEdge_Xend_retained (u:Fin 25→ℝ) {τ:ℝ} (ht:0<τ)
    (hsmall:τ<cTrueEdgeRadius u) : cTrueEdgeXEnd u τ∈cEdgeRetained (bCenteredPrefix u) := by
  let p:=bCenteredPrefix u
  let β:=cCoord p (B0_cEdge p) 2+bCenteredH1 u-p.eps*bCenteredH4 u
  refine ⟨Real.sqrt_pos.2 ht,Or.inr ?_⟩
  have he:cGuard2 p (cTrueEdgeXEnd u τ).1 (cTrueEdgeXEnd u τ).2.2.2=
      Real.sqrt τ*β+(Real.sqrt τ)⁻¹:=by
    unfold cGuard2 cTrueEdgeXEnd p β;ring
  change cGuard2 p (cTrueEdgeXEnd u τ).1 (cTrueEdgeXEnd u τ).2.2.2≠0
  rw [he]
  have hs:=Real.sqrt_pos.2 ht
  change τ < (|β|+1)⁻¹ at hsmall
  rw [←one_div] at hsmall
  have hmul:τ*(|β|+1)<1:=(lt_div_iff₀ (by positivity)).mp hsmall
  intro h
  have hh:=congrArg (fun a:ℝ=>Real.sqrt τ*a) h
  rw [mul_add,←mul_assoc,←pow_two,Real.sq_sqrt ht.le,mul_inv_cancel₀ hs.ne',mul_zero] at hh
  nlinarith [abs_nonneg β,neg_abs_le β,mul_le_mul_of_nonneg_left (neg_abs_le β) ht.le]

lemma cTrueRawDifference_Xend (u:Fin 25→ℝ) (τ:ℝ) :
    cTrueRawDifference u (cTrueEdgeXEnd u τ)=![((Real.sqrt τ)⁻¹),0,0,Real.sqrt τ] := by
  funext i;fin_cases i <;> simp [cTrueRawDifference,cTrueEdgeXEnd] <;> ring

lemma cTrueEdgeNorm_Xend (u:Fin 25→ℝ) (v:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ) (τ:ℝ) :
    cTrueEdgeNorm u v b (cTrueEdgeXEnd u τ) (cEdgeLiftA a τ)=cHalfNorm u v cEdgeK a b τ := by
  funext i
  fin_cases i <;> simp [cTrueEdgeNorm,cTrueRawDifference_Xend,cEdgeLiftA,cHalfNorm,cNcoeff,cEdgeK]

theorem cTrueActualEdge_joined (u:Fin 25→ℝ) (v:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ)
    {P:Mat33} (hP:P∈cTrueActualRetainedFiber u v b) {τ:ℝ} (ht:0<τ)
    (hsmall:τ<cTrueEdgeRadius u) :
    JoinedIn (cTrueActualRetainedFiber u v b) P (cHalfProj u v cEdgeK a b τ) := by
  apply (cTrueActualRetainedFiber_connected u v b).joinedIn _ hP
  rw [cHalfProj_eq_actual_norm u v cEdgeK a b ht,←cTrueEdgeNorm_Xend u v a b τ]
  exact ⟨(cTrueEdgeXEnd u τ,cEdgeLiftA a τ),⟨cTrueEdge_Xend_retained u ht hsmall,Set.mem_univ _⟩,rfl⟩

theorem cTrueActualPathToFreeEdge (u:Fin 25→ℝ) (v:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ)
    {P:Mat33} (hP:P∈cTrueActualRetainedFiber u v b) :
    let e:=cHalfProj u v cEdgeK a b 0
    e∈OmegaC ∧ e∉Gr8Pi31 ∧ JoinedIn (cTrueActualRetainedFiber u v b∪{e}) P e := by
  intro e
  let d:ℝ:=cTrueEdgeRadius u
  have hd:0<d:=cTrueEdgeRadius_pos u
  have hhalf:0<d/2:=by positivity
  have hlt:d/2<d:=by linarith
  have hfirst:JoinedIn (cTrueActualRetainedFiber u v b∪{e}) P (cHalfProj u v cEdgeK a b (d/2)):=
    (cTrueActualEdge_joined u v a b hP hhalf hlt).mono subset_union_left
  let f:ℝ→Mat33:=fun t=>cHalfProj u v cEdgeK a b ((d/2)*(1-t))
  have hc:Continuous f:=(continuous_cHalfProj u v cEdgeK a b).comp
    (continuous_const.mul (continuous_const.sub continuous_id))
  have hf0:f 0=cHalfProj u v cEdgeK a b (d/2):=by simp [f]
  have hf1:f 1=e:=by simp [f,e]
  have hmap:f '' Set.Icc (0:ℝ) 1⊆cTrueActualRetainedFiber u v b∪{e}:=by
    rintro R ⟨t,ht,rfl⟩
    rcases eq_or_lt_of_le ht.2 with he|he
    · subst t; exact Or.inr (Set.mem_singleton_iff.mpr hf1)
    · have hp:0<(d/2)*(1-t):=mul_pos hhalf (sub_pos.mpr he)
      have hh:(d/2)*(1-t)<d:=by
        have hh:1-t≤1:=by linarith [ht.1]
        have hmul:=mul_le_mul_of_nonneg_left hh hhalf.le
        rw [mul_one] at hmul
        exact hmul.trans_lt hlt
      exact Or.inl (cTrueActualEdge_joined u v a b hP hp hh).target_mem
  exact ⟨cHalfProj_boundary_mem_OmegaC u v _ a b,cHalfProj_not_drop u v _ a b 0,
    hfirst.trans (JoinedIn.ofLine hc.continuousOn hf0 hf1 hmap)⟩

/-- Actual physical C retained projector locus in the true centered
difference coordinates. Every point of the constructed fiber lies here. -/
def cPhysicalRetained : Set Mat33 :=
  {P | ∃ n:Fin 25→ℝ,P=normProj25 .product24 n ∧
    cTrueRawDiffCoords n 1∈cEdgeRetained (bCenteredPrefix n)}

theorem cTrueFiber_subset_physical (u:Fin 25→ℝ) (v:Fin 4→ℝ) (b:Fin 3→ℝ) :
    cTrueActualRetainedFiber u v b⊆cPhysicalRetained := by
  rintro P ⟨⟨z,a⟩,hz,rfl⟩
  refine ⟨cTrueEdgeNorm u v b z a,rfl,?_⟩
  rw [cTrueEdgeNorm_coords]
  exact hz.1

#print axioms cTrueFiber_subset_physical
#print axioms cTrueActualPathToFreeEdge
#print axioms cTrueEdgeNorm_coords
#print axioms cTrueCenteredGuardNum_exact
#print axioms cGenericTrueActualInRetainedFiber
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source ActualACHalfCenterExact
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Metric
noncomputable section

/-- The center of the original actual A half chart is the original
physical free-edge projector, not merely some point of the local image. -/
theorem aHalfCoordCenter_actual (u0:Fin 25→ℝ) (v:Fin 5→ℝ)
    (hω:(bCenteredPrefix u0).h+aShiftA u0-(bCenteredPrefix u0).d0≠0)
    (hD:(bCenteredPrefix u0).D_guard (aShiftA u0) (aShiftB u0)≠0)
    (hD0:(bCenteredPrefix u0).D0_drop≠0)
    (hχ:2*(bCenteredPrefix u0).chi≠(bCenteredPrefix u0).h*(bCenteredPrefix u0).B) :
    aHalfForward (aHalfCoordCenter u0 v)=aHalfProj u0 v (aEdgeK u0) 0 := by
  let e:=aHalfProj u0 v (aEdgeK u0) 0
  let x0:=aHalfCoordCenter u0 v
  let t:=fun n:ℕ=>1/((n:ℝ)+1)
  have ht:Tendsto t atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
  let n:=fun j:ℕ=>aHalfNorm u0 v (aEdgeK u0) (t j)
  have hn:Tendsto (fun j=>normProj25 .square16 (n j)) atTop (𝓝 e):=by
    apply ((continuous_aHalfProj u0 v (aEdgeK u0)).continuousAt.tendsto.comp ht).congr
    intro j
    exact aHalfProj_eq_actual_norm u0 v (aEdgeK u0) (by unfold t;positivity)
  have hCoord:=aCompleteRawCoords_components u0 v hω hD hD0 hχ hn
  have hx:Tendsto (fun j=>aCompleteRawCoordsComponents (n j)) atTop (𝓝 x0):=
    hCoord.1.prodMk_nhds (hCoord.2.1.prodMk_nhds (hCoord.2.2.1.prodMk_nhds (hCoord.2.2.2.1.prodMk_nhds
      (hCoord.2.2.2.2.1.prodMk_nhds hCoord.2.2.2.2.2))))
  have hD0x:(prefixCoords x0.2.1).D0_drop≠0:=by
    change (prefixCoords (acProjectorPrefixCoords .square16 e)).D0_drop≠0
    unfold e
    rw [aHalf_prefix_readback u0 v (aEdgeK u0)]
    exact hD0
  have hOpen:IsOpen {w:ACompleteCoordComponents|(prefixCoords w.2.1).D0_drop≠0}:=by
    apply isOpen_ne.preimage
    unfold PrefixParams.D0_drop PrefixParams.D_guard PrefixParams.delta PrefixParams.eps prefixCoords
    fun_prop
  have hF:ContinuousAt aHalfForward x0:=aHalfForward_contOn.continuousAt (hOpen.mem_nhds hD0x)
  have hreg:=aHalfRawGuards_eventually u0 v hω hD hD0 hn
  have hk:aHalfActualComp u0≠0:=by intro h;have hh:=congrFun h 0;norm_num [aHalfActualComp] at hh
  have hc:=scale_nonzero_eventually hCoord.2.2.2.2.2 hk
  have he:∀ᶠ j in atTop,
      aHalfForward (aCompleteRawCoordsComponents (n j))=normProj25 .square16 (n j):=by
    filter_upwards [hreg,hc] with j hj hnon
    exact aHalfForward_recovers_raw _ hj.1 hj.2.1 hj.2.2 hnon
  have he':(fun j=>aHalfForward (aCompleteRawCoordsComponents (n j))) =ᶠ[atTop]
      (fun j=>normProj25 .square16 (n j)) := he
  exact tendsto_nhds_unique (hF.tendsto.comp hx) (hn.congr' he'.symm)

/-- The original C guarded half-chart center is its own physical X-end,
including the actual old-space terminal correction. -/
theorem cHalfCoordCenter_actual (u0:Fin 25→ℝ) (v:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ)
    (hD:(bCenteredPrefix u0).D0_drop≠0)
    (hχ:2*(bCenteredPrefix u0).chi≠(bCenteredPrefix u0).h*(bCenteredPrefix u0).B)
    (hK:K_drop (bCenteredPrefix u0) (cHalfW u0 b)≠0) :
    cHalfForward (cHalfCoordCenter u0 v a b)=cHalfProj u0 v cEdgeK a b 0 := by
  let e:=cHalfProj u0 v cEdgeK a b 0
  let x0:=cHalfCoordCenter u0 v a b
  let t:=fun n:ℕ=>1/((n:ℝ)+1)
  have ht:Tendsto t atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
  let n:=fun j:ℕ=>cHalfNorm u0 v cEdgeK a b (t j)
  have hn:Tendsto (fun j=>normProj25 .product24 (n j)) atTop (𝓝 e):=by
    apply ((continuous_cHalfProj u0 v cEdgeK a b).continuousAt.tendsto.comp ht).congr
    intro j
    exact cHalfProj_eq_actual_norm u0 v cEdgeK a b (by unfold t;positivity)
  have hCoord:=cCompleteRawCoords_components u0 v a b hD hχ hK hn
  have hx:=cCompleteBoundCoords_limit u0 v a b hD hχ hK hn
  have hDx:(prefixCoords x0.2.1).D0_drop≠0:=by
    change (prefixCoords (acProjectorPrefixCoords .product24 e)).D0_drop≠0
    unfold e
    rw [cHalf_prefix_readback u0 v cEdgeK a b]
    exact hD
  have hOpen:IsOpen {w:CCompleteCoordComponents|(prefixCoords w.2.1).D0_drop≠0}:=by
    apply isOpen_ne.preimage
    unfold PrefixParams.D0_drop PrefixParams.D_guard PrefixParams.delta PrefixParams.eps prefixCoords
    fun_prop
  have hF:ContinuousAt cHalfForward x0:=cHalfForward_contOn.continuousAt (hOpen.mem_nhds hDx)
  have hreg:=(cActualHalf_terminal_limit u0 v cEdgeK a b hD hK hn).1
  have hk:(![1,bCenteredH4 u0,bCenteredH2 u0]:Fin 3→ℝ)≠0:=by intro h;have hh:=congrFun h 0;norm_num at hh
  have hc:=scale_nonzero_eventually hCoord.2.2.2.2.1 hk
  have he:∀ᶠ j in atTop,cHalfForward (cCompleteBoundCoords (n j))=normProj25 .product24 (n j):=by
    filter_upwards [hreg,hc] with j hj hnon
    exact cHalfForward_recovers_raw _ hj.1 hj.2 hnon
  have he':(fun j=>cHalfForward (cCompleteBoundCoords (n j))) =ᶠ[atTop]
      (fun j=>normProj25 .product24 (n j)) := he
  exact tendsto_nhds_unique (hF.tendsto.comp hx) (hn.congr' he'.symm)

#print axioms aHalfCoordCenter_actual
#print axioms cHalfCoordCenter_actual
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source ActualCFreeBoundaryConnection
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Metric Topology
noncomputable section

/-- Same true original C connection, including its terminal K guard;
the retained actual path and the half-image use precisely the same
raw mean, last parameters and X-edge. -/
theorem actualC_generic_free_half (u:Fin 25→ℝ) (hi:AlgebraicIndependent ℚ u) :
    let v:=cRawMean u
    let a:=cRawFinalA u
    let b:=cRawFinalB u
    let e:=cHalfProj u v cEdgeK a b 0
    let x0:=cHalfCoordCenter u v a b
    e∈OmegaC ∧ e∉Gr8Pi31 ∧ cHalfForward x0=e ∧
    JoinedIn (cPhysicalRetained∪{e}) (normProj25 .product24 u) e ∧
    ∃ r>0,∃ δ>0,
      let H:=closedBall x0 r∩{w|0≤w.2.2.2.1}
      OmegaUnion∩ball e δ=(cHalfForward '' H)∩ball e δ ∧
      Nonempty (H ≃ₜ (cHalfForward '' H)) := by
  intro v a b e x0
  obtain ⟨hD0,hχ,hK⟩:=actualC_open_guards u hi
  obtain ⟨he,hDrop,hpath⟩:=cTrueActualPathToFreeEdge u v a b (cGenericTrueActualInRetainedFiber u hi)
  exact ⟨he,hDrop,cHalfCoordCenter_actual u v a b hD0 hχ hK,hpath.mono (union_subset_union (cTrueFiber_subset_physical u v b) Subset.rfl),
    actualC_union_free_half u v a b hD0 hχ hK⟩

theorem actualC_generic_incident_free_half (u:Fin 25→ℝ) {p:E32}
    (hp:AlgebraicIndependent ℚ p) (hfix:matVec33 (normProj25 .product24 u) p=p) :
    let v:=cRawMean u
    let a:=cRawFinalA u
    let b:=cRawFinalB u
    let e:=cHalfProj u v cEdgeK a b 0
    let x0:=cHalfCoordCenter u v a b
    e∈OmegaC ∧ e∉Gr8Pi31 ∧ cHalfForward x0=e ∧
    JoinedIn (cPhysicalRetained∪{e}) (normProj25 .product24 u) e ∧
    ∃ r>0,∃ δ>0,
      let H:=closedBall x0 r∩{w|0≤w.2.2.2.1}
      OmegaUnion∩ball e δ=(cHalfForward '' H)∩ball e δ ∧
      Nonempty (H ≃ₜ (cHalfForward '' H)) :=
  actualC_generic_free_half u (norm_params_independent_of_fix .product24 u hp hfix)

#print axioms actualC_generic_incident_free_half

end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source ActualACFreeBoundaryConnection
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Metric Topology
noncomputable section

/-- One actual original generic A retained fiber reaches its true half
boundary and the physical local half-image theorem applies there.
The path, boundary membership and relative image use the SAME raw
prefix/mean, not unrelated witnesses. -/
theorem actualA_generic_free_half (u:Fin 25→ℝ) (hi:AlgebraicIndependent ℚ u) :
    let v:=aRawMean u
    let e:=aHalfProj u v (aEdgeK u) 0
    let x0:=aHalfCoordCenter u v
    e∈OmegaA ∧ e∉Gr8Pi31 ∧ aHalfForward x0=e ∧
    JoinedIn (aPhysicalPositiveRetained∪{e}) (normProj25 .square16 u) e ∧
    ∃ r>0,∃ δ>0,
      let H:=closedBall x0 r∩{w|0≤w.2.2.2.2.1}
      OmegaUnion∩ball e δ=(aHalfForward '' H)∩ball e δ ∧
      Nonempty (H ≃ₜ (aHalfForward '' H)) := by
  intro v e x0
  obtain ⟨hD0,hχ,hω,hD⟩:=actualA_open_guards u hi
  have he:=aHalfProj_boundary_mem_OmegaA u v (aEdgeK u)
  have hDrop:=aHalfProj_not_drop u v (aEdgeK u) 0
  have hpath:=(aPositivePathToFreeEdge u v (aGenericActualInPositiveFiber u hi)).mono
    (union_subset_union (aPositiveFiber_subset_physical u v) Subset.rfl)
  exact ⟨he,hDrop,aHalfCoordCenter_actual u v hω hD hD0 hχ,hpath,actualA_union_free_half u v hω hD hD0 hχ⟩

/-- Any algebraically generic actual incident target has the required raw
A normalization genericity, so no new generic assumption is introduced
in the entrance to the actual retained fiber. -/
theorem actualA_generic_incident_free_half (u:Fin 25→ℝ) {p:E32}
    (hp:AlgebraicIndependent ℚ p) (hfix:matVec33 (normProj25 .square16 u) p=p) :
    let v:=aRawMean u
    let e:=aHalfProj u v (aEdgeK u) 0
    let x0:=aHalfCoordCenter u v
    e∈OmegaA ∧ e∉Gr8Pi31 ∧ aHalfForward x0=e ∧
    JoinedIn (aPhysicalPositiveRetained∪{e}) (normProj25 .square16 u) e ∧
    ∃ r>0,∃ δ>0,
      let H:=closedBall x0 r∩{w|0≤w.2.2.2.2.1}
      OmegaUnion∩ball e δ=(aHalfForward '' H)∩ball e δ ∧
      Nonempty (H ≃ₜ (aHalfForward '' H)) :=
  actualA_generic_free_half u (norm_params_independent_of_fix .square16 u hp hfix)

#print axioms actualA_generic_incident_free_half

end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

-- Source ActualHalfZeroErasure
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Metric Topology
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The flat zero move preserves the actual closed halfspace when the
translation points inward. The target can lie outside the halfspace. -/
theorem flatZeroRelocate_map_halfBall
    (ℓ : H →L[ℝ] ℝ) (a : ℝ) (x y : H) {r : ℝ}
    (hr : 0 < r) (hxy : ‖x-y‖ < r/2) (hx : a ≤ ℓ x) (hy : ℓ y < a) :
    MapsTo (flatZeroRelocate x y r)
      (closedBall y r ∩ {z | a ≤ ℓ z})
      (closedBall y r ∩ {z | a ≤ ℓ z}) := by
  intro z hz
  refine ⟨flatZeroRelocate_map_ball x y hr hxy hz.1, ?_⟩
  change a ≤ ℓ (z + flatZeroCut y z r • (x-y))
  rw [map_add,map_smul,map_sub,smul_eq_mul]
  exact hz.2.trans (le_add_of_nonneg_right
    (mul_nonneg (le_max_left _ _) (sub_nonneg.mpr (hy.le.trans hx))))

/-- An explicit physical section modification on a relative chart half-ball.
The exterior target has no physical preimage. No Euler/extension axiom or
section-existence assumption is used: the actual old section is changed by
precomposition with the supported inward translation in its local frame. -/
theorem erase_actual_union_half_patch
    (w : FlatActualUnionPoint→E32) (hw : Continuous w)
    (hperp : ∀ P,matVec33 P.val (w P)=0)
    (hD : ∀ P, P.val∈Gr8Pi31→w P=e32)
    (ℓ : H →L[ℝ] ℝ) (a : ℝ)
    (x y : H) {r : ℝ} (hr:0<r) (hxy:‖x-y‖<r/2)
    (hx:a≤ℓ x) (hy:ℓ y<a)
    (K : Set H) (hK:K=closedBall y r ∩ {z | a≤ℓ z})
    (P : H→FlatActualUnionPoint) (ψ : FlatActualUnionPoint→H)
    (T : Set FlatActualUnionPoint) (hT : T=P '' K) (hclosed:IsClosed T)
    (hψ:ContinuousOn ψ T) (hleft:∀ z∈K,ψ (P z)=z)
    (hboundary:∀ R∈frontier T, ‖ψ R-y‖=r)
    (hdrop:∀ R∈T,R.val∉Gr8Pi31)
    (v : H→FlatLocal25) (hv : ContinuousOn v K)
    (hV : ∀ z∈K,v z=0↔z=x)
    (decode : H×FlatLocal25→E32)
    (hd : ContinuousOn decode {p | p.1∈K})
    (hdp : ∀ z∈K,∀ k,matVec33 (P z).val (decode (z,k))=0)
    (hdz : ∀ z∈K,∀ k,decode (z,k)=0↔k=0)
    (he : ∀ z∈K,decode (z,v z)=w (P z)) :
    ∃ w' : FlatActualUnionPoint→E32, Continuous w' ∧
      (∀ R,matVec33 R.val (w' R)=0) ∧
      (∀ R,R.val∈Gr8Pi31→w' R=e32) ∧
      (∀ R∉T,w' R=w R) ∧
      (∀ R∈T,w' R≠0) := by
  classical
  have hmove : MapsTo (flatZeroRelocate x y r) K K := by
    rw [hK]
    exact flatZeroRelocate_map_halfBall ℓ a x y hr hxy hx hy
  let g := v ∘ flatZeroRelocate x y r
  have hg : ContinuousOn g K :=
    hv.comp (flatZeroRelocate_continuous x y r).continuousOn hmove
  have hgb : ∀ z, r≤‖z-y‖→g z=v z := by
    intro z hz
    change v (flatZeroRelocate x y r z)=v z
    rw [flatZeroRelocate_boundary x y z hr hz]
  have hgz : ∀ z∈K,g z≠0 := by
    intro z hz hz0
    have hpre := (hV _ (hmove hz)).mp hz0
    have hzy := (flatZeroRelocate_unique_preimage x y z hr hxy).mp hpre
    rw [hK,hzy] at hz
    exact (not_le.mpr hy) hz.2
  have hm : MapsTo ψ T K := by
    intro R hR
    rw [hT] at hR
    obtain ⟨z,hz,rfl⟩:=hR
    rwa [hleft z hz]
  have hright : ∀ R∈T,P (ψ R)=R := by
    intro R hR
    rw [hT] at hR
    obtain ⟨z,hz,rfl⟩:=hR
    rw [hleft z hz]
  let p : FlatActualUnionPoint→H×FlatLocal25 := fun R=>(ψ R,g (ψ R))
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
    change decode (ψ R,g (ψ R))≠0
    exact fun h => hgz _ (hm hR) ((hdz _ (hm hR) _).mp h)

#print axioms flatZeroRelocate_map_halfBall
#print axioms erase_actual_union_half_patch
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5
