module
public import Ch4Geom.M018
public import Ch4Geom.M020
public import DropUnion.ACFiniteCharts
public import Ch4Geom.M017

-- Source DropUnion.ActualMovingEscapeFull
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
open scoped Matrix
noncomputable section
theorem aActualMovingEscape_full {α:Type*} {f:Filter α} [NeBot f]
    {p:α→PrefixParams} {p0:PrefixParams} {a b ω:α→ℝ} {a0 b0 ω0:ℝ}
    {P:α→ℝ[X]} {P0:ℝ[X]} (hP0:P0∈EPlus_sub)
    {G:α→Fin 7→E32} {G0:Fin 7→E32} (hG0:LinearIndependent ℝ G0)
    (hGT:Tendsto G f (𝓝 G0))
    (hU0:Submodule.span ℝ (Set.range G0)=Submodule.map polyToE32 (aOld p0 a0 b0 ω0 P0))
    (hU:∀ᶠ t in f,LinearIndependent ℝ (G t) ∧
      Submodule.span ℝ (Set.range (G t))=Submodule.map polyToE32 (aOld (p t) (a t) (b t) (ω t) (P t)))
    (isS:Bool) (hB:Tendsto (fun t=>aEdgeCompFrame (p t) isS) f (𝓝 (aEdgeCompFrame p0 isS)))
    {c:α→ℝ} {x:α→Fin 4→ℝ} (hc:∀ᶠ t in f,c t≠0)
    (hsmall:Tendsto (fun t=>(c t)⁻¹ • edgeCompVec (aEdgeCompFrame (p t) isS) (x t)) f (𝓝 0))
    {Y0:E32}
    (hY:Tendsto (fun t=>gramAnn (G t)
      (vecProd32 (c t • edgeAxisVec isS+edgeCompVec (aEdgeCompFrame (p t) isS) (x t))
        (c t • edgeAxisVec isS+edgeCompVec (aEdgeCompFrame (p t) isS) (x t)))) f (𝓝 Y0)) :
    let K := edgeLeftInverse (movingEdgeColumns G0 (aEdgeCompFrame p0 isS) ((2:ℝ) • edgeAxisVec isS))*ᵥ Y0
    Tendsto (fun t=>c t • x t) f (𝓝 K) ∧
      Y0=gramAnn G0 (vecProd32 ((2:ℝ) • edgeAxisVec isS) (edgeCompVec (aEdgeCompFrame p0 isS) K)) := by
  intro K
  have hInj := aActualEdgeColumns_injective p0 a0 b0 ω0 hP0 isS hG0 hU0
  have hD2 : ∀ᶠ t in f,gramAnn (G t) (vecProd32 (edgeAxisVec isS) (edgeAxisVec isS))=0 := by
    filter_upwards [hU] with t ht
    exact actual_edge_axis_kernel ht.1 ht.2 isS (Submodule.mem_sup_left (edgeAxis_sq_mem_V (p t) isS))
  have hlim := moving_edge_scaled_coordinates_limit hG0 hGT hB tendsto_const_nhds hInj hc hsmall hD2 hY
  exact ⟨hlim,moving_edge_limit_in_exact_range hG0 hGT hB tendsto_const_nhds hc hsmall hD2 hY hlim⟩

theorem cActualMovingEscape_full {α:Type*} {f:Filter α} [NeBot f]
    {p:α→PrefixParams} {p0:PrefixParams}
    {G:α→Fin 6→E32} {G0:Fin 6→E32} (hG0:LinearIndependent ℝ G0)
    (hGT:Tendsto G f (𝓝 G0))
    (hU0:Submodule.span ℝ (Set.range G0)=Submodule.map polyToE32 (V_sub p0))
    (hU:∀ᶠ t in f,LinearIndependent ℝ (G t) ∧
      Submodule.span ℝ (Set.range (G t))=Submodule.map polyToE32 (V_sub (p t)))
    (isS:Bool) (hB:Tendsto (fun t=>cEdgeCompFrame (p t) isS) f (𝓝 (cEdgeCompFrame p0 isS)))
    {c:α→ℝ} {x:α→Fin 3→ℝ} (hc:∀ᶠ t in f,c t≠0)
    (hsmall:Tendsto (fun t=>(c t)⁻¹ • edgeCompVec (cEdgeCompFrame (p t) isS) (x t)) f (𝓝 0))
    {Y0:E32}
    (hY:Tendsto (fun t=>gramAnn (G t)
      (vecProd32 (c t • edgeAxisVec isS+edgeCompVec (cEdgeCompFrame (p t) isS) (x t))
        (c t • edgeAxisVec isS+edgeCompVec (cEdgeCompFrame (p t) isS) (x t)))) f (𝓝 Y0)) :
    let K := edgeLeftInverse (movingEdgeColumns G0 (cEdgeCompFrame p0 isS) ((2:ℝ) • edgeAxisVec isS))*ᵥ Y0
    Tendsto (fun t=>c t • x t) f (𝓝 K) ∧
      Y0=gramAnn G0 (vecProd32 ((2:ℝ) • edgeAxisVec isS) (edgeCompVec (cEdgeCompFrame p0 isS) K)) := by
  intro K
  have hInj := cActualEdgeColumns_injective p0 isS hG0 hU0
  have hD2 : ∀ᶠ t in f,gramAnn (G t) (vecProd32 (edgeAxisVec isS) (edgeAxisVec isS))=0 := by
    filter_upwards [hU] with t ht
    exact actual_edge_axis_kernel ht.1 ht.2 isS (edgeAxis_sq_mem_V (p t) isS)
  have hlim := moving_edge_scaled_coordinates_limit hG0 hGT hB tendsto_const_nhds hInj hc hsmall hD2 hY
  exact ⟨hlim,moving_edge_limit_in_exact_range hG0 hGT hB tendsto_const_nhds hc hsmall hD2 hY hlim⟩

#print axioms aActualMovingEscape_full
#print axioms cActualMovingEscape_full
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source DropUnion.ActualAxisSplit
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
def aAxisIdx (isS:Bool) : Fin 5 := if isS then 3 else 4
def aAxisOther (isS:Bool) : Fin 4→Fin 5 := if isS then ![0,1,2,4] else ![0,1,2,3]
def cAxisIdx (isS:Bool) : Fin 4 := if isS then 2 else 3
def cAxisOther (isS:Bool) : Fin 3→Fin 4 := if isS then ![0,1,3] else ![0,1,2]

theorem continuous_aEdgeCompFrame (isS:Bool) :
    Continuous (fun z:Fin 8→ℝ=>aEdgeCompFrame (prefixCoords z) isS) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_centeredTVec
  · exact continuous_centeredHVec
  · change Continuous (fun _ : Fin 8→ℝ=>polyToE32 Q_poly)
    exact continuous_const
  · cases isS
    · change Continuous (fun _ : Fin 8→ℝ=>polyToE32 S_poly)
      exact continuous_const
    · change Continuous (fun _ : Fin 8→ℝ=>polyToE32 X)
      exact continuous_const

theorem continuous_cEdgeCompFrame (isS:Bool) :
    Continuous (fun z:Fin 8→ℝ=>cEdgeCompFrame (prefixCoords z) isS) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_centeredHVec
  · change Continuous (fun _ : Fin 8→ℝ=>polyToE32 Q_poly)
    exact continuous_const
  · cases isS
    · change Continuous (fun _ : Fin 8→ℝ=>polyToE32 S_poly)
      exact continuous_const
    · change Continuous (fun _ : Fin 8→ℝ=>polyToE32 X)
      exact continuous_const

theorem aAxis_split (p:PrefixParams) (isS:Bool) (x:Fin 5→ℝ) :
    edgeCompVec (aSquareFullFrame p) x=
      x (aAxisIdx isS) • edgeAxisVec isS+edgeCompVec (aEdgeCompFrame p isS) (fun i=>x (aAxisOther isS i)) := by
  cases isS <;> simp [edgeCompVec,aSquareFullFrame,aAxisIdx,aAxisOther,edgeAxisVec,edgeAxis,
    aEdgeCompFrame,aEdgeCompPoly,Fin.sum_univ_succ] <;> abel
theorem cAxis_split (p:PrefixParams) (isS:Bool) (x:Fin 4→ℝ) :
    edgeCompVec (cSquareFullFrame p) x=
      x (cAxisIdx isS) • edgeAxisVec isS+edgeCompVec (cEdgeCompFrame p isS) (fun i=>x (cAxisOther isS i)) := by
  cases isS <;> simp [edgeCompVec,cSquareFullFrame,cAxisIdx,cAxisOther,edgeAxisVec,edgeAxis,
    cEdgeCompFrame,cEdgeCompPoly,Fin.sum_univ_succ] <;> abel

lemma aEdgeCompFrame_poly (p:PrefixParams) (isS:Bool) (x:Fin 4→ℝ) :
    edgeCompVec (aEdgeCompFrame p isS) x =
      polyToE32 (aN p (x 0) (x 1) (eplusPoly (x 2) (if isS then 0 else x 3) (if isS then x 3 else 0))) := by
  cases isS <;> simp [edgeCompVec,aEdgeCompFrame,aEdgeCompPoly,aN,eplusPoly,Fin.sum_univ_succ,
    ←poly_smul,map_add,add_assoc]
lemma cEdgeCompFrame_poly (p:PrefixParams) (isS:Bool) (x:Fin 3→ℝ) :
    edgeCompVec (cEdgeCompFrame p isS) x =
      polyToE32 (lowN p (x 0) (eplusPoly (x 1) (if isS then 0 else x 2) (if isS then x 2 else 0))) := by
  cases isS <;> simp [edgeCompVec,cEdgeCompFrame,cEdgeCompPoly,lowN,eplusPoly,Fin.sum_univ_succ,
    ←poly_smul,map_add]

/-- Actual normalized coordinates approaching one projective A axis satisfy
exact square-chart convergence; no arbitrary rate estimate is an extra premise. -/
theorem aActualAxis_limit {z:ℕ→Fin 8→ℝ} {z0:Fin 8→ℝ} (hz:Tendsto z atTop (𝓝 z0))
    {a b ω:ℕ→ℝ} {a0 b0 ω0:ℝ} {P:ℕ→ℝ[X]} {P0:ℝ[X]} (hP0:P0∈EPlus_sub)
    {G:ℕ→Fin 7→E32} {G0:Fin 7→E32} (hG:LinearIndependent ℝ G0) (hGT:Tendsto G atTop (𝓝 G0))
    (hU0:Submodule.span ℝ (Set.range G0)=Submodule.map polyToE32 (aOld (prefixCoords z0) a0 b0 ω0 P0))
    (hU:∀ᶠ n in atTop,LinearIndependent ℝ (G n) ∧
      Submodule.span ℝ (Set.range (G n))=Submodule.map polyToE32 (aOld (prefixCoords (z n)) (a n) (b n) (ω n) (P n)))
    (x:ℕ→Fin 5→ℝ) (hx:Tendsto (fun n=>‖x n‖) atTop atTop) {v:Fin 5→ℝ}
    (hv:Tendsto (fun n=>‖x n‖⁻¹ • x n) atTop (𝓝 v)) (isS:Bool)
    (hi:v (aAxisIdx isS)≠0) (hj:∀ i,v (aAxisOther isS i)=0)
    {Y0:E32}
    (hY:Tendsto (fun n=>gramAnn (G n)
      (vecProd32 (edgeCompVec (aSquareFullFrame (prefixCoords (z n))) (x n))
        (edgeCompVec (aSquareFullFrame (prefixCoords (z n))) (x n)))) atTop (𝓝 Y0)) :
    ∃ K:Fin 4→ℝ, Tendsto (fun n=>(x n (aAxisIdx isS))⁻¹) atTop (𝓝 0) ∧
      Tendsto (fun n=>x n (aAxisIdx isS) • (fun i=>x n (aAxisOther isS i))) atTop (𝓝 K) ∧
      Y0=gramAnn G0 (vecProd32 ((2:ℝ) • edgeAxisVec isS) (edgeCompVec (aEdgeCompFrame (prefixCoords z0) isS) K)) := by
  let c:=fun n=>x n (aAxisIdx isS)
  let r:=fun n i=>x n (aAxisOther isS i)
  obtain ⟨hc,hr⟩ := axis_ratio_limit hv (aAxisIdx isS) (aAxisOther isS) hi hj
  have hB := (continuous_aEdgeCompFrame isS).continuousAt.tendsto.comp hz
  have hsmall0:=edgeCompVec_continuous.continuousAt.tendsto.comp (hB.prodMk_nhds hr)
  have hsmall : Tendsto (fun n=>(c n)⁻¹ • edgeCompVec (aEdgeCompFrame (prefixCoords (z n)) isS) (r n)) atTop (𝓝 0) := by
    have h0:edgeCompVec (aEdgeCompFrame (prefixCoords z0) isS) 0=0 := by simp [edgeCompVec]
    change Tendsto (fun n=>edgeCompVec (aEdgeCompFrame (prefixCoords (z n)) isS) ((c n)⁻¹ • r n)) atTop
      (𝓝 (edgeCompVec (aEdgeCompFrame (prefixCoords z0) isS) 0)) at hsmall0
    simpa only [edgeCompVec_smul,h0] using hsmall0
  have hY' : Tendsto (fun n=>gramAnn (G n)
      (vecProd32 (c n • edgeAxisVec isS+edgeCompVec (aEdgeCompFrame (prefixCoords (z n)) isS) (r n))
        (c n • edgeAxisVec isS+edgeCompVec (aEdgeCompFrame (prefixCoords (z n)) isS) (r n)))) atTop (𝓝 Y0) := by
    simpa only [aAxis_split (prefixCoords _) isS,c,r] using hY
  obtain ⟨hK,hY0⟩:=aActualMovingEscape_full hP0 hG hGT hU0 hU isS hB hc hsmall hY'
  exact ⟨_,axis_denominator_inv_tendsto_zero hx hv (aAxisIdx isS) hi,hK,hY0⟩

/-- Actual C axis analogue, using only three complementary coefficients. -/
theorem cActualAxis_limit {z:ℕ→Fin 8→ℝ} {z0:Fin 8→ℝ} (hz:Tendsto z atTop (𝓝 z0))
    {G:ℕ→Fin 6→E32} {G0:Fin 6→E32} (hG:LinearIndependent ℝ G0) (hGT:Tendsto G atTop (𝓝 G0))
    (hU0:Submodule.span ℝ (Set.range G0)=Submodule.map polyToE32 (V_sub (prefixCoords z0)))
    (hU:∀ᶠ n in atTop,LinearIndependent ℝ (G n) ∧
      Submodule.span ℝ (Set.range (G n))=Submodule.map polyToE32 (V_sub (prefixCoords (z n))))
    (x:ℕ→Fin 4→ℝ) (hx:Tendsto (fun n=>‖x n‖) atTop atTop) {v:Fin 4→ℝ}
    (hv:Tendsto (fun n=>‖x n‖⁻¹ • x n) atTop (𝓝 v)) (isS:Bool)
    (hi:v (cAxisIdx isS)≠0) (hj:∀ i,v (cAxisOther isS i)=0)
    {Y0:E32}
    (hY:Tendsto (fun n=>gramAnn (G n)
      (vecProd32 (edgeCompVec (cSquareFullFrame (prefixCoords (z n))) (x n))
        (edgeCompVec (cSquareFullFrame (prefixCoords (z n))) (x n)))) atTop (𝓝 Y0)) :
    ∃ K:Fin 3→ℝ, Tendsto (fun n=>(x n (cAxisIdx isS))⁻¹) atTop (𝓝 0) ∧
      Tendsto (fun n=>x n (cAxisIdx isS) • (fun i=>x n (cAxisOther isS i))) atTop (𝓝 K) ∧
      Y0=gramAnn G0 (vecProd32 ((2:ℝ) • edgeAxisVec isS) (edgeCompVec (cEdgeCompFrame (prefixCoords z0) isS) K)) := by
  let c:=fun n=>x n (cAxisIdx isS)
  let r:=fun n i=>x n (cAxisOther isS i)
  obtain ⟨hc,hr⟩ := axis_ratio_limit hv (cAxisIdx isS) (cAxisOther isS) hi hj
  have hB := (continuous_cEdgeCompFrame isS).continuousAt.tendsto.comp hz
  have hsmall0:=edgeCompVec_continuous.continuousAt.tendsto.comp (hB.prodMk_nhds hr)
  have hsmall : Tendsto (fun n=>(c n)⁻¹ • edgeCompVec (cEdgeCompFrame (prefixCoords (z n)) isS) (r n)) atTop (𝓝 0) := by
    have h0:edgeCompVec (cEdgeCompFrame (prefixCoords z0) isS) 0=0 := by simp [edgeCompVec]
    change Tendsto (fun n=>edgeCompVec (cEdgeCompFrame (prefixCoords (z n)) isS) ((c n)⁻¹ • r n)) atTop
      (𝓝 (edgeCompVec (cEdgeCompFrame (prefixCoords z0) isS) 0)) at hsmall0
    simpa only [edgeCompVec_smul,h0] using hsmall0
  have hY' : Tendsto (fun n=>gramAnn (G n)
      (vecProd32 (c n • edgeAxisVec isS+edgeCompVec (cEdgeCompFrame (prefixCoords (z n)) isS) (r n))
        (c n • edgeAxisVec isS+edgeCompVec (cEdgeCompFrame (prefixCoords (z n)) isS) (r n)))) atTop (𝓝 Y0) := by
    simpa only [cAxis_split (prefixCoords _) isS,c,r] using hY
  obtain ⟨hK,hY0⟩:=cActualMovingEscape_full hG hGT hU0 hU isS hB hc hsmall hY'
  exact ⟨_,axis_denominator_inv_tendsto_zero hx hv (cAxisIdx isS) hi,hK,hY0⟩

#print axioms aActualAxis_limit
#print axioms cActualAxis_limit
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source DropUnion.ActualXEndSubsequence
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

theorem aActualSend_not_Xend (p:PrefixParams) (a b ω:ℝ) {P:ℝ[X]} (hP:P∈EPlus_sub)
    {G:Fin 7→E32} (hG:LinearIndependent ℝ G)
    (hU:Submodule.span ℝ (Set.range G)=Submodule.map polyToE32 (aOld p a b ω P))
    {q j:ℝ} (hq:q≠0) {E:ℝ[X]} (hE:E∈EPlus_sub) (K:Fin 4→ℝ) :
    gramAnn G (polyToE32 (X*aN p q j E)) ≠
      gramAnn G (vecProd32 ((2:ℝ) • edgeAxisVec true) (edgeCompVec (aEdgeCompFrame p true) K)) := by
  intro h
  rw [aEdgeCompFrame_poly,vecProd32_smul_left] at h
  have hF:eplusPoly (K 2) 0 (K 3)∈EPlus_sub := (mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  have hc:=aN_cap p (K 0) (K 1) hF
  change gramAnn G (polyToE32 (X*aN p q j E)) =
    gramAnn G ((2:ℝ) • vecProd32 (polyToE32 S_poly) (polyToE32 (aN p (K 0) (K 1) (eplusPoly (K 2) 0 (K 3))))) at h
  rw [vecProd32_poly _ _ (hasCap_mono (by decide) hasCap_S) (hasCap_mono (by decide) hc),←map_smul,poly_smul] at h
  have hEq : C (2:ℝ)*(S_poly*aN p (K 0) (K 1) (eplusPoly (K 2) 0 (K 3))) =
    S_poly*aN p (2*K 0) (2*K 1) (eplusPoly (2*K 2) 0 (2*K 3)) := by
      unfold aN eplusPoly
      simp only [map_mul,map_ofNat,map_zero,zero_mul]; ring
  rw [hEq] at h
  have hF2:eplusPoly (2*K 2) 0 (2*K 3)∈EPlus_sub := (mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  exact (aEdge_Xend_no_Send p a b ω hP hE hF2 hq)
    ((polyAnn_eq_iff_mem hG hU (fun R hR=>hasCap_mono (by decide) (aOld_cap16 p a b ω hP hR))
      (hasCap_mono (by decide) (hasCap_mul hasCap_X (aN_cap p q j hE)))
      (hasCap_mono (by decide) (hasCap_mul hasCap_S (aN_cap p (2*K 0) (2*K 1) hF2)))).mp h)

theorem cActualSend_not_Xend (p:PrefixParams)
    {G:Fin 6→E32} (hG:LinearIndependent ℝ G)
    (hU:Submodule.span ℝ (Set.range G)=Submodule.map polyToE32 (V_sub p))
    {j:ℝ} (hj:j≠0) {E:ℝ[X]} (hE:E∈EPlus_sub) (K:Fin 3→ℝ) :
    gramAnn G (polyToE32 (X*lowN p j E)) ≠
      gramAnn G (vecProd32 ((2:ℝ) • edgeAxisVec true) (edgeCompVec (cEdgeCompFrame p true) K)) := by
  intro h
  rw [cEdgeCompFrame_poly,vecProd32_smul_left] at h
  have hF:eplusPoly (K 1) 0 (K 2)∈EPlus_sub := (mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  have hc:=lowN_cap8 p (K 0) hF
  change gramAnn G (polyToE32 (X*lowN p j E)) =
    gramAnn G ((2:ℝ) • vecProd32 (polyToE32 S_poly) (polyToE32 (lowN p (K 0) (eplusPoly (K 1) 0 (K 2))))) at h
  rw [vecProd32_poly _ _ (hasCap_mono (by decide) hasCap_S) (hasCap_mono (by decide) hc),←map_smul,poly_smul] at h
  have hEq : C (2:ℝ)*(S_poly*lowN p (K 0) (eplusPoly (K 1) 0 (K 2))) =
    S_poly*lowN p (2*K 0) (eplusPoly (2*K 1) 0 (2*K 2)) := by
      unfold lowN eplusPoly
      simp only [map_mul,map_ofNat,map_zero,zero_mul]; ring
  rw [hEq] at h
  have hF2:eplusPoly (2*K 1) 0 (2*K 2)∈EPlus_sub := (mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  exact (cEdge_Xend_no_Send p hE hF2 hj)
    ((polyAnn_eq_iff_mem hG hU (fun R hR=>hasCap_mono (by decide) (mem_V_sub_props p hR).1)
      (hasCap_mono (by decide) (hasCap_mul hasCap_X (lowN_cap8 p j hE)))
      (hasCap_mono (by decide) (hasCap_mul hasCap_S (lowN_cap8 p (2*K 0) hF2)))).mp h)

/-- Actual approaching A X-end must admit an X-chart subsequence, with K converging
and inverse X coefficient tending to zero. All finite and S competitors excluded. -/
theorem aActualXEnd_subseq {z:ℕ→Fin 8→ℝ} {z0:Fin 8→ℝ} (hz:Tendsto z atTop (𝓝 z0))
    (hD:(prefixCoords z0).D0_drop≠0) (hχ:2*(prefixCoords z0).chi≠(prefixCoords z0).h*(prefixCoords z0).B)
    {a b ω:ℕ→ℝ} (a0 b0 ω0 pQ pS pX:ℝ) {P:ℕ→ℝ[X]}
    {G:ℕ→Fin 7→E32} {G0:Fin 7→E32} (hG:LinearIndependent ℝ G0) (hGT:Tendsto G atTop (𝓝 G0))
    (hU0:Submodule.span ℝ (Set.range G0)=Submodule.map polyToE32 (aOld (prefixCoords z0) a0 b0 ω0 (eplusPoly pQ pS pX)))
    (hU:∀ᶠ n in atTop,LinearIndependent ℝ (G n) ∧
      Submodule.span ℝ (Set.range (G n))=Submodule.map polyToE32 (aOld (prefixCoords (z n)) (a n) (b n) (ω n) (P n)))
    (x:ℕ→Fin 5→ℝ) {kT kH:ℝ} (hk:kT≠0) {F:ℝ[X]} (hF:F∈EPlus_sub)
    (hY:Tendsto (fun n=>gramAnn (G n)
      (vecProd32 (edgeCompVec (aSquareFullFrame (prefixCoords (z n))) (x n))
        (edgeCompVec (aSquareFullFrame (prefixCoords (z n))) (x n)))) atTop
      (𝓝 (gramAnn G0 (polyToE32 (X*aN (prefixCoords z0) kT kH F))))) :
    ∃ φ:ℕ→ℕ, StrictMono φ ∧ ∃ K:Fin 4→ℝ,
      Tendsto (fun n=>(x (φ n) 4)⁻¹) atTop (𝓝 0) ∧
      Tendsto (fun n=>x (φ n) 4 • (fun i=>x (φ n) (aAxisOther false i))) atTop (𝓝 K) ∧
      gramAnn G0 (polyToE32 (X*aN (prefixCoords z0) kT kH F))=
        gramAnn G0 (vecProd32 ((2:ℝ) • edgeAxisVec false) (edgeCompVec (aEdgeCompFrame (prefixCoords z0) false) K)) := by
  have hP0:eplusPoly pQ pS pX∈EPlus_sub := (mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  have hx:=aActualEdge_norm_diverges hz hD a0 b0 ω0 pQ pS pX hG hGT hU0 x hk hF hY
  obtain ⟨v,hv,h0,h1,h2,h34,φ,hφ,hlim⟩ :=
    aActualEscape_subseq hz hD hχ a0 b0 ω0 pQ pS pX hG hGT hU0 x hx hY
  have ht:=hφ.tendsto_atTop
  have hU' := ht.eventually hU
  have h4:v 4≠0 := by
    intro hz4
    have h3:v 3≠0 := by
      intro hz3
      have hh:v=0 := by funext i; fin_cases i <;> assumption
      simp [hh] at hv
    have hj:∀ i,v (aAxisOther true i)=0 := by intro i; fin_cases i <;> assumption
    obtain ⟨K,_,_,he⟩ := aActualAxis_limit (hz.comp ht) hP0 hG (hGT.comp ht)
      hU0 hU' (x∘φ) (hx.comp ht) hlim true h3 hj (hY.comp ht)
    exact aActualSend_not_Xend _ _ _ _ hP0 hG hU0 hk hF K he
  have h3 : v 3=0 := (mul_eq_zero.mp h34).resolve_right h4
  have hj:∀ i,v (aAxisOther false i)=0 := by intro i; fin_cases i <;> assumption
  obtain ⟨K,hc,hK,hEq⟩ := aActualAxis_limit (hz.comp ht) hP0 hG (hGT.comp ht)
    hU0 hU' (x∘φ) (hx.comp ht) hlim false h4 hj (hY.comp ht)
  exact ⟨φ,hφ,K,hc,hK,hEq⟩

theorem cActualXEnd_subseq {z:ℕ→Fin 8→ℝ} {z0:Fin 8→ℝ} (hz:Tendsto z atTop (𝓝 z0))
    (hχ:2*(prefixCoords z0).chi≠(prefixCoords z0).h*(prefixCoords z0).B)
    {G:ℕ→Fin 6→E32} {G0:Fin 6→E32} (hG:LinearIndependent ℝ G0) (hGT:Tendsto G atTop (𝓝 G0))
    (hU0:Submodule.span ℝ (Set.range G0)=Submodule.map polyToE32 (V_sub (prefixCoords z0)))
    (hU:∀ᶠ n in atTop,LinearIndependent ℝ (G n) ∧
      Submodule.span ℝ (Set.range (G n))=Submodule.map polyToE32 (V_sub (prefixCoords (z n))))
    (x:ℕ→Fin 4→ℝ) {kH:ℝ} (hk:kH≠0) {F:ℝ[X]} (hF:F∈EPlus_sub)
    (hY:Tendsto (fun n=>gramAnn (G n)
      (vecProd32 (edgeCompVec (cSquareFullFrame (prefixCoords (z n))) (x n))
        (edgeCompVec (cSquareFullFrame (prefixCoords (z n))) (x n)))) atTop
      (𝓝 (gramAnn G0 (polyToE32 (X*lowN (prefixCoords z0) kH F))))) :
    ∃ φ:ℕ→ℕ, StrictMono φ ∧ ∃ K:Fin 3→ℝ,
      Tendsto (fun n=>(x (φ n) 3)⁻¹) atTop (𝓝 0) ∧
      Tendsto (fun n=>x (φ n) 3 • (fun i=>x (φ n) (cAxisOther false i))) atTop (𝓝 K) ∧
      gramAnn G0 (polyToE32 (X*lowN (prefixCoords z0) kH F))=
        gramAnn G0 (vecProd32 ((2:ℝ) • edgeAxisVec false) (edgeCompVec (cEdgeCompFrame (prefixCoords z0) false) K)) := by
  have hx:=cActualEdge_norm_diverges hz hG hGT hU0 x hk hF hY
  obtain ⟨v,hv,h0,h1,h23,φ,hφ,hlim⟩ :=
    cActualEscape_subseq hz hχ hG hGT hU0 x hx hY
  have ht:=hφ.tendsto_atTop
  have hU' := ht.eventually hU
  have h3:v 3≠0 := by
    intro hz3
    have h2:v 2≠0 := by
      intro hz2
      have hh:v=0 := by funext i; fin_cases i <;> assumption
      simp [hh] at hv
    have hj:∀ i,v (cAxisOther true i)=0 := by intro i; fin_cases i <;> assumption
    obtain ⟨K,_,_,he⟩ := cActualAxis_limit (hz.comp ht) hG (hGT.comp ht)
      hU0 hU' (x∘φ) (hx.comp ht) hlim true h2 hj (hY.comp ht)
    exact cActualSend_not_Xend _ hG hU0 hk hF K he
  have h2 : v 2=0 := (mul_eq_zero.mp h23).resolve_right h3
  have hj:∀ i,v (cAxisOther false i)=0 := by intro i; fin_cases i <;> assumption
  obtain ⟨K,hc,hK,hEq⟩ := cActualAxis_limit (hz.comp ht) hG (hGT.comp ht)
    hU0 hU' (x∘φ) (hx.comp ht) hlim false h3 hj (hY.comp ht)
  exact ⟨φ,hφ,K,hc,hK,hEq⟩

#print axioms aActualXEnd_subseq
#print axioms cActualXEnd_subseq
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source DropUnion.ActualXEndLimit
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
open scoped Matrix
noncomputable section

lemma edgeCompVec_ann_mul {r s:ℕ} (G:Fin s→E32) (B:Fin r→E32) (D:E32) (K:Fin r→ℝ) :
    gramAnn G (vecProd32 D (edgeCompVec B K))=edgeCompVec (movingEdgeColumns G B D) K := by
  rw [vecProd32_sum_right]
  unfold edgeCompVec movingEdgeColumns
  rw [map_sum]
  simp only [map_smul]

lemma edge_limit_coordinates_unique {r s:ℕ} (G:Fin s→E32) (B:Fin r→E32) (D Y:E32)
    (hF:LinearIndependent ℝ (movingEdgeColumns G B D)) (K:Fin r→ℝ)
    (h:Y=gramAnn G (vecProd32 D (edgeCompVec B K))) :
    K=edgeLeftInverse (movingEdgeColumns G B D)*ᵥ Y := by
  rw [h,edgeCompVec_ann_mul,edgeLeftInverse_exact hF]

theorem aActualXEnd_limit {z:ℕ→Fin 8→ℝ} {z0:Fin 8→ℝ} (hz:Tendsto z atTop (𝓝 z0))
    (hD:(prefixCoords z0).D0_drop≠0) (hχ:2*(prefixCoords z0).chi≠(prefixCoords z0).h*(prefixCoords z0).B)
    {a b ω:ℕ→ℝ} (a0 b0 ω0 pQ pS pX:ℝ) {P:ℕ→ℝ[X]}
    {G:ℕ→Fin 7→E32} {G0:Fin 7→E32} (hG:LinearIndependent ℝ G0) (hGT:Tendsto G atTop (𝓝 G0))
    (hU0:Submodule.span ℝ (Set.range G0)=Submodule.map polyToE32 (aOld (prefixCoords z0) a0 b0 ω0 (eplusPoly pQ pS pX)))
    (hU:∀ᶠ n in atTop,LinearIndependent ℝ (G n) ∧
      Submodule.span ℝ (Set.range (G n))=Submodule.map polyToE32 (aOld (prefixCoords (z n)) (a n) (b n) (ω n) (P n)))
    (x:ℕ→Fin 5→ℝ) {kT kH:ℝ} (hk:kT≠0) {F:ℝ[X]} (hF:F∈EPlus_sub)
    (hY:Tendsto (fun n=>gramAnn (G n)
      (vecProd32 (edgeCompVec (aSquareFullFrame (prefixCoords (z n))) (x n))
        (edgeCompVec (aSquareFullFrame (prefixCoords (z n))) (x n)))) atTop
      (𝓝 (gramAnn G0 (polyToE32 (X*aN (prefixCoords z0) kT kH F))))) :
    let K0 := edgeLeftInverse (movingEdgeColumns G0 (aEdgeCompFrame (prefixCoords z0) false) ((2:ℝ) • edgeAxisVec false))*ᵥ (gramAnn G0 (polyToE32 (X*aN (prefixCoords z0) kT kH F)))
    Tendsto (fun n=>(x n 4)⁻¹) atTop (𝓝 0) ∧
      Tendsto (fun n=>x n 4 • (fun i=>x n (aAxisOther false i))) atTop (𝓝 K0) := by
  intro K0
  have hP0:eplusPoly pQ pS pX∈EPlus_sub := (mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  have hF0:=aActualEdgeColumns_injective (prefixCoords z0) a0 b0 ω0 hP0 false hG hU0
  have hboth : Tendsto (fun n=>((x n 4)⁻¹,x n 4 • (fun i=>x n (aAxisOther false i)))) atTop (𝓝 ((0:ℝ),K0)) := by
    apply tendsto_of_subseq_tendsto
    intro φ φT
    obtain ⟨ψ,_,K,hc,hK,hEq⟩ := aActualXEnd_subseq (hz.comp φT) hD hχ a0 b0 ω0 pQ pS pX
      hG (hGT.comp φT) hU0 (φT.eventually hU) (x∘φ) hk hF (hY.comp φT)
    have hK0:K=K0 := edge_limit_coordinates_unique G0 (aEdgeCompFrame (prefixCoords z0) false) ((2:ℝ) • edgeAxisVec false) _ hF0 K hEq
    rw [hK0] at hK
    exact ⟨ψ,hc.prodMk_nhds hK⟩
  exact ⟨continuous_fst.continuousAt.tendsto.comp hboth,continuous_snd.continuousAt.tendsto.comp hboth⟩

theorem cActualXEnd_limit {z:ℕ→Fin 8→ℝ} {z0:Fin 8→ℝ} (hz:Tendsto z atTop (𝓝 z0))
    (hχ:2*(prefixCoords z0).chi≠(prefixCoords z0).h*(prefixCoords z0).B)
    {G:ℕ→Fin 6→E32} {G0:Fin 6→E32} (hG:LinearIndependent ℝ G0) (hGT:Tendsto G atTop (𝓝 G0))
    (hU0:Submodule.span ℝ (Set.range G0)=Submodule.map polyToE32 (V_sub (prefixCoords z0)))
    (hU:∀ᶠ n in atTop,LinearIndependent ℝ (G n) ∧
      Submodule.span ℝ (Set.range (G n))=Submodule.map polyToE32 (V_sub (prefixCoords (z n))))
    (x:ℕ→Fin 4→ℝ) {kH:ℝ} (hk:kH≠0) {F:ℝ[X]} (hF:F∈EPlus_sub)
    (hY:Tendsto (fun n=>gramAnn (G n)
      (vecProd32 (edgeCompVec (cSquareFullFrame (prefixCoords (z n))) (x n))
        (edgeCompVec (cSquareFullFrame (prefixCoords (z n))) (x n)))) atTop
      (𝓝 (gramAnn G0 (polyToE32 (X*lowN (prefixCoords z0) kH F))))) :
    let K0 := edgeLeftInverse (movingEdgeColumns G0 (cEdgeCompFrame (prefixCoords z0) false) ((2:ℝ) • edgeAxisVec false))*ᵥ (gramAnn G0 (polyToE32 (X*lowN (prefixCoords z0) kH F)))
    Tendsto (fun n=>(x n 3)⁻¹) atTop (𝓝 0) ∧
      Tendsto (fun n=>x n 3 • (fun i=>x n (cAxisOther false i))) atTop (𝓝 K0) := by
  intro K0
  have hF0:=cActualEdgeColumns_injective (prefixCoords z0) false hG hU0
  have hboth : Tendsto (fun n=>((x n 3)⁻¹,x n 3 • (fun i=>x n (cAxisOther false i)))) atTop (𝓝 ((0:ℝ),K0)) := by
    apply tendsto_of_subseq_tendsto
    intro φ φT
    obtain ⟨ψ,_,K,hc,hK,hEq⟩ := cActualXEnd_subseq (hz.comp φT) hχ
      hG (hGT.comp φT) hU0 (φT.eventually hU) (x∘φ) hk hF (hY.comp φT)
    have hK0:K=K0 := edge_limit_coordinates_unique G0 (cEdgeCompFrame (prefixCoords z0) false) ((2:ℝ) • edgeAxisVec false) _ hF0 K hEq
    rw [hK0] at hK
    exact ⟨ψ,hc.prodMk_nhds hK⟩
  exact ⟨continuous_fst.continuousAt.tendsto.comp hboth,continuous_snd.continuousAt.tendsto.comp hboth⟩

#print axioms aActualXEnd_limit
#print axioms cActualXEnd_limit
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

-- Source DropUnion.ATerminalMeanInverse
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
open scoped Matrix
noncomputable section

def aV2Frame (p:PrefixParams) : Fin 17→E32 := fun i=>polyToE32 (v2Basis p i)
lemma aV2Frame_span (p:PrefixParams) :
    Submodule.span ℝ (Set.range (aV2Frame p))=Submodule.map polyToE32 (V2_sub p) := by
  rw [v2_eq_span_v2Basis,Submodule.map_span,←Set.range_comp]
  rfl

lemma aN_zero_coordinates (p:PrefixParams) (x:Fin 5→ℝ)
    (h:aN p (x 0) (x 1) (eplusPoly (x 2) (x 3) (x 4))=0) : x=0 := by
  have hE:eplusPoly (x 2) (x 3) (x 4)∈EPlus_sub := (mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  have h0 := aN12 p (x 0) (x 1) hE
  rw [h,coeff_zero] at h0
  have h8:=congrArg (fun r:ℝ[X]=>r.coeff 8) h
  have h4:=congrArg (fun r:ℝ[X]=>r.coeff 4) h
  have h2:=congrArg (fun r:ℝ[X]=>r.coeff 2) h
  have h1:=congrArg (fun r:ℝ[X]=>r.coeff 1) h
  simp [aN,←h0,map_zero,zero_mul,zero_add,eplusPoly,Q_poly,S_poly,H_drop,coeff_X_pow,coeff_C_mul] at h8 h4 h2 h1
  funext i
  fin_cases i
  · exact h0.symm
  · exact h8
  · exact h4
  · exact h2
  · exact h1

theorem aActualMeanColumns_independent (p:PrefixParams) (a b ω:ℝ) {P:ℝ[X]}
    (hP:P∈EPlus_sub) (hω:p.h+a-p.d0≠0) (hD:p.D_guard a b≠0) (hD0:p.D0_drop≠0) :
    LinearIndependent ℝ (movingEdgeColumns (aV2Frame p) (aSquareFullFrame p)
      ((2:ℝ) • polyToE32 (M_A_poly p a b ω P))) := by
  let G:=aV2Frame p
  let M:=M_A_poly p a b ω P
  have hG:LinearIndependent ℝ G:=centered_V2_vecBasis_independent p hD0
  rw [Fintype.linearIndependent_iff]
  intro x hx
  let R:=aN p (x 0) (x 1) (eplusPoly (x 2) (x 3) (x 4))
  have hE:eplusPoly (x 2) (x 3) (x 4)∈EPlus_sub := (mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  have hRc:=aN_cap p (x 0) (x 1) hE
  have hsum:=edgeCompVec_ann_mul G (aSquareFullFrame p) ((2:ℝ) • polyToE32 M) x
  rw [aSquareFullFrame_eq,vecProd32_smul_left,vecProd32_poly _ _
    (hasCap_mono (by decide) (aM_cap16 p a b ω hP)) (hasCap_mono (by decide) hRc),map_smul] at hsum
  change edgeCompVec (movingEdgeColumns G (aSquareFullFrame p) ((2:ℝ) • polyToE32 M)) x=0 at hx
  rw [hx] at hsum
  have hzero : gramAnn G (polyToE32 (M*R))=0 :=
    (smul_eq_zero.mp hsum).resolve_left (by norm_num)
  have hmem:polyToE32 (M*R)∈Submodule.map polyToE32 (V2_sub p) := by
    rw [←aV2Frame_span]
    exact (gramAnn_ker_iff hG _).mp hzero
  obtain ⟨W,hW,hEW⟩:=Submodule.mem_map.mp hmem
  have hpoly:=polyToE32_inj_cap32 (hasCap_mono (by decide) (V2_cap24 p hW))
    (hasCap_mono (by decide) (hasCap_mul (aM_cap16 p a b ω hP) hRc)) hEW
  rw [hpoly] at hW
  have hR: R∈VPlus_sub p := aN_mem_VPlus _ _ _ hE
  have hRzero := A_mul_mod_V2_injective p hP hω hD hR hW
  have hx0:=aN_zero_coordinates p x hRzero
  intro i; exact congrFun hx0 i

def aTerminalMeanRead (p:PrefixParams) (M Y:ℝ[X]) : Fin 5→ℝ :=
  edgeLeftInverse (movingEdgeColumns (aV2Frame p) (aSquareFullFrame p) ((2:ℝ) • polyToE32 M)) *ᵥ
    gramAnn (aV2Frame p) (polyToE32 (Y-M^2))

/-- Exact original terminal mean from the actual last degree-32 representative
modulo its true U; the unknown square N does not enter this readback. -/
theorem aTerminalMeanRead_exact (p:PrefixParams) (a b ω:ℝ) {P:ℝ[X]} (hP:P∈EPlus_sub)
    (hω:p.h+a-p.d0≠0) (hD:p.D_guard a b≠0) (hD0:p.D0_drop≠0)
    (x:Fin 5→ℝ) {N Y:ℝ[X]} (hN:N∈VPlus_sub p)
    (hY:Y-aTerminal (M_A_poly p a b ω P)
      (aN p (x 0) (x 1) (eplusPoly (x 2) (x 3) (x 4))) N∈aOld p a b ω P) :
    aTerminalMeanRead p (M_A_poly p a b ω P) Y=x := by
  let G:=aV2Frame p
  let M:=M_A_poly p a b ω P
  let R:=aN p (x 0) (x 1) (eplusPoly (x 2) (x 3) (x 4))
  have hE:eplusPoly (x 2) (x 3) (x 4)∈EPlus_sub := (mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  have hR:R∈VPlus_sub p:=aN_mem_VPlus _ _ _ hE
  have hb:=aActualMeanColumns_independent p a b ω hP hω hD hD0
  have hG:LinearIndependent ℝ G:=centered_V2_vecBasis_independent p hD0
  have hU:=aV2Frame_span p
  have hRest:Y-M^2-C 2*(M*R)∈V2_sub p := by
    have hdiff := aOld_le_V2 p a b ω hP hY
    have hsq (Q:ℝ[X]) (hQ:Q∈VPlus_sub p):Q^2∈V2_sub p := by
      rw [pow_two]
      exact aV_mul_mem_V2 p (aVPlus_le_V p hQ) (aVPlus_le_V p hQ)
    have hh := Submodule.add_mem _ hdiff (Submodule.sub_mem _ (hsq R hR) (hsq N hN))
    have he:Y-M^2-C 2*(M*R)=(Y-aTerminal M R N)+(R^2-N^2) := by unfold aTerminal; rw [map_ofNat]; ring
    exact he ▸ hh
  have hzero:gramAnn G (polyToE32 (Y-M^2-C 2*(M*R)))=0 :=
    (gramAnn_ker_iff hG _).mpr (by rw [hU];exact Submodule.mem_map_of_mem hRest)
  rw [map_sub,map_sub,sub_eq_zero] at hzero
  have hc:=aN_cap p (x 0) (x 1) hE
  have hEq:=edgeCompVec_ann_mul G (aSquareFullFrame p) ((2:ℝ) • polyToE32 M) x
  rw [aSquareFullFrame_eq,vecProd32_smul_left,vecProd32_poly _ _
    (hasCap_mono (by decide) (aM_cap16 p a b ω hP)) (hasCap_mono (by decide) hc),map_smul] at hEq
  change gramAnn G (polyToE32 (Y-M^2))=gramAnn G (polyToE32 (C 2*(M*R))) at hzero
  rw [←poly_smul,map_smul,map_smul] at hzero
  rw [hEq] at hzero
  unfold aTerminalMeanRead
  rw [hzero,edgeLeftInverse_exact hb]

#print axioms aTerminalMeanRead_exact
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5

-- Source BGeneralSeamReadW
section PhysicalPart6
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix
noncomputable section
set_option maxHeartbeats 600000

def genSeamWFrame (p : PrefixParams) : Fin 4→E32 :=
  fun i=>polyToE32 (v8PlusBasis p i)

lemma genSeamWFrame_eq (p : PrefixParams) (w : Fin 4→ℝ) :
    edgeCompVec (genSeamWFrame p) w=polyToE32 (genSeamW p w) := by
  unfold edgeCompVec genSeamWFrame
  simp only [←map_smul,←map_sum]
  rw [Fin.sum_univ_four]
  congr 1
  unfold v8PlusBasis genSeamW eplusPoly
  simp [smul_eq_C_mul]
  ring

theorem genSeamWColumns_independent (p : PrefixParams) (hD : p.D0_drop≠0)
    (ρ s x : ℝ) (v : Fin 3→ℝ) (hguard : polyOf3 v*L0_drop p∉V2_sub p) :
    LinearIndependent ℝ (movingEdgeColumns (aV2Frame p) (genSeamWFrame p)
       (polyToE32 (genSeamM p ρ s x 0 v))) := by
  let G := aV2Frame p
  let M := genSeamM p ρ s x 0 v
  have hG : LinearIndependent ℝ G := centered_V2_vecBasis_independent p hD
  rw [Fintype.linearIndependent_iff]
  intro w hw
  have he := edgeCompVec_ann_mul G (genSeamWFrame p) (polyToE32 M) w
  rw [genSeamWFrame_eq,vecProd32_poly _ _ (hasCap_mono (by decide) (genSeamM_cap p ρ s x 0 v).1)
    (hasCap_mono (by decide) (genSeamW_cap p w))] at he
  change edgeCompVec (movingEdgeColumns G (genSeamWFrame p) (polyToE32 M)) w=0 at hw
  rw [hw] at he
  have hm : polyToE32 (M*genSeamW p w)∈Submodule.map polyToE32 (V2_sub p) := by
    rw [←aV2Frame_span]
    exact (gramAnn_ker_iff hG _).mp he
  obtain ⟨q,hq,hqeq⟩ := Submodule.mem_map.mp hm
  have hEq := polyToE32_inj_cap32 (hasCap_mono (by decide) (V2_cap24 p hq))
    (hasCap_mono (by decide) (hasCap_mul (genSeamM_cap p ρ s x 0 v).1 (genSeamW_cap p w))) hqeq
  rw [hEq] at hq
  have hK : K_drop p (genSeamL p 0 v)=0 := by rw [genSeamK p hD,zero_smul]
  have hψ : eplusPoly 0 s x∈EPlus_sub := (mem_EPlus_iff _).mpr ⟨0,s,x,rfl⟩
  have hz := B_seam_mul_mod_V2_injective p hψ (genSeamL_mem p 0 v) hK (hasCap_polyOf3 v) hguard (genSeamW_mem p w) hq
  have hz' : genSeamW p w=genSeamW p 0 := by rw [hz]; simp [genSeamW,eplusPoly]
  have hw0 := genSeamW_injective p hz'
  intro i; exact congrFun hw0 i

def genSeamWRead (p : PrefixParams) (M Y : ℝ[X]) : Fin 4→ℝ :=
  edgeLeftInverse (movingEdgeColumns (aV2Frame p) (genSeamWFrame p) (polyToE32 M)) *ᵥ
    gramAnn (aV2Frame p) (polyToE32 (Y-M*T_drop p))

/-- The actual continuous-matrix formula for the four last-factor
coordinates, evaluated on the original canonical degree-32 column. -/
theorem genSeamWRead_exact (p : PrefixParams) (hD : p.D0_drop≠0)
    (ρ s x : ℝ) (v : Fin 3→ℝ) (hguard : polyOf3 v*L0_drop p∉V2_sub p)
    (u : Fin 5→ℝ) (w : Fin 4→ℝ) (c : ℝ) (q : ℝ[X]) (hq : q∈V_sub p) :
    let M:=genSeamM p ρ s x 0 v
    genSeamWRead p M (genSeamZ p ρ s x 0 v u w+C c*M+q)=w := by
  intro M
  let Y := genSeamZ p ρ s x 0 v u w+C c*M+q
  let G := aV2Frame p
  have hG : LinearIndependent ℝ G:=centered_V2_vecBasis_independent p hD
  have hU : genSeamU p u*(T_drop p+genSeamW p w)∈V2_sub p :=
    Submodule.subset_span ⟨_,genSeamU_mem p u,_,genSeamWplusT_mem p w,rfl⟩
  have hM : C c*M∈V2_sub p := by rw [←smul_eq_C_mul]; exact Submodule.smul_mem _ _ (genSeamM_mem_V2 p ρ s x 0 v)
  have hRest : Y-M*T_drop p-M*genSeamW p w∈V2_sub p := by
    have he : Y-M*T_drop p-M*genSeamW p w=genSeamU p u*(T_drop p+genSeamW p w)+C c*M+q := by unfold Y genSeamZ; change (M+genSeamU p u)*(T_drop p+genSeamW p w)+C c*M+q-M*T_drop p-M*genSeamW p w=_; ring
    rw [he]
    exact Submodule.add_mem _ (Submodule.add_mem _ hU hM) (genSeamV_le_V2 p hq)
  have hz : gramAnn G (polyToE32 (Y-M*T_drop p-M*genSeamW p w))=0 :=
    (gramAnn_ker_iff hG _).mpr (by rw [aV2Frame_span]; exact Submodule.mem_map_of_mem hRest)
  rw [map_sub,map_sub,sub_eq_zero] at hz
  have he := edgeCompVec_ann_mul G (genSeamWFrame p) (polyToE32 M) w
  rw [genSeamWFrame_eq,vecProd32_poly _ _ (hasCap_mono (by decide) (genSeamM_cap p ρ s x 0 v).1)
    (hasCap_mono (by decide) (genSeamW_cap p w))] at he
  change genSeamWRead p M Y=w
  unfold genSeamWRead
  rw [show gramAnn (aV2Frame p) (polyToE32 (Y-M*T_drop p))=edgeCompVec (movingEdgeColumns G (genSeamWFrame p) (polyToE32 M)) w from hz.trans he,
    edgeLeftInverse_exact (genSeamWColumns_independent p hD ρ s x v hguard)]

#print axioms genSeamWRead_exact
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart6

-- Source BGeneralSeamReadU
section PhysicalPart7
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix
noncomputable section
set_option maxHeartbeats 700000

def genSeamUFrame (p : PrefixParams) : Fin 5→E32 := fun i=>polyToE32 (vPlusBasis p i)
def genSeamOldFrame (p : PrefixParams) (M : ℝ[X]) : Fin 7→E32 :=
  Fin.snoc (fun i : Fin 6=>polyToE32 (vBasis p i)) (polyToE32 M)

lemma genSeamUFrame_eq (p : PrefixParams) (u : Fin 5→ℝ) :
    edgeCompVec (genSeamUFrame p) u=polyToE32 (genSeamU p u) := by
  unfold edgeCompVec genSeamUFrame
  simp only [←map_smul,←map_sum]
  rw [Fin.sum_univ_succ,Fin.sum_univ_four]
  congr 1
  unfold vPlusBasis genSeamU eplusPoly
  simp [smul_eq_C_mul]
  ring

lemma genSeamOldFrame_independent (p : PrefixParams) (ρ s x τ : ℝ) (v : Fin 3→ℝ) :
    LinearIndependent ℝ (genSeamOldFrame p (genSeamM p ρ s x τ v)) := by
  have he : genSeamOldFrame p (genSeamM p ρ s x τ v)=genSeamBasis p ρ s x τ v 0 0 ∘ (Fin.castLE (by decide : 7≤8)) := by
    ext i
    fin_cases i <;> rfl
  rw [he]
  exact (genSeamBasis_independent p ρ s x τ v 0 0).comp _ (Fin.castLE_injective _)

lemma genSeamOldFrame_repr (p : PrefixParams) (M : ℝ[X]) (z : E32)
    (h : z∈Submodule.span ℝ (Set.range (genSeamOldFrame p M))) :
    ∃ c:ℝ,∃ q∈V_sub p, z=polyToE32 (C c*M+q) := by
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h
  let q := ∑ i:Fin 6,a i.castSucc • vBasis p i
  have hq : q∈V_sub p := Submodule.sum_mem _ fun i _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  refine ⟨a (Fin.last 6),q,hq,?_⟩
  rw [←ha,Fin.sum_univ_castSucc]
  simp [genSeamOldFrame,q,map_sum,map_smul,←smul_eq_C_mul]
  rw [show (6:Fin 7)=Fin.last 6 from rfl,Fin.snoc_last]
  abel

lemma genSeamOldFrame_mem (p : PrefixParams) (M q : ℝ[X]) (hq : q∈V_sub p) (c : ℝ) :
    polyToE32 (C c*M+q)∈Submodule.span ℝ (Set.range (genSeamOldFrame p M)) := by
  rw [map_add,←smul_eq_C_mul,map_smul]
  apply Submodule.add_mem
  · apply Submodule.smul_mem
    exact Submodule.subset_span ⟨Fin.last 6,by unfold genSeamOldFrame; rw [Fin.snoc_last]⟩
  · unfold V_sub at hq
    induction hq using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩:=hy
      exact Submodule.subset_span ⟨i.castSucc,by simp [genSeamOldFrame]⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul a b _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

theorem genSeamUColumns_independent (p : PrefixParams) (hD : p.D0_drop≠0)
    (ρ s x : ℝ) (v : Fin 3→ℝ) (hv : v≠0) (w : Fin 4→ℝ) :
    LinearIndependent ℝ (movingEdgeColumns (genSeamOldFrame p (genSeamM p ρ s x 0 v)) (genSeamUFrame p)
       (polyToE32 (T_drop p+genSeamW p w))) := by
  let M:=genSeamM p ρ s x 0 v
  let G:=genSeamOldFrame p M
  let T:=T_drop p+genSeamW p w
  have hG:=genSeamOldFrame_independent p ρ s x 0 v
  have hTcap : HasCap 12 T := hasCap_add (hasCap_T p) (hasCap_mono (by decide) (genSeamW_cap p w))
  rw [Fintype.linearIndependent_iff]
  intro u hu
  have he := edgeCompVec_ann_mul G (genSeamUFrame p) (polyToE32 T) u
  rw [genSeamUFrame_eq,vecProd32_poly _ _ (hasCap_mono (by decide) hTcap)
    (hasCap_mono (by decide) (genSeamU_cap p u))] at he
  change edgeCompVec (movingEdgeColumns G (genSeamUFrame p) (polyToE32 T)) u=0 at hu
  rw [hu] at he
  obtain ⟨c,q,hq,hqeq⟩:=genSeamOldFrame_repr p M _ ((gramAnn_ker_iff hG _).mp he)
  have hEq:=polyToE32_inj_cap32 (hasCap_mono (by decide) (hasCap_mul hTcap (genSeamU_cap p u)))
    (hasCap_add (hasCap_mono (by decide) (hasCap_C_mul _ (genSeamM_cap p ρ s x 0 v).1))
      (hasCap_mono (by decide) (mem_V_sub_props p hq).1)) hqeq
  rw [mul_comm] at hEq
  have hz:=genSeamU_zero p u (genSeamU_kernel_at_zero p hD ρ s x v hv u w c q hq hEq)
  intro i; exact congrFun hz i

def genSeamURead (p : PrefixParams) (M Y : ℝ[X]) (w : Fin 4→ℝ) : Fin 5→ℝ :=
  let T:=T_drop p+genSeamW p w
  edgeLeftInverse (movingEdgeColumns (genSeamOldFrame p M) (genSeamUFrame p) (polyToE32 T)) *ᵥ
    gramAnn (genSeamOldFrame p M) (polyToE32 (Y-M*T))

theorem genSeamURead_exact (p : PrefixParams) (hD : p.D0_drop≠0)
    (ρ s x : ℝ) (v : Fin 3→ℝ) (hv : v≠0) (u : Fin 5→ℝ) (w : Fin 4→ℝ)
    (c : ℝ) (q : ℝ[X]) (hq : q∈V_sub p) :
    let M:=genSeamM p ρ s x 0 v
    genSeamURead p M (genSeamZ p ρ s x 0 v u w+C c*M+q) w=u := by
  intro M
  let Y:=genSeamZ p ρ s x 0 v u w+C c*M+q
  let T:=T_drop p+genSeamW p w
  let G:=genSeamOldFrame p M
  have hG:=genSeamOldFrame_independent p ρ s x 0 v
  have hTcap : HasCap 12 T := hasCap_add (hasCap_T p) (hasCap_mono (by decide) (genSeamW_cap p w))
  have hRest : Y-M*T-T*genSeamU p u=C c*M+q := by
    unfold Y genSeamZ; change (M+genSeamU p u)*T+C c*M+q-M*T-T*genSeamU p u=_; ring
  have hz : gramAnn G (polyToE32 (Y-M*T-T*genSeamU p u))=0 := by
    rw [hRest]
    exact (gramAnn_ker_iff hG _).mpr (genSeamOldFrame_mem p M q hq c)
  rw [map_sub,map_sub,sub_eq_zero] at hz
  have he:=edgeCompVec_ann_mul G (genSeamUFrame p) (polyToE32 T) u
  rw [genSeamUFrame_eq,vecProd32_poly _ _ (hasCap_mono (by decide) hTcap)
    (hasCap_mono (by decide) (genSeamU_cap p u))] at he
  change genSeamURead p M Y w=u
  change edgeLeftInverse (movingEdgeColumns G (genSeamUFrame p) (polyToE32 T)) *ᵥ gramAnn G (polyToE32 (Y-M*T))=u
  rw [show gramAnn G (polyToE32 (Y-M*T))=edgeCompVec (movingEdgeColumns G (genSeamUFrame p) (polyToE32 T)) u from hz.trans he,
    edgeLeftInverse_exact (genSeamUColumns_independent p hD ρ s x v hv w)]

#print axioms genSeamURead_exact
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart7
