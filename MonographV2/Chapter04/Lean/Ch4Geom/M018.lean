module
public import Ch4Geom.M017

-- Source DropUnion.ActualMovingEscape
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
open scoped Matrix
noncomputable section

lemma edgeAxis_sq_mem_V (p:PrefixParams) (isS:Bool) :
    edgeAxis isS*edgeAxis isS∈V_sub p := by
  cases isS
  · change X*X∈V_sub p
    rw [←pow_two]
    exact Submodule.subset_span ⟨2,rfl⟩
  · change S_poly*S_poly∈V_sub p
    have h : S_poly*S_poly=Q_poly := by unfold S_poly Q_poly; ring
    rw [h]
    exact Submodule.subset_span ⟨3,rfl⟩

lemma actual_edge_axis_kernel {s:ℕ} {G:Fin s→E32} (hG:LinearIndependent ℝ G)
    {U:Submodule ℝ ℝ[X]} (hU:Submodule.span ℝ (Set.range G)=Submodule.map polyToE32 U)
    (isS:Bool) (hmem:edgeAxis isS*edgeAxis isS∈U) :
    gramAnn G (vecProd32 (polyToE32 (edgeAxis isS)) (polyToE32 (edgeAxis isS)))=0 := by
  rw [vecProd32_poly _ _ (hasCap_mono (by decide) (edgeAxis_cap isS))
    (hasCap_mono (by decide) (edgeAxis_cap isS)),gramAnn_ker_iff hG,hU]
  exact Submodule.mem_map_of_mem hmem

def aEdgeCompFrame (p:PrefixParams) (isS:Bool) : Fin 4→E32 :=
  fun i=>polyToE32 (aEdgeCompPoly p isS i)
def cEdgeCompFrame (p:PrefixParams) (isS:Bool) : Fin 3→E32 :=
  fun i=>polyToE32 (cEdgeCompPoly p isS i)
def edgeAxisVec (isS:Bool) : E32 := polyToE32 (edgeAxis isS)

/-- Actual A square escape: the convergent moving prefix and fifth original line
define precisely U. No lower singular-value or escape rate premise. The projective
axis direction and bounded quotient are the only input limits; c*x converges. -/
theorem aActualMovingEscape {α:Type*} {f:Filter α}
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
    Tendsto (fun t=>c t • x t) f
      (𝓝 (edgeLeftInverse (movingEdgeColumns G0 (aEdgeCompFrame p0 isS) ((2:ℝ) • edgeAxisVec isS))*ᵥ Y0)) := by
  have hInj := aActualEdgeColumns_injective p0 a0 b0 ω0 hP0 isS hG0 hU0
  have hD2 : ∀ᶠ t in f,gramAnn (G t) (vecProd32 (edgeAxisVec isS) (edgeAxisVec isS))=0 := by
    filter_upwards [hU] with t ht
    exact actual_edge_axis_kernel ht.1 ht.2 isS (Submodule.mem_sup_left (edgeAxis_sq_mem_V (p t) isS))
  exact moving_edge_scaled_coordinates_limit hG0 hGT hB tendsto_const_nhds hInj hc hsmall hD2 hY

/-- C analogue at the actual first-four-product V frame, with the true 3-dimensional
complement to the projective axis. -/
theorem cActualMovingEscape {α:Type*} {f:Filter α}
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
    Tendsto (fun t=>c t • x t) f
      (𝓝 (edgeLeftInverse (movingEdgeColumns G0 (cEdgeCompFrame p0 isS) ((2:ℝ) • edgeAxisVec isS))*ᵥ Y0)) := by
  have hInj := cActualEdgeColumns_injective p0 isS hG0 hU0
  have hD2 : ∀ᶠ t in f,gramAnn (G t) (vecProd32 (edgeAxisVec isS) (edgeAxisVec isS))=0 := by
    filter_upwards [hU] with t ht
    exact actual_edge_axis_kernel ht.1 ht.2 isS (edgeAxis_sq_mem_V (p t) isS)
  exact moving_edge_scaled_coordinates_limit hG0 hGT hB tendsto_const_nhds hInj hc hsmall hD2 hY

#print axioms aActualMovingEscape
#print axioms cActualMovingEscape
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source DropUnion.ActualEdgeDirection
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
theorem moving_square_projective_kernel {s:ℕ} {α:Type*} {f:Filter α} [NeBot f]
    {G:α→Fin s→E32} {G0:Fin s→E32} (hG:LinearIndependent ℝ G0)
    (hGT:Tendsto G f (𝓝 G0)) {N:α→E32} {N0:E32} {scale:α→ℝ}
    (hscale:Tendsto scale f (𝓝 0))
    (hN:Tendsto (fun t=>scale t • N t) f (𝓝 N0))
    {Y0:E32} (hY:Tendsto (fun t=>gramAnn (G t) (vecProd32 (N t) (N t))) f (𝓝 Y0)) :
    gramAnn G0 (vecProd32 N0 N0)=0 := by
  have hAnn := (gramAnnMatrix_continuousAt hG).tendsto.comp hGT
  have hProd := continuous_vecProd32.continuousAt.tendsto.comp (hN.prodMk_nhds hN)
  have hmv : Continuous (fun z:Mat33×E32=>matVec33 z.1 z.2) := by
    open StructureCompetition.SemiGeometry StructureCompetition.RealProjection in
    exact pmap_continuous pmap_matVec33
  have hlim : Tendsto (fun t=>gramAnn (G t) (vecProd32 (scale t • N t) (scale t • N t))) f
      (𝓝 (gramAnn G0 (vecProd32 N0 N0))) := hmv.continuousAt.tendsto.comp (hAnn.prodMk_nhds hProd)
  have hzero : Tendsto (fun t=>gramAnn (G t) (vecProd32 (scale t • N t) (scale t • N t))) f (𝓝 0) := by
    have H := (hscale.mul hscale).smul hY
    simpa only [zero_mul,zero_smul,vecProd32_smul_left,vecProd32_smul_right,map_smul,smul_smul] using H
  exact tendsto_nhds_unique hlim hzero

lemma projective_kernel_poly_mem {s:ℕ} {G:Fin s→E32} (hG:LinearIndependent ℝ G)
    {U:Submodule ℝ ℝ[X]} (hU:Submodule.span ℝ (Set.range G)=Submodule.map polyToE32 U)
    (hUcap:∀ P∈U,HasCap 32 P) {N:ℝ[X]} (hN:HasCap 12 N)
    (hz:gramAnn G (vecProd32 (polyToE32 N) (polyToE32 N))=0) : N^2∈U := by
  rw [vecProd32_poly N N (hasCap_mono (by decide) hN) (hasCap_mono (by decide) hN),
    gramAnn_ker_iff hG,hU] at hz
  obtain ⟨P,hP,hEq⟩ := Submodule.mem_map.mp hz
  have h := congrArg vecPoly32 hEq
  rw [vecPoly32_polyToE32 (hUcap P hP),
    vecPoly32_polyToE32 (hasCap_mono (by decide) (hasCap_mul hN hN))] at h
  rw [h,←pow_two] at hP
  exact hP

/-- At a convergent moving original A base, any projective normalized limit of
bounded quotient squares is an X or S direction, including all original exceptional
finite branches. The guards are exactly the original DROP-FLAG guards. -/
theorem aActualProjectiveDirection {α:Type*} {f:Filter α} [NeBot f]
    {p:PrefixParams} (hD:p.D0_drop≠0) (hχ:2*p.chi≠p.h*p.B)
    (a b ω pQ pS pX q j k l m:ℝ)
    {G:α→Fin 7→E32} {G0:Fin 7→E32} (hG:LinearIndependent ℝ G0)
    (hGT:Tendsto G f (𝓝 G0))
    (hU:Submodule.span ℝ (Set.range G0)=Submodule.map polyToE32 (aOld p a b ω (eplusPoly pQ pS pX)))
    {N:α→E32} {scale:α→ℝ} (hscale:Tendsto scale f (𝓝 0))
    (hN:Tendsto (fun t=>scale t • N t) f
      (𝓝 (polyToE32 (aN p q j (eplusPoly k l m)))))
    {Y0:E32} (hY:Tendsto (fun t=>gramAnn (G t) (vecProd32 (N t) (N t))) f (𝓝 Y0)) :
    q=0 ∧ j=0 ∧ k=0 ∧ l*m=0 := by
  have hP : eplusPoly pQ pS pX∈EPlus_sub := (mem_EPlus_iff _).mpr ⟨pQ,pS,pX,rfl⟩
  have hE : eplusPoly k l m∈EPlus_sub := (mem_EPlus_iff _).mpr ⟨k,l,m,rfl⟩
  have hz := moving_square_projective_kernel hG hGT hscale hN hY
  have hm := projective_kernel_poly_mem hG hU (fun P' hP'=>hasCap_mono (by decide)
    (aOld_cap16 p a b ω hP hP')) (aN_cap p q j hE) hz
  exact (aEdge_escape_iff p hD hχ a b ω pQ pS pX q j k l m).mp (by
    simpa [aOld,aN,eplusPoly,add_assoc] using hm)

/-- Corresponding actual C projective direction classification. -/
theorem cActualProjectiveDirection {α:Type*} {f:Filter α} [NeBot f]
    {p:PrefixParams} (hχ:2*p.chi≠p.h*p.B)
    (j k l m:ℝ)
    {G:α→Fin 6→E32} {G0:Fin 6→E32} (hG:LinearIndependent ℝ G0)
    (hGT:Tendsto G f (𝓝 G0))
    (hU:Submodule.span ℝ (Set.range G0)=Submodule.map polyToE32 (V_sub p))
    {N:α→E32} {scale:α→ℝ} (hscale:Tendsto scale f (𝓝 0))
    (hN:Tendsto (fun t=>scale t • N t) f
      (𝓝 (polyToE32 (lowN p j (eplusPoly k l m)))))
    {Y0:E32} (hY:Tendsto (fun t=>gramAnn (G t) (vecProd32 (N t) (N t))) f (𝓝 Y0)) :
    j=0 ∧ k=0 ∧ l*m=0 := by
  have hE : eplusPoly k l m∈EPlus_sub := (mem_EPlus_iff _).mpr ⟨k,l,m,rfl⟩
  have hz := moving_square_projective_kernel hG hGT hscale hN hY
  have hm := projective_kernel_poly_mem hG hU (fun P' hP'=>hasCap_mono (by decide)
    (mem_V_sub_props p hP').1) (hasCap_mono (by decide) (lowN_cap8 p j hE)) hz
  exact (cEdge_escape_iff p hχ j k l m).mp (by
    simpa [lowN,eplusPoly,add_assoc] using hm)

#print axioms aActualProjectiveDirection
#print axioms cActualProjectiveDirection
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source DropUnion.MovingEdgeLimitRange
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
open scoped Matrix
noncomputable section

lemma edgeCompVec_continuous {r:ℕ} :
    Continuous (fun z:(Fin r→E32)×(Fin r→ℝ)=>edgeCompVec z.1 z.2) := by
  unfold edgeCompVec
  exact continuous_finsetSum _ (fun i _=>((continuous_apply i).comp continuous_snd).smul
    ((continuous_apply i).comp continuous_fst))

/-- The exact moving bilinear factorization used by the previous convergence theorem,
now exposed as an equality to recover the limiting quotient itself. -/
lemma moving_edge_square_identity {r s:ℕ} (G:Fin s→E32) (B:Fin r→E32)
    (D:E32) (c:ℝ) (x:Fin r→ℝ) (hc:c≠0)
    (hD:gramAnn G (vecProd32 D D)=0) :
    gramAnn G (vecProd32 (c • D+edgeCompVec B x) (c • D+edgeCompVec B x)) =
      edgeCompVec (movingEdgeColumns G B ((2:ℝ) • D+c⁻¹ • edgeCompVec B x)) (c • x) := by
  let R := edgeCompVec B x
  have hComp : edgeCompVec B (c • x)=c • R := by
    unfold R edgeCompVec
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.smul_apply,smul_smul]
    rfl
  have hFsum : edgeCompVec (movingEdgeColumns G B ((2:ℝ) • D+c⁻¹ • R)) (c • x)=
      gramAnn G (vecProd32 ((2:ℝ) • D+c⁻¹ • R) (c • R)) := by
    rw [←hComp,vecProd32_sum_right]
    unfold movingEdgeColumns edgeCompVec
    rw [map_sum]
    simp only [map_smul]
  rw [hFsum]
  change gramAnn G (vecProd32 (c • D+R) (c • D+R))=gramAnn G (vecProd32 ((2:ℝ) • D+c⁻¹ • R) (c • R))
  simp only [vecProd32_add_left,vecProd32_add_right,vecProd32_smul_left,vecProd32_smul_right,
    map_add,map_smul,hD,smul_zero,zero_add,vecProd32_comm R D]
  rw [smul_add,smul_smul,smul_smul,mul_inv_cancel₀ hc,one_smul]
  module

theorem moving_edge_limit_in_exact_range {r s:ℕ} {α:Type*} {f:Filter α} [NeBot f]
    {G:α→Fin s→E32} {G0:Fin s→E32} (hG:LinearIndependent ℝ G0)
    (hGT:Tendsto G f (𝓝 G0)) {B:α→Fin r→E32} {B0:Fin r→E32}
    (hBT:Tendsto B f (𝓝 B0)) {D:α→E32} {D0:E32} (hDT:Tendsto D f (𝓝 D0))
    {c:α→ℝ} {x:α→Fin r→ℝ} (hc:∀ᶠ t in f,c t≠0)
    (hsmall:Tendsto (fun t=>(c t)⁻¹ • edgeCompVec (B t) (x t)) f (𝓝 0))
    (hD2:∀ᶠ t in f,gramAnn (G t) (vecProd32 (D t) (D t))=0)
    {Y0:E32} {K:Fin r→ℝ}
    (hY:Tendsto (fun t=>gramAnn (G t)
      (vecProd32 (c t • D t+edgeCompVec (B t) (x t))
        (c t • D t+edgeCompVec (B t) (x t)))) f (𝓝 Y0))
    (hK:Tendsto (fun t=>c t • x t) f (𝓝 K)) :
    Y0=gramAnn G0 (vecProd32 ((2:ℝ) • D0) (edgeCompVec B0 K)) := by
  let E := fun t=> (2:ℝ) • D t+(c t)⁻¹ • edgeCompVec (B t) (x t)
  let F := fun t=>movingEdgeColumns (G t) (B t) (E t)
  let F0 := movingEdgeColumns G0 B0 ((2:ℝ) • D0)
  have hET:Tendsto E f (𝓝 ((2:ℝ) • D0)) := by
    simpa [E] using (tendsto_const_nhds.smul hDT).add hsmall
  have hFT:Tendsto F f (𝓝 F0) := movingEdgeColumns_tendsto hG hGT hBT hET
  have hlim := edgeCompVec_continuous.continuousAt.tendsto.comp (hFT.prodMk_nhds hK)
  have heq : ∀ᶠ t in f,gramAnn (G t)
      (vecProd32 (c t • D t+edgeCompVec (B t) (x t))
        (c t • D t+edgeCompVec (B t) (x t)))=edgeCompVec (F t) (c t • x t) := by
    filter_upwards [hc,hD2] with t ht hd
    exact moving_edge_square_identity (G t) (B t) (D t) (c t) (x t) ht hd
  have h := tendsto_nhds_unique (hY.congr' heq) hlim
  rw [h,vecProd32_sum_right]
  unfold F0 movingEdgeColumns edgeCompVec
  rw [map_sum]
  simp only [map_smul]

#print axioms moving_edge_limit_in_exact_range
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3
