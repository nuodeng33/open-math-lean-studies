module
public import Ch4Geom.M028
public import Ch4Geom.M021

-- Source DropUnion.CProjectorXEndLimit
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
open scoped Matrix
noncomputable section

def cActualNCoords (u:Fin 25→ℝ) : Fin 4→ℝ :=
  ![cDiffJ u,cDiffQ u,cDiffS u,cDiffX u]

theorem cProjectorXEnd_limit {u:ℕ→Fin 25→ℝ} {P0:Mat33}
    (hP:Tendsto (fun n=>normProj25 .product24 (u n)) atTop (𝓝 P0))
    (hd:(pivotBlock8 (shapePiv8 .product24) P0).det≠0)
    (hD:(prefixCoords (acProjectorPrefixCoords .product24 P0)).D0_drop≠0)
    (hχ:2*(prefixCoords (acProjectorPrefixCoords .product24 P0)).chi≠
      (prefixCoords (acProjectorPrefixCoords .product24 P0)).h*(prefixCoords (acProjectorPrefixCoords .product24 P0)).B)
    {kH:ℝ} (hk:kH≠0) {F:ℝ[X]} (hF:F∈EPlus_sub)
    (hY0:cProjectorSquareQuotient P0=
      gramAnn (cVFrame (prefixCoords (acProjectorPrefixCoords .product24 P0)))
        (polyToE32 (X*lowN (prefixCoords (acProjectorPrefixCoords .product24 P0)) kH F))) :
    let p0:=prefixCoords (acProjectorPrefixCoords .product24 P0)
    let Y0:=cProjectorSquareQuotient P0
    let K0:=edgeLeftInverse (movingEdgeColumns (cVFrame p0) (cEdgeCompFrame p0 false)
      ((2:ℝ) • edgeAxisVec false))*ᵥ Y0
    Tendsto (fun n=>(cActualNCoords (u n) 3)⁻¹) atTop (𝓝 0) ∧
      Tendsto (fun n=>cActualNCoords (u n) 3 • (fun i=>cActualNCoords (u n) (cAxisOther false i))) atTop (𝓝 K0) := by
  intro p0 Y0 K0
  let z:=fun n=>acProjectorPrefixCoords .product24 (normProj25 .product24 (u n))
  let z0:=acProjectorPrefixCoords .product24 P0
  let G:=fun n=>cVFrame (prefixCoords (z n))
  let G0:=cVFrame p0
  have hz:Tendsto z atTop (𝓝 z0) := (acProjectorPrefixCoords_continuousAt _ hd).tendsto.comp hP
  have hGT:Tendsto G atTop (𝓝 G0) := continuous_cVFrame.continuousAt.tendsto.comp hz
  have hDfun:Continuous (fun z:Fin 8→ℝ=>(prefixCoords z).D0_drop) := by
    unfold PrefixParams.D0_drop PrefixParams.D_guard PrefixParams.delta PrefixParams.eps prefixCoords
    fun_prop
  have hDn:∀ᶠ n in atTop,(prefixCoords (z n)).D0_drop≠0 :=
    (hDfun.continuousAt.tendsto.comp hz).eventually_ne hD
  have hU:∀ᶠ n in atTop,LinearIndependent ℝ (G n)∧
    Submodule.span ℝ (Set.range (G n))=Submodule.map polyToE32 (V_sub (prefixCoords (z n))) := hDn.mono fun n hn=>
      ⟨cVFrame_independent _ hn,cVFrame_span _⟩
  have hY:Tendsto (fun n=>cProjectorSquareQuotient (normProj25 .product24 (u n))) atTop (𝓝 Y0) :=
    (cProjectorSquareQuotient_contAt hd hD).tendsto.comp hP
  have hYeq:∀ᶠ n in atTop,cProjectorSquareQuotient (normProj25 .product24 (u n))=
      gramAnn (G n) (vecProd32 (edgeCompVec (cSquareFullFrame (prefixCoords (z n))) (cActualNCoords (u n)))
        (edgeCompVec (cSquareFullFrame (prefixCoords (z n))) (cActualNCoords (u n)))) := by
    filter_upwards [hDn] with n hn
    have hp:=acCanonicalPrefix_actual .product24 (u n)
    change (prefixCoords (acProjectorPrefixCoords .product24 (normProj25 .product24 (u n)))).D0_drop≠0 at hn
    rw [hp] at hn
    rw [cProjectorSquareQuotient_actual _ hn]
    change _=gramAnn (cVFrame (prefixCoords (acProjectorPrefixCoords .product24 (normProj25 .product24 (u n)))))
      (vecProd32 (edgeCompVec (cSquareFullFrame (prefixCoords (acProjectorPrefixCoords .product24 (normProj25 .product24 (u n))))) (cActualNCoords (u n)))
        (edgeCompVec (cSquareFullFrame (prefixCoords (acProjectorPrefixCoords .product24 (normProj25 .product24 (u n))))) (cActualNCoords (u n))))
    rw [hp,cSquareFullFrame_eq]
    let N:=lowN (bCenteredPrefix (u n)) (cDiffJ (u n)) (eplusPoly (cDiffQ (u n)) (cDiffS (u n)) (cDiffX (u n)))
    have hN:HasCap 32 N := hasCap_mono (by decide) (lowN_cap8 _ _ ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩))
    change gramAnn (cVFrame (bCenteredPrefix (u n))) (polyToE32 (N^2)) =
      gramAnn (cVFrame (bCenteredPrefix (u n))) (vecProd32 (polyToE32 N) (polyToE32 N))
    rw [vecProd32_poly _ _ hN hN,pow_two]
  have hYn:=hY.congr' hYeq
  dsimp only [Y0] at hYn
  rw [hY0] at hYn
  have hlim:=cActualXEnd_limit hz hχ (cVFrame_independent _ hD) hGT (cVFrame_span _) hU
    (fun n=>cActualNCoords (u n)) hk hF hYn
  unfold K0 Y0
  rw [hY0]
  exact hlim

#print axioms cProjectorXEnd_limit
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1
