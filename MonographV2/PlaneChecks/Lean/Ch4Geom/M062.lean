module
public import DropUnion.ACPolynomialFlags
public import Ch4Geom.M060
public import Ch4Geom.M024

-- Source DropUnion.ACChartFlagEquality
section PhysicalPart1
/-! Equal translated orthogonal projectors determine the center, all
eight prefix parameters, and the final two pivots modulo earlier rows. -/
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial
noncomputable section

private lemma acFlag_vec (p : PrefixParams) (M Y : ℝ[X]) (i : Fin 8) :
    polyToE32 (acFlagPoly p M Y i) = acCenteredFrame p M Y i := by
  fin_cases i <;> rfl

private lemma acFlag_projector_span (s : Rank32.Shape) (t : ℝ) (p : PrefixParams) (M Y : ℝ[X])
    (hD:p.D0_drop≠0) (hd:12<wirePivotDeg s 6) (hd32:wirePivotDeg s 6<32)
    (hm:HasCap (wirePivotDeg s 6) M) (hm1:M.coeff (wirePivotDeg s 6)=1)
    (hy:HasCap 32 Y) (hy1:Y.coeff 32=1) :
    subspaceOfProj (affineSpaceProj (-t) (acCenteredProj p M Y)) =
      Submodule.map polyToE32 (Submodule.span ℝ (range (fun j : Fin 8 =>
        (acFlagPoly p M Y j).comp (X+C (-t))))) := by
  let G:=acCenteredFrame p M Y
  have hLI:LinearIndependent ℝ G:=acCenteredFrame_independent _ _ _ hD hd hd32 hm hm1 hy1
  have hLI' := hLI.map' (shiftVecLin (-t)) (LinearMap.ker_eq_bot.mpr (shiftVecLin_inj (-t)))
  have hs:=span_gramSchmidt8 hLI'
  unfold acCenteredProj
  rw [affineSpaceProj_basis (-t) G hLI,subspaceOfProj_projOfFrame hs.1,hs.2,Submodule.map_span,←Set.range_comp]
  have he : (shiftVecLin (-t)) ∘ G =
      polyToE32 ∘ (fun j => (acFlagPoly p M Y j).comp (X+C (-t))) := by
    funext j
    change shiftVec32 (-t) (acCenteredFrame p M Y j) =
      polyToE32 ((acFlagPoly p M Y j).comp (X+C (-t)))
    rw [←acFlag_vec]
    exact shiftVec32_poly _ (hasCap_mono ((wirePolyBasis35_triangular s 0).2.1 j)
      (acFlag_cap s p M Y hm hy j))
  rw [he]

private lemma acFlag_mapped_span_injective (G H : Fin 8 → ℝ[X])
    (hg : ∀ j, HasCap 32 (G j)) (hh : ∀ j, HasCap 32 (H j))
    (he : Submodule.map polyToE32 (Submodule.span ℝ (range G)) =
      Submodule.map polyToE32 (Submodule.span ℝ (range H))) :
    Submodule.span ℝ (range G) = Submodule.span ℝ (range H) := by
  apply le_antisymm
  · intro a ha
    have h : polyToE32 a∈Submodule.map polyToE32 (Submodule.span ℝ (range H)) := by
      rw [←he];exact ⟨a,ha,rfl⟩
    obtain ⟨b,hb,hab⟩ := h
    have e : b=a := by
      have e' := congrArg vecPoly32 hab
      rwa [vecPoly32_polyToE32 (acFlagSpan_cap H 32 hh hb),vecPoly32_polyToE32 (acFlagSpan_cap G 32 hg ha)] at e'
    exact e ▸ hb
  · intro a ha
    have h : polyToE32 a∈Submodule.map polyToE32 (Submodule.span ℝ (range G)) := by
      rw [he];exact ⟨a,ha,rfl⟩
    obtain ⟨b,hb,hab⟩ := h
    have e : b=a := by
      have e' := congrArg vecPoly32 hab
      rwa [vecPoly32_polyToE32 (acFlagSpan_cap G 32 hg hb),vecPoly32_polyToE32 (acFlagSpan_cap H 32 hh ha)] at e'
    exact e ▸ hb

private lemma acFlag_shift_back (P : ℝ[X]) (t : ℝ) :
    (P.comp (X+C (-t))).comp (X+C t)=P := by
  rw [comp_assoc,add_comp,X_comp,C_comp,add_assoc,←map_add,add_neg_cancel,map_zero,add_zero,comp_X]

private lemma acFlag_centered_span (G H : Fin 8 → ℝ[X]) (t : ℝ)
    (he : Submodule.span ℝ (range (fun j => (G j).comp (X+C (-t)))) =
      Submodule.span ℝ (range (fun j => (H j).comp (X+C (-t))))) :
    Submodule.span ℝ (range G)=Submodule.span ℝ (range H) := by
  have hh:=congrArg (Submodule.map (bShiftLin t)) he
  rw [Submodule.map_span,Submodule.map_span,←Set.range_comp,←Set.range_comp] at hh
  have eG:(bShiftLin t) ∘ (fun j => (G j).comp (X+C (-t)))=G:=by
    funext j
    exact acFlag_shift_back (G j) t
  have eH:(bShiftLin t) ∘ (fun j => (H j).comp (X+C (-t)))=H:=by
    funext j
    exact acFlag_shift_back (H j) t
  rwa [eG,eH] at hh

/-- Original common physical flag readback used by the two actual half-chart
injectivity consumers. All rows are the literal original polynomial frame. -/
theorem acCenteredFlags_equal (s : Rank32.Shape) (t t' : ℝ)
    (p q : PrefixParams) (M M' Y Y' : ℝ[X]) (hp:p.D0_drop≠0) (hq:q.D0_drop≠0)
    (hd:12<wirePivotDeg s 6) (hd32:wirePivotDeg s 6<32)
    (hm:HasCap (wirePivotDeg s 6) M) (hm1:M.coeff (wirePivotDeg s 6)=1)
    (hm':HasCap (wirePivotDeg s 6) M') (hm1':M'.coeff (wirePivotDeg s 6)=1)
    (hy:HasCap 32 Y) (hy1:Y.coeff 32=1)
    (hy':HasCap 32 Y') (hy1':Y'.coeff 32=1)
    (he:affineSpaceProj (-t) (acCenteredProj p M Y)=affineSpaceProj (-t') (acCenteredProj q M' Y')) :
    t=t' ∧ p=q ∧ M-M'∈V_sub p ∧
      Y-Y'∈V_sub p⊔Submodule.span ℝ ({M}:Set ℝ[X]) := by
  let G:=acFlagPoly p M Y
  let H:=acFlagPoly q M' Y'
  let Gs:Fin 8→ℝ[X]:=fun j=>(G j).comp (X+C (-t))
  let Hs:Fin 8→ℝ[X]:=fun j=>(H j).comp (X+C (-t'))
  have hmono:StrictMono (wirePivotDeg s):=(wirePolyBasis35_triangular s 0).1
  have gc:=acFlag_cap s p M Y hm hy
  have hc:=acFlag_cap s q M' Y' hm' hy'
  have gt:=acFlag_top s p M Y hm1 hy1
  have ht:=acFlag_top s q M' Y' hm1' hy1'
  have gsc : ∀ j,HasCap (wirePivotDeg s j) (Gs j):=fun j=>shiftPoly_cap (gc j) _
  have hsc : ∀ j,HasCap (wirePivotDeg s j) (Hs j):=fun j=>shiftPoly_cap (hc j) _
  have gst : ∀ j,(Gs j).coeff (wirePivotDeg s j)=1:=fun j=>shiftPoly_monicTop (gc j) (gt j) _
  have hst : ∀ j,(Hs j).coeff (wirePivotDeg s j)=1:=fun j=>shiftPoly_monicTop (hc j) (ht j) _
  have hmap:=congrArg subspaceOfProj he
  rw [acFlag_projector_span s t p M Y hp hd hd32 hm hm1 hy hy1,
    acFlag_projector_span s t' q M' Y' hq hd hd32 hm' hm1' hy' hy1'] at hmap
  have heS:=acFlag_mapped_span_injective Gs Hs
    (fun j=>hasCap_mono ((wirePolyBasis35_triangular s 0).2.1 j) (gsc j))
    (fun j=>hasCap_mono ((wirePolyBasis35_triangular s 0).2.1 j) (hsc j)) hmap
  have hquart:=acFlag_diff (wirePivotDeg s) hmono Gs Hs gsc hsc gst hst heS 3

  have heT : t=t' := acFlag_quartic_read s Hs hsc t t' hquart
  subst t'
  have hcenter := acFlag_centered_span G H t heS
  exact ⟨rfl,acFlag_identify s p q M M' Y Y' hm hm1 hm' hm1' hy hy1 hy' hy1' hcenter⟩

#print axioms acCenteredFlags_equal
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1
