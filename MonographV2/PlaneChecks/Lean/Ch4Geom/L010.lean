import Ch4Geom.L009
import Ch4Geom.M060
import Ch4Geom.M038

-- Source ActualAFinitePositiveNormalize
section PhysicalPart1
namespace MultiplicationBudget.DropUnion
open Set Polynomial
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 1000000

/-- Interchanging the two original last operands reverses their finite
difference, without changing their actual projector. -/
theorem aFiniteActualN_swap (u:Fin 25→ℝ):aActualNCoords (aRawSwap u) = -aActualNCoords u:=by
  have hp:=aEdgeNorm_actual_coords u (aRawMean u) (aRawDiffCoords u 1)
  have hm:=aEdgeNorm_actual_coords u (aRawMean u) (aRawDiffCoords u (-1))
  rw [aRawEdgeNorm_plus,aRawDiffCoeffs_exact,one_smul] at hp
  rw [aRawEdgeNorm_minus,aRawDiffCoeffs_exact,neg_smul,one_smul] at hm
  rw [hm,hp]
  funext i
  fin_cases i <;> simp [aCenteredLowCoords] <;> ring

/-- The original degree-24 square-quotient coefficient is exactly q²
even on the collision locus or without prior choice of its sign. -/
theorem aFiniteActualQ_abs (u:Fin 25→ℝ)
    (hω:(bCenteredPrefix u).h+aShiftA u-(bCenteredPrefix u).d0≠0)
    (hD:(bCenteredPrefix u).D_guard (aShiftA u) (aShiftB u)≠0)
    (hD0:(bCenteredPrefix u).D0_drop≠0):
    Real.sqrt ((vecPoly32 (aProjectorSquareQuotient (normProj25 .square16 u))).coeff 24)
      =|aActualNCoords u 0|:=by
  let p:=bCenteredPrefix u
  let x:=aActualNCoords u
  let R:=vecPoly32 (aProjectorSquareQuotient (normProj25 .square16 u))
  let E:=eplusPoly (x 2) (x 3) (x 4)
  have hP:aShiftP u∈EPlus_sub:=(mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  have hE:E∈EPlus_sub:=(mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  have hR:=aFiniteActual_representative u hω hD hD0
  rw [←aActualNCoords_exact u] at hR
  change (aN p (x 0) (x 1) E)^2-R∈aOld p (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u) at hR
  have hc:=aOld_cap16 p (aShiftA u) (aShiftB u) (aShiftOmega u) hP hR
  have h24:=hc 24 (by decide)
  rw [coeff_sub,pow_two,show (24:ℕ)=12+12 by decide,
    coeff_top_mul (aN_cap p (x 0) (x 1) hE) (aN_cap p (x 0) (x 1) hE),
    aN12 p (x 0) (x 1) hE] at h24
  have hR24:R.coeff 24=(x 0)^2:=by nlinarith
  change Real.sqrt (R.coeff 24)=|x 0|
  rw [hR24,Real.sqrt_sq_eq_abs]

/-- A nonzero observed degree-24 coefficient allows a genuine original
raw representative with positive terminal q, preserving all original
prefix/fifth guards. In particular there is no exclusion of possible
negative-q approaching raw programs. -/
theorem aFiniteActual_positive_normalize (u:Fin 25→ℝ)
    (hω:(bCenteredPrefix u).h+aShiftA u-(bCenteredPrefix u).d0≠0)
    (hD:(bCenteredPrefix u).D_guard (aShiftA u) (aShiftB u)≠0)
    (hD0:(bCenteredPrefix u).D0_drop≠0)
    (hq:0<Real.sqrt ((vecPoly32 (aProjectorSquareQuotient (normProj25 .square16 u))).coeff 24)):
    ∃ v:Fin 25→ℝ, normProj25 .square16 v=normProj25 .square16 u ∧
      0<aActualNCoords v 0 ∧
      (bCenteredPrefix v).h+aShiftA v-(bCenteredPrefix v).d0≠0 ∧
      (bCenteredPrefix v).D_guard (aShiftA v) (aShiftB v)≠0 ∧
      (bCenteredPrefix v).D0_drop≠0:=by
  rw [aFiniteActualQ_abs u hω hD hD0] at hq
  by_cases hp:0<aActualNCoords u 0
  · exact ⟨u,rfl,hp,hω,hD,hD0⟩
  · let v:=aRawSwap u
    have hP:normProj25 .square16 v=normProj25 .square16 u:=aRawSwap_proj u
    have hx:aActualNCoords v=-aActualNCoords u:=aFiniteActualN_swap u
    have hqv:0<aActualNCoords v 0:=by
      rw [hx,Pi.neg_apply]
      rwa [abs_of_nonpos (le_of_not_gt hp)] at hq
    have hprefix:bCenteredPrefix v=bCenteredPrefix u:=by
      rw [←acCanonicalPrefix_actual .square16 v,←acCanonicalPrefix_actual .square16 u,hP]
    have hAv:aShiftA v=aShiftA u:=by
      rw [←(aProjectorFifth_AB_actual v).1,←(aProjectorFifth_AB_actual u).1,hP]
    have hBv:aShiftB v=aShiftB u:=by
      rw [←(aProjectorFifth_AB_actual v).2,←(aProjectorFifth_AB_actual u).2,hP]
    refine ⟨v,hP,hqv,?_,?_,?_⟩
    · rw [hprefix,hAv];exact hω
    · rw [hprefix,hAv,hBv];exact hD
    · rw [hprefix];exact hD0
#print axioms aFiniteActualN_swap
#print axioms aFiniteActualQ_abs
#print axioms aFiniteActual_positive_normalize
end
end MultiplicationBudget.DropUnion

end PhysicalPart1

-- Source ActualAFiniteRetainedRead
section PhysicalPart2
namespace MultiplicationBudget.DropUnion
open Set Polynomial
open scoped Matrix
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 1100000

/-- All preliminary readouts are exact on the genuine positive-q raw
branch, including the collision locus itself. No retained assumption
is used before proving its stability. -/
theorem aFinitePartial_actual (u:Fin 25→ℝ)
    (hω:(bCenteredPrefix u).h+aShiftA u-(bCenteredPrefix u).d0≠0)
    (hD:(bCenteredPrefix u).D_guard (aShiftA u) (aShiftB u)≠0)
    (hD0:(bCenteredPrefix u).D0_drop≠0) (hq:0<aActualNCoords u 0):
    let w:=aFiniteProjectorInput (normProj25 .square16 u)
    let x:=aActualNCoords u
    aFiniteVq w=x 0 ∧ aFiniteVj w=x 1 ∧
       aFiniteVs w=x 3-x 2*aShiftA u ∧ aFiniteVx w=x 4-x 2*aShiftB u:=by
  intro w x
  let p:=bCenteredPrefix u
  let f:Fin 6→ℝ:=![aShiftA u,aShiftB u,aShiftOmega u,aShiftPQ u,aShiftPS u,aShiftPX u]
  let R:=vecPoly32 (aProjectorSquareQuotient (normProj25 .square16 u))
  have hp:prefixCoords w.1=p:=acCanonicalPrefix_actual .square16 u
  have hf:w.2.1=f:=aProjectorFifth_actual u hω hD
  have hR:=aFiniteActual_representative u hω hD hD0
  rw [←aActualNCoords_exact u] at hR
  exact aFinitePartial_of_data w x p f R hp hf rfl hq hR

-- The mathematical proof below has passed with standard axioms only.
-- Constructor-name shadowing lint itself times out while inspecting this
-- deeply nested explicit projector expression; suppress only that lint
-- for this declaration, retaining warningAsError and full kernel checking.
set_option linter.constructorNameAsVariable false in
/-- The observed strictly positive original denominator excludes precisely
the original finite collision. The sign-normalized actual representative
therefore lies in the retained physical family. -/
theorem aFiniteRetained_from_read (u:Fin 25→ℝ)
    (hω:(bCenteredPrefix u).h+aShiftA u-(bCenteredPrefix u).d0≠0)
    (hD:(bCenteredPrefix u).D_guard (aShiftA u) (aShiftB u)≠0)
    (hD0:(bCenteredPrefix u).D0_drop≠0)
    (hq:0<aFiniteVq (aFiniteProjectorInput (normProj25 .square16 u)))
    (hden:0<aFiniteVden (aFiniteProjectorInput (normProj25 .square16 u))) :
    ∃ v:Fin 25→ℝ,normProj25 .square16 v=normProj25 .square16 u ∧
      0<aActualNCoords v 0 ∧
      (bCenteredPrefix v).h+aShiftA v-(bCenteredPrefix v).d0≠0 ∧
      (bCenteredPrefix v).D_guard (aShiftA v) (aShiftB v)≠0 ∧
      (bCenteredPrefix v).D0_drop≠0 ∧
      ¬(aActualNCoords v 1=aActualNCoords v 0*aShiftOmega v ∧
        ∃ r:ℝ,eplusPoly (aActualNCoords v 2) (aActualNCoords v 3) (aActualNCoords v 4)=
        C (aActualNCoords v 0)*aShiftP v+C r*monicQuartic (aShiftA v) (aShiftB v)) :=by
  have hqr:0<Real.sqrt ((vecPoly32 (aProjectorSquareQuotient (normProj25 .square16 u))).coeff 24):=
    lt_of_lt_of_eq hq (congrArg Real.sqrt (vecPoly32_coeff _ (24:Fin 33)).symm)
  obtain ⟨v,hP,hqv,hωv,hDv,hD0v⟩:=aFiniteActual_positive_normalize u hω hD hD0 hqr
  refine ⟨v,hP,hqv,hωv,hDv,hD0v,?_⟩
  -- Keep the original observed input (and its denominator) throughout.
  let x:=aActualNCoords v
  let f:Fin 6→ℝ:=![aShiftA v,aShiftB v,aShiftOmega v,aShiftPQ v,aShiftPS v,aShiftPX v]
  have hs:=aFinitePartial_actual v hωv hDv hD0v hqv
  dsimp only at hs
  rw [hP] at hs
  have hff':aProjectorFifthRead (normProj25 .square16 v)=f:=aProjectorFifth_actual v hωv hDv
  rw [hP] at hff'
  have hff:(aFiniteProjectorInput (normProj25 .square16 u)).2.1=f:=hff'
  generalize hW:aFiniteProjectorInput (normProj25 .square16 u)=w at hden hs hff
  exact aFinitePartialRetained_of_data w x f hff hqv hden hs.1 hs.2.1 hs.2.2.1 hs.2.2.2

#print axioms aFinitePartial_actual
#print axioms aFiniteRetained_from_read
end
end MultiplicationBudget.DropUnion

end PhysicalPart2

-- Source ActualAFiniteVQuarticContinuous
section PhysicalPart3
namespace MultiplicationBudget.DropUnion
open Set Polynomial Filter Topology
open scoped Matrix
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 2000000

def aFiniteVQuarticBasis (w:AFiniteVecInput) : Fin 4→E32:=
  ![centeredHVec w.1,polyToE32 Q_poly,polyToE32 S_poly,polyToE32 X]
def aFiniteVQuarticFactor (w:AFiniteVecInput) : E32:=
  polyToE32 Q_poly+w.2.1 0 • polyToE32 S_poly+w.2.1 1 • polyToE32 X

lemma aFiniteVQuarticColumns_eq (w:AFiniteVecInput) :
    aFiniteQuarticColumns (prefixCoords w.1) (w.2.1 0) (w.2.1 1)=
      movingEdgeColumns (cVFrame (prefixCoords w.1)) (aFiniteVQuarticBasis w) (aFiniteVQuarticFactor w):=by
  let p:=prefixCoords w.1
  let a:=w.2.1 0
  let b:=w.2.1 1
  have hB (i:Fin 4):aFiniteVQuarticBasis w i=polyToE32 (aFiniteQuarticBasis p i):=by
    fin_cases i <;> rfl
  have hF:aFiniteVQuarticFactor w=polyToE32 (monicQuartic a b):=by
    unfold aFiniteVQuarticFactor monicQuartic
    rw [map_add,map_add,←Polynomial.smul_eq_C_mul,←Polynomial.smul_eq_C_mul,map_smul,map_smul]
  have hBcap (i:Fin 4):HasCap 32 (aFiniteQuarticBasis p i):=by
    fin_cases i
    · exact hasCap_mono (by decide) (hasCap_H p)
    · exact hasCap_mono (by decide) hasCap_Q
    · exact hasCap_mono (by decide) hasCap_S
    · exact hasCap_mono (by decide) hasCap_X
  funext i
  unfold aFiniteQuarticColumns movingEdgeColumns
  rw [hB i,hF,vecProd32_poly _ _ (hasCap_mono (by decide) (hasCap_monicQuartic a b)) (hBcap i)]

/-- Real moving quartic columns and actual Gram projection use the same
certified original independent frame; the preliminary Y continuity is
discharged by aFiniteVPrelim_contAt at the genuine positive q. -/
theorem aFiniteVc_contAt (w:AFiniteVecInput)
    (hω:(prefixCoords w.1).h+w.2.1 0-(prefixCoords w.1).d0≠0)
    (hD:(prefixCoords w.1).D_guard (w.2.1 0) (w.2.1 1)≠0)
    (hD0:(prefixCoords w.1).D0_drop≠0) (cY:ContinuousAt aFiniteVY w):
    ContinuousAt aFiniteVc w:=by
  have cz:Continuous (fun t:AFiniteVecInput=>t.1):=continuous_fst
  have cf:Continuous (fun t:AFiniteVecInput=>t.2.1):=continuous_fst.comp continuous_snd
  have cG:Continuous (fun t:AFiniteVecInput=>cVFrame (prefixCoords t.1)):=
    continuous_cVFrame.comp cz
  have cB:Continuous aFiniteVQuarticBasis:=by
    apply continuous_pi;intro i;fin_cases i
    · exact continuous_centeredHVec.comp cz
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
  have cDvec:Continuous aFiniteVQuarticFactor:=
    (continuous_const.add (((continuous_apply 0).comp cf).smul continuous_const)).add
      (((continuous_apply 1).comp cf).smul continuous_const)
  have hG0:=cVFrame_independent (prefixCoords w.1) hD0
  have hF0:=aFiniteQuarticColumns_independent (prefixCoords w.1) (w.2.1 0) (w.2.1 1) hω hD hD0
  have cCols:ContinuousAt (fun t:AFiniteVecInput=>aFiniteQuarticColumns (prefixCoords t.1)
      (t.2.1 0) (t.2.1 1)) w:=by
    rw [show (fun t:AFiniteVecInput=>aFiniteQuarticColumns (prefixCoords t.1)
      (t.2.1 0) (t.2.1 1))=(fun t=>movingEdgeColumns
        (cVFrame (prefixCoords t.1)) (aFiniteVQuarticBasis t) (aFiniteVQuarticFactor t))
      from funext aFiniteVQuarticColumns_eq]
    exact movingEdgeColumns_tendsto hG0 cG.continuousAt.tendsto cB.continuousAt.tendsto cDvec.continuousAt.tendsto
  have cInv:ContinuousAt (fun t:AFiniteVecInput=>edgeLeftInverse
      (aFiniteQuarticColumns (prefixCoords t.1) (t.2.1 0) (t.2.1 1))) w:=by
    change ContinuousAt ((fun G:Fin 4→E32=>edgeLeftInverse G) ∘ (fun t:AFiniteVecInput=>
      aFiniteQuarticColumns (prefixCoords t.1) (t.2.1 0) (t.2.1 1))) w
    exact ContinuousAt.comp (f:=fun t:AFiniteVecInput=>aFiniteQuarticColumns (prefixCoords t.1) (t.2.1 0) (t.2.1 1))
      (g:=fun G:Fin 4→E32=>edgeLeftInverse G) (edgeLeftInverse_continuousAt hF0) cCols
  have cAnn:ContinuousAt (fun t:AFiniteVecInput=>gramAnnMatrix (cVFrame (prefixCoords t.1))) w:=by
    change ContinuousAt ((fun G:Fin 6→E32=>gramAnnMatrix G) ∘ (fun t:AFiniteVecInput=>cVFrame (prefixCoords t.1))) w
    exact ContinuousAt.comp (f:=fun t:AFiniteVecInput=>cVFrame (prefixCoords t.1))
      (g:=fun G:Fin 6→E32=>gramAnnMatrix G) (gramAnnMatrix_continuousAt hG0) cG.continuousAt
  have hmv:Continuous (fun z:Mat33×E32=>matVec33 z.1 z.2):=by
    open StructureCompetition.SemiGeometry StructureCompetition.RealProjection in
    exact pmap_continuous pmap_matVec33
  have cTarget:ContinuousAt (fun t:AFiniteVecInput=>
      gramAnn (cVFrame (prefixCoords t.1)) (aFiniteVY t)) w:=by
    change ContinuousAt ((fun z:Mat33×E32=>matVec33 z.1 z.2) ∘
      (fun t:AFiniteVecInput=>(gramAnnMatrix (cVFrame (prefixCoords t.1)),aFiniteVY t))) w
    exact ContinuousAt.comp (f:=fun t:AFiniteVecInput=>(gramAnnMatrix (cVFrame (prefixCoords t.1)),aFiniteVY t))
      (g:=fun z:Mat33×E32=>matVec33 z.1 z.2) hmv.continuousAt (cAnn.prodMk cY)
  have hmv4:Continuous (fun z:Matrix (Fin 4) (Fin 33) ℝ×E32=>z.1 *ᵥ z.2):=by
    apply continuous_pi;intro i
    change Continuous (fun z:Matrix (Fin 4) (Fin 33) ℝ×E32=>∑ j:Fin 33,z.1 i j*z.2 j)
    exact continuous_finsetSum _ fun j _=>((continuous_apply j).comp
      ((continuous_apply i).comp continuous_fst)).mul ((continuous_apply j).comp continuous_snd)
  unfold aFiniteVc
  change ContinuousAt ((fun z:Matrix (Fin 4) (Fin 33) ℝ×E32=>z.1 *ᵥ z.2) ∘
    (fun t:AFiniteVecInput=>(edgeLeftInverse (aFiniteQuarticColumns (prefixCoords t.1) (t.2.1 0) (t.2.1 1)),
      gramAnn (cVFrame (prefixCoords t.1)) (aFiniteVY t)))) w
  exact ContinuousAt.comp (f:=fun t:AFiniteVecInput=>(edgeLeftInverse (aFiniteQuarticColumns (prefixCoords t.1) (t.2.1 0) (t.2.1 1)),
    gramAnn (cVFrame (prefixCoords t.1)) (aFiniteVY t)))
    (g:=fun z:Matrix (Fin 4) (Fin 33) ℝ×E32=>z.1 *ᵥ z.2) hmv4.continuousAt (cInv.prodMk cTarget)
#print axioms aFiniteVQuarticColumns_eq
#print axioms aFiniteVc_contAt

end
end MultiplicationBudget.DropUnion

end PhysicalPart3

-- Source ActualAFiniteVKContinuous
section PhysicalPart4
namespace MultiplicationBudget.DropUnion
open Set Polynomial Filter Topology
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 700000

/-- Continuous scalar rational recovery in an arbitrary input space,
avoiding concrete Gram inverse expansion during type unification. -/
theorem aFiniteKScalar_contAt {X:Type*} [TopologicalSpace X] {w:X}
    {α β γ den a b v₀ v₁ v₂ v₃:X→ℝ}
    (cα:ContinuousAt α w) (cβ:ContinuousAt β w) (cγ:ContinuousAt γ w)
    (cden:ContinuousAt den w) (ca:ContinuousAt a w) (cb:ContinuousAt b w)
    (c₀:ContinuousAt v₀ w) (c₁:ContinuousAt v₁ w) (c₂:ContinuousAt v₂ w) (c₃:ContinuousAt v₃ w)
    (hden:0<den w):
    ContinuousAt (fun t=>(α t*v₀ t+β t*(v₂ t-a t*v₁ t)+γ t*(v₃ t-b t*v₁ t))/(2*den t)) w:=by
  have h₂:ContinuousAt (fun t=>v₂ t-a t*v₁ t) w:=c₂.sub (ca.mul c₁)
  have h₃:ContinuousAt (fun t=>v₃ t-b t*v₁ t) w:=c₃.sub (cb.mul c₁)
  have hnum:ContinuousAt (fun t=>α t*v₀ t+β t*(v₂ t-a t*v₁ t)+γ t*(v₃ t-b t*v₁ t)) w:=
    ((cα.mul c₀).add (cβ.mul h₂)).add (cγ.mul h₃)
  have hdom:ContinuousAt (fun t=>2*den t) w:=continuousAt_const.mul cden
  exact hnum.div hdom (by positivity)

theorem aFiniteVk_contAt (w:AFiniteVecInput)
    (hω:(prefixCoords w.1).h+w.2.1 0-(prefixCoords w.1).d0≠0)
    (hD:(prefixCoords w.1).D_guard (w.2.1 0) (w.2.1 1)≠0)
    (hD0:(prefixCoords w.1).D0_drop≠0)
    (hq:0<aFiniteVq w) (hden:0<aFiniteVden w):ContinuousAt aFiniteVk w:=by
  obtain ⟨_,_,_,_,cY,cα,cβ,cγ,cden⟩:=aFiniteVPrelim_contAt w hq
  have cc:ContinuousAt aFiniteVc w:=aFiniteVc_contAt w hω hD hD0 cY
  have cci (i:Fin 4):ContinuousAt (fun t:AFiniteVecInput=>aFiniteVc t i) w:=
    (continuous_apply i).continuousAt.comp cc
  exact aFiniteKScalar_contAt (α:=aFiniteVα) (β:=aFiniteVβ) (γ:=aFiniteVγ) (den:=aFiniteVden)
    (a:=fun t=>t.2.1 0) (b:=fun t=>t.2.1 1)
    (v₀:=fun t=>aFiniteVc t 0) (v₁:=fun t=>aFiniteVc t 1)
    (v₂:=fun t=>aFiniteVc t 2) (v₃:=fun t=>aFiniteVc t 3)
    cα cβ cγ cden (((continuous_apply 0).comp (continuous_fst.comp continuous_snd)).continuousAt)
    (((continuous_apply 1).comp (continuous_fst.comp continuous_snd)).continuousAt)
    (cci 0) (cci 1) (cci 2) (cci 3) hden

#print axioms aFiniteKScalar_contAt
#print axioms aFiniteVk_contAt
end
end MultiplicationBudget.DropUnion

end PhysicalPart4

-- Source ActualAFiniteVReadContinuous
section PhysicalPart5
namespace MultiplicationBudget.DropUnion
open Set Polynomial Filter Topology
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 700000

theorem aFiniteReadVector_contAt {X:Type*} [TopologicalSpace X] {w:X}
    {q j k s x a b:X→ℝ}
    (cq:ContinuousAt q w) (cj:ContinuousAt j w) (ck:ContinuousAt k w)
    (cs:ContinuousAt s w) (cx:ContinuousAt x w) (ca:ContinuousAt a w) (cb:ContinuousAt b w):
    ContinuousAt (fun t=> ![q t,j t,k t,s t+k t*a t,x t+k t*b t]) w:=by
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact cq
  · exact cj
  · exact ck
  · exact cs.add (ck.mul ca)
  · exact cx.add (ck.mul cb)

theorem aFiniteVRead_contAt (w:AFiniteVecInput)
    (hω:(prefixCoords w.1).h+w.2.1 0-(prefixCoords w.1).d0≠0)
    (hD:(prefixCoords w.1).D_guard (w.2.1 0) (w.2.1 1)≠0)
    (hD0:(prefixCoords w.1).D0_drop≠0)
    (hq:0<aFiniteVq w) (hden:0<aFiniteVden w):ContinuousAt aFiniteVRead w:=by
  obtain ⟨cq,cj,cs,cx,_,_,_,_,_⟩:=aFiniteVPrelim_contAt w hq
  exact aFiniteReadVector_contAt (q:=aFiniteVq) (j:=aFiniteVj) (k:=aFiniteVk) (s:=aFiniteVs) (x:=aFiniteVx)
    (a:=fun t=>t.2.1 0) (b:=fun t=>t.2.1 1)
    cq cj (aFiniteVk_contAt w hω hD hD0 hq hden) cs cx
    (((continuous_apply 0).comp (continuous_fst.comp continuous_snd)).continuousAt)
    (((continuous_apply 1).comp (continuous_fst.comp continuous_snd)).continuousAt)

#print axioms aFiniteVRead_contAt
end
end MultiplicationBudget.DropUnion

end PhysicalPart5

-- Source ActualAFiniteVGuard
section PhysicalPart6
namespace MultiplicationBudget.DropUnion
open Set Polynomial Filter Topology
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 700000

theorem aFiniteScalarGuard_of_read (f:Fin 6→ℝ) (x:Fin 5→ℝ) (q j k s t:ℝ)
    (hr:![q,j,k,s+k*f 0,t+k*f 1]=x) (hq:0<x 0)
    (hRet:¬(x 1=x 0*f 2 ∧ ∃ r:ℝ,eplusPoly (x 2) (x 3) (x 4)=
      C (x 0)*eplusPoly (f 3) (f 4) (f 5)+C r*monicQuartic (f 0) (f 1))):
    0<q ∧ 0<(j-q*f 2)^2+(s-q*f 4+f 0*q*f 3)^2+(t-q*f 5+f 1*q*f 3)^2:=by
  have hqr:q=x 0:=congrFun hr 0
  have hjr:j=x 1:=congrFun hr 1
  have hkr:k=x 2:=congrFun hr 2
  have hlr:s+k*f 0=x 3:=congrFun hr 3
  have hmr:t+k*f 1=x 4:=congrFun hr 4
  have hs:s=x 3-x 2*f 0:=by rw [hkr] at hlr;linarith
  have ht:t=x 4-x 2*f 1:=by rw [hkr] at hmr;linarith
  refine ⟨by rw [hqr];exact hq,?_⟩
  rw [hqr,hjr,hs,ht]
  exact (aFinite_k_readout (f 0) (f 1) (f 2)
    (x 0) (x 1) (x 2) (x 3) (x 4) (f 3) (f 4) (f 5) hRet).1

theorem aFiniteVGuard_of_read (w:AFiniteVecInput) (x:Fin 5→ℝ)
    (hr:aFiniteVRead w=x) (hq:0<x 0)
    (hRet:¬(x 1=x 0*w.2.1 2 ∧ ∃ r:ℝ,eplusPoly (x 2) (x 3) (x 4)=
      C (x 0)*eplusPoly (w.2.1 3) (w.2.1 4) (w.2.1 5)+
        C r*monicQuartic (w.2.1 0) (w.2.1 1))) :
    0<aFiniteVq w ∧ 0<aFiniteVden w:=by
  exact aFiniteScalarGuard_of_read w.2.1 x (aFiniteVq w) (aFiniteVj w)
    (aFiniteVk w) (aFiniteVs w) (aFiniteVx w) hr hq hRet

#print axioms aFiniteVGuard_of_read
end
end MultiplicationBudget.DropUnion

end PhysicalPart6

-- Source ActualAFiniteVReadData
section PhysicalPart7
namespace MultiplicationBudget.DropUnion
open Set Polynomial Filter Topology
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 700000

theorem aFiniteVConditions_of_data (w:AFiniteVecInput) (p:PrefixParams) (f:Fin 6→ℝ)
    (hp:prefixCoords w.1=p) (hf:w.2.1=f)
    (hω:p.h+f 0-p.d0≠0) (hD:p.D_guard (f 0) (f 1)≠0) (hD0:p.D0_drop≠0):
    ((prefixCoords w.1).h+w.2.1 0-(prefixCoords w.1).d0≠0) ∧
    ((prefixCoords w.1).D_guard (w.2.1 0) (w.2.1 1)≠0) ∧
    ((prefixCoords w.1).D0_drop≠0):=by
  rw [hp,hf]
  exact ⟨hω,hD,hD0⟩

theorem aFiniteVRead_of_data (w:AFiniteVecInput) (x:Fin 5→ℝ) (p:PrefixParams) (f:Fin 6→ℝ)
    (hp:prefixCoords w.1=p) (hf:w.2.1=f)
    (hω:p.h+f 0-p.d0≠0) (hD:p.D_guard (f 0) (f 1)≠0) (hD0:p.D0_drop≠0)
    (hr:aFiniteVRead w=x) (hq:0<x 0)
    (hRet:¬(x 1=x 0*f 2 ∧ ∃ r:ℝ,eplusPoly (x 2) (x 3) (x 4)=
      C (x 0)*eplusPoly (f 3) (f 4) (f 5)+C r*monicQuartic (f 0) (f 1))):
    ContinuousAt aFiniteVRead w:=by
  obtain ⟨hωw,hDw,hD0w⟩:=aFiniteVConditions_of_data w p f hp hf hω hD hD0
  have hRetw:¬(x 1=x 0*w.2.1 2 ∧ ∃ r:ℝ,eplusPoly (x 2) (x 3) (x 4)=
      C (x 0)*eplusPoly (w.2.1 3) (w.2.1 4) (w.2.1 5)+C r*monicQuartic (w.2.1 0) (w.2.1 1)):=by rw [hf];exact hRet
  obtain ⟨hqv,hden⟩:=aFiniteVGuard_of_read w x hr hq hRetw
  exact aFiniteVRead_contAt w hωw hDw hD0w hqv hden
#print axioms aFiniteVRead_of_data
end
end MultiplicationBudget.DropUnion

end PhysicalPart7

-- Source ActualAFiniteProjectorInputContinuous
section PhysicalPart8
namespace MultiplicationBudget.DropUnion
open Set Polynomial Filter Topology
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 700000

theorem aFiniteProjectorInput_contAt (P:Mat33)
    (hd:(pivotBlock8 (shapePiv8 .square16) P).det≠0)
    (hω:(prefixCoords (aFiniteProjectorInput P).1).h+(aFiniteProjectorInput P).2.1 0-
      (prefixCoords (aFiniteProjectorInput P).1).d0≠0)
    (hD:(prefixCoords (aFiniteProjectorInput P).1).D_guard
      ((aFiniteProjectorInput P).2.1 0) ((aFiniteProjectorInput P).2.1 1)≠0)
    (hD0:(prefixCoords (aFiniteProjectorInput P).1).D0_drop≠0):
    ContinuousAt aFiniteProjectorInput P:=by
  have hg:=aProjectorRead_guards P ⟨hω,hD⟩
  have hp:=acProjectorPrefixCoords_continuousAt .square16 hd
  have hf:=aProjectorFifthRead_contAt hd hg.1 hg.2
  have hR:=aProjectorSquareQuotient_contAt hd hω hD hD0
  unfold aFiniteProjectorInput
  exact hp.prodMk (hf.prodMk hR)

#print axioms aFiniteProjectorInput_contAt
end
end MultiplicationBudget.DropUnion

end PhysicalPart8

-- Source ActualAFiniteObservedRaw
section PhysicalPart9
namespace MultiplicationBudget.DropUnion
open Set Polynomial Filter Topology
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 900000

-- Constructor-name lint alone times out on the already elaborated concrete projector.
set_option linter.constructorNameAsVariable false in
theorem aFiniteInputGuard_actual (u:Fin 25→ℝ)
    (hω:(bCenteredPrefix u).h+aShiftA u-(bCenteredPrefix u).d0≠0)
    (hD:(bCenteredPrefix u).D_guard (aShiftA u) (aShiftB u)≠0)
    (hD0:(bCenteredPrefix u).D0_drop≠0) (hq:0<aActualNCoords u 0)
    (hRet:¬(aActualNCoords u 1=aActualNCoords u 0*aShiftOmega u ∧
      ∃ r:ℝ,eplusPoly (aActualNCoords u 2) (aActualNCoords u 3) (aActualNCoords u 4)=
      C (aActualNCoords u 0)*aShiftP u+C r*monicQuartic (aShiftA u) (aShiftB u))):
    aFiniteInputGuard (aFiniteProjectorInput (normProj25 .square16 u)):=by
  let P:=normProj25 .square16 u
  let w:=aFiniteProjectorInput P
  let x:=aActualNCoords u
  let p:=bCenteredPrefix u
  let f:Fin 6→ℝ:=![aShiftA u,aShiftB u,aShiftOmega u,aShiftPQ u,aShiftPS u,aShiftPX u]
  have hp:prefixCoords w.1=p:=acCanonicalPrefix_actual .square16 u
  have hf:w.2.1=f:=aProjectorFifth_actual u hω hD
  obtain ⟨hωw,hDw,hD0w⟩:=aFiniteVConditions_of_data w p f hp hf hω hD hD0
  have hr:aFiniteVRead w=x:=aFiniteProjectorNRead_exact u hω hD hD0 hq hRet
  have hRetw:¬(x 1=x 0*w.2.1 2 ∧ ∃ r:ℝ,eplusPoly (x 2) (x 3) (x 4)=
    C (x 0)*eplusPoly (w.2.1 3) (w.2.1 4) (w.2.1 5)+C r*monicQuartic (w.2.1 0) (w.2.1 1)):=by
    rw [hf];exact hRet
  obtain ⟨hqv,hden⟩:=aFiniteVGuard_of_read w x hr hq hRetw
  change aFiniteInputGuard w
  generalize hW:w=w' at hD0w hωw hDw hqv hden ⊢
  exact ⟨hD0w,hωw,hDw,hqv,hden⟩

set_option linter.constructorNameAsVariable false in
theorem aFiniteInputGuard_raw_retained (u:Fin 25→ℝ)
    (ho:aFiniteInputGuard (aFiniteProjectorInput (normProj25 .square16 u))):
    ∃ v:Fin 25→ℝ,normProj25 .square16 v=normProj25 .square16 u ∧
      0<aActualNCoords v 0 ∧
      (bCenteredPrefix v).h+aShiftA v-(bCenteredPrefix v).d0≠0 ∧
      (bCenteredPrefix v).D_guard (aShiftA v) (aShiftB v)≠0 ∧
      (bCenteredPrefix v).D0_drop≠0 ∧
      ¬(aActualNCoords v 1=aActualNCoords v 0*aShiftOmega v ∧
        ∃ r:ℝ,eplusPoly (aActualNCoords v 2) (aActualNCoords v 3) (aActualNCoords v 4)=
        C (aActualNCoords v 0)*aShiftP v+C r*monicQuartic (aShiftA v) (aShiftB v)):=by
  obtain ⟨hD0,hω,hD,hq,hden⟩:=ho
  have hp:=acCanonicalPrefix_actual .square16 u
  obtain ⟨ha,hb⟩:=aProjectorFifth_AB_actual u
  change (prefixCoords (acProjectorPrefixCoords .square16 (normProj25 .square16 u))).D0_drop≠0 at hD0
  change (prefixCoords (acProjectorPrefixCoords .square16 (normProj25 .square16 u))).h+
    aProjectorFifthRead (normProj25 .square16 u) 0-
    (prefixCoords (acProjectorPrefixCoords .square16 (normProj25 .square16 u))).d0≠0 at hω
  change (prefixCoords (acProjectorPrefixCoords .square16 (normProj25 .square16 u))).D_guard
    (aProjectorFifthRead (normProj25 .square16 u) 0) (aProjectorFifthRead (normProj25 .square16 u) 1)≠0 at hD
  rw [hp] at hD0
  rw [hp,ha] at hω
  rw [hp,ha,hb] at hD
  apply aFiniteRetained_from_read u hω hD hD0
  · generalize hW:aFiniteProjectorInput (normProj25 .square16 u)=w at hq ⊢
    exact hq
  · generalize hW:aFiniteProjectorInput (normProj25 .square16 u)=w at hden ⊢
    exact hden

#print axioms aFiniteInputGuard_actual
#print axioms aFiniteInputGuard_raw_retained
end
end MultiplicationBudget.DropUnion

end PhysicalPart9
