import Ch4Geom.L018
import Ch4Geom.L008
import Ch4Geom.M005
import Mathlib.Data.Set.Card
import DropUnion.CollarAndSurgery25
import Ch4Geom.L012
import Ch4Geom.L016
import Ch4Geom.M063
import Mathlib.Analysis.Calculus.Deriv.Mul

-- Source ActualACEraseAllGerm
section PhysicalPart1
namespace MultiplicationBudget.DropUnion
open Set Filter Topology
noncomputable section
set_option maxHeartbeats 900000

/-- All original A and C zeros, and only those, can be removed by finite
actual physical surgery. Every original B zero remains at the same point,
so its original cardinality is not altered by these removals. -/
theorem erase_all_actual_AC_germ {p:E32} (hp:0<p (Fin.last 32))
    (hi:AlgebraicIndependent ℚ p) (F:Finset FlatActualUnionPoint)
    (hsource:∀ R∈F,collarSection p R.val=0 ∧
      ∃ s:Rank32.Shape,∃ u:Fin 25→ℝ,normProj25 s u=R.val)
    (w w₀:FlatActualUnionPoint→E32) (hw:Continuous w)
    (hperp:∀ R,matVec33 R.val (w R)=0)
    (hD:∀ R,R.val∈Gr8Pi31→w R=e32)
    (hzero:∀ R,w R=0↔R∈F) (hgerm:∀ R,w R=0→w =ᶠ[𝓝 R] w₀) :
    ∃ w':FlatActualUnionPoint→E32,Continuous w' ∧
      (∀ R,matVec33 R.val (w' R)=0) ∧
      (∀ R,R.val∈Gr8Pi31→w' R=e32) ∧
      (∀ R,w' R=0↔R∈F ∧ R.val∈OmegaB) ∧ (∀ R,w' R=0→w' =ᶠ[𝓝 R] w₀) := by
  classical
  induction F using Finset.strongInductionOn generalizing w with
  | _ F ih =>
    by_cases hDone:∀ R∈F,R.val∈OmegaB
    · exact ⟨w,hw,hperp,hD,fun R=>(hzero R).trans
        ⟨fun hf=>⟨hf,hDone R hf⟩,And.left⟩,hgerm⟩
    · push Not at hDone
      obtain ⟨X,hXF,hXB⟩:=hDone
      obtain ⟨hXc,s,u,hu⟩:=hsource X hXF
      have hfix:matVec33 (normProj25 s u) p=p:=by
        rw [hu]
        exact ((collarSection_zero_iff hp (OmegaUnion_subset_Gr8 X.property)).1).mp hXc
      have hfin:({R:FlatActualUnionPoint|w R=0}:Set FlatActualUnionPoint).Finite:=
        F.finite_toSet.subset (fun R hz=>(hzero R).mp hz)
      have hXz:w X=0:=(hzero X).mpr hXF
      have hremove:∃ Y:FlatActualUnionPoint,w Y=0 ∧ Y.val∉OmegaB ∧
          ∃ w':FlatActualUnionPoint→E32,Continuous w' ∧
            (∀ R,matVec33 R.val (w' R)=0) ∧
            (∀ R,R.val∈Gr8Pi31→w' R=e32) ∧
            (∀ R,w' R=0↔w R=0 ∧ R≠Y) ∧ (∀ R,w' R=0→w' =ᶠ[𝓝 R] w₀):=by
        cases s with
        | square16 =>
          obtain ⟨Y,hY,_,hYB,w',h1,h2,h3,h4,h5⟩:=erase_one_actual_A_germ u hi hfix X hu.symm w w₀ hw hperp hD hfin hXz hgerm
          exact ⟨Y,hY,hYB,w',h1,h2,h3,h4,h5⟩
        | product20 =>
          exact (hXB (hu ▸ subset_closure (bNormProj_actual u))).elim
        | product24 =>
          obtain ⟨Y,hY,_,hYB,w',h1,h2,h3,h4,h5⟩:=erase_one_actual_C_germ u hi hfix X hu.symm w w₀ hw hperp hD hfin hXz hgerm
          exact ⟨Y,hY,hYB,w',h1,h2,h3,h4,h5⟩
      obtain ⟨Y,hY,hYnB,w',h1,h2,h3,h4,h5⟩:=hremove
      have hYF:Y∈F:=(hzero Y).mp hY
      have hz':∀ R,w' R=0↔R∈F.erase Y:=by
        intro R
        rw [h4,hzero,Finset.mem_erase,and_comm]
      have hsource':∀ R∈F.erase Y,collarSection p R.val=0 ∧
          ∃ s:Rank32.Shape,∃ u:Fin 25→ℝ,normProj25 s u=R.val:=
        fun R hR=>hsource R (Finset.mem_of_mem_erase hR)
      obtain ⟨w'',j1,j2,j3,j4,j5⟩:=ih (F.erase Y) (Finset.erase_ssubset hYF)
        hsource' w' h1 h2 h3 hz' h5
      refine ⟨w'',j1,j2,j3,?_,j5⟩
      intro R
      rw [j4,Finset.mem_erase]
      exact ⟨fun hh=>⟨hh.1.2,hh.2⟩,fun hh=>⟨⟨fun he=>hYnB (he ▸ hh.2),hh.1⟩,hh.2⟩⟩

#print axioms erase_all_actual_AC_germ
end
end MultiplicationBudget.DropUnion

end PhysicalPart1

-- Source ActualCollarACReduction
section PhysicalPart2
namespace MultiplicationBudget.DropUnion
open Set Filter Topology
noncomputable section
set_option maxHeartbeats 900000

/-- Original global collar on the actual compact union, after eliminating
ALL A/C zeros. Every remaining zero is an actual normalized original
B incident, still with the entire original collar germ and transverse
residual. No boundary, path or Euler-class assumptions remain here. -/
theorem actual_collar_reduce_to_B :
    ∃ (p:Point33) (w:FlatActualUnionPoint→E32),
      0<p (Fin.last 32) ∧ AlgebraicIndependent ℚ p ∧
      p∉closure (outputCone actualFrontierUnion) ∧ Continuous w ∧
      (∀ R,matVec33 R.val (w R)=0) ∧
      (∀ R,R.val∈Gr8Pi31→w R=e32) ∧
      ({R:FlatActualUnionPoint|w R=0}:Set FlatActualUnionPoint).Finite ∧
      (∀ R,w R=0↔collarSection p R.val=0 ∧ R.val∈OmegaB) ∧
      (∀ R,w R=0→w=ᶠ[𝓝 R] (fun S=>collarSection p S.val)) ∧
      ∀ R,w R=0→∃ u:GatePoint25,
        normProj25 .product20 u=R.val ∧
        AlgebraicIndependent ℚ u ∧ normResidual25 .product20 p u=0 ∧
        ∃ A:GatePoint25≃L[ℝ] (Nonpivot25 .product20→ℝ),
          HasStrictFDerivAt (normResidual25 .product20 p) A.toContinuousLinearMap u := by
  classical
  obtain ⟨p,hp,hi,ho,hF,hrep⟩:=actual_collar_generic_union
  let F:=hF.toFinset
  let w₀:FlatActualUnionPoint→E32:=fun R=>collarSection p R.val
  have hz:∀ R,w₀ R=0↔R∈F:=by
    intro R
    change collarSection p R.val=0↔R∈hF.toFinset
    rw [Set.Finite.mem_toFinset]
    rfl
  have hS:∀ R∈F,collarSection p R.val=0 ∧
      ∃ s:Rank32.Shape,∃ u:Fin 25→ℝ,normProj25 s u=R.val:=by
    intro R hR
    have he:collarSection p R.val=0:=(hz R).mpr hR
    obtain ⟨⟨s,u,hu,_,_,_⟩,_⟩:=hrep R he
    exact ⟨he,s,u,hu⟩
  obtain ⟨w,h1,h2,h3,h4,h5⟩:=erase_all_actual_AC_germ hp hi F hS
    w₀ w₀ ((continuous_collarSection p).comp continuous_subtypeVal)
    (fun R=>collarSection_perp p (OmegaUnion_subset_Gr8 R.property))
    (fun R hR=>collarSection_eq_e32_on_Gr8Pi31 p hR) hz
    (fun _ _=>Filter.EventuallyEq.rfl)
  have hW:∀ R,w R=0↔collarSection p R.val=0 ∧ R.val∈OmegaB:=by
    intro R
    exact (h4 R).trans (and_congr (hz R).symm Iff.rfl)
  refine ⟨p,w,hp,hi,ho,h1,h2,h3,
    F.finite_toSet.subset (fun R hR=>((h4 R).mp hR).1),hW,h5,?_⟩
  intro R hR
  obtain ⟨he,hB⟩:=(hW R).mp hR
  obtain ⟨⟨s,u,hu,hind,hres,A,hA⟩,_⟩:=hrep R he
  cases s with
  | square16 =>
    have hfix:matVec33 (normProj25 .square16 u) p=p:=by
      rw [hu]
      exact ((collarSection_zero_iff hp (OmegaUnion_subset_Gr8 R.property)).1).mp he
    exact ((actualA_generic_incident_exclusive u hi hfix).1 (hu.symm ▸ hB)).elim
  | product20 => exact ⟨u,hu,hind,hres,A,hA⟩
  | product24 => exact ((actualC_incident_exclusive u).2 (hu.symm ▸ hB)).elim

#print axioms actual_collar_reduce_to_B
end
end MultiplicationBudget.DropUnion

end PhysicalPart2

-- Source ActualBGlobalSection
section PhysicalPart3
namespace MultiplicationBudget.DropUnion
open Set Filter Topology
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 1000000

/-- Actual finite even original B zeros can all be erased one pair at a
time. Every intermediate section preserves the full original collar germ
at every remaining zero, so the next actual transverse proof is valid. -/
theorem erase_all_actual_B_even (p:Point33) (hp:0<p (Fin.last 32))
    (hi:AlgebraicIndependent ℚ p) (F:Finset FlatActualUnionPoint)
    (hev:Even F.card)
    (hrep:∀ R∈F,∃ u:GatePoint25,normProj25 .product20 u=R.val ∧ matVec33 R.val p=p)
    (w:FlatActualUnionPoint→E32) (hw:Continuous w)
    (hperp:∀ R,matVec33 R.val (w R)=0)
    (hD:∀ R,R.val∈Gr8Pi31→w R=e32)
    (hzero:∀ R,w R=0↔R∈F)
    (hgerm:∀ R∈F,w=ᶠ[𝓝 R] fun S=>collarSection p S.val):
    ∃ w':FlatActualUnionPoint→E32,Continuous w' ∧
      (∀ R,matVec33 R.val (w' R)=0) ∧
      (∀ R,R.val∈Gr8Pi31→w' R=e32) ∧ (∀ R,w' R≠0):=by
  classical
  induction F using Finset.strongInductionOn generalizing w with
  | _ F ih =>
    by_cases he:F=∅
    · refine ⟨w,hw,hperp,hD,fun R h=>?_⟩
      have hh: R∈F:=(hzero R).mp h
      rw [he] at hh
      exact Finset.notMem_empty R hh
    · have hFn:F.Nonempty:=Finset.ne_empty_iff_nonempty.mp he
      obtain ⟨X,hXF⟩:=hFn
      let G:=F.erase X
      have hGcard:G.card=F.card-1:=Finset.card_erase_of_mem hXF
      have hFpos:0<F.card:=Finset.card_pos.mpr ⟨X,hXF⟩
      have hFtwo:2≤F.card:=by obtain ⟨k,hk⟩:=hev;omega
      have hGn:G.Nonempty:=Finset.card_pos.mp (by omega)
      obtain ⟨Y,hYG⟩:=hGn
      have hY' := Finset.mem_erase.mp hYG
      let H:=G.erase Y
      have hHcard:H.card=F.card-2:=by rw [Finset.card_erase_of_mem hYG,hGcard];omega
      have hHsub:H⊆F:=(Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hHlt:H⊂F:=Finset.ssubset_iff_subset_ne.mpr ⟨hHsub,by intro heq;rw [heq] at hHcard;omega⟩
      have hHe:Even H.card:=by
        obtain ⟨k,hk⟩:=hev
        refine ⟨k-1,?_⟩
        omega
      have hXH:X∉(H:Set FlatActualUnionPoint):=by simp [H,G]
      have hYH:Y∉(H:Set FlatActualUnionPoint):=by simp [H]
      have heq (R:FlatActualUnionPoint):R∈F↔R∈(H:Set FlatActualUnionPoint)∨R=X∨R=Y:=by
        change R∈F↔R∈H∨R=X∨R=Y
        simp only [H,G,Finset.mem_erase]
        constructor
        · intro hR
          by_cases hRX:R=X
          · exact Or.inr (Or.inl hRX)
          · by_cases hRY:R=Y
            · exact Or.inr (Or.inr hRY)
            · exact Or.inl ⟨hRY,hRX,hR⟩
        · rintro (⟨_,_,hR⟩|rfl|rfl)
          · exact hR
          · exact hXF
          · exact hY'.2
      obtain ⟨u,hu,hx⟩:=hrep X hXF
      obtain ⟨v,hv,hy⟩:=hrep Y hY'.2
      obtain ⟨w',hw',hperp',hD',hzero',hgerm'⟩:=erase_actual_B_pair p hp hi (H:Set FlatActualUnionPoint)
        H.finite_toSet X Y hY'.1.symm hXH hYH u v hu hv w hw hperp hD
        (fun R=>(hzero R).trans (heq R)) (fun R h=>hgerm R ((heq R).mpr h)) hx hy
      exact ih H hHlt hHe (fun R h=>hrep R (hHsub h)) w' hw' hperp' hD' hzero' hgerm'

/-- The actual compact union admits the original nonvanishing perpendicular
section whenever the original generic complex B count is even. This is
the constructive relative Euler step: true finite pair deletion, not an
assumption that an abstract Euler class vanishes. -/
theorem actual_nonvanishing_section_if_B_even (hEven:Even OrderedB.N):
    ∃ w:FlatActualUnionPoint→E32,Continuous w ∧
      (∀ R,matVec33 R.val (w R)=0) ∧
      (∀ R,R.val∈Gr8Pi31→w R=e32) ∧ (∀ R,w R≠0) := by
  classical
  obtain ⟨p,w,hp,hi,_,hw,hperp,hD,hF,hzero,hgerm,hrep⟩:=actual_collar_reduce_to_B
  let F:=hF.toFinset
  have hFmem (R:FlatActualUnionPoint):R∈F↔w R=0:=by
    change R∈hF.toFinset↔_
    rw [Set.Finite.mem_toFinset];rfl
  have hfront:∀ P∈OmegaB,collarSection p P=0→P∈ActualSpacesB:=by
    intro P hP hz
    let R:FlatActualUnionPoint:=⟨P,Or.inl (Or.inr hP)⟩
    have hR:w R=0:=(hzero R).mpr ⟨hz,hP⟩
    obtain ⟨u,hu,_,_,_⟩:=hrep R hR
    change R.val∈ActualSpacesB
    rw [←hu]
    exact bNormProj_actual u
  have hParity:= (orderedB_actual_compact_parity hp hi hfront).mpr hEven
  let E: (F:Set FlatActualUnionPoint) ≃ {P:Mat33 // P∈OmegaB ∧ collarSection p P=0}:=
    { toFun:=fun R=>⟨R.val.val,⟨((hzero R.val).mp ((hFmem _).mp R.property)).2,
        ((hzero R.val).mp ((hFmem _).mp R.property)).1⟩⟩
      invFun:=fun P=>⟨⟨P.val,Or.inl (Or.inr P.property.1)⟩,
        (hFmem _).mpr ((hzero _).mpr ⟨P.property.2,P.property.1⟩)⟩
      left_inv:=by intro R;apply Subtype.ext;apply Subtype.ext;rfl
      right_inv:=by intro P;apply Subtype.ext;rfl }
  have hEvenF:Even F.card:=by
    rw [←Set.ncard_coe_finset,←Nat.card_coe_set_eq,Nat.card_congr E]
    exact hParity
  have hrepF:∀ R∈F,∃ u:GatePoint25,normProj25 .product20 u=R.val ∧ matVec33 R.val p=p:=by
    intro R hR
    have hw0: w R=0:=(hFmem _).mp hR
    obtain ⟨u,hu,_,_,_⟩:=hrep R hw0
    exact ⟨u,hu,((collarSection_zero_iff hp (OmegaUnion_subset_Gr8 R.property)).1).mp ((hzero R).mp hw0).1⟩
  exact erase_all_actual_B_even p hp hi F hEvenF hrepF w hw hperp hD
    (fun R=>(hFmem R).symm) (fun R hR=>hgerm R ((hFmem R).mp hR))

#print axioms erase_all_actual_B_even
#print axioms actual_nonvanishing_section_if_B_even
end
end MultiplicationBudget.DropUnion

end PhysicalPart3

-- Source ActualBEvenRetraction
section PhysicalPart4
namespace MultiplicationBudget.DropUnion
open Set Topology
noncomputable section
set_option maxHeartbeats 600000

/-- The actual conditional B-even relative section, normalized and
transported by the original shortest-rotation construction, gives both
the unframed and framed retractions on precisely the original Ω union.
The subsequent no-fill lemma is a separate original topology obligation. -/
theorem actual_grassmann_stiefel_retractions_if_B_even (hEven:Even OrderedB.N):
    (∃ u:Mat33→E32,ContinuousOn u OmegaUnion ∧
      (∀ P∈OmegaUnion,normSq33 (u P)=1) ∧
      (∀ P∈OmegaUnion,matVec33 P (u P)=0) ∧
      (∀ P∈OmegaUnion,P∈Gr8Pi31→u P=e32)) ∧
    (∃ Ψ:Mat33→Mat33,ContinuousOn Ψ OmegaUnion ∧
      (∀ P∈OmegaUnion,Ψ P∈Gr8Pi31) ∧
      (∀ P∈OmegaUnion,P∈Gr8Pi31→Ψ P=P)) ∧
    (let Ω_hat:={F:Fin 8→E32|IsFrame8 F∧projOfFrame F∈OmegaUnion}
      ∃ Φ:(Fin 8→E32)→(Fin 8→E32),ContinuousOn Φ Ω_hat ∧
        (∀ F∈Ω_hat,IsFrame8Pi31 (Φ F)) ∧
        (∀ F∈Ω_hat,(∀ i:Fin 8,inPi31 (F i))→Φ F=F)):=by
  classical
  obtain ⟨w,hw,hperp,hD,hnz⟩:=actual_nonvanishing_section_if_B_even hEven
  let W:Mat33→E32:=fun P=>if h:P∈OmegaUnion then w ⟨P,h⟩ else 0
  have hW (P:Mat33) (hP:P∈OmegaUnion):W P=w ⟨P,hP⟩:=by simp [W,hP]
  have hcont:ContinuousOn W OmegaUnion:=by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hw.congr (fun R=>(hW R.val R.property).symm)
  exact grassmann_and_stiefel_retraction_of_nonvanishing_perp_section OmegaUnion_subset_Gr8
    hcont (by intro P hP;rw [hW P hP];exact hperp ⟨P,hP⟩)
    (by intro P hP;rw [hW P hP];exact hnz ⟨P,hP⟩)
    (by intro P hP h;rw [hW P hP];exact hD ⟨P,hP⟩ h)

#print axioms actual_grassmann_stiefel_retractions_if_B_even
end
end MultiplicationBudget.DropUnion

end PhysicalPart4

-- Source ActualACPositiveMemFiber
section PhysicalPart5
namespace MultiplicationBudget.DropUnion
open Set Metric Topology Polynomial
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 1000000

/-- The original positive retained A polynomial guard is sufficient for
membership in the literal original fixed-mean positive fiber. No generic
polynomial or generic target hypothesis is imposed. -/
theorem aActualPositive_mem_fiber (u:Fin 25→ℝ)
    (hq:0<aActualNCoords u 0)
    (hRet:¬(aActualNCoords u 1=aActualNCoords u 0*aShiftOmega u ∧
      ∃ r:ℝ,eplusPoly (aActualNCoords u 2) (aActualNCoords u 3) (aActualNCoords u 4)=
      C (aActualNCoords u 0)*aShiftP u+C r*monicQuartic (aShiftA u) (aShiftB u))):
    normProj25 .square16 u∈aActualPositiveFiber u (aRawMean u):=by
  let z:=aRawDiffCoords u 1
  let x:=aActualNCoords u
  have hx:x=aCenteredLowCoords u (aEdgeNormCoeffs u z):=by
    have h:=aEdgeNorm_actual_coords u (aRawMean u) z
    change aActualNCoords (aEdgeNorm u (aRawMean u) (aRawDiffCoords u 1))=
      aCenteredLowCoords u (aEdgeNormCoeffs u z) at h
    rw [aRawEdgeNorm_plus] at h
    exact h
  have hqz:x 0=z.1:=congrFun hx 0
  have hq':0<z.1:=by rw [←hqz];exact hq
  refine ⟨z,⟨hq',?_⟩,aRawDiffProj u 1 (Or.inl rfl)⟩
  by_contra! h
  have hj:z.2.2.1=z.1*centeredAomega u:=sub_eq_zero.mp h.1
  have hJ:x 1-x 0*aShiftOmega u=0:=by
    rw [hx]
    simp [aCenteredLowCoords,aEdgeNormCoeffs,aShiftOmega]
    rw [hj]
    unfold centeredAomega
    ring
  have hS:x 3-x 0*aShiftPS u-(x 2-x 0*aShiftPQ u)*aShiftA u=0:=by
    rw [hx]
    simp [aCenteredLowCoords,aEdgeNormCoeffs,aShiftPS,aShiftPQ,aShiftA]
    rw [hj]
    unfold centeredAomega
    linear_combination h.2.1
  have hX:x 4-x 0*aShiftPX u-(x 2-x 0*aShiftPQ u)*aShiftB u=0:=by
    rw [hx]
    simp [aCenteredLowCoords,aEdgeNormCoeffs,aShiftPX,aShiftPQ,aShiftB]
    rw [hj]
    unfold centeredAomega
    linear_combination h.2.2+2*bCenter u*h.2.1
  have hg: (x 0,x 2,x 1,x 3,x 4)∈aEdgeRetainedPositive (aShiftA u) (aShiftB u)
      (aShiftOmega u) (aShiftPQ u) (aShiftPS u) (aShiftPX u):=
    (aEdgePositive_guard_exact _ _ _ _ _ _ _ _ _ _ _).mpr ⟨hq,hRet⟩
  rcases hg.2 with hJ'|hS'|hX'
  · exact hJ' hJ
  · exact hS' hS
  · exact hX' hX

/-- The original positive-H retained C polynomial guard similarly suffices
to enter its literal actual fixed prefix/mean/terminal-octic fiber. -/
theorem cActualPositive_mem_fiber (u:Fin 25→ℝ)
    (hj:0<cDiffJ u)
    (hg:cGuard1 (bCenteredPrefix u) (cDiffJ u) (cDiffS u-(bCenteredPrefix u).delta*cDiffQ u)≠0 ∨
      cGuard2 (bCenteredPrefix u) (cDiffJ u) (cDiffX u-(bCenteredPrefix u).eps*cDiffQ u)≠0):
    normProj25 .product24 u∈cTrueActualRetainedFiber u (cRawMean u) (cRawFinalB u):=by
  let z:=cTrueRawDiffCoords u 1
  have hz:z∈cEdgeRetained (bCenteredPrefix u):=by
    exact ⟨by simpa only [z,cTrueRawDiffCoords,one_mul] using hj,
      by simpa only [z,cTrueRawDiffCoords,one_mul] using hg⟩
  exact ⟨(z,cRawFinalA u),⟨hz,Set.mem_univ _⟩,cTrueRawDiffProj u 1 (Or.inl rfl)⟩

#print axioms aActualPositive_mem_fiber
#print axioms cActualPositive_mem_fiber
end
end MultiplicationBudget.DropUnion

end PhysicalPart5

-- Source ActualACRetainedChartedFreePath
section PhysicalPart6
namespace MultiplicationBudget.DropUnion
open Set Metric Topology Polynomial
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 900000

/-- Every original positive retained A point in the genuine open-guard
stratum (not merely a generic zero) has a charted path to a free half-face.
All hypotheses are the literal original finite and half-boundary guards. -/
theorem actualA_retained_charted_free_path (u:Fin 25→ℝ)
    (hD0:(bCenteredPrefix u).D0_drop≠0)
    (hχ:2*(bCenteredPrefix u).chi≠(bCenteredPrefix u).h*(bCenteredPrefix u).B)
    (hω:(bCenteredPrefix u).h+aShiftA u-(bCenteredPrefix u).d0≠0)
    (hD:(bCenteredPrefix u).D_guard (aShiftA u) (aShiftB u)≠0)
    (hq:0<aActualNCoords u 0)
    (hRet:¬(aActualNCoords u 1=aActualNCoords u 0*aShiftOmega u ∧
      ∃ r:ℝ,eplusPoly (aActualNCoords u 2) (aActualNCoords u 3) (aActualNCoords u 4)=
      C (aActualNCoords u 0)*aShiftP u+C r*monicQuartic (aShiftA u) (aShiftB u))):
    let v:=aRawMean u
    let e:=aHalfProj u v (aEdgeK u) 0
    let x0:=aHalfCoordCenter u v
    e∈OmegaA ∧ e∉Gr8Pi31 ∧ (pivotBlock8 (shapePiv8 .square16) e).det≠0 ∧
      JoinedIn (aActualChartedFiniteLocus∪{e}) (normProj25 .square16 u) e ∧
      ∃ r>0,∃ δ>0,
        let H:=closedBall x0 r∩{w|0≤w.2.2.2.2.1}
        OmegaUnion∩ball e δ=(aHalfForward '' H)∩ball e δ ∧
        Nonempty (H≃ₜ (aHalfForward '' H)):=by
  intro v e x0
  have hP:=aActualPositive_mem_fiber u hq hRet
  have hpath:=aPositivePathToFreeEdge u v hP
  have hs:aActualPositiveFiber u v⊆aActualChartedFiniteLocus:=aActualPositiveFiber_openCharts u v hω hD hD0
  exact ⟨aHalfProj_boundary_mem_OmegaA u v (aEdgeK u),aHalfProj_not_drop u v (aEdgeK u) 0,
    aHalfProj_pivot u v (aEdgeK u) 0,hpath.mono (union_subset_union hs Subset.rfl),
    actualA_union_free_half u v hω hD hD0 hχ⟩

/-- Every literal retained positive-H C point in the true original guarded
stratum reaches a free half-face through the corresponding actual charted locus. -/
theorem actualC_retained_charted_free_path (u:Fin 25→ℝ)
    (hD:(bCenteredPrefix u).D0_drop≠0)
    (hχ:2*(bCenteredPrefix u).chi≠(bCenteredPrefix u).h*(bCenteredPrefix u).B)
    (hK:K_drop (bCenteredPrefix u) (cHalfW u (cRawFinalB u))≠0)
    (hj:0<cDiffJ u)
    (hg:cGuard1 (bCenteredPrefix u) (cDiffJ u) (cDiffS u-(bCenteredPrefix u).delta*cDiffQ u)≠0 ∨
      cGuard2 (bCenteredPrefix u) (cDiffJ u) (cDiffX u-(bCenteredPrefix u).eps*cDiffQ u)≠0):
    let v:=cRawMean u
    let a:=cRawFinalA u
    let b:=cRawFinalB u
    let e:=cHalfProj u v cEdgeK a b 0
    let x0:=cHalfCoordCenter u v a b
    e∈OmegaC ∧ e∉Gr8Pi31 ∧ (pivotBlock8 (shapePiv8 .product24) e).det≠0 ∧
      JoinedIn (cActualChartedFiniteLocus∪{e}) (normProj25 .product24 u) e ∧
      ∃ r>0,∃ δ>0,
        let H:=closedBall x0 r∩{w|0≤w.2.2.2.1}
        OmegaUnion∩ball e δ=(cHalfForward '' H)∩ball e δ ∧
        Nonempty (H≃ₜ (cHalfForward '' H)):=by
  intro v a b e x0
  have hP:=cActualPositive_mem_fiber u hj hg
  obtain ⟨he,hDrop,hpath⟩:=cTrueActualPathToFreeEdge u v a b hP
  have hs:cTrueActualRetainedFiber u v b⊆cActualChartedFiniteLocus:=cTrueActualRetainedFiber_openCharts u v b hD hK
  exact ⟨he,hDrop,cHalfProj_pivot u v cEdgeK a b 0,hpath.mono (union_subset_union hs Subset.rfl),
    actualC_union_free_half u v a b hD hχ hK⟩

#print axioms actualA_retained_charted_free_path
#print axioms actualC_retained_charted_free_path
end
end MultiplicationBudget.DropUnion

end PhysicalPart6

-- Source ActualAZeroBranchChartedFreePath
section PhysicalPart7
namespace MultiplicationBudget.DropUnion
open Set Metric Topology Polynomial
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 900000

/-- The original q=0 A branch with nonzero j reaches the very same
actual free face through the positive finite charted locus. The initial
exceptional point is explicitly allowed, not falsely declared an
interior positive-q chart. No genericity assumption is made. -/
theorem actualA_zero_branch_charted_free_path (u:Fin 25→ℝ)
    (hD0:(bCenteredPrefix u).D0_drop≠0)
    (hχ:2*(bCenteredPrefix u).chi≠(bCenteredPrefix u).h*(bCenteredPrefix u).B)
    (hω:(bCenteredPrefix u).h+aShiftA u-(bCenteredPrefix u).d0≠0)
    (hD:(bCenteredPrefix u).D_guard (aShiftA u) (aShiftB u)≠0)
    (hq:aActualNCoords u 0=0) (hj:aActualNCoords u 1≠0):
    let v:=aRawMean u
    let P0:=normProj25 .square16 u
    let e:=aHalfProj u v (aEdgeK u) 0
    let x0:=aHalfCoordCenter u v
    e∈OmegaA ∧ e∉Gr8Pi31 ∧ (pivotBlock8 (shapePiv8 .square16) e).det≠0 ∧
      JoinedIn ((aActualChartedFiniteLocus∪{P0})∪{e}) P0 e ∧
      ∃ r>0,∃ δ>0,
        let H:=closedBall x0 r∩{w|0≤w.2.2.2.2.1}
        OmegaUnion∩ball e δ=(aHalfForward '' H)∩ball e δ ∧
        Nonempty (H≃ₜ (aHalfForward '' H)):=by
  intro v P0 e x0
  let z:=aRawDiffCoords u 1
  let x:=aActualNCoords u
  have hx:x=aCenteredLowCoords u (aEdgeNormCoeffs u z):=by
    have h:=aEdgeNorm_actual_coords u v z
    change aActualNCoords (aEdgeNorm u (aRawMean u) (aRawDiffCoords u 1))=
      aCenteredLowCoords u (aEdgeNormCoeffs u z) at h
    rw [aRawEdgeNorm_plus] at h
    exact h
  have hqz:z.1=0:=(congrFun hx 0).symm.trans hq
  have hjz:z.2.2.1≠0:=by
    have hjx:x 1=z.2.2.1:=by
      rw [hx]
      simp [aCenteredLowCoords,aEdgeNormCoeffs,hqz]
    rw [←hjx]
    exact hj
  let zt:=fun t:ℝ=>(t,z.2.1,z.2.2.1+t*centeredAomega u,z.2.2.2.1,z.2.2.2.2)
  have hzt:Continuous zt:=by unfold zt;fun_prop
  let F:=fun t:ℝ=>aEdgeProj u v (zt t)
  have hF:Continuous F:=(aEdgeProj_continuous u v).comp hzt
  have hF0:F 0=P0:=by
    have he:zt 0=z:=by
      simp [zt]
      exact Prod.ext hqz.symm rfl
    change aEdgeProj u v (zt 0)=P0
    rw [he]
    exact aRawDiffProj u 1 (Or.inl rfl)
  have hp(t:ℝ) (ht:0<t):F t∈aActualPositiveFiber u v:=by
    refine ⟨zt t,⟨ht,Or.inl ?_⟩,rfl⟩
    change z.2.2.1+t*centeredAomega u-t*centeredAomega u≠0
    simpa only [add_sub_cancel_right] using hjz
  have hsub:aActualPositiveFiber u v⊆aActualChartedFiniteLocus:=aActualPositiveFiber_openCharts u v hω hD hD0
  have hmap:F '' Set.Icc (0:ℝ) 1⊆aActualChartedFiniteLocus∪{P0}:=by
    rintro _ ⟨t,ht,rfl⟩
    rcases eq_or_lt_of_le ht.1 with he|he
    · subst t
      exact Or.inr (Set.mem_singleton_iff.mpr hF0)
    · exact Or.inl (hsub (hp t he))
  have hfirst:JoinedIn (aActualChartedFiniteLocus∪{P0}) P0 (F 1):=
    JoinedIn.ofLine hF.continuousOn hF0 rfl hmap
  have hs:=aPositivePathToFreeEdge u v (hp 1 (by norm_num))
  have hsecond:JoinedIn ((aActualChartedFiniteLocus∪{P0})∪{e}) (F 1) e:=
    hs.mono (union_subset_union (hsub.trans subset_union_left) Subset.rfl)
  exact ⟨aHalfProj_boundary_mem_OmegaA u v (aEdgeK u),aHalfProj_not_drop u v (aEdgeK u) 0,
    aHalfProj_pivot u v (aEdgeK u) 0,(hfirst.mono subset_union_left).trans hsecond,
    actualA_union_free_half u v hω hD hD0 hχ⟩

#print axioms actualA_zero_branch_charted_free_path
end
end MultiplicationBudget.DropUnion

end PhysicalPart7

-- Source ActualCBoundaryTransverseLiteral
section PhysicalPart8
namespace MultiplicationBudget.DropUnion
open Polynomial
noncomputable section

private lemma cBoundaryK_cap_top (p:PrefixParams) (k:Fin 3→ℝ):
    HasCap 8 (cChartK p k) ∧ (cChartK p k).coeff 8=k 0:=by
  have hE:eplusPoly (k 1) (k 2) 0∈EPlus_sub:=(mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  exact ⟨lowN_cap8 p (k 0) hE,lowN8 p (k 0) hE⟩

theorem cReducedSquare_coeff16_exact (p:PrefixParams) (k:Fin 3→ℝ) (τ:ℝ):
    (cReducedSquare p τ k).coeff 16=τ*(k 0)^2:=by
  obtain ⟨hK,h8⟩:=cBoundaryK_cap_top p k
  have hx:HasCap 9 (X*cChartK p k):=hasCap_mul hasCap_X hK
  have hsq:((cChartK p k)^2).coeff 16=(k 0)^2:=by
    rw [pow_two,show (16:ℕ)=8+8 by decide,coeff_top_mul hK hK,h8,pow_two]
  unfold cReducedSquare
  rw [coeff_add,coeff_C_mul,coeff_C_mul,hx 16 (by decide),hsq,mul_zero,zero_add]

theorem cReducedSquare_boundary_HX (p:PrefixParams) (k:Fin 3→ℝ):
    (cReducedSquare p 0 k).coeff 9=2*k 0:=by
  obtain ⟨hK,h8⟩:=cBoundaryK_cap_top p k
  have hx:(X*cChartK p k).coeff 9=k 0:=by
    rw [show (9:ℕ)=1+8 by decide,coeff_top_mul hasCap_X hK,coeff_X_one,one_mul,h8]
  unfold cReducedSquare
  rw [coeff_add,coeff_C_mul,coeff_C_mul,hx,zero_mul,add_zero]

/-- The printed H² transverse entry is literally the derivative of the
actual reduced-square coefficient of degree16, at the original half face.
Its value cannot vanish for the original positive K_H guard. -/
theorem cReducedSquare_boundary_transverse (p:PrefixParams) (k:Fin 3→ℝ) (hk:0<k 0):
    (cReducedSquare p 0 k).coeff 16=0 ∧
    (cReducedSquare p 0 k).coeff 9≠0 ∧
    HasDerivAt (fun τ:ℝ=>(cReducedSquare p τ k).coeff 16) ((k 0)^2) 0 ∧
    (k 0)^2≠0:=by
  have he:(fun τ:ℝ=>(cReducedSquare p τ k).coeff 16)=fun τ=>τ*(k 0)^2:=
    funext (cReducedSquare_coeff16_exact p k)
  refine ⟨by rw [cReducedSquare_coeff16_exact,zero_mul],?_,?_,pow_ne_zero 2 hk.ne'⟩
  · rw [cReducedSquare_boundary_HX]
    exact mul_ne_zero (by norm_num) hk.ne'
  · rw [he]
    simpa only [one_mul] using (hasDerivAt_id' (0:ℝ)).mul_const ((k 0)^2)

/-- The H² transverse coordinate really descends to the original square
quotient: any representative differing by the actual old space V_sub
has the same degree16 coordinate. -/
theorem cReducedSquare_quotient_coeff16 (p:PrefixParams) (k:Fin 3→ℝ) (τ:ℝ) (R:ℝ[X])
    (hR:R-cReducedSquare p τ k∈V_sub p):R.coeff 16=τ*(k 0)^2:=by
  have hzero: (R-cReducedSquare p τ k).coeff 16=0:=(mem_V_sub_props p hR).1 16 (by decide)
  rw [coeff_sub,cReducedSquare_coeff16_exact] at hzero
  exact sub_eq_zero.mp hzero

#print axioms cReducedSquare_boundary_transverse
#print axioms cReducedSquare_quotient_coeff16
end
end MultiplicationBudget.DropUnion

end PhysicalPart8
