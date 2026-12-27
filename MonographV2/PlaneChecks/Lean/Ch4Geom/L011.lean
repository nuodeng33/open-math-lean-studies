import Ch4Geom.M061
import Ch4Geom.M060
import Ch4Geom.L010
import Ch4Geom.L009
import Ch4Geom.M063

-- Source ActualAFiniteEdgeAssembly
section PhysicalPart1
namespace MultiplicationBudget.DropUnion
open Set Polynomial Filter Topology
open scoped Matrix
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 700000

lemma aFiniteEdge_prefix (u:Fin 25→ℝ) (v:Fin 5→ℝ) (z:AEdgeCoords):
    centeredPrefixOfNorm (aEdgeNorm u v z)=centeredPrefixOfNorm u:=by
  unfold centeredPrefixOfNorm centeredT8
  rfl

def aFiniteEdgeK (u:Fin 25→ℝ) (z:AEdgeCoords):Fin 5→ℝ:=
  fun i=>aEdgeNormCoeffs u z i-if i=0 then 1 else 0
lemma aFiniteEdgeK_coeff (u:Fin 25→ℝ) (z:AEdgeCoords):
    aNcoeff (aFiniteEdgeK u z) 1=aEdgeNormCoeffs u z:=by
  funext i
  unfold aNcoeff aFiniteEdgeK
  simp only [Real.sqrt_one,one_mul,inv_one]
  split <;> ring
lemma aFiniteEdge_eq_half (u:Fin 25→ℝ) (v:Fin 5→ℝ) (z:AEdgeCoords):
    aEdgeNorm u v z=aHalfNorm u v (aFiniteEdgeK u z) 1:=by
  unfold aEdgeNorm aHalfNorm
  dsimp only
  rw [aFiniteEdgeK_coeff]

lemma aFiniteEdge_fifth (u:Fin 25→ℝ) (v:Fin 5→ℝ) (z:AEdgeCoords):
    normPolyBasis25 .square16 (aEdgeNorm u v z) 6=normPolyBasis25 .square16 u 6:=by
  rw [aFiniteEdge_eq_half]
  exact aHalfNorm_first7 u v (aFiniteEdgeK u z) 1 6 (by decide)

lemma aFiniteEdge_terminal (u:Fin 25→ℝ) (v:Fin 5→ℝ) (z:AEdgeCoords):
    normPolyBasis25 .square16 (aEdgeNorm u v z) 7=
      (normPolyBasis25 .square16 u 6+aLowShift u (v+aEdgeNormCoeffs u z))*
      (normPolyBasis25 .square16 u 6+aLowShift u (v-aEdgeNormCoeffs u z)):=by
  rw [aFiniteEdge_eq_half,aHalfNorm_last,aFiniteEdgeK_coeff]

#print axioms aFiniteEdge_prefix
#print axioms aFiniteEdge_fifth
#print axioms aFiniteEdge_terminal
end
end MultiplicationBudget.DropUnion

end PhysicalPart1

-- Source ActualAFiniteEdgeTerminalSemantic
section PhysicalPart2
namespace MultiplicationBudget.DropUnion
open Set Polynomial Filter Topology
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 700000

/-- Original edge terminal expression compared in opaque polynomial
coordinates, avoiding normalization of the concrete 25-slot generating
program. The three equalities are actual slot identities. -/
theorem aFiniteEdge_terminal_semantic (u:Fin 25→ℝ) (v:Fin 5→ℝ) (z:AEdgeCoords)
    (M L N:ℝ[X]) (hM:normPolyBasis25 .square16 u 6=M)
    (hL:aLowShift u v=L) (hN:aLowShift u (aEdgeNormCoeffs u z)=N):
    normPolyBasis25 .square16 (aEdgeNorm u v z) 7=aTerminal M L N:=by
  rw [aFiniteEdge_terminal,aLowShift_add,aLowShift_sub,hM,hL,hN]
  unfold aTerminal
  ring

#print axioms aFiniteEdge_terminal_semantic
end
end MultiplicationBudget.DropUnion

end PhysicalPart2

-- Source ActualAFiniteRawForward
section PhysicalPart3
namespace MultiplicationBudget.DropUnion
open Set Polynomial Filter Topology
open scoped Matrix
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 1800000

abbrev AFiniteChartCoords := ℝ×(Fin 8→ℝ)×(Fin 6→ℝ)×(Fin 5→ℝ)×(Fin 5→ℝ)

/-- The original centered raw 25 slots. The last two operands have the
same mean and opposite exact finite differences. No X-coordinate
nonvanishing is required (unlike the escape half-chart). -/
def aFiniteRawLift (w:AFiniteChartCoords) : Fin 25→ℝ :=
  let u:=aChartLift w.2.1 w.2.2.1
  let m:=w.2.2.2.1
  let n:=w.2.2.2.2
  aEdgeNorm u (acChartLower5 u m) (n 0,n 2,n 1,n 3,n 4)

def aFiniteForward (w:AFiniteChartCoords):Mat33 :=
  affineSpaceProj (-w.1) (normProj25 .square16 (aFiniteRawLift w))

theorem aFiniteForward_actual (w:AFiniteChartCoords) : aFiniteForward w∈ActualSpacesA:=by
  unfold aFiniteForward
  exact affineSpaceProj_actual_A _ (aNormProj_actual _)

lemma aFiniteRawLift_centered (w:AFiniteChartCoords) : aFiniteRawLift w 0=0:=rfl

lemma aFiniteRawLift_prefix (w:AFiniteChartCoords) (hD:(prefixCoords w.2.1).D0_drop≠0):
    centeredPrefixOfNorm (aFiniteRawLift w)=prefixCoords w.2.1:=by
  unfold aFiniteRawLift
  rw [aFiniteEdge_prefix]
  exact aChartLift_prefix _ _ hD

lemma aFiniteRawLift_fifth (w:AFiniteChartCoords) (hD:(prefixCoords w.2.1).D0_drop≠0):
    normPolyBasis25 .square16 (aFiniteRawLift w) 6=aChartFifth w.2.1 w.2.2.1:=by
  unfold aFiniteRawLift
  rw [aFiniteEdge_fifth]
  exact aChartLift_fifth _ _ hD

lemma aFiniteRawLift_terminal (w:AFiniteChartCoords) (hD:(prefixCoords w.2.1).D0_drop≠0) :
    normPolyBasis25 .square16 (aFiniteRawLift w) 7=
      aTerminal (aChartFifth w.2.1 w.2.2.1) (aChartMean (prefixCoords w.2.1) w.2.2.2.1)
        (aChartMean (prefixCoords w.2.1) w.2.2.2.2):=by
  let u:=aChartLift w.2.1 w.2.2.1
  let m:=w.2.2.2.1
  let n:=w.2.2.2.2
  let v:=acChartLower5 u m
  let z:AEdgeCoords:=(n 0,n 2,n 1,n 3,n 4)
  let p:=prefixCoords w.2.1
  let M:=aChartFifth w.2.1 w.2.2.1
  let L:=aChartMean p m
  let N:=aChartMean p n
  have hp:=aChartLift_prefix w.2.1 w.2.2.1 hD
  have hM:normPolyBasis25 .square16 u 6=M:=aChartLift_fifth w.2.1 w.2.2.1 hD
  have hL:aLowShift u v=L:=by
    rw [acChartLower5_exactA u m (by rfl),hp]
  have hN:aLowShift u (aEdgeNormCoeffs u z)=N:=by
    rw [aEdgeNorm_low_identity u (by rfl) z,hp]
    rfl
  exact aFiniteEdge_terminal_semantic u v z M L N hM hL hN

/-- Original finite chart forward as the actual translated normalized
projector, with the same polynomial frame used by the inverse. -/
theorem aFiniteForward_frame (w:AFiniteChartCoords) (hD:(prefixCoords w.2.1).D0_drop≠0):
    aFiniteForward w=affineSpaceProj (-w.1) (acCenteredProj (prefixCoords w.2.1)
      (aChartFifth w.2.1 w.2.2.1)
      (aTerminal (aChartFifth w.2.1 w.2.2.1) (aChartMean (prefixCoords w.2.1) w.2.2.2.1)
        (aChartMean (prefixCoords w.2.1) w.2.2.2.2))) :=by
  let u:=aFiniteRawLift w
  let p:=prefixCoords w.2.1
  let M:=aChartFifth w.2.1 w.2.2.1
  let Y:=aTerminal M (aChartMean p w.2.2.2.1) (aChartMean p w.2.2.2.2)
  let P:=normProj25 .square16 u
  have hp:normPrefixPoly6 .square16 u=V_sub p:=by
    rw [centered_normPrefix_eq _ _ (aFiniteRawLift_centered w),aFiniteRawLift_prefix w hD]
  have hM:normPolyBasis25 .square16 u 6=M:=aFiniteRawLift_fifth w hD
  have hY:normPolyBasis25 .square16 u 7=Y:=aFiniteRawLift_terminal w hD
  have hLI:LinearIndependent ℝ (acCenteredFrame p M Y):=
    acCenteredFrame_independent _ _ _ hD (by decide :12<16) (by decide)
      (aChartFifth_top _ _).1 (aChartFifth_top _ _).2 (by rw [←hY];exact (normPolyBasis25_triangular .square16 u 7).2)
  have hlow:Submodule.map polyToE32 (V_sub p)≤subspaceOfProj P:=by
    rw [←hp,normPrefixPoly6_eq_span,Submodule.map_span,←Set.range_comp]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    simp only [Function.comp_apply,normBasis6_agrees]
    exact (mem_subspaceOfProj_iff P
      (polyToE32 (normPolyBasis25 .square16 u (Fin.castLE (by decide) i)))).mpr
        ((normProj25_frame_fixes .square16 u).2 (Fin.castLE (by decide) i))
  have hfix:∀ i,matVec33 P (acCenteredFrame p M Y i)=acCenteredFrame p M Y i:=by
    intro i;rw [←mem_subspaceOfProj_iff]
    fin_cases i
    · exact hlow (Submodule.mem_map_of_mem (Submodule.subset_span ⟨0,rfl⟩))
    · exact hlow (Submodule.mem_map_of_mem (Submodule.subset_span ⟨1,rfl⟩))
    · exact hlow (Submodule.mem_map_of_mem (Submodule.subset_span ⟨2,rfl⟩))
    · exact hlow (Submodule.mem_map_of_mem (Submodule.subset_span ⟨3,rfl⟩))
    · exact hlow (Submodule.mem_map_of_mem (Submodule.subset_span ⟨4,rfl⟩))
    · exact hlow (Submodule.mem_map_of_mem (Submodule.subset_span ⟨5,rfl⟩))
    · change polyToE32 M∈subspaceOfProj P
      rw [←hM,mem_subspaceOfProj_iff]
      exact (normProj25_frame_fixes .square16 u).2 6
    · change polyToE32 Y∈subspaceOfProj P
      rw [←hY,mem_subspaceOfProj_iff]
      exact (normProj25_frame_fixes .square16 u).2 7
  have he:P=acCenteredProj p M Y:=(eq_projOfFrame_gramSchmidt8_of_fixes (normProj25_frame_fixes .square16 u).1 hLI hfix).2
  change affineSpaceProj (-w.1) P=affineSpaceProj (-w.1) (acCenteredProj p M Y)
  rw [he]

#print axioms aFiniteForward_actual
#print axioms aFiniteRawLift_terminal
#print axioms aFiniteForward_frame
end
end MultiplicationBudget.DropUnion

end PhysicalPart3

-- Source ActualAFiniteProjectorCompose
section PhysicalPart4
namespace MultiplicationBudget.DropUnion
open Set Polynomial Filter Topology
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 1600000

theorem aFiniteProjectorRead_of_data (P:Mat33) (x:Fin 5→ℝ) (p:PrefixParams) (f:Fin 6→ℝ)
    (hd:(pivotBlock8 (shapePiv8 .square16) P).det≠0)
    (hp:prefixCoords (aFiniteProjectorInput P).1=p)
    (hf:(aFiniteProjectorInput P).2.1=f)
    (hω:p.h+f 0-p.d0≠0) (hD:p.D_guard (f 0) (f 1)≠0)
    (hD0:p.D0_drop≠0) (hr:aFiniteProjectorNRead P=x) (hq:0<x 0)
    (hRet:¬(x 1=x 0*f 2 ∧ ∃ r:ℝ,eplusPoly (x 2) (x 3) (x 4)=
      C (x 0)*eplusPoly (f 3) (f 4) (f 5)+C r*monicQuartic (f 0) (f 1))) :
    ContinuousAt aFiniteProjectorNRead P:=by
  let w:=aFiniteProjectorInput P
  obtain ⟨hωw,hDw,hD0w⟩:=aFiniteVConditions_of_data w p f hp hf hω hD hD0
  have hInput:ContinuousAt aFiniteProjectorInput P:=
    aFiniteProjectorInput_contAt P hd hωw hDw hD0w
  have hV:ContinuousAt aFiniteVRead w:=aFiniteVRead_of_data w x p f hp hf hω hD hD0 hr hq hRet
  change ContinuousAt (aFiniteVRead ∘ aFiniteProjectorInput) P
  exact ContinuousAt.comp (f:=aFiniteProjectorInput) (g:=aFiniteVRead) hV hInput

#print axioms aFiniteProjectorRead_of_data
end
end MultiplicationBudget.DropUnion

end PhysicalPart4

-- Source ActualAFiniteNContinuous
section PhysicalPart5
namespace MultiplicationBudget.DropUnion
open Set Polynomial Filter Topology
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 700000

theorem aFiniteProjectorNRead_contAt (u:Fin 25→ℝ)
    (hω:(bCenteredPrefix u).h+aShiftA u-(bCenteredPrefix u).d0≠0)
    (hD:(bCenteredPrefix u).D_guard (aShiftA u) (aShiftB u)≠0)
    (hD0:(bCenteredPrefix u).D0_drop≠0) (hq:0<aActualNCoords u 0)
    (hRet:¬(aActualNCoords u 1=aActualNCoords u 0*aShiftOmega u ∧
      ∃ r:ℝ,eplusPoly (aActualNCoords u 2) (aActualNCoords u 3) (aActualNCoords u 4)=
      C (aActualNCoords u 0)*aShiftP u+C r*monicQuartic (aShiftA u) (aShiftB u))) :
    ContinuousAt aFiniteProjectorNRead (normProj25 .square16 u) :=by
  exact aFiniteProjectorRead_of_data (normProj25 .square16 u) (aActualNCoords u)
    (bCenteredPrefix u) ![aShiftA u,aShiftB u,aShiftOmega u,aShiftPQ u,aShiftPS u,aShiftPX u]
    (actual_norm_pivot_det .square16 u) (acCanonicalPrefix_actual .square16 u)
    (aProjectorFifth_actual u hω hD) hω hD hD0 (aFiniteProjectorNRead_exact u hω hD hD0 hq hRet) hq hRet

#print axioms aFiniteProjectorNRead_contAt
end
end MultiplicationBudget.DropUnion

end PhysicalPart5

-- Source ActualAFiniteChartRecovery
section PhysicalPart6
namespace MultiplicationBudget.DropUnion
open Set Polynomial Filter Topology
open scoped Matrix
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 1600000

/-- Original full 25 real coordinates of the actual finite retained A
projector (free center, common prefix, fifth parameters, mean and the
positive terminal difference). -/
def aFiniteChartRead (P:Mat33):AFiniteChartCoords :=
  (acProjectorCenter .square16 P,acProjectorPrefixCoords .square16 P,
    aProjectorFifthRead P,aProjectorMeanRead P,aFiniteProjectorNRead P)

theorem aFiniteChartRead_contAt (u:Fin 25→ℝ)
    (hω:(bCenteredPrefix u).h+aShiftA u-(bCenteredPrefix u).d0≠0)
    (hD:(bCenteredPrefix u).D_guard (aShiftA u) (aShiftB u)≠0)
    (hD0:(bCenteredPrefix u).D0_drop≠0) (hq:0<aActualNCoords u 0)
    (hRet:¬(aActualNCoords u 1=aActualNCoords u 0*aShiftOmega u ∧
      ∃ r:ℝ,eplusPoly (aActualNCoords u 2) (aActualNCoords u 3) (aActualNCoords u 4)=
      C (aActualNCoords u 0)*aShiftP u+C r*monicQuartic (aShiftA u) (aShiftB u))) :
    ContinuousAt aFiniteChartRead (normProj25 .square16 u):=by
  let P:=normProj25 .square16 u
  have hd:=actual_norm_pivot_det .square16 u
  have hp:=acCanonicalPrefix_actual .square16 u
  have hf:=aProjectorFifth_actual u hω hD
  have hω':(prefixCoords (acProjectorPrefixCoords .square16 P)).h+aProjectorFifthRead P 0-
      (prefixCoords (acProjectorPrefixCoords .square16 P)).d0≠0:=by unfold P;rw [hp,hf];exact hω
  have hD':(prefixCoords (acProjectorPrefixCoords .square16 P)).D_guard (aProjectorFifthRead P 0) (aProjectorFifthRead P 1)≠0:=by
    unfold P;rw [hp,hf];exact hD
  have hD0':(prefixCoords (acProjectorPrefixCoords .square16 P)).D0_drop≠0:=by unfold P;rw [hp];exact hD0
  have hg:=aProjectorRead_guards P ⟨hω',hD'⟩
  exact (acProjectorCenter_continuousAt .square16 hd).prodMk
    ((acProjectorPrefixCoords_continuousAt .square16 hd).prodMk
      ((aProjectorFifthRead_contAt hd hg.1 hg.2).prodMk
        ((aProjectorMeanRead_contAt hd hω' hD' hD0').prodMk
          (aFiniteProjectorNRead_contAt u hω hD hD0 hq hRet))))

/-- The full finite readout / forward composite is the actual normalized
projector, not merely an equal residual in a chosen quotient. This is
the right inverse needed for the compact-closure no-escape consumer. -/
theorem aFiniteForward_recovers_actual (u:Fin 25→ℝ)
    (hω:(bCenteredPrefix u).h+aShiftA u-(bCenteredPrefix u).d0≠0)
    (hD:(bCenteredPrefix u).D_guard (aShiftA u) (aShiftB u)≠0)
    (hD0:(bCenteredPrefix u).D0_drop≠0) (hq:0<aActualNCoords u 0)
    (hRet:¬(aActualNCoords u 1=aActualNCoords u 0*aShiftOmega u ∧
      ∃ r:ℝ,eplusPoly (aActualNCoords u 2) (aActualNCoords u 3) (aActualNCoords u 4)=
      C (aActualNCoords u 0)*aShiftP u+C r*monicQuartic (aShiftA u) (aShiftB u))) :
    aFiniteForward (aFiniteChartRead (normProj25 .square16 u))=normProj25 .square16 u:=by
  let P:=normProj25 .square16 u
  let w:=aFiniteChartRead P
  let p:=bCenteredPrefix u
  let z:=acProjectorPrefixCoords .square16 P
  let f:=aProjectorFifthRead P
  let v:=aProjectorMeanRead P
  let x:=aFiniteProjectorNRead P
  let M:=M_A_poly p (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u)
  let Y:=aTerminal M (aChartMean p v) (aChartMean p x)
  let W:=Submodule.map (bShiftLin (bCenter u)) (Submodule.span ℝ (range (normPolyBasis25 .square16 u)))
  have hp:prefixCoords z=p:=acCanonicalPrefix_actual .square16 u
  have hf:=aProjectorFifth_actual u hω hD
  have hM:aChartFifth z f=M:=by
    unfold aChartFifth aFifthParamsPoly z f P M
    rw [hf,acCanonicalPrefix_actual]
    rfl
  have hx:x=aActualNCoords u:=aFiniteProjectorNRead_exact u hω hD hD0 hq hRet
  have hN:aChartMean p x=aActualDifference u:=by
    rw [hx];exact aActualNCoords_exact u
  have hwD:(prefixCoords w.2.1).D0_drop≠0:=by
    change (prefixCoords z).D0_drop≠0
    rw [hp];exact hD0
  have hYtop:Y.coeff 32=1:=by
    have hh: normPolyBasis25 .square16 (aFiniteRawLift w) 7=
        aTerminal (aChartFifth z f) (aChartMean (prefixCoords z) v) (aChartMean (prefixCoords z) x):=
      aFiniteRawLift_terminal w hwD
    rw [hp,hM] at hh
    rw [←show normPolyBasis25 .square16 (aFiniteRawLift w) 7=Y from hh]
    exact (normPolyBasis25_triangular .square16 (aFiniteRawLift w) 7).2
  have hcenter:=acProjectorCenter_cross .square16 _ u
    (acCanonical_cross_lower_diff .square16 .square16 u (actual_norm_pivot_det .square16 u))
  have hP:P∈Gr8:=(normProj25_frame_fixes .square16 u).1
  have hS:subspaceOfProj (affineSpaceProj (bCenter u) P)=Submodule.map polyToE32 W:=affine_normProj_span _ _ _
  have hV:V_sub p≤W:=actual_shifted_V_subset .square16 u
  have hm:M∈W:=actual_shifted_M_memA u
  have hOld:aOld p (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u)≤W:=sup_le hV
    (Submodule.span_le.mpr fun _ h=>by rw [Set.mem_singleton_iff] at h;rwa [h])
  have hdiff:(vecPoly32 (acCanonicalBasis .square16 P 7)).comp (X+C (bCenter u))-Y∈W:=by
    unfold Y
    rw [hN]
    exact hOld (aActualMean_repr u hω hD hD0)
  have hactual:=actual_shifted_canonical_member .square16 u 7
  rw [hS] at hactual
  have hYmem:polyToE32 Y∈Submodule.map polyToE32 W:=by
    have hh:=Submodule.sub_mem _ hactual (Submodule.mem_map_of_mem hdiff)
    rw [map_sub,sub_sub_cancel] at hh
    exact hh
  have hG:LinearIndependent ℝ (acCenteredFrame p M Y):=by
    rw [←hM]
    exact acCenteredFrame_independent _ _ _ hD0 (by decide :12<16) (by decide)
      (aChartFifth_top z f).1 (aChartFifth_top z f).2 hYtop
  have hFix:∀ i,matVec33 (affineSpaceProj (bCenter u) P) (acCenteredFrame p M Y i)=acCenteredFrame p M Y i:=by
    intro i;rw [←mem_subspaceOfProj_iff,hS]
    fin_cases i
    · exact Submodule.mem_map_of_mem (hV (Submodule.subset_span ⟨0,rfl⟩))
    · exact Submodule.mem_map_of_mem (hV (Submodule.subset_span ⟨1,rfl⟩))
    · exact Submodule.mem_map_of_mem (hV (Submodule.subset_span ⟨2,rfl⟩))
    · exact Submodule.mem_map_of_mem (hV (Submodule.subset_span ⟨3,rfl⟩))
    · exact Submodule.mem_map_of_mem (hV (Submodule.subset_span ⟨4,rfl⟩))
    · exact Submodule.mem_map_of_mem (hV (Submodule.subset_span ⟨5,rfl⟩))
    · exact Submodule.mem_map_of_mem hm
    · exact hYmem
  have hcentered:affineSpaceProj (bCenter u) P=acCenteredProj p M Y:=
    (eq_projOfFrame_gramSchmidt8_of_fixes (affineSpaceProj_Gr8 _ hP) hG hFix).2
  change aFiniteForward w=P
  rw [aFiniteForward_frame w hwD]
  change affineSpaceProj (-acProjectorCenter .square16 P)
    (acCenteredProj (prefixCoords z) (aChartFifth z f)
      (aTerminal (aChartFifth z f) (aChartMean (prefixCoords z) v) (aChartMean (prefixCoords z) x)))=P
  rw [hp,hM,hcenter]
  change affineSpaceProj (-bCenter u) (acCenteredProj p M Y)=P
  rw [←hcentered,affineSpaceProj_inverse _ hP]

#print axioms aFiniteChartRead_contAt
#print axioms aFiniteForward_recovers_actual
end
end MultiplicationBudget.DropUnion

end PhysicalPart6

-- Source ActualAFiniteForwardInjective
section PhysicalPart7
namespace MultiplicationBudget.DropUnion
open Set Polynomial
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 1000000

/-- All original regular finite A guards in genuine 25-dimensional
coordinates, with the positive difference branch. -/
def aFiniteChartGuard (w:AFiniteChartCoords):Prop:=
  let p:=prefixCoords w.2.1
  let f:=w.2.2.1
  let n:=w.2.2.2.2
  p.D0_drop≠0 ∧ p.h+f 0-p.d0≠0 ∧ p.D_guard (f 0) (f 1)≠0 ∧
    0<n 0 ∧ ¬(n 1=n 0*f 2 ∧ ∃ r:ℝ,eplusPoly (n 2) (n 3) (n 4)=
      C (n 0)*eplusPoly (f 3) (f 4) (f 5)+C r*monicQuartic (f 0) (f 1))

/-- True full finite A injectivity by original centered flags, exact mean
inverse and the exact positive finite square inverse. -/
theorem aFiniteForward_injOn : Set.InjOn aFiniteForward {w|aFiniteChartGuard w}:=by
  rintro ⟨t,z,f,m,n⟩ h ⟨t',z',f',m',n'⟩ h' he
  dsimp only [aFiniteChartGuard] at h h'
  let p:=prefixCoords z
  let q:=prefixCoords z'
  let M:=aChartFifth z f
  let M':=aChartFifth z' f'
  let Y:=aTerminal M (aChartMean p m) (aChartMean p n)
  let Y':=aTerminal M' (aChartMean q m') (aChartMean q n')
  have hYraw:normPolyBasis25 .square16 (aFiniteRawLift (t,z,f,m,n)) 7=Y:=
    aFiniteRawLift_terminal (t,z,f,m,n) h.1
  have hYraw':normPolyBasis25 .square16 (aFiniteRawLift (t',z',f',m',n')) 7=Y':=
    aFiniteRawLift_terminal (t',z',f',m',n') h'.1
  have hY0:HasCap 32 Y:=hYraw ▸ (normPolyBasis25_triangular .square16 (aFiniteRawLift (t,z,f,m,n)) 7).1
  have hY1:Y.coeff 32=1:=hYraw ▸ (normPolyBasis25_triangular .square16 (aFiniteRawLift (t,z,f,m,n)) 7).2
  have hY'0:HasCap 32 Y':=hYraw' ▸ (normPolyBasis25_triangular .square16 (aFiniteRawLift (t',z',f',m',n')) 7).1
  have hY'1:Y'.coeff 32=1:=hYraw' ▸ (normPolyBasis25_triangular .square16 (aFiniteRawLift (t',z',f',m',n')) 7).2
  have he':affineSpaceProj (-t) (acCenteredProj p M Y)=affineSpaceProj (-t') (acCenteredProj q M' Y'):=by
    rw [←aFiniteForward_frame (t,z,f,m,n) h.1,←aFiniteForward_frame (t',z',f',m',n') h'.1]
    exact he
  obtain ⟨ht,hp,hM,hY⟩:=acCenteredFlags_equal .square16 t t' p q M M' Y Y'
    h.1 h'.1 (by decide) (by decide) (aChartFifth_top z f).1 (aChartFifth_top z f).2
    (aChartFifth_top z' f').1 (aChartFifth_top z' f').2 hY0 hY1 hY'0 hY'1 he'
  have hz:z=z':=prefixCoords_injective hp
  subst t';subst z'
  have hf0:M-M_A_poly p (f 0) (f 1) (f 2) (eplusPoly (f 3) (f 4) (f 5))∈V_sub p:=by
    change M-M∈V_sub p
    rw [sub_self];exact Submodule.zero_mem _
  have hf1:M-M_A_poly p (f' 0) (f' 1) (f' 2) (eplusPoly (f' 3) (f' 4) (f' 5))∈V_sub p:=hM
  obtain ⟨ha,hb,hω,hE⟩:=aFifth_inverse_exact p (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) hf0 h.2.1 h.2.2.1
  obtain ⟨ha',hb',hω',hE'⟩:=aFifth_inverse_exact p (f' 0) (f' 1) (f' 2) (f' 3) (f' 4) (f' 5) hf1 h'.2.1 h'.2.2.1
  have hEeq:=hE.symm.trans hE'
  have hf:f=f':=by
    funext i
    fin_cases i
    · exact ha.symm.trans ha'
    · exact hb.symm.trans hb'
    · exact hω.symm.trans hω'
    · exact congrFun hEeq 0
    · exact congrFun hEeq 1
    · exact congrFun hEeq 2
  subst f'
  have hP:eplusPoly (f 3) (f 4) (f 5)∈EPlus_sub:=(mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  have hN:aChartMean p n∈VPlus_sub p:=aChartMean_mem p n
  have hN':aChartMean p n'∈VPlus_sub p:=aChartMean_mem p n'
  have hY0eq:Y-aTerminal M (aChartMean p m) (aChartMean p n)∈aOld p (f 0) (f 1) (f 2)
      (eplusPoly (f 3) (f 4) (f 5)):=by
    change Y-Y∈_
    rw [sub_self];exact Submodule.zero_mem _
  have hm:=aTerminalMeanRead_exact p (f 0) (f 1) (f 2) hP h.2.1 h.2.2.1 h.1 m hN hY0eq
  have hm':=aTerminalMeanRead_exact p (f 0) (f 1) (f 2) hP h.2.1 h.2.2.1 h.1 m' hN' hY
  have hmm:m=m':=hm.symm.trans hm'
  clear hm hm'
  subst m'
  let R:ℝ[X]:=(aChartMean p n)^2
  have hR0:(aChartMean p n)^2-R∈aOld p (f 0) (f 1) (f 2) (eplusPoly (f 3) (f 4) (f 5)):=by
    change R-R∈_
    rw [sub_self];exact Submodule.zero_mem _
  have hR1:(aChartMean p n')^2-R∈aOld p (f 0) (f 1) (f 2) (eplusPoly (f 3) (f 4) (f 5)):=by
    have heq:(aChartMean p n')^2-R=Y-Y':=by
      change (aChartMean p n')^2-(aChartMean p n)^2=
        aTerminal M (aChartMean p m) (aChartMean p n)-
          aTerminal M (aChartMean p m) (aChartMean p n')
      unfold aTerminal
      ring
    rw [heq]
    change Y-Y'∈V_sub p⊔Submodule.span ℝ ({M}:Set ℝ[X])
    exact hY
  have hr:=aFiniteNRead_exact p (f 0) (f 1) (f 2) (n 0) (n 1) (n 2) (n 3) (n 4)
    (f 3) (f 4) (f 5) h.2.1 h.2.2.1 h.1 h.2.2.2.1 h.2.2.2.2 hR0
  have hr':=aFiniteNRead_exact p (f 0) (f 1) (f 2) (n' 0) (n' 1) (n' 2) (n' 3) (n' 4)
    (f 3) (f 4) (f 5) h.2.1 h.2.2.1 h.1 h'.2.2.2.1 h'.2.2.2.2 hR1
  have hn:n=n':=by
    have hh:=hr.symm.trans hr'
    funext i
    fin_cases i
    · change n 0=n' 0;exact congrFun hh 0
    · change n 1=n' 1;exact congrFun hh 1
    · change n 2=n' 2;exact congrFun hh 2
    · change n 3=n' 3;exact congrFun hh 3
    · change n 4=n' 4;exact congrFun hh 4
  subst n'
  rfl

#print axioms aFiniteForward_injOn
end
end MultiplicationBudget.DropUnion

end PhysicalPart7

-- Source ActualAFiniteReadDomainGuard
section PhysicalPart8
namespace MultiplicationBudget.DropUnion
open Set Polynomial Filter Topology
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 900000

theorem aFiniteChartRead_guard_actual (u:Fin 25→ℝ)
    (hω:(bCenteredPrefix u).h+aShiftA u-(bCenteredPrefix u).d0≠0)
    (hD:(bCenteredPrefix u).D_guard (aShiftA u) (aShiftB u)≠0)
    (hD0:(bCenteredPrefix u).D0_drop≠0) (hq:0<aActualNCoords u 0)
    (hRet:¬(aActualNCoords u 1=aActualNCoords u 0*aShiftOmega u ∧
      ∃ r:ℝ,eplusPoly (aActualNCoords u 2) (aActualNCoords u 3) (aActualNCoords u 4)=
      C (aActualNCoords u 0)*aShiftP u+C r*monicQuartic (aShiftA u) (aShiftB u))):
    aFiniteChartGuard (aFiniteChartRead (normProj25 .square16 u)):=by
  unfold aFiniteChartGuard aFiniteChartRead
  dsimp only
  rw [acCanonicalPrefix_actual .square16 u,aProjectorFifth_actual u hω hD,
    aFiniteProjectorNRead_exact u hω hD hD0 hq hRet]
  exact ⟨hD0,hω,hD,hq,hRet⟩

#print axioms aFiniteChartRead_guard_actual
end
end MultiplicationBudget.DropUnion

end PhysicalPart8

-- Source ActualAFiniteDomainOpen
section PhysicalPart9
namespace MultiplicationBudget.DropUnion
open Set Polynomial Filter Topology
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 700000

def aFiniteChartDen (f:Fin 6→ℝ) (n:Fin 5→ℝ):ℝ:=
  (n 1-n 0*f 2)^2+
  (n 3-n 2*f 0-n 0*f 4+f 0*n 0*f 3)^2+
  (n 4-n 2*f 1-n 0*f 5+f 1*n 0*f 3)^2

theorem aFiniteChart_noncollision_iff (f:Fin 6→ℝ) (n:Fin 5→ℝ):
    (¬(n 1=n 0*f 2 ∧ ∃ r:ℝ,eplusPoly (n 2) (n 3) (n 4)=
      C (n 0)*eplusPoly (f 3) (f 4) (f 5)+C r*monicQuartic (f 0) (f 1)))↔0<aFiniteChartDen f n:=by
  constructor
  · intro h
    exact (aFinite_k_readout (f 0) (f 1) (f 2) (n 0) (n 1) (n 2) (n 3) (n 4)
      (f 3) (f 4) (f 5) h).1
  · intro h
    rintro ⟨hj,r,he⟩
    have h4:=congrArg (fun P:ℝ[X]=>P.coeff 4) he
    have h2:=congrArg (fun P:ℝ[X]=>P.coeff 2) he
    have h1:=congrArg (fun P:ℝ[X]=>P.coeff 1) he
    simp only [eplusPoly,monicQuartic,Q_poly,S_poly,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X] at h4 h2 h1
    norm_num at h4 h2 h1
    have hα:n 1-n 0*f 2=0:=sub_eq_zero.mpr hj
    have hr:r=n 2-n 0*f 3:=by linarith
    rw [hr] at h2 h1
    have hβ:n 3-n 2*f 0-n 0*f 4+f 0*n 0*f 3=0:=by nlinarith [h2]
    have hγ:n 4-n 2*f 1-n 0*f 5+f 1*n 0*f 3=0:=by nlinarith [h1]
    unfold aFiniteChartDen at h
    rw [hα,hβ,hγ] at h
    norm_num at h

theorem aFiniteChartGuard_open : IsOpen {w:AFiniteChartCoords|aFiniteChartGuard w}:=by
  apply isOpen_iff_mem_nhds.mpr
  intro w hw
  obtain ⟨hD,hω,hDf,hq,hret⟩:=hw
  have cD:Continuous (fun t:AFiniteChartCoords=>(prefixCoords t.2.1).D0_drop):=by
    unfold PrefixParams.D0_drop PrefixParams.D_guard PrefixParams.delta PrefixParams.eps prefixCoords
    dsimp only
    fun_prop
  have cω:Continuous (fun t:AFiniteChartCoords=>(prefixCoords t.2.1).h+t.2.2.1 0-(prefixCoords t.2.1).d0):=by
    unfold prefixCoords
    dsimp only
    fun_prop
  have cDf:Continuous (fun t:AFiniteChartCoords=>(prefixCoords t.2.1).D_guard (t.2.2.1 0) (t.2.2.1 1)):=by
    unfold PrefixParams.D_guard prefixCoords
    dsimp only
    fun_prop
  have cq:Continuous (fun t:AFiniteChartCoords=>t.2.2.2.2 0):=by fun_prop
  have cden:Continuous (fun t:AFiniteChartCoords=>aFiniteChartDen t.2.2.1 t.2.2.2.2):=by
    unfold aFiniteChartDen
    fun_prop
  have hd:(0:ℝ)<aFiniteChartDen w.2.2.1 w.2.2.2.2:=(aFiniteChart_noncollision_iff _ _).mp hret
  filter_upwards [cD.continuousAt.eventually_ne hD,cω.continuousAt.eventually_ne hω,
    cDf.continuousAt.eventually_ne hDf,continuousAt_const.eventually_lt cq.continuousAt hq,
    continuousAt_const.eventually_lt cden.continuousAt hd] with t htD htω htDf htq htden
  exact ⟨htD,htω,htDf,htq,(aFiniteChart_noncollision_iff _ _).mpr htden⟩

#print axioms aFiniteChartGuard_open
end
end MultiplicationBudget.DropUnion

end PhysicalPart9
