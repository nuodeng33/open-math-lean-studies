module
public import Ch4Geom.M049
public import DropUnion.CTerminalRecovery
public import Ch4Geom.M046

-- Source DropUnion.ACompleteHalfComponents
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
abbrev ACompleteCoordComponents := ℝ × (Fin 8→ℝ) × (Fin 6→ℝ) × (Fin 5→ℝ) × ℝ × (Fin 4→ℝ)
def aCompleteRawCoordsComponents (u:Fin 25→ℝ) : ACompleteCoordComponents :=
  let P:=normProj25 .square16 u
  let x:=aActualNCoords u
  (acProjectorCenter .square16 P,acProjectorPrefixCoords .square16 P,aProjectorFifthRead P,
    aProjectorMeanRead P,(x 4)⁻¹^2,x 4 • (fun i=>x (aAxisOther false i)))

theorem aCompleteRawCoords_components (u0:Fin 25→ℝ) (v:Fin 5→ℝ)
    (hω:(bCenteredPrefix u0).h+aShiftA u0-(bCenteredPrefix u0).d0≠0)
    (hD:(bCenteredPrefix u0).D_guard (aShiftA u0) (aShiftB u0)≠0)
    (hD0:(bCenteredPrefix u0).D0_drop≠0)
    (hχ:2*(bCenteredPrefix u0).chi≠(bCenteredPrefix u0).h*(bCenteredPrefix u0).B)
    {u:ℕ→Fin 25→ℝ} (hP:Tendsto (fun n=>normProj25 .square16 (u n)) atTop (𝓝 (aHalfProj u0 v (aEdgeK u0) 0))) :
    let P0:=aHalfProj u0 v (aEdgeK u0) 0
    let P:=fun n=>normProj25 .square16 (u n)
    Tendsto (fun n=>acProjectorCenter .square16 (P n)) atTop (𝓝 (acProjectorCenter .square16 P0)) ∧
    Tendsto (fun n=>acProjectorPrefixCoords .square16 (P n)) atTop (𝓝 (acProjectorPrefixCoords .square16 P0)) ∧
    Tendsto (fun n=>aProjectorFifthRead (P n)) atTop (𝓝 (aProjectorFifthRead P0)) ∧
    Tendsto (fun n=>aProjectorMeanRead (P n)) atTop (𝓝 (aProjectorMeanRead P0)) ∧
    Tendsto (fun n=>(aActualNCoords (u n) 4)⁻¹^2) atTop (𝓝 0) ∧
    Tendsto (fun n=>aActualNCoords (u n) 4 • (fun i=>aActualNCoords (u n) (aAxisOther false i))) atTop
      (𝓝 (aHalfActualComp u0)) := by
  intro P0 P
  have hd:=aHalfProj_pivot u0 v (aEdgeK u0) 0
  have hp0:=aHalf_prefix_readback u0 v (aEdgeK u0)
  have hv0:=aHalf_fifth_readback u0 v (aEdgeK u0) hω hD
  have hω':(prefixCoords (acProjectorPrefixCoords .square16 P0)).h+aProjectorFifthRead P0 0-
    (prefixCoords (acProjectorPrefixCoords .square16 P0)).d0≠0:=by rw [hp0,hv0];exact hω
  have hD':(prefixCoords (acProjectorPrefixCoords .square16 P0)).D_guard (aProjectorFifthRead P0 0)
    (aProjectorFifthRead P0 1)≠0:=by rw [hp0,hv0];exact hD
  have hD0':(prefixCoords (acProjectorPrefixCoords .square16 P0)).D0_drop≠0:=by rw [hp0];exact hD0
  have hc:= (acProjectorCenter_continuousAt .square16 hd).tendsto.comp hP
  have hp:= (acProjectorPrefixCoords_continuousAt .square16 hd).tendsto.comp hP
  have hg:=aProjectorRead_guards P0 ⟨hω',hD'⟩
  have hv:= (aProjectorFifthRead_contAt hd hg.1 hg.2).tendsto.comp hP
  have hm:= (aProjectorMeanRead_contAt hd hω' hD' hD0').tendsto.comp hP
  let z:=fun n=>acProjectorPrefixCoords .square16 (normProj25 .square16 (u n))
  let a:=fun n=>aProjectorFifthRead (normProj25 .square16 (u n))
  have hωfun:Continuous (fun w:(Fin 8→ℝ)×(Fin 6→ℝ)=>(prefixCoords w.1).h+w.2 0-(prefixCoords w.1).d0) := by
    unfold prefixCoords;fun_prop
  have hDfun:Continuous (fun w:(Fin 8→ℝ)×(Fin 6→ℝ)=>(prefixCoords w.1).D_guard (w.2 0) (w.2 1)) := by
    unfold PrefixParams.D_guard prefixCoords;fun_prop
  have hD0fun:Continuous (fun z:Fin 8→ℝ=>(prefixCoords z).D0_drop) := by
    unfold PrefixParams.D0_drop PrefixParams.D_guard PrefixParams.delta PrefixParams.eps prefixCoords;fun_prop
  have hωn:= (hωfun.continuousAt.tendsto.comp (hp.prodMk_nhds hv)).eventually_ne hω'
  have hDn:= (hDfun.continuousAt.tendsto.comp (hp.prodMk_nhds hv)).eventually_ne hD'
  have hD0n:= (hD0fun.continuousAt.tendsto.comp hp).eventually_ne hD0'
  have hRaw:∀ᶠ n in atTop,(bCenteredPrefix (u n)).h+aShiftA (u n)-(bCenteredPrefix (u n)).d0≠0 ∧
      (bCenteredPrefix (u n)).D_guard (aShiftA (u n)) (aShiftB (u n))≠0 ∧ (bCenteredPrefix (u n)).D0_drop≠0 := by
    filter_upwards [hωn,hDn,hD0n] with n ho hd' h0
    have hAB:=aProjectorFifth_AB_actual (u n)
    change (prefixCoords (z n)).h+a n 0-(prefixCoords (z n)).d0≠0 at ho
    change (prefixCoords (z n)).D_guard (a n 0) (a n 1)≠0 at hd'
    change (prefixCoords (z n)).D0_drop≠0 at h0
    dsimp only [z,a] at ho hd' h0
    rw [acCanonicalPrefix_actual,hAB.1] at ho
    rw [acCanonicalPrefix_actual,hAB.1,hAB.2] at hd'
    rw [acCanonicalPrefix_actual] at h0
    exact ⟨ho,hd',h0⟩
  have hX:Tendsto (fun n=>aRawHalfRead (aActualNCoords (u n))) atTop (𝓝 (0,aHalfActualComp u0)):=by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨δ,hδ,hnear⟩:=aActualRaw_nearby u0 v hω hD hD0 hχ ε he
    filter_upwards [hRaw,Metric.tendsto_nhds.mp hP δ hδ] with n hR hclose
    exact hnear _ hR.1 hR.2.1 hR.2.2 hclose
  have hX1:=continuous_fst.continuousAt.tendsto.comp hX
  have hX2:=continuous_snd.continuousAt.tendsto.comp hX
  have hτ:=hX1.pow 2
  simp only [zero_pow (by decide:(2:ℕ)≠0)] at hτ
  exact ⟨hc,hp,hv,hm,hτ,hX2⟩

#print axioms aCompleteRawCoords_components
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source DropUnion.CActualRawNearby
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

theorem cActualRaw_nearby (u0:Fin 25→ℝ) (v:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ)
    (hD:(bCenteredPrefix u0).D0_drop≠0)
    (hχ:2*(bCenteredPrefix u0).chi≠(bCenteredPrefix u0).h*(bCenteredPrefix u0).B) :
    ∀ ε>0,∃ δ>0,∀ u:Fin 25→ℝ,dist (normProj25 .product24 u) (cHalfProj u0 v cEdgeK a b 0)<δ→
      dist (cRawHalfRead u) (0,(![1,bCenteredH4 u0,bCenteredH2 u0]:Fin 3→ℝ))<ε := by
  intro ε he
  obtain ⟨δ,hd,hnear⟩:=cActualHalf_nearby u0 v a b hD hχ ε he
  rw [cHalfK_exact u0 v a b hD] at hnear
  exact ⟨δ,hd,hnear⟩

#print axioms cActualRaw_nearby
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source DropUnion.CTerminalPhysicalRecovery
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
open scoped Matrix
noncomputable section

def cTerminalUFrame (z:Fin 8→ℝ) (P:E32) : Fin 7→E32 :=
  ![polyToE32 1,polyToE32 X,polyToE32 S_poly,polyToE32 Q_poly,centeredHVec z,centeredTVec z,P]

lemma cTerminalUFrame_span (z:Fin 8→ℝ) (P:ℝ[X]) :
    Submodule.span ℝ (range (cTerminalUFrame z (polyToE32 P)))=
      Submodule.map polyToE32 (V_sub (prefixCoords z) ⊔ Submodule.span ℝ ({P}:Set ℝ[X])) := by
  rw [Submodule.map_sup,Submodule.map_span,Set.image_singleton,←cVFrame_span]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨i,rfl⟩
    fin_cases i
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨0,rfl⟩)
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨1,rfl⟩)
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨2,rfl⟩)
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨3,rfl⟩)
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨4,rfl⟩)
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨5,rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  · apply sup_le
    · apply Submodule.span_le.mpr
      rintro x ⟨i,rfl⟩
      exact Submodule.subset_span ⟨Fin.castLE (by decide) i,by fin_cases i <;> rfl⟩
    · apply Submodule.span_le.mpr
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst x
      exact Submodule.subset_span ⟨6,rfl⟩

lemma cTerminalUFrame_independent (z:Fin 8→ℝ) (P:ℝ[X]) (hD:(prefixCoords z).D0_drop≠0)
    (hP24:P.coeff 24=1) : LinearIndependent ℝ (cTerminalUFrame z (polyToE32 P)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let p:=prefixCoords z
  have h24:=congrFun hc (24:Fin 33)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h24
  have h6:c 6=0 := by
    rw [Finset.sum_eq_single (6:Fin 7)] at h24
    · change c 6*P.coeff 24=0 at h24
      rw [hP24,mul_one] at h24
      exact h24
    · intro i _ hi
      have hlow: cTerminalUFrame z (polyToE32 P) i 24=0 := by
        fin_cases i
        · exact hasCap_one 24 (by decide)
        · change (X:ℝ[X]).coeff 24=0; simp [coeff_X]
        · exact hasCap_S 24 (by decide)
        · exact hasCap_Q 24 (by decide)
        · exact hasCap_H p 24 (by decide)
        · exact hasCap_T p 24 (by decide)
        · exact (hi rfl).elim
      rw [hlow,mul_zero]
    · simp
  let d : Fin 6→ℝ := fun i=>c i.castSucc
  have hd:∑ i:Fin 6,d i • cVFrame p i=0 := by
    rw [Fin.sum_univ_castSucc] at hc
    have hz : c (Fin.last 6)=0 := h6
    rw [hz,zero_smul,add_zero] at hc
    convert hc using 1
    apply Finset.sum_congr rfl
    intro i _
    fin_cases i <;> rfl
  have hzero:=Fintype.linearIndependent_iff.mp (cVFrame_independent p hD) d hd
  intro i
  fin_cases i
  · exact hzero 0
  · exact hzero 1
  · exact hzero 2
  · exact hzero 3
  · exact hzero 4
  · exact hzero 5
  · exact h6

theorem cTerminalUFrame_cont : Continuous (fun w:(Fin 8→ℝ)×E32=>cTerminalUFrame w.1 w.2) := by
  apply continuous_pi;intro i;fin_cases i
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_centeredHVec.comp continuous_fst
  · exact continuous_centeredTVec.comp continuous_fst
  · exact continuous_snd

end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3
