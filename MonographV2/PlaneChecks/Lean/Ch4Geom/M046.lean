module
public import Ch4Geom.M045
public import Ch4Geom.M026
public import Ch4Geom.M025
public import Ch4Geom.M028
public import Ch4Geom.M020
public import Ch4Geom.M021

-- Source BDivisorActualProjectionU
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 900000

private theorem typed_seq_comp {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f:X→Y) (g:ℕ→X) (x:X) (hf:ContinuousAt f x) (hg:Tendsto g atTop (𝓝 x)):
    Tendsto (fun n=>f (g n)) atTop (𝓝 (f x)) := hf.tendsto.comp hg

private theorem divisorT_seq (p:ℕ→Fin 8→ℝ) (w:ℕ→Fin 4→ℝ)
    (p0:Fin 8→ℝ) (w0:Fin 4→ℝ) (hp:Tendsto p atTop (𝓝 p0)) (hw:Tendsto w atTop (𝓝 w0)):
    Tendsto (fun n=>divisorActualTplusW (p n) (w n)) atTop (𝓝 (divisorActualTplusW p0 w0)):=by
  let f:((Fin 8→ℝ)×(Fin 4→ℝ))→E32:=fun z=>divisorActualTplusW z.1 z.2
  let g:ℕ→((Fin 8→ℝ)×(Fin 4→ℝ)):=fun n=>(p n,w n)
  have hf:Continuous f:=continuous_divisorActualTplusW
  have hg:Tendsto g atTop (𝓝 (p0,w0)):=hp.prodMk_nhds hw
  change Tendsto (fun n=>f (g n)) atTop (𝓝 (f (p0,w0)))
  exact typed_seq_comp f g (p0,w0) hf.continuousAt hg

private theorem divisorUInput_seq (p:ℕ→Fin 8→ℝ) (M T Y:ℕ→E32)
    (p0:Fin 8→ℝ) (M0 T0 Y0:E32)
    (hp:Tendsto p atTop (𝓝 p0)) (hM:Tendsto M atTop (𝓝 M0))
    (hT:Tendsto T atTop (𝓝 T0)) (hY:Tendsto Y atTop (𝓝 Y0)):
    Tendsto (fun n=>divisorActualUInput (p n) (M n) (T n) (Y n)) atTop
      (𝓝 (divisorActualUInput p0 M0 T0 Y0)):=by
  let f:((Fin 8→ℝ)×E32×E32×E32)→SeamMovingReadInput 5 7:=
    fun z=>divisorActualUInput z.1 z.2.1 z.2.2.1 z.2.2.2
  let g:ℕ→((Fin 8→ℝ)×E32×E32×E32):=fun n=>(p n,M n,T n,Y n)
  have hf:Continuous f:=continuous_divisorActualUInput
  have hg:Tendsto g atTop (𝓝 (p0,M0,T0,Y0)):=hp.prodMk_nhds (hM.prodMk_nhds (hT.prodMk_nhds hY))
  change Tendsto (fun n=>f (g n)) atTop (𝓝 (f (p0,M0,T0,Y0)))
  exact typed_seq_comp f g (p0,M0,T0,Y0) hf.continuousAt hg

private theorem divisorMovingU_seq (I:ℕ→SeamMovingReadInput 5 7) (I0:SeamMovingReadInput 5 7)
    (hI:Tendsto I atTop (𝓝 I0)) (hG:LinearIndependent ℝ I0.1)
    (hF:LinearIndependent ℝ (movingEdgeColumns I0.1 I0.2.1 I0.2.2.1)):
    Tendsto (fun n=>seamMovingRead (I n)) atTop (𝓝 (seamMovingRead I0)) ∧
      (∀ᶠ n in atTop,LinearIndependent ℝ (movingEdgeColumns (I n).1 (I n).2.1 (I n).2.2.1)) := by
  exact ⟨typed_seq_comp seamMovingRead I I0 (seamMovingRead_continuousAt I0 hG hF) hI,
    (hI.eventually (seamMovingRead_eventual_rank I0 hG hF)).mono fun _ h=>h.2⟩

/-- All actual last U coordinates converge at the true divisor crossing:
the original sample rank plus continuous moving inputs supplies the
rank premise on every sufficiently close actual projector. -/
theorem divisorActualProjectionU_tendsto
    (p:ℕ→Fin 8→ℝ) (ρ a s x:ℕ→ℝ) (l:ℕ→Fin 3→ℝ)
    (u:ℕ→Fin 5→ℝ) (w:ℕ→Fin 4→ℝ)
    (hP:Tendsto (fun n=>divisorFiniteProj (prefixCoords (p n)) (ρ n) (a n) (s n) (x n) (l n) (u n) (w n))
      atTop (𝓝 divisorRealCenter)):
    Tendsto u atTop (𝓝 0) := by
  obtain ⟨hp,hρ,ha,hs,hx,hl⟩:=divisorActualProjectionFifth_tendsto p ρ a s x l u w hP
  have hw:=divisorActualProjectionW_tendsto p ρ a s x l u w hP
  let P:ℕ→Mat33:=fun n=>divisorFiniteProj (prefixCoords (p n)) (ρ n) (a n) (s n) (x n) (l n) (u n) (w n)
  let M:ℕ→E32:=fun n=>polyToE32 (genFiniteM (prefixCoords (p n)) (ρ n) (a n) (s n) (x n) (l n))
  let M0:E32:=polyToE32 (genFiniteM (prefixCoords divisorCenterPrefix) 0 0 1 0 divisorCenterL)
  let T:ℕ→E32:=fun n=>divisorActualTplusW (p n) (w n)
  let T0:=divisorActualTplusW divisorCenterPrefix divisorCenterW
  let Y:ℕ→E32:=fun n=>bCanonicalBasis (P n) 7
  let Y0:E32:=bCanonicalBasis divisorRealCenter 7
  have hM:Tendsto M atTop (𝓝 M0):=divisorLiteralMVec_tendsto p ρ a s x l hp hρ ha hs hx hl
  have hT:Tendsto T atTop (𝓝 T0):=
    divisorT_seq p w divisorCenterPrefix divisorCenterW hp hw
  have hPiv:(pivotBlock8 (shapePiv8 .product20) divisorRealCenter).det≠0:=
    divisorFiniteProj_pivotDet (prefixCoords divisorCenterPrefix) 0 0 1 0 divisorCenterL 0 divisorCenterW
  have hY:Tendsto Y atTop (𝓝 Y0):=
    ((continuous_apply (7:Fin 8)).continuousAt.comp (bCanonicalBasis_continuousAt hPiv)).tendsto.comp hP
  let I:ℕ→SeamMovingReadInput 5 7:=fun n=>divisorActualUInput (p n) (M n) (T n) (Y n)
  let I0:=divisorActualUInput divisorCenterPrefix M0 T0 Y0
  have hI:Tendsto I atTop (𝓝 I0):=
    divisorUInput_seq p M T Y divisorCenterPrefix M0 T0 Y0 hp hM hT hY
  have hM0cap:HasCap 32 (genFiniteM (prefixCoords divisorCenterPrefix) 0 0 1 0 divisorCenterL):=
    hasCap_mono (by decide) (genFiniteM_cap _ _ _ _ _ _).1
  have hG:LinearIndependent ℝ I0.1:=by
    dsimp [I0,divisorActualUInput,M0]
    rw [vecPoly32_polyToE32 hM0cap]
    exact genFiniteOldFrame_independent _ _ (genFiniteM_cap _ _ _ _ _ _).2
  have hF:LinearIndependent ℝ (movingEdgeColumns I0.1 I0.2.1 I0.2.2.1):=by
    change LinearIndependent ℝ (movingEdgeColumns
      (genSeamOldFrame (prefixCoords divisorCenterPrefix) (vecPoly32 M0))
      (genSeamUFrame (prefixCoords divisorCenterPrefix)) T0)
    unfold M0 T0
    rw [vecPoly32_polyToE32 hM0cap,divisorActualTplusW_exact]
    exact divisorCenter_UColumns_independent
  obtain ⟨hreadT,hrank⟩:=divisorMovingU_seq I I0 hI hG hF
  have he0:seamMovingRead I0=0:=
    divisorLiteral_U_read divisorCenterPrefix 0 0 1 0 divisorCenterL 0 divisorCenterW divisorCenter_UColumns_independent
  rw [he0] at hreadT
  apply hreadT.congr'
  filter_upwards [hrank] with n hn
  have hc:HasCap 32 (genFiniteM (prefixCoords (p n)) (ρ n) (a n) (s n) (x n) (l n)):=
    hasCap_mono (by decide) (genFiniteM_cap _ _ _ _ _ _).1
  change LinearIndependent ℝ (movingEdgeColumns
    (genSeamOldFrame (prefixCoords (p n)) (vecPoly32 (M n)))
      (genSeamUFrame (prefixCoords (p n))) (T n)) at hn
  unfold M T at hn
  rw [vecPoly32_polyToE32 hc,divisorActualTplusW_exact] at hn
  exact divisorLiteral_U_read (p n) (ρ n) (a n) (s n) (x n) (l n) (u n) (w n) hn

#print axioms divisorActualProjectionU_tendsto
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source DropUnion.AActualSquareQuotient
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxRecDepth 3000
set_option maxHeartbeats 1000000

def aFifthParamsPoly (z:Fin 8→ℝ) (v:Fin 6→ℝ) : ℝ[X] :=
  M_A_poly (prefixCoords z) (v 0) (v 1) (v 2) (eplusPoly (v 3) (v 4) (v 5))
def aFifthParamsVec (z:Fin 8→ℝ) (v:Fin 6→ℝ) : E32 :=
  vecProd32 (centeredTVec z+v 2 • centeredHVec z+v 3 • polyToE32 Q_poly+
    v 4 • polyToE32 S_poly+v 5 • polyToE32 X)
    (polyToE32 Q_poly+v 0 • polyToE32 S_poly+v 1 • polyToE32 X)
lemma aFifthParamsVec_poly (z:Fin 8→ℝ) (v:Fin 6→ℝ) :
    aFifthParamsVec z v=polyToE32 (aFifthParamsPoly z v) := by
  unfold aFifthParamsVec aFifthParamsPoly M_A_poly
  have hL : HasCap 12 (T_drop (prefixCoords z)+C (v 2)*H_drop (prefixCoords z)+eplusPoly (v 3) (v 4) (v 5)) :=
    hasCap_add (hasCap_add (hasCap_T _) (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_H _))))
      (hasCap_mono (by decide) (hasCap_eplus _ _ _))
  rw [←vecProd32_poly _ _ (hasCap_mono (by decide) hL) (hasCap_mono (by decide) (hasCap_monicQuartic _ _))]
  unfold centeredTVec centeredHVec eplusPoly monicQuartic
  simp only [map_add,←poly_smul,map_smul,add_assoc]
theorem continuous_aFifthParamsVec :
    Continuous (fun w:(Fin 8→ℝ)×(Fin 6→ℝ)=>aFifthParamsVec w.1 w.2) := by
  unfold aFifthParamsVec
  have hL (i:Fin 6):Continuous (fun w:(Fin 8→ℝ)×(Fin 6→ℝ)=>w.2 i) := (continuous_apply i).comp continuous_snd
  have hT:=continuous_centeredTVec.comp (continuous_fst : Continuous (Prod.fst : (Fin 8→ℝ)×(Fin 6→ℝ)→Fin 8→ℝ))
  have hH:=continuous_centeredHVec.comp (continuous_fst : Continuous (Prod.fst : (Fin 8→ℝ)×(Fin 6→ℝ)→Fin 8→ℝ))
  exact continuous_vecProd32_comp ((((hT.add ((hL 2).smul hH)).add ((hL 3).smul continuous_const)).add
    ((hL 4).smul continuous_const)).add ((hL 5).smul continuous_const))
      ((continuous_const.add ((hL 0).smul continuous_const)).add ((hL 1).smul continuous_const))

def aUFrame (p:PrefixParams) (M:ℝ[X]) : Fin 7→E32 :=
  ![polyToE32 1,polyToE32 X,polyToE32 S_poly,polyToE32 Q_poly,polyToE32 (H_drop p),polyToE32 (T_drop p),polyToE32 M]
lemma aUFrame_span (p:PrefixParams) (a b ω:ℝ) (P:ℝ[X]) :
    Submodule.span ℝ (Set.range (aUFrame p (M_A_poly p a b ω P)))=
      Submodule.map polyToE32 (aOld p a b ω P) := by
  let M:=M_A_poly p a b ω P
  unfold aOld
  rw [Submodule.map_sup,←cVFrame_span,Submodule.map_span]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_range_self (0:Fin 6)))
    · exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_range_self (1:Fin 6)))
    · exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_range_self (2:Fin 6)))
    · exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_range_self (3:Fin 6)))
    · exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_range_self (4:Fin 6)))
    · exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_range_self (5:Fin 6)))
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨M,rfl,rfl⟩)
  · apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply Submodule.subset_span
      refine ⟨i.castSucc,?_⟩
      fin_cases i <;> rfl
    · apply Submodule.span_le.mpr
      rintro _ ⟨_,rfl,rfl⟩
      exact Submodule.subset_span ⟨6,rfl⟩

lemma aUFrame_independent (p:PrefixParams) (a b ω:ℝ) {P:ℝ[X]} (hP:P∈EPlus_sub) (hD0:p.D0_drop≠0) :
    LinearIndependent ℝ (aUFrame p (M_A_poly p a b ω P)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let M:=M_A_poly p a b ω P
  have h16:=congrFun hc (16:Fin 33)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h16
  have h6:c 6=0 := by
    rw [Finset.sum_eq_single (6:Fin 7)] at h16
    · change c 6*M.coeff 16=0 at h16
      rw [aM16 p a b ω hP,mul_one] at h16
      exact h16
    · intro i _ hi
      have hlow: aUFrame p M i 16=0 := by
        fin_cases i
        · exact hasCap_one 16 (by decide)
        · change (X:ℝ[X]).coeff 16=0; simp [coeff_X]
        · exact hasCap_S 16 (by decide)
        · exact hasCap_Q 16 (by decide)
        · exact hasCap_H p 16 (by decide)
        · exact hasCap_T p 16 (by decide)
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
  have hzero:=Fintype.linearIndependent_iff.mp (cVFrame_independent p hD0) d hd
  intro i
  fin_cases i
  · exact hzero 0
  · exact hzero 1
  · exact hzero 2
  · exact hzero 3
  · exact hzero 4
  · exact hzero 5
  · exact h6

def aProjectorMVec (P:Mat33) : E32 := aFifthParamsVec
  (acProjectorPrefixCoords .square16 P) (aProjectorFifthRead P)
def aProjectorYVec (P:Mat33) : E32 :=
  shiftVec32 (acProjectorCenter .square16 P) (acCanonicalBasis .square16 P 7)
def aProjectorTermInput (P:Mat33) : ATerminalReadInput :=
  (acProjectorPrefixCoords .square16 P,aProjectorMVec P,aProjectorYVec P)
def aProjectorMeanRead (P:Mat33) : Fin 5→ℝ := aTermReadVec (aProjectorTermInput P)
def aProjectorMeanVec (P:Mat33) : E32 := aProjectorMVec P+
  edgeCompVec (aSquareFullFrame (prefixCoords (acProjectorPrefixCoords .square16 P))) (aProjectorMeanRead P)
def aProjectorUFrame (P:Mat33) : Fin 7→E32 :=
  let p:=acProjectorPrefixCoords .square16 P
  ![polyToE32 1,polyToE32 X,polyToE32 S_poly,polyToE32 Q_poly,centeredHVec p,centeredTVec p,aProjectorMVec P]
def aProjectorSquareQuotient (P:Mat33) : E32 :=
  gramAnn (aProjectorUFrame P)
    (vecProd32 (aProjectorMeanVec P) (aProjectorMeanVec P)-aProjectorYVec P)

/-- Actual real normalized A projector recovers the true terminal mean and square
quotient. There exists a genuine original N (all real coordinates), not an
artificial quotient-space preimage. -/
theorem aProjectorSquareQuotient_actual (u:Fin 25→ℝ)
    (hω:(bCenteredPrefix u).h+aShiftA u-(bCenteredPrefix u).d0≠0)
    (hD:(bCenteredPrefix u).D_guard (aShiftA u) (aShiftB u)≠0) (hD0:(bCenteredPrefix u).D0_drop≠0) :
    ∃ x:Fin 5→ℝ,
      aProjectorSquareQuotient (normProj25 .square16 u)=
        gramAnn (aUFrame (bCenteredPrefix u) (M_A_poly (bCenteredPrefix u) (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u)))
          (vecProd32 (edgeCompVec (aSquareFullFrame (bCenteredPrefix u)) x)
            (edgeCompVec (aSquareFullFrame (bCenteredPrefix u)) x)) := by
  let P:=normProj25 .square16 u
  let p:=bCenteredPrefix u
  let M:=M_A_poly p (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u)
  let Y:=(vecPoly32 (acCanonicalBasis .square16 P 7)).comp (X+C (bCenter u))
  let U:=aOld p (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u)
  have hP:aShiftP u∈EPlus_sub := (mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  have hMc:=aM_cap16 p (aShiftA u) (aShiftB u) (aShiftOmega u) hP
  have hd:=actual_norm_pivot_det .square16 u
  have hc:=acProjectorCenter_cross .square16 _ u (acCanonical_cross_lower_diff .square16 .square16 u hd)
  have hp:=acCanonicalPrefix_actual .square16 u
  have hM:aProjectorMVec P=polyToE32 M := by
    unfold aProjectorMVec
    rw [aProjectorFifth_actual _ hω hD,aFifthParamsVec_poly]
    unfold aFifthParamsPoly
    rw [hp]
    rfl
  have hY:aProjectorYVec P=polyToE32 Y := by unfold aProjectorYVec;rw [hc];rfl
  obtain ⟨mean,hmean,N,hN,hEq⟩ := aActualTerminal_repr u
  obtain ⟨q,j,k,l,m,hmeanEq⟩ := (mem_VPlus_iff p mean).mp hmean
  obtain ⟨qN,jN,kN,lN,mN,hNEq⟩ := (mem_VPlus_iff p N).mp hN
  let v:Fin 5→ℝ := ![q,j,k,l,m]
  let x:Fin 5→ℝ := ![qN,jN,kN,lN,mN]
  have hv:aN p (v 0) (v 1) (eplusPoly (v 2) (v 3) (v 4))=mean := by
    rw [hmeanEq];simp [v,aN,eplusPoly]
  have hx:aN p (x 0) (x 1) (eplusPoly (x 2) (x 3) (x 4))=N := by
    rw [hNEq];simp [x,aN,eplusPoly]
  have hRead : aProjectorMeanRead P=v := by
    unfold aProjectorMeanRead aProjectorTermInput
    rw [hM,hY,aTermReadVec_poly _ _ _ (hasCap_mono (by decide) hMc),hp]
    exact aTerminalMeanRead_exact p _ _ _ hP hω hD hD0 v hN (by rw [hv];exact hEq)
  have hMeanVec:aProjectorMeanVec P=polyToE32 (M+mean) := by
    unfold aProjectorMeanVec
    rw [hM,hRead,hp,aSquareFullFrame_eq,hv,map_add]
  have hUc:aProjectorUFrame P=aUFrame p M := by
    unfold aProjectorUFrame
    rw [hM]
    unfold centeredHVec centeredTVec aUFrame
    dsimp only
    rw [hp]
  have hMeanCap:HasCap 32 (M+mean) := hasCap_mono (by decide) (hasCap_add hMc
    (hasCap_mono (by decide) (mem_V_sub_props p (aVPlus_le_V p hmean)).1))
  have hNCap:HasCap 32 N := hasCap_mono (by decide) (mem_V_sub_props p (aVPlus_le_V p hN)).1
  have hzero:gramAnn (aUFrame p M) (polyToE32 (Y-aTerminal M mean N))=0 :=
    (gramAnn_ker_iff (aUFrame_independent p _ _ _ hP hD0) _).mpr (by rw [aUFrame_span]; exact Submodule.mem_map_of_mem hEq)
  refine ⟨x,?_⟩
  unfold aProjectorSquareQuotient
  rw [hUc,hMeanVec,hY,vecProd32_poly _ _ hMeanCap hMeanCap,←pow_two,←map_sub,
    aSquareFullFrame_eq,hx,vecProd32_poly _ _ hNCap hNCap,←pow_two]
  have he : (M+mean)^2-Y=N^2-(Y-aTerminal M mean N) := by unfold aTerminal;ring
  rw [he,map_sub,map_sub,hzero,sub_zero]

#print axioms aProjectorSquareQuotient_actual
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source DropUnion.AActualDifference
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
def aActualDifference (u:Fin 25→ℝ) : ℝ[X] :=
  let p:=bCenteredPrefix u
  let M:=M_A_poly p (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u)
  let rawM:=normPolyBasis25 .square16 u 6
  let v1:Fin 5→ℝ := ![u 15,u 16,u 17,u 18,u 19]
  let v2:Fin 5→ℝ := ![u 20,u 21,u 22,u 23,u 24]
  let L:=rawM.comp (X+C (bCenter u))+ (aLowShift u v1).comp (X+C (bCenter u))-M
  let R:=rawM.comp (X+C (bCenter u))+ (aLowShift u v2).comp (X+C (bCenter u))-M
  C (1/2:ℝ)*((L-C (L.coeff 0))-(R-C (R.coeff 0)))

theorem aActualTerminal_repr_explicit (u:Fin 25→ℝ) :
    let p:=bCenteredPrefix u
    let M:=M_A_poly p (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u)
    ∃ mean∈VPlus_sub p, aActualDifference u∈VPlus_sub p ∧
      (vecPoly32 (acCanonicalBasis .square16 (normProj25 .square16 u) 7)).comp (X+C (bCenter u))-
        aTerminal M mean (aActualDifference u)∈aOld p (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u) := by
  dsimp only
  let p:=bCenteredPrefix u
  let M:=M_A_poly p (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u)
  let rawM:=normPolyBasis25 .square16 u 6
  let U:=aOld p (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u)
  let v1:Fin 5→ℝ := ![u 15,u 16,u 17,u 18,u 19]
  let v2:Fin 5→ℝ := ![u 20,u 21,u 22,u 23,u 24]
  let L:=rawM.comp (X+C (bCenter u))+ (aLowShift u v1).comp (X+C (bCenter u))-M
  let R:=rawM.comp (X+C (bCenter u))+ (aLowShift u v2).comp (X+C (bCenter u))-M
  have hshift (v:Fin 5→ℝ) : (aLowShift u v).comp (X+C (bCenter u))∈V_sub p := by
    rw [←bCenter_prefix_span,←actual_prefixSpan_common6 .square16 u]
    exact Submodule.mem_map_of_mem (aLowShift_mem u v)
  have hL:L∈V_sub p := by
    unfold L
    rw [show rawM.comp (X+C (bCenter u))+(aLowShift u v1).comp (X+C (bCenter u))-M=
      (rawM.comp (X+C (bCenter u))-M)+(aLowShift u v1).comp (X+C (bCenter u)) by ring]
    exact Submodule.add_mem _ (aShiftFifth_mod_V u) (hshift v1)
  have hR:R∈V_sub p := by
    unfold R
    rw [show rawM.comp (X+C (bCenter u))+(aLowShift u v2).comp (X+C (bCenter u))-M=
      (rawM.comp (X+C (bCenter u))-M)+(aLowShift u v2).comp (X+C (bCenter u)) by ring]
    exact Submodule.add_mem _ (aShiftFifth_mod_V u) (hshift v2)
  let L0:=L-C (L.coeff 0)
  let R0:=R-C (R.coeff 0)
  have hL0:L0∈VPlus_sub p:=aV_split_constant _ hL
  have hR0:R0∈VPlus_sub p:=aV_split_constant _ hR
  let mean:=C (1/2:ℝ)*(L0+R0)
  let N:=C (1/2:ℝ)*(L0-R0)
  have hm:mean∈VPlus_sub p := by unfold mean;rw [←poly_smul]; exact Submodule.smul_mem _ _ (Submodule.add_mem _ hL0 hR0)
  have hn:N∈VPlus_sub p := by unfold N;rw [←poly_smul]; exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hL0 hR0)
  have h1:(1:ℝ[X])∈V_sub p := Submodule.subset_span ⟨0,rfl⟩
  have hM:M∈U:=Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton M))
  have hL':M+L0∈U := Submodule.add_mem _ hM (Submodule.mem_sup_left (aVPlus_le_V p hL0))
  have hR':M+R0∈U := Submodule.add_mem _ hM (Submodule.mem_sup_left (aVPlus_le_V p hR0))
  have hform:normPolyBasis25 .square16 u 7=(rawM+aLowShift u v1)*(rawM+aLowShift u v2) := by
    change (rawM+C (u 15)*normX .square16 u+C (u 16)*normS .square16 u+C (u 17)*normQ .square16 u+
      C (u 18)*normH .square16 u+C (u 19)*normT .square16 u)*
      (rawM+C (u 20)*normX .square16 u+C (u 21)*normS .square16 u+C (u 22)*normQ .square16 u+
      C (u 23)*normH .square16 u+C (u 24)*normT .square16 u)=_
    unfold aLowShift v1 v2
    simp; ring
  have hraw:(normPolyBasis25 .square16 u 7).comp (X+C (bCenter u))=(M+L)*(M+R) := by
    rw [hform,mul_comp,add_comp,add_comp]
    unfold L R
    ring
  have heq : (M+L0)*(M+R0)=aTerminal M mean N := by
    unfold aTerminal mean N
    have hC:2*C (1/2:ℝ)=(1:ℝ[X]) := by rw [←map_ofNat C 2,←map_mul];norm_num
    calc
      _=M^2+(2*C (1/2:ℝ))*(M*(L0+R0))+(2*C (1/2:ℝ))^2*(L0*R0) := by rw [hC,one_pow,one_mul,one_mul];ring
      _=_ := by ring
  have hd : (M+L)*(M+R)-(M+L0)*(M+R0)=
      C (R.coeff 0)*(M+L0)+C (L.coeff 0)*(M+R0)+C (L.coeff 0*R.coeff 0) := by
    unfold L0 R0
    rw [map_mul]
    ring
  have hRaw:(normPolyBasis25 .square16 u 7).comp (X+C (bCenter u))-aTerminal M mean N∈U := by
    rw [hraw,←heq,hd,←poly_smul,←poly_smul]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hL')
      (Submodule.smul_mem _ _ hR')) (Submodule.mem_sup_left (prefix_const_mem _ h1 _))
  have hCanon := aShiftOld_span_le u (Submodule.mem_map_of_mem (actual_last_canonical_div .square16 u))
  change ((normPolyBasis25 .square16 u 7-vecPoly32 (acCanonicalBasis .square16 (normProj25 .square16 u) 7)).comp
    (X+C (bCenter u)))∈U at hCanon
  rw [sub_comp] at hCanon
  have hN:N=aActualDifference u:=by
    unfold N L0 R0 L R aActualDifference v1 v2 rawM M p
    rfl
  rw [←hN]
  refine ⟨mean,hm,hn,?_⟩
  have hFinal:=Submodule.sub_mem _ hRaw hCanon
  convert hFinal using 1
  ring

theorem aProjectorSquareQuotient_explicit (u:Fin 25→ℝ)
    (hω:(bCenteredPrefix u).h+aShiftA u-(bCenteredPrefix u).d0≠0)
    (hD:(bCenteredPrefix u).D_guard (aShiftA u) (aShiftB u)≠0) (hD0:(bCenteredPrefix u).D0_drop≠0) :
    aProjectorSquareQuotient (normProj25 .square16 u)=
        gramAnn (aUFrame (bCenteredPrefix u) (M_A_poly (bCenteredPrefix u) (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u)))
          (polyToE32 ((aActualDifference u)^2)) := by
  let P:=normProj25 .square16 u
  let p:=bCenteredPrefix u
  let M:=M_A_poly p (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u)
  let Y:=(vecPoly32 (acCanonicalBasis .square16 P 7)).comp (X+C (bCenter u))
  let U:=aOld p (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u)
  have hP:aShiftP u∈EPlus_sub := (mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  have hMc:=aM_cap16 p (aShiftA u) (aShiftB u) (aShiftOmega u) hP
  have hd:=actual_norm_pivot_det .square16 u
  have hc:=acProjectorCenter_cross .square16 _ u (acCanonical_cross_lower_diff .square16 .square16 u hd)
  have hp:=acCanonicalPrefix_actual .square16 u
  have hM:aProjectorMVec P=polyToE32 M := by
    unfold aProjectorMVec
    rw [aProjectorFifth_actual _ hω hD,aFifthParamsVec_poly]
    unfold aFifthParamsPoly
    rw [hp]
    rfl
  have hY:aProjectorYVec P=polyToE32 Y := by unfold aProjectorYVec;rw [hc];rfl
  obtain ⟨mean,hmean,hN,hEq⟩ := aActualTerminal_repr_explicit u
  let N:=aActualDifference u
  obtain ⟨q,j,k,l,m,hmeanEq⟩ := (mem_VPlus_iff p mean).mp hmean
  let v:Fin 5→ℝ := ![q,j,k,l,m]
  have hv:aN p (v 0) (v 1) (eplusPoly (v 2) (v 3) (v 4))=mean := by
    rw [hmeanEq];simp [v,aN,eplusPoly]
  have hRead : aProjectorMeanRead P=v := by
    unfold aProjectorMeanRead aProjectorTermInput
    rw [hM,hY,aTermReadVec_poly _ _ _ (hasCap_mono (by decide) hMc),hp]
    exact aTerminalMeanRead_exact p _ _ _ hP hω hD hD0 v hN (by rw [hv];exact hEq)
  have hMeanVec:aProjectorMeanVec P=polyToE32 (M+mean) := by
    unfold aProjectorMeanVec
    rw [hM,hRead,hp,aSquareFullFrame_eq,hv,map_add]
  have hUc:aProjectorUFrame P=aUFrame p M := by
    unfold aProjectorUFrame
    rw [hM]
    unfold centeredHVec centeredTVec aUFrame
    dsimp only
    rw [hp]
  have hMeanCap:HasCap 32 (M+mean) := hasCap_mono (by decide) (hasCap_add hMc
    (hasCap_mono (by decide) (mem_V_sub_props p (aVPlus_le_V p hmean)).1))
  have hzero:gramAnn (aUFrame p M) (polyToE32 (Y-aTerminal M mean N))=0 :=
    (gramAnn_ker_iff (aUFrame_independent p _ _ _ hP hD0) _).mpr (by rw [aUFrame_span]; exact Submodule.mem_map_of_mem hEq)
  unfold aProjectorSquareQuotient
  rw [hUc,hMeanVec,hY,vecProd32_poly _ _ hMeanCap hMeanCap,←pow_two,←map_sub]
  have he : (M+mean)^2-Y=N^2-(Y-aTerminal M mean N) := by unfold aTerminal;ring
  rw [he,map_sub,map_sub,hzero,sub_zero]


#print axioms aProjectorSquareQuotient_explicit
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source DropUnion.AProjectorQuotientContinuous
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

theorem aProjectorRead_guards (P:Mat33)
    (h : (let z:=acProjectorPrefixCoords .square16 P
     let v:=aProjectorFifthRead P
     (prefixCoords z).h+v 0-(prefixCoords z).d0≠0 ∧ (prefixCoords z).D_guard (v 0) (v 1)≠0)) :
    ((aProjectorFifthInput P).1 0+aVecReadA (aProjectorFifthInput P)-(aProjectorFifthInput P).1 3≠0) ∧
      (aVecJ (aProjectorFifthInput P)).det≠0 := by
  refine ⟨h.1,?_⟩
  rw [aVecJ,det_J_mat]
  exact neg_ne_zero.mpr h.2

theorem aProjectorMVec_contAt {P:Mat33} (hd:(pivotBlock8 (shapePiv8 .square16) P).det≠0)
    (hω:(prefixCoords (acProjectorPrefixCoords .square16 P)).h+aProjectorFifthRead P 0-
      (prefixCoords (acProjectorPrefixCoords .square16 P)).d0≠0)
    (hD:(prefixCoords (acProjectorPrefixCoords .square16 P)).D_guard (aProjectorFifthRead P 0) (aProjectorFifthRead P 1)≠0) :
    ContinuousAt aProjectorMVec P := by
  have hgeom : (prefixCoords (acProjectorPrefixCoords .square16 P)).h+aProjectorFifthRead P 0-(prefixCoords (acProjectorPrefixCoords .square16 P)).d0≠0 ∧ (prefixCoords (acProjectorPrefixCoords .square16 P)).D_guard (aProjectorFifthRead P 0) (aProjectorFifthRead P 1)≠0 := ⟨hω,hD⟩
  have hg:=aProjectorRead_guards P hgeom
  have hz:=acProjectorPrefixCoords_continuousAt .square16 hd
  have hv:=aProjectorFifthRead_contAt hd hg.1 hg.2
  change ContinuousAt ((fun w:(Fin 8→ℝ)×(Fin 6→ℝ)=>aFifthParamsVec w.1 w.2) ∘ (fun Q:Mat33=>(acProjectorPrefixCoords .square16 Q,aProjectorFifthRead Q))) P
  exact continuous_aFifthParamsVec.continuousAt.comp (hz.prodMk hv)

theorem aProjectorYVec_contAt {P:Mat33} (hd:(pivotBlock8 (shapePiv8 .square16) P).det≠0) :
    ContinuousAt aProjectorYVec P :=
  bShift_continuousAt (acProjectorCenter .square16) (fun Q=>acCanonicalBasis .square16 Q 7)
      (acProjectorCenter_continuousAt _ hd) (acCanonicalRow_continuousAt _ hd 7)

theorem aProjectorMeanRead_contAt {P:Mat33} (hd:(pivotBlock8 (shapePiv8 .square16) P).det≠0)
    (hω:(prefixCoords (acProjectorPrefixCoords .square16 P)).h+aProjectorFifthRead P 0-
      (prefixCoords (acProjectorPrefixCoords .square16 P)).d0≠0)
    (hD:(prefixCoords (acProjectorPrefixCoords .square16 P)).D_guard (aProjectorFifthRead P 0) (aProjectorFifthRead P 1)≠0)
    (hD0:(prefixCoords (acProjectorPrefixCoords .square16 P)).D0_drop≠0) :
    ContinuousAt aProjectorMeanRead P := by
  let z:=acProjectorPrefixCoords .square16 P
  let v:=aProjectorFifthRead P
  let M:=aFifthParamsPoly z v
  let Y:=(vecPoly32 (acCanonicalBasis .square16 P 7)).comp (X+C (acProjectorCenter .square16 P))
  have hE:eplusPoly (v 3) (v 4) (v 5)∈EPlus_sub := (mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  have hM:aProjectorMVec P=polyToE32 M:=aFifthParamsVec_poly z v
  have hY:aProjectorYVec P=polyToE32 Y:=rfl
  have hI:aProjectorTermInput P=(z,polyToE32 M,polyToE32 Y) := by unfold aProjectorTermInput;rw [hM,hY]
  have hcontI:ContinuousAt aProjectorTermInput P :=
    (acProjectorPrefixCoords_continuousAt _ hd).prodMk ((aProjectorMVec_contAt hd hω hD).prodMk (aProjectorYVec_contAt hd))
  have hcont:ContinuousAt aTermReadVec (aProjectorTermInput P) := by
    rw [hI]
    exact aTermReadVec_contAt z M Y (v 0) (v 1) (v 2) hE hω hD hD0 rfl
  exact hcont.comp hcontI

theorem aProjectorUFrame_span (P:Mat33) :
    Submodule.span ℝ (Set.range (aProjectorUFrame P))=Submodule.map polyToE32
      (aOld (prefixCoords (acProjectorPrefixCoords .square16 P))
        (aProjectorFifthRead P 0) (aProjectorFifthRead P 1) (aProjectorFifthRead P 2)
        (eplusPoly (aProjectorFifthRead P 3) (aProjectorFifthRead P 4) (aProjectorFifthRead P 5))) := by
  unfold aProjectorUFrame aProjectorMVec
  rw [aFifthParamsVec_poly]
  exact aUFrame_span _ _ _ _ _

theorem aProjectorUFrame_independent (P:Mat33)
    (hD0:(prefixCoords (acProjectorPrefixCoords .square16 P)).D0_drop≠0) :
    LinearIndependent ℝ (aProjectorUFrame P) := by
  unfold aProjectorUFrame aProjectorMVec
  rw [aFifthParamsVec_poly]
  exact aUFrame_independent _ _ _ _ ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩) hD0

theorem aProjectorUFrame_contAt {P:Mat33} (hd:(pivotBlock8 (shapePiv8 .square16) P).det≠0)
    (hω:(prefixCoords (acProjectorPrefixCoords .square16 P)).h+aProjectorFifthRead P 0-
      (prefixCoords (acProjectorPrefixCoords .square16 P)).d0≠0)
    (hD:(prefixCoords (acProjectorPrefixCoords .square16 P)).D_guard (aProjectorFifthRead P 0) (aProjectorFifthRead P 1)≠0) :
    ContinuousAt aProjectorUFrame P := by
  rw [continuousAt_pi]
  intro i
  fin_cases i
  · change ContinuousAt (fun _ : Mat33=>polyToE32 (1:ℝ[X])) P
    exact continuousAt_const
  · change ContinuousAt (fun _ : Mat33=>polyToE32 X) P
    exact continuousAt_const
  · change ContinuousAt (fun _ : Mat33=>polyToE32 S_poly) P
    exact continuousAt_const
  · change ContinuousAt (fun _ : Mat33=>polyToE32 Q_poly) P
    exact continuousAt_const
  · exact continuous_centeredHVec.continuousAt.comp (acProjectorPrefixCoords_continuousAt _ hd)
  · exact continuous_centeredTVec.continuousAt.comp (acProjectorPrefixCoords_continuousAt _ hd)
  · exact aProjectorMVec_contAt hd hω hD

theorem aProjectorSquareQuotient_contAt {P:Mat33} (hd:(pivotBlock8 (shapePiv8 .square16) P).det≠0)
    (hω:(prefixCoords (acProjectorPrefixCoords .square16 P)).h+aProjectorFifthRead P 0-
      (prefixCoords (acProjectorPrefixCoords .square16 P)).d0≠0)
    (hD:(prefixCoords (acProjectorPrefixCoords .square16 P)).D_guard (aProjectorFifthRead P 0) (aProjectorFifthRead P 1)≠0)
    (hD0:(prefixCoords (acProjectorPrefixCoords .square16 P)).D0_drop≠0) :
    ContinuousAt aProjectorSquareQuotient P := by
  have hM:=aProjectorMVec_contAt hd hω hD
  have hmean:=aProjectorMeanRead_contAt hd hω hD hD0
  have hB:=continuous_aSquareFullFrame.continuousAt.comp (acProjectorPrefixCoords_continuousAt _ hd)
  have hMv:ContinuousAt aProjectorMeanVec P := hM.add
    (edgeCompVec_continuous.continuousAt.comp (hB.prodMk hmean))
  have hY:=aProjectorYVec_contAt hd
  have hp:ContinuousAt (fun Q=>vecProd32 (aProjectorMeanVec Q) (aProjectorMeanVec Q)) P := by
    change ContinuousAt ((fun z:E32×E32=>vecProd32 z.1 z.2) ∘ (fun Q:Mat33=>(aProjectorMeanVec Q,aProjectorMeanVec Q))) P
    exact continuous_vecProd32.continuousAt.comp (hMv.prodMk hMv)
  have hAnn:ContinuousAt (fun Q=>gramAnnMatrix (aProjectorUFrame Q)) P :=
    ContinuousAt.comp (f:=aProjectorUFrame) (gramAnnMatrix_continuousAt (aProjectorUFrame_independent P hD0)) (aProjectorUFrame_contAt hd hω hD)
  have hmv : Continuous (fun z:Mat33×E32=>matVec33 z.1 z.2) := by
    open StructureCompetition.SemiGeometry StructureCompetition.RealProjection in
    exact pmap_continuous pmap_matVec33
  exact hmv.continuousAt.comp (hAnn.prodMk (hp.sub hY))

#print axioms aProjectorSquareQuotient_contAt
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

-- Source DropUnion.AActualFifthAB
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
lemma aFifth_AB_exact (p:PrefixParams) (a b ω pQ pS pX:ℝ) {M:ℝ[X]}
    (hM:M-M_A_poly p a b ω (eplusPoly pQ pS pX)∈V_sub p) :
    aReadA p M=a ∧ aReadB p M=b := by
  let E := eplusPoly pQ pS pX
  let e := monicQuartic a b
  let v := M-M_A_poly p a b ω E
  have hv:v∈V_sub p := hM
  have hvc := (mem_V_sub_props p hv).1
  have hEq : M=T_drop p*e+C ω*(H_drop p*e)+E*e+v := by
    unfold v M_A_poly
    ring
  have hHcap:=hasCap_mul (hasCap_H p) (hasCap_monicQuartic a b)
  have hEcap:=hasCap_mul (hasCap_eplus pQ pS pX) (hasCap_monicQuartic a b)
  have ha : aReadA p M=a := by
    rw [aReadA,hEq,coeff_add,coeff_add,coeff_add,coeff_C_mul,
      hHcap 14 (by decide),hEcap 14 (by decide),hvc 14 (by decide),(aT_mul_e_coeff p a b).1]
    ring
  have hb : aReadB p M=b := by
    rw [aReadB,hEq,coeff_add,coeff_add,coeff_add,coeff_C_mul,
      hHcap 13 (by decide),hEcap 13 (by decide),hvc 13 (by decide),(aT_mul_e_coeff p a b).2]
    ring
  exact ⟨ha,hb⟩

theorem aProjectorFifth_AB_actual (u:Fin 25→ℝ) :
    aProjectorFifthRead (normProj25 .square16 u) 0=aShiftA u ∧
    aProjectorFifthRead (normProj25 .square16 u) 1=aShiftB u := by
  let P:=normProj25 .square16 u
  let M := (vecPoly32 (acCanonicalBasis .square16 P 6)).comp (X+C (bCenter u))
  have hd := actual_norm_pivot_det .square16 u
  have hc : acProjectorCenter .square16 P=bCenter u :=
    acProjectorCenter_cross _ _ u (acCanonical_cross_lower_diff .square16 .square16 u hd)
  have hp:=acCanonicalPrefix_actual .square16 u
  have hm : bShiftLin (bCenter u) (normPolyBasis25 .square16 u 6-vecPoly32 (acCanonicalBasis .square16 P 6)) ∈
      Submodule.map (bShiftLin (bCenter u)) (normPrefixSpan .product20 u 6) := Submodule.mem_map_of_mem (aFifth_canonical_lower_diff u)
  rw [bCenter_prefix_span] at hm
  change ((normPolyBasis25 .square16 u 6-vecPoly32 (acCanonicalBasis .square16 P 6)).comp
    (X+C (bCenter u)))∈V_sub (bCenteredPrefix u) at hm
  rw [sub_comp] at hm
  have hM : M-M_A_poly (bCenteredPrefix u) (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u)∈V_sub (bCenteredPrefix u) := by
    have hv:=Submodule.sub_mem _ (aShiftFifth_mod_V u) hm
    have he : (normPolyBasis25 .square16 u 6).comp (X+C (bCenter u))-
      M_A_poly (bCenteredPrefix u) (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u)-
      ((normPolyBasis25 .square16 u 6).comp (X+C (bCenter u))-M)=
      M-M_A_poly (bCenteredPrefix u) (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u) := by ring
    exact he ▸ hv
  unfold aProjectorFifthRead aVecReadAll aProjectorFifthInput aProjectorFifthVec
  rw [hc]
  change aReadA (prefixCoords (acProjectorPrefixCoords .square16 P)) M=aShiftA u ∧ aReadB (prefixCoords (acProjectorPrefixCoords .square16 P)) M=aShiftB u

  rw [hp]
  exact aFifth_AB_exact _ _ _ _ _ _ _ hM

#print axioms aProjectorFifth_AB_actual
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5

-- Source DropUnion.AProjectorXEndLimit
section PhysicalPart6
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
open scoped Matrix
noncomputable section

def aActualRawSquareRep (u:Fin 25→ℝ) (x:Fin 5→ℝ) : Prop :=
    aProjectorSquareQuotient (normProj25 .square16 u)=
        gramAnn (aProjectorUFrame (normProj25 .square16 u))
          (vecProd32 (edgeCompVec (aSquareFullFrame (bCenteredPrefix u)) x)
            (edgeCompVec (aSquareFullFrame (bCenteredPrefix u)) x))

theorem aActualRawSquareRep_exists (u:Fin 25→ℝ)
    (hω:(bCenteredPrefix u).h+aShiftA u-(bCenteredPrefix u).d0≠0)
    (hD:(bCenteredPrefix u).D_guard (aShiftA u) (aShiftB u)≠0)
    (hD0:(bCenteredPrefix u).D0_drop≠0) :
    ∃ x, aActualRawSquareRep u x := by
  obtain ⟨x,hx⟩:=aProjectorSquareQuotient_actual u hω hD hD0
  refine ⟨x,?_⟩
  unfold aActualRawSquareRep
  rw [hx]
  congr 2
  unfold aProjectorUFrame aProjectorMVec
  rw [aFifthParamsVec_poly,aProjectorFifth_actual _ hω hD]
  unfold aFifthParamsPoly aUFrame centeredHVec centeredTVec aShiftP
  dsimp only
  rw [acCanonicalPrefix_actual]
  rfl

theorem aProjectorXEnd_limit {u:ℕ→Fin 25→ℝ} {P0:Mat33}
    (hP:Tendsto (fun n=>normProj25 .square16 (u n)) atTop (𝓝 P0))
    (hd:(pivotBlock8 (shapePiv8 .square16) P0).det≠0)
    (hω:(prefixCoords (acProjectorPrefixCoords .square16 P0)).h+aProjectorFifthRead P0 0-
      (prefixCoords (acProjectorPrefixCoords .square16 P0)).d0≠0)
    (hD:(prefixCoords (acProjectorPrefixCoords .square16 P0)).D_guard (aProjectorFifthRead P0 0) (aProjectorFifthRead P0 1)≠0)
    (hD0:(prefixCoords (acProjectorPrefixCoords .square16 P0)).D0_drop≠0)
    (hχ:2*(prefixCoords (acProjectorPrefixCoords .square16 P0)).chi≠
      (prefixCoords (acProjectorPrefixCoords .square16 P0)).h*(prefixCoords (acProjectorPrefixCoords .square16 P0)).B)
    {kT kH:ℝ} (hk:kT≠0) {F:ℝ[X]} (hF:F∈EPlus_sub)
    (hY0:aProjectorSquareQuotient P0=
      gramAnn (aProjectorUFrame P0) (polyToE32 (X*aN (prefixCoords (acProjectorPrefixCoords .square16 P0)) kT kH F))) :
    ∃ x:ℕ→Fin 5→ℝ, (∀ᶠ n in atTop,aActualRawSquareRep (u n) (x n)) ∧
      Tendsto (fun n=>(x n 4)⁻¹) atTop (𝓝 0) ∧
      Tendsto (fun n=>x n 4 • (fun i=>x n (aAxisOther false i))) atTop
        (𝓝 (edgeLeftInverse (movingEdgeColumns (aProjectorUFrame P0)
          (aEdgeCompFrame (prefixCoords (acProjectorPrefixCoords .square16 P0)) false)
          ((2:ℝ) • edgeAxisVec false))*ᵥ aProjectorSquareQuotient P0)) := by
  classical
  let P:=fun n=>normProj25 .square16 (u n)
  let z:=fun n=>acProjectorPrefixCoords .square16 (P n)
  let z0:=acProjectorPrefixCoords .square16 P0
  let v:=fun n=>aProjectorFifthRead (P n)
  let v0:=aProjectorFifthRead P0
  have hz:Tendsto z atTop (𝓝 z0) := (acProjectorPrefixCoords_continuousAt _ hd).tendsto.comp hP
  have hg:=aProjectorRead_guards P0 ⟨hω,hD⟩
  have hv:Tendsto v atTop (𝓝 v0) := (aProjectorFifthRead_contAt hd hg.1 hg.2).tendsto.comp hP
  have hωfun:Continuous (fun w:(Fin 8→ℝ)×(Fin 6→ℝ)=>(prefixCoords w.1).h+w.2 0-(prefixCoords w.1).d0) := by
    unfold prefixCoords;fun_prop
  have hDfun:Continuous (fun w:(Fin 8→ℝ)×(Fin 6→ℝ)=>(prefixCoords w.1).D_guard (w.2 0) (w.2 1)) := by
    unfold PrefixParams.D_guard prefixCoords
    fun_prop
  have hD0fun:Continuous (fun z:Fin 8→ℝ=>(prefixCoords z).D0_drop) := by
    unfold PrefixParams.D0_drop PrefixParams.D_guard PrefixParams.delta PrefixParams.eps prefixCoords
    fun_prop
  have hωn:= (hωfun.continuousAt.tendsto.comp (hz.prodMk_nhds hv)).eventually_ne hω
  have hDn:= (hDfun.continuousAt.tendsto.comp (hz.prodMk_nhds hv)).eventually_ne hD
  have hD0n:= (hD0fun.continuousAt.tendsto.comp hz).eventually_ne hD0
  have hRaw:∀ᶠ n in atTop,∃ x,aActualRawSquareRep (u n) x := by
    filter_upwards [hωn,hDn,hD0n] with n ho hd' h0
    have hAB:=aProjectorFifth_AB_actual (u n)
    change (prefixCoords (z n)).h+v n 0-(prefixCoords (z n)).d0≠0 at ho
    change (prefixCoords (z n)).D_guard (v n 0) (v n 1)≠0 at hd'
    change (prefixCoords (z n)).D0_drop≠0 at h0
    dsimp only [z,v,P] at ho hd' h0
    rw [acCanonicalPrefix_actual,hAB.1] at ho
    rw [acCanonicalPrefix_actual,hAB.1,hAB.2] at hd'
    rw [acCanonicalPrefix_actual] at h0
    exact aActualRawSquareRep_exists _ ho hd' h0
  let x:ℕ→Fin 5→ℝ:=fun n=>if h:∃ q,aActualRawSquareRep (u n) q then Classical.choose h else 0
  have hx:∀ᶠ n in atTop,aActualRawSquareRep (u n) (x n) := hRaw.mono fun n h=>by
    simp only [x,dite_eq_left h]; exact Classical.choose_spec h
  let G:=fun n=>aProjectorUFrame (P n)
  let G0:=aProjectorUFrame P0
  have hGT:Tendsto G atTop (𝓝 G0) := (aProjectorUFrame_contAt hd hω hD).tendsto.comp hP
  have hU:∀ᶠ n in atTop,LinearIndependent ℝ (G n)∧
    Submodule.span ℝ (range (G n))=Submodule.map polyToE32
      (aOld (prefixCoords (z n)) (v n 0) (v n 1) (v n 2) (eplusPoly (v n 3) (v n 4) (v n 5))) := by
    filter_upwards [hD0n] with n hn
    exact ⟨aProjectorUFrame_independent _ hn,aProjectorUFrame_span _⟩
  have hY:Tendsto (fun n=>aProjectorSquareQuotient (P n)) atTop (𝓝 (aProjectorSquareQuotient P0)) :=
    (aProjectorSquareQuotient_contAt hd hω hD hD0).tendsto.comp hP
  have hYeq:∀ᶠ n in atTop,aProjectorSquareQuotient (P n)=
      gramAnn (G n) (vecProd32 (edgeCompVec (aSquareFullFrame (prefixCoords (z n))) (x n))
        (edgeCompVec (aSquareFullFrame (prefixCoords (z n))) (x n))) := by
    filter_upwards [hx] with n hn
    unfold aActualRawSquareRep at hn
    dsimp only [P,G,z]
    rwa [acCanonicalPrefix_actual]
  have hYn:=hY.congr' hYeq
  rw [hY0] at hYn
  have hlim:=aActualXEnd_limit hz hD0 hχ (v0 0) (v0 1) (v0 2) (v0 3) (v0 4) (v0 5)
    (aProjectorUFrame_independent _ hD0) hGT (aProjectorUFrame_span P0) hU x hk hF hYn
  refine ⟨x,hx, hlim.1,?_⟩
  rw [hY0]
  exact hlim.2

#print axioms aProjectorXEnd_limit
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart6
