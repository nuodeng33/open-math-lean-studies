module
public import Ch4Geom.M048
public import Ch4Geom.M046
public import Ch4Geom.M035

-- Source DropUnion.AActualHalfSquare
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

theorem aHalf_square_formula (u:Fin 25→ℝ) (v:Fin 5→ℝ)
    (hω:(bCenteredPrefix u).h+aShiftA u-(bCenteredPrefix u).d0≠0)
    (hD:(bCenteredPrefix u).D_guard (aShiftA u) (aShiftB u)≠0)
    (hD0:(bCenteredPrefix u).D0_drop≠0) :
    let p:=bCenteredPrefix u
    let P:=aHalfProj u v (aEdgeK u)
    aProjectorSquareQuotient (P 0)=
      gramAnn (aProjectorUFrame (P 0)) (polyToE32 (X*aN p 2 (2*(bCenterT8 u+u 14+1))
        (eplusPoly (2*(bCenterT4 u+(u 14+1)*bCenteredH4 u))
          (2*(bCenterT2 u+(u 14+1)*bCenteredH2 u))
          (2*(bCenterT1 u+(u 14+1)*bCenteredH1 u))))) := by
  intro p P
  let K:=aHalfKCentered u
  let G:=aProjectorUFrame (P 0)
  let l:=𝓝[Set.Ioi (0:ℝ)] 0
  have : NeBot l := mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioi]; exact le_rfl)
  have hp:=aHalf_prefix_readback u v (aEdgeK u)
  have hv:=aHalf_fifth_readback u v (aEdgeK u) hω hD
  have hd:=aHalfProj_pivot u v (aEdgeK u) 0
  have hω':(prefixCoords (acProjectorPrefixCoords .square16 (P 0))).h+aProjectorFifthRead (P 0) 0-
    (prefixCoords (acProjectorPrefixCoords .square16 (P 0))).d0≠0:=by rw [hp,hv]; exact hω
  have hD':(prefixCoords (acProjectorPrefixCoords .square16 (P 0))).D_guard (aProjectorFifthRead (P 0) 0)
    (aProjectorFifthRead (P 0) 1)≠0:=by rw [hp,hv]; exact hD
  have hD0':(prefixCoords (acProjectorPrefixCoords .square16 (P 0))).D0_drop≠0:=by rw [hp];exact hD0
  have hU:G=aUFrame p (M_A_poly p (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u)):=by
    unfold G aProjectorUFrame aProjectorMVec
    rw [aFifthParamsVec_poly,hv]
    dsimp only
    unfold centeredHVec centeredTVec aFifthParamsPoly aUFrame
    rw [hp]
    rfl
  have ht:Tendsto P l (𝓝 (P 0)) := (continuous_aHalfProj u v (aEdgeK u)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hQ: Tendsto (fun τ=>aProjectorSquareQuotient (P τ)) l (𝓝 (aProjectorSquareQuotient (P 0))) :=
    (aProjectorSquareQuotient_contAt hd hω' hD' hD0').tendsto.comp ht
  have hEq : ∀ᶠ τ in l,aProjectorSquareQuotient (P τ)=
      τ • gramAnn G (polyToE32 (K^2))+
      gramAnn G (polyToE32 (2*X*K)) := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hτ':0<τ := hτ
    let w:=aHalfNorm u v (aEdgeK u) τ
    change aProjectorSquareQuotient (aHalfProj u v (aEdgeK u) τ)=_
    rw [aHalfProj_eq_actual_norm u v (aEdgeK u) hτ',aProjectorSquareQuotient_explicit w hω hD hD0,aHalf_difference,hU]
    change gramAnn (aUFrame p (M_A_poly p (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u)))
       (polyToE32 ((C (Real.sqrt τ)*K+C ((Real.sqrt τ)⁻¹)*X)^2))=_
    rw [←hU]
    have hsq:=Real.sq_sqrt hτ'.le
    have hs:Real.sqrt τ≠0 := (Real.sqrt_pos.2 hτ').ne'
    have hinv:(Real.sqrt τ)*(Real.sqrt τ)⁻¹=1 := mul_inv_cancel₀ hs
    have he: (C (Real.sqrt τ)*K+C ((Real.sqrt τ)⁻¹)*X)^2 =
        C τ*K^2+2*X*K+C (((Real.sqrt τ)⁻¹)^2)*S_poly := by
      have hcs : C (Real.sqrt τ)^2=C τ:=by rw [←map_pow,hsq]
      have hci : C (Real.sqrt τ)*C ((Real.sqrt τ)⁻¹) = (1:ℝ[X]) := by rw [←map_mul,hinv,map_one]
      rw [S_poly,map_pow]
      calc
        _=C (Real.sqrt τ)^2*K^2+2*(C (Real.sqrt τ)*C ((Real.sqrt τ)⁻¹))*(X*K)+C ((Real.sqrt τ)⁻¹)^2*X^2:=by ring
        _=_:=by rw [hcs,hci];ring
    rw [he,←poly_smul,←poly_smul,map_add,map_add,map_smul,map_smul,map_add,map_add,map_smul,map_smul]
    have hzero:gramAnn (G) (polyToE32 S_poly)=0 :=
      (gramAnn_ker_iff (aProjectorUFrame_independent (P 0) hD0') _).mpr (by rw [aProjectorUFrame_span]; exact Submodule.mem_map_of_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨2,rfl⟩)))
    rw [hzero,smul_zero,add_zero]
  have hcont : Continuous (fun τ:ℝ=>τ • gramAnn G (polyToE32 (K^2))+
      gramAnn G (polyToE32 (2*X*K))) :=
    (continuous_id.smul continuous_const).add continuous_const
  have hlim:= hcont.continuousAt.tendsto.mono_left (show l≤𝓝 0 from nhdsWithin_le_nhds)
  have heq:=tendsto_nhds_unique hQ (hlim.congr' (EventuallyEq.symm hEq))
  rw [zero_smul,zero_add] at heq
  rw [heq]
  congr 2
  unfold K aHalfKCentered aN eplusPoly
  simp only [map_mul,map_one,map_ofNat]
  ring

#print axioms aHalf_square_formula
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source DropUnion.AActualHalfLimit
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
open scoped Matrix
noncomputable section

theorem aActualHalf_limit (u0:Fin 25→ℝ) (v:Fin 5→ℝ)
    (hω:(bCenteredPrefix u0).h+aShiftA u0-(bCenteredPrefix u0).d0≠0)
    (hD:(bCenteredPrefix u0).D_guard (aShiftA u0) (aShiftB u0)≠0)
    (hD0:(bCenteredPrefix u0).D0_drop≠0)
    (hχ:2*(bCenteredPrefix u0).chi≠(bCenteredPrefix u0).h*(bCenteredPrefix u0).B)
    {u:ℕ→Fin 25→ℝ}
    (hP:Tendsto (fun n=>normProj25 .square16 (u n)) atTop (𝓝 (aHalfProj u0 v (aEdgeK u0) 0))) :
    let P0:=aHalfProj u0 v (aEdgeK u0) 0
    let p0:=bCenteredPrefix u0
    let K0:=edgeLeftInverse (movingEdgeColumns (aProjectorUFrame P0) (aEdgeCompFrame p0 false)
      ((2:ℝ) • edgeAxisVec false))*ᵥ aProjectorSquareQuotient P0
    ∃ x:ℕ→Fin 5→ℝ, (∀ᶠ n in atTop,aActualRawSquareRep (u n) (x n)) ∧
      Tendsto (fun n=>(x n 4)⁻¹) atTop (𝓝 0) ∧
      Tendsto (fun n=>x n 4 • (fun i=>x n (aAxisOther false i))) atTop (𝓝 K0) := by
  intro P0 p0 K0
  have hp:=aHalf_prefix_readback u0 v (aEdgeK u0)
  have hv:=aHalf_fifth_readback u0 v (aEdgeK u0) hω hD
  have hω':(prefixCoords (acProjectorPrefixCoords .square16 P0)).h+aProjectorFifthRead P0 0-
    (prefixCoords (acProjectorPrefixCoords .square16 P0)).d0≠0:=by rw [hp,hv]; exact hω
  have hD':(prefixCoords (acProjectorPrefixCoords .square16 P0)).D_guard (aProjectorFifthRead P0 0)
    (aProjectorFifthRead P0 1)≠0:=by rw [hp,hv]; exact hD
  have hD0':(prefixCoords (acProjectorPrefixCoords .square16 P0)).D0_drop≠0:=by rw [hp];exact hD0
  have hχ':2*(prefixCoords (acProjectorPrefixCoords .square16 P0)).chi≠
    (prefixCoords (acProjectorPrefixCoords .square16 P0)).h*(prefixCoords (acProjectorPrefixCoords .square16 P0)).B:=by rw [hp];exact hχ
  let F:=eplusPoly (2*(bCenterT4 u0+(u0 14+1)*bCenteredH4 u0))
    (2*(bCenterT2 u0+(u0 14+1)*bCenteredH2 u0))
    (2*(bCenterT1 u0+(u0 14+1)*bCenteredH1 u0))
  have hF:F∈EPlus_sub := (mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  have hY:aProjectorSquareQuotient P0=
    gramAnn (aProjectorUFrame P0) (polyToE32
      (X*aN (prefixCoords (acProjectorPrefixCoords .square16 P0)) 2 (2*(bCenterT8 u0+u0 14+1)) F)) := by
    rw [hp]
    exact aHalf_square_formula u0 v hω hD hD0
  have h:= aProjectorXEnd_limit hP (aHalfProj_pivot u0 v (aEdgeK u0) 0)
    hω' hD' hD0' hχ' (by norm_num : (2:ℝ)≠0) hF hY
  rw [hp] at h
  exact h

#print axioms aActualHalf_limit
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source DropUnion.AProjectorXEndAllRep
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
open scoped Matrix
noncomputable section
theorem aProjectorXEnd_allRep_limit {u:ℕ→Fin 25→ℝ} {P0:Mat33}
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
    ∀ x:ℕ→Fin 5→ℝ, (∀ᶠ n in atTop,aActualRawSquareRep (u n) (x n)) →
      Tendsto (fun n=>(x n 4)⁻¹) atTop (𝓝 0) ∧
      Tendsto (fun n=>x n 4 • (fun i=>x n (aAxisOther false i))) atTop
        (𝓝 (edgeLeftInverse (movingEdgeColumns (aProjectorUFrame P0)
          (aEdgeCompFrame (prefixCoords (acProjectorPrefixCoords .square16 P0)) false)
          ((2:ℝ) • edgeAxisVec false))*ᵥ aProjectorSquareQuotient P0)) := by
  intro x hx
  let P:=fun n=>normProj25 .square16 (u n)
  let z:=fun n=>acProjectorPrefixCoords .square16 (P n)
  let z0:=acProjectorPrefixCoords .square16 P0
  let v:=fun n=>aProjectorFifthRead (P n)
  let v0:=aProjectorFifthRead P0
  have hz:Tendsto z atTop (𝓝 z0) := (acProjectorPrefixCoords_continuousAt _ hd).tendsto.comp hP
  have hD0fun:Continuous (fun z:Fin 8→ℝ=>(prefixCoords z).D0_drop) := by
    unfold PrefixParams.D0_drop PrefixParams.D_guard PrefixParams.delta PrefixParams.eps prefixCoords
    fun_prop
  have hD0n:= (hD0fun.continuousAt.tendsto.comp hz).eventually_ne hD0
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
  refine ⟨hlim.1,?_⟩
  rw [hY0]
  exact hlim.2


#print axioms aProjectorXEnd_allRep_limit
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source DropUnion.CActualHalfLimit
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
open scoped Matrix
noncomputable section

theorem cActualHalf_limit (u0:Fin 25→ℝ) (v:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ)
    (hD:(bCenteredPrefix u0).D0_drop≠0)
    (hχ:2*(bCenteredPrefix u0).chi≠(bCenteredPrefix u0).h*(bCenteredPrefix u0).B)
    {u:ℕ→Fin 25→ℝ}
    (hP:Tendsto (fun n=>normProj25 .product24 (u n)) atTop (𝓝 (cHalfProj u0 v cEdgeK a b 0))) :
    let P0:=cHalfProj u0 v cEdgeK a b 0
    let p0:=bCenteredPrefix u0
    let K0:=edgeLeftInverse (movingEdgeColumns (cVFrame p0) (cEdgeCompFrame p0 false)
      ((2:ℝ) • edgeAxisVec false))*ᵥ cProjectorSquareQuotient P0
    Tendsto (fun n=>(cActualNCoords (u n) 3)⁻¹) atTop (𝓝 0) ∧
    Tendsto (fun n=>cActualNCoords (u n) 3 • (fun i=>cActualNCoords (u n) (cAxisOther false i))) atTop (𝓝 K0) := by
  intro P0 p0 K0
  have hp:=cHalf_prefix_readback u0 v cEdgeK a b
  have hD':(prefixCoords (acProjectorPrefixCoords .product24 P0)).D0_drop≠0:=by rw [hp];exact hD
  have hχ':2*(prefixCoords (acProjectorPrefixCoords .product24 P0)).chi≠
    (prefixCoords (acProjectorPrefixCoords .product24 P0)).h*(prefixCoords (acProjectorPrefixCoords .product24 P0)).B:=by rw [hp];exact hχ
  let F:=eplusPoly (2*bCenteredH4 u0) (2*bCenteredH2 u0) (2*bCenteredH1 u0)
  have hF:F∈EPlus_sub := (mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  have hY:cProjectorSquareQuotient P0=
    gramAnn (cVFrame (prefixCoords (acProjectorPrefixCoords .product24 P0)))
      (polyToE32 (X*lowN (prefixCoords (acProjectorPrefixCoords .product24 P0)) 2 F)):=by
    rw [hp]
    exact cHalf_square_formula u0 v a b hD
  have h:= cProjectorXEnd_limit hP (cHalfProj_pivot u0 v cEdgeK a b 0) hD' hχ'
    (by norm_num : (2:ℝ)≠0) hF hY
  dsimp only at h
  rw [hp] at h
  exact h

#print axioms cActualHalf_limit
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

-- Source DropUnion.ActualHalfNearby
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
open scoped Matrix
noncomputable section

/-- A uniform neighborhood for all representatives follows from the complete
sequence theorem, not from arbitrary choice of a single representative. -/
theorem local_all_of_seq {X A B:Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    (s:Set X) (f:X→A) (g:X→B) (a:A) (b:B)
    (hs:∀ x:ℕ→X,(∀ n,x n∈s)→Tendsto (f∘x) atTop (𝓝 a)→Tendsto (g∘x) atTop (𝓝 b)) :
    ∀ ε>0,∃ δ>0,∀ x∈s,dist (f x) a<δ→dist (g x) b<ε := by
  classical
  intro ε hε
  by_contra hn
  push Not at hn
  have hchoose (n:ℕ):∃ x∈s,dist (f x) a<1/((n:ℝ)+1) ∧ ε≤dist (g x) b :=
    hn (1/((n:ℝ)+1)) (by positivity)
  choose x hxs hxf hxg using hchoose
  have hp:Tendsto (f∘x) atTop (𝓝 a):=by
    apply Metric.tendsto_atTop.mpr
    intro e he
    obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)) e he
    refine ⟨N,fun n hn=>lt_trans (hxf n) ?_⟩
    have h:=hN n hn
    change dist (1/((n:ℝ)+1)) 0<e at h
    rwa [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at h
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp (hs x hxs hp) ε hε
  exact (not_lt_of_ge (hxg N)) (hN N le_rfl)

def cRawHalfRead (u:Fin 25→ℝ) : ℝ×(Fin 3→ℝ) :=
  ((cActualNCoords u 3)⁻¹,cActualNCoords u 3 • (fun i=>cActualNCoords u (cAxisOther false i)))

theorem cActualHalf_nearby (u0:Fin 25→ℝ) (v:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ)
    (hD:(bCenteredPrefix u0).D0_drop≠0)
    (hχ:2*(bCenteredPrefix u0).chi≠(bCenteredPrefix u0).h*(bCenteredPrefix u0).B) :
    let P0:=cHalfProj u0 v cEdgeK a b 0
    let K0:=edgeLeftInverse (movingEdgeColumns (cVFrame (bCenteredPrefix u0))
      (cEdgeCompFrame (bCenteredPrefix u0) false) ((2:ℝ) • edgeAxisVec false))*ᵥ cProjectorSquareQuotient P0
    ∀ ε>0,∃ δ>0,∀ u:Fin 25→ℝ, dist (normProj25 .product24 u) P0<δ →
      dist (cRawHalfRead u) (0,K0)<ε := by
  intro P0 K0 ε he
  obtain ⟨δ,hd,hnear⟩:=local_all_of_seq Set.univ (normProj25 .product24) cRawHalfRead P0 (0,K0)
    (fun u _ hP=>by
      have h:=cActualHalf_limit u0 v a b hD hχ hP
      exact h.1.prodMk_nhds h.2) ε he
  exact ⟨δ,hd,fun u=>hnear u (mem_univ _)⟩

def aRawHalfRead (x:Fin 5→ℝ) : ℝ×(Fin 4→ℝ) :=
  ((x 4)⁻¹,x 4 • (fun i=>x (aAxisOther false i)))

theorem aActualHalf_nearby (u0:Fin 25→ℝ) (v:Fin 5→ℝ)
    (hω:(bCenteredPrefix u0).h+aShiftA u0-(bCenteredPrefix u0).d0≠0)
    (hD:(bCenteredPrefix u0).D_guard (aShiftA u0) (aShiftB u0)≠0)
    (hD0:(bCenteredPrefix u0).D0_drop≠0)
    (hχ:2*(bCenteredPrefix u0).chi≠(bCenteredPrefix u0).h*(bCenteredPrefix u0).B) :
    let P0:=aHalfProj u0 v (aEdgeK u0) 0
    let K0:=edgeLeftInverse (movingEdgeColumns (aProjectorUFrame P0) (aEdgeCompFrame (bCenteredPrefix u0) false)
      ((2:ℝ) • edgeAxisVec false))*ᵥ aProjectorSquareQuotient P0
    ∀ ε>0,∃ δ>0,∀ (u:Fin 25→ℝ) (x:Fin 5→ℝ),
      aActualRawSquareRep u x → dist (normProj25 .square16 u) P0<δ→dist (aRawHalfRead x) (0,K0)<ε := by
  intro P0 K0
  have hp:=aHalf_prefix_readback u0 v (aEdgeK u0)
  have hv:=aHalf_fifth_readback u0 v (aEdgeK u0) hω hD
  have hω':(prefixCoords (acProjectorPrefixCoords .square16 P0)).h+aProjectorFifthRead P0 0-
    (prefixCoords (acProjectorPrefixCoords .square16 P0)).d0≠0:=by rw [hp,hv]; exact hω
  have hD':(prefixCoords (acProjectorPrefixCoords .square16 P0)).D_guard (aProjectorFifthRead P0 0)
    (aProjectorFifthRead P0 1)≠0:=by rw [hp,hv]; exact hD
  have hD0':(prefixCoords (acProjectorPrefixCoords .square16 P0)).D0_drop≠0:=by rw [hp];exact hD0
  have hχ':2*(prefixCoords (acProjectorPrefixCoords .square16 P0)).chi≠
    (prefixCoords (acProjectorPrefixCoords .square16 P0)).h*(prefixCoords (acProjectorPrefixCoords .square16 P0)).B:=by rw [hp];exact hχ
  let F:=eplusPoly (2*(bCenterT4 u0+(u0 14+1)*bCenteredH4 u0))
    (2*(bCenterT2 u0+(u0 14+1)*bCenteredH2 u0))
    (2*(bCenterT1 u0+(u0 14+1)*bCenteredH1 u0))
  have hF:F∈EPlus_sub := (mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  have hY:aProjectorSquareQuotient P0=
    gramAnn (aProjectorUFrame P0) (polyToE32
      (X*aN (prefixCoords (acProjectorPrefixCoords .square16 P0)) 2 (2*(bCenterT8 u0+u0 14+1)) F)) := by
    rw [hp]
    exact aHalf_square_formula u0 v hω hD hD0
  intro ε he
  let s:Set ((Fin 25→ℝ)×(Fin 5→ℝ)) := {z | aActualRawSquareRep z.1 z.2}
  obtain ⟨δ,hd,hnear⟩:=local_all_of_seq s (fun z=>normProj25 .square16 z.1)
    (fun z=>aRawHalfRead z.2) P0 (0,K0)
    (fun z hz hP=>by
      have h:=aProjectorXEnd_allRep_limit hP (aHalfProj_pivot u0 v (aEdgeK u0) 0)
        hω' hD' hD0' hχ' (by norm_num : (2:ℝ)≠0) hF hY (fun n=>(z n).2)
        (Eventually.of_forall hz)
      rw [hp] at h
      exact h.1.prodMk_nhds h.2) ε he
  exact ⟨δ,hd,fun u x hx=>hnear (u,x) hx⟩

#print axioms cActualHalf_nearby
#print axioms aActualHalf_nearby
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5

-- Source DropUnion.AActualNCoordinates
section PhysicalPart6
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

/-- The raw terminal difference itself (not an arbitrary quadratic preimage)
is read in the original centered V-plus coordinate basis. -/
def aActualNCoords (u:Fin 25→ℝ) : Fin 5→ℝ :=
  let p:=bCenteredPrefix u
  let N:=aActualDifference u
  let q:=N.coeff 12
  let j:=(N-C q*T_drop p).coeff 8
  let R:=N-C q*T_drop p-C j*H_drop p
  ![q,j,R.coeff 4,R.coeff 2,R.coeff 1]

theorem aActualNCoords_exact (u:Fin 25→ℝ) :
    let p:=bCenteredPrefix u
    let x:=aActualNCoords u
    aN p (x 0) (x 1) (eplusPoly (x 2) (x 3) (x 4))=aActualDifference u := by
  intro p x
  obtain ⟨_,_,hN,_⟩:=aActualTerminal_repr_explicit u
  obtain ⟨q,j,k,l,m,hEq⟩:=(mem_VPlus_iff p (aActualDifference u)).mp hN
  have hcoords:x=![q,j,k,l,m] := by
    unfold x aActualNCoords
    rw [hEq]
    dsimp only
    have hq:(C q*T_drop p+C j*H_drop p+eplusPoly k l m).coeff 12=q := by
      rw [coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_T_12,hasCap_H p 12 (by decide),
        hasCap_eplus k l m 12 (by decide),mul_one,mul_zero,add_zero,add_zero]
    rw [hq]
    have hj:(C q*T_drop p+C j*H_drop p+eplusPoly k l m-C q*T_drop p).coeff 8=j:=by
      rw [show C q*T_drop p+C j*H_drop p+eplusPoly k l m-C q*T_drop p=C j*H_drop p+eplusPoly k l m by ring,
        coeff_add,coeff_C_mul,coeff_H_8,hasCap_eplus k l m 8 (by decide),mul_one,add_zero]
    rw [hj]
    have hr:C q*T_drop p+C j*H_drop p+eplusPoly k l m-C q*T_drop p-C j*H_drop p=eplusPoly k l m:=by ring
    rw [hr]
    funext i;fin_cases i
    · rfl
    · rfl
    · simp [eplusPoly,Q_poly,S_poly,coeff_C_mul,coeff_X_pow]
    · simp [eplusPoly,Q_poly,S_poly,coeff_C_mul,coeff_X_pow]
    · simp [eplusPoly,Q_poly,S_poly,coeff_C_mul,coeff_X_pow]
  rw [hcoords,hEq]
  rfl

theorem aActualNCoords_valid (u:Fin 25→ℝ)
    (hω:(bCenteredPrefix u).h+aShiftA u-(bCenteredPrefix u).d0≠0)
    (hD:(bCenteredPrefix u).D_guard (aShiftA u) (aShiftB u)≠0)
    (hD0:(bCenteredPrefix u).D0_drop≠0) :
    aActualRawSquareRep u (aActualNCoords u) := by
  have hEq:=aProjectorSquareQuotient_explicit u hω hD hD0
  unfold aActualRawSquareRep
  rw [hEq,aSquareFullFrame_eq,aActualNCoords_exact]
  obtain ⟨_,_,hN,_⟩:=aActualTerminal_repr_explicit u
  have hNcap:HasCap 32 (aActualDifference u) :=
    hasCap_mono (by decide) (mem_V_sub_props _ (aVPlus_le_V _ hN)).1
  rw [vecProd32_poly _ _ hNcap hNcap,←pow_two]
  congr 2
  unfold aProjectorUFrame aProjectorMVec
  rw [aFifthParamsVec_poly,aProjectorFifth_actual _ hω hD]
  unfold aFifthParamsPoly aUFrame centeredHVec centeredTVec aShiftP
  dsimp only
  rw [acCanonicalPrefix_actual]
  rfl

#print axioms aActualNCoords_exact
#print axioms aActualNCoords_valid
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart6

-- Source DropUnion.ActualHalfBoundaryK
section PhysicalPart7
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
open scoped Matrix
noncomputable section

lemma cHalfK_vec (u:Fin 25→ℝ) :
    edgeCompVec (cEdgeCompFrame (bCenteredPrefix u) false)
      (![1,bCenteredH4 u,bCenteredH2 u]:Fin 3→ℝ)=
      polyToE32 (lowN (bCenteredPrefix u) 1 (eplusPoly (bCenteredH4 u) (bCenteredH2 u) 0)) := by
  unfold edgeCompVec cEdgeCompFrame cEdgeCompPoly lowN eplusPoly
  simp [Fin.sum_univ_succ,map_add,map_one,map_zero,←poly_smul,map_smul]

theorem cHalfK_exact (u:Fin 25→ℝ) (v:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ)
    (hD:(bCenteredPrefix u).D0_drop≠0) :
    let P:=cHalfProj u v cEdgeK a b 0
    let p:=bCenteredPrefix u
    edgeLeftInverse (movingEdgeColumns (cVFrame p) (cEdgeCompFrame p false)
      ((2:ℝ) • edgeAxisVec false))*ᵥ cProjectorSquareQuotient P =
      (![1,bCenteredH4 u,bCenteredH2 u]:Fin 3→ℝ) := by
  intro P p
  let K:Fin 3→ℝ:=![1,bCenteredH4 u,bCenteredH2 u]
  let R:=lowN p 1 (eplusPoly (bCenteredH4 u) (bCenteredH2 u) 0)
  let G:=cVFrame p
  have hG:=cVFrame_independent p hD
  have hF:=cActualEdgeColumns_injective p false hG (cVFrame_span p)
  have hRc:HasCap 8 R:=lowN_cap8 _ _ ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩)
  have hzero:gramAnn G (polyToE32 S_poly)=0 :=
    (gramAnn_ker_iff hG _).mpr (by rw [cVFrame_span];exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨2,rfl⟩))
  have hY:cProjectorSquareQuotient P=
      gramAnn G (vecProd32 ((2:ℝ) • edgeAxisVec false) (edgeCompVec (cEdgeCompFrame p false) K)) := by
    rw [cHalf_square_formula u v a b hD,cHalfK_vec]
    change gramAnn G (polyToE32 (X*lowN p 2 (eplusPoly (2*bCenteredH4 u) (2*bCenteredH2 u) (2*bCenteredH1 u)))) =
      gramAnn G (vecProd32 ((2:ℝ) • polyToE32 X) (polyToE32 R))
    rw [vecProd32_smul_left,vecProd32_poly _ _ (hasCap_mono (by decide) hasCap_X) (hasCap_mono (by decide) hRc)]
    have he:X*lowN p 2 (eplusPoly (2*bCenteredH4 u) (2*bCenteredH2 u) (2*bCenteredH1 u))=
      C 2*(X*R)+C (2*bCenteredH1 u)*S_poly := by
      unfold R lowN eplusPoly S_poly
      simp only [map_mul,map_zero,zero_mul,add_zero,map_one,map_ofNat]
      ring
    rw [he,←poly_smul,←poly_smul]
    simp only [map_add,map_smul,hzero,smul_zero,add_zero]
  exact (edge_limit_coordinates_unique G (cEdgeCompFrame p false) ((2:ℝ) • edgeAxisVec false) _ hF K hY).symm

#print axioms cHalfK_exact
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart7

-- Source DropUnion.AActualHalfBoundaryK
section PhysicalPart8
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
open scoped Matrix
noncomputable section

def aHalfActualComp (u:Fin 25→ℝ) : Fin 4→ℝ :=
  ![1,bCenterT8 u+u 14+1,bCenterT4 u+(u 14+1)*bCenteredH4 u,bCenterT2 u+(u 14+1)*bCenteredH2 u]

lemma aHalfK_vec (u:Fin 25→ℝ) :
    edgeCompVec (aEdgeCompFrame (bCenteredPrefix u) false) (aHalfActualComp u)=
      polyToE32 (aN (bCenteredPrefix u) 1 (bCenterT8 u+u 14+1)
        (eplusPoly (bCenterT4 u+(u 14+1)*bCenteredH4 u) (bCenterT2 u+(u 14+1)*bCenteredH2 u) 0)) := by
  let x:Fin 5→ℝ:=![1,bCenterT8 u+u 14+1,bCenterT4 u+(u 14+1)*bCenteredH4 u,
    bCenterT2 u+(u 14+1)*bCenteredH2 u,0]
  have hx:edgeCompVec (aSquareFullFrame (bCenteredPrefix u)) x=
    edgeCompVec (aEdgeCompFrame (bCenteredPrefix u) false) (aHalfActualComp u) := by
    unfold edgeCompVec
    rw [Fin.sum_univ_castSucc]
    have hz:x (Fin.last 4)=0:=rfl
    rw [hz,zero_smul,add_zero]
    apply Finset.sum_congr rfl
    intro i _
    fin_cases i <;> rfl
  rw [←hx,aSquareFullFrame_eq]
  rfl

theorem aHalfK_exact (u:Fin 25→ℝ) (v:Fin 5→ℝ)
    (hω:(bCenteredPrefix u).h+aShiftA u-(bCenteredPrefix u).d0≠0)
    (hD:(bCenteredPrefix u).D_guard (aShiftA u) (aShiftB u)≠0)
    (hD0:(bCenteredPrefix u).D0_drop≠0) :
    let P:=aHalfProj u v (aEdgeK u) 0
    let p:=bCenteredPrefix u
    edgeLeftInverse (movingEdgeColumns (aProjectorUFrame P) (aEdgeCompFrame p false)
      ((2:ℝ) • edgeAxisVec false))*ᵥ aProjectorSquareQuotient P = aHalfActualComp u := by
  intro P p
  let K:=aHalfActualComp u
  let R:=aN p 1 (bCenterT8 u+u 14+1)
    (eplusPoly (bCenterT4 u+(u 14+1)*bCenteredH4 u) (bCenterT2 u+(u 14+1)*bCenteredH2 u) 0)
  let G:=aProjectorUFrame P
  have hp:=aHalf_prefix_readback u v (aEdgeK u)
  have hv:=aHalf_fifth_readback u v (aEdgeK u) hω hD
  have hD0':(prefixCoords (acProjectorPrefixCoords .square16 P)).D0_drop≠0:=by rw [hp];exact hD0
  have hG:=aProjectorUFrame_independent P hD0'
  have hU:=aProjectorUFrame_span P
  rw [hp,hv] at hU
  have hU':Submodule.span ℝ (range G)=Submodule.map polyToE32
    (aOld p (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u)):=hU
  have hE:aShiftP u∈EPlus_sub := (mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  have hF:=aActualEdgeColumns_injective p _ _ _ hE false hG hU'
  have hRc:HasCap 12 R:=aN_cap _ _ _ ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩)
  have hzero:gramAnn G (polyToE32 S_poly)=0 :=
    (gramAnn_ker_iff hG _).mpr (by rw [hU'];exact Submodule.mem_map_of_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨2,rfl⟩)))
  have hY:aProjectorSquareQuotient P=
      gramAnn G (vecProd32 ((2:ℝ) • edgeAxisVec false) (edgeCompVec (aEdgeCompFrame p false) K)) := by
    rw [aHalf_square_formula u v hω hD hD0,aHalfK_vec]
    change _=gramAnn G (vecProd32 ((2:ℝ) • polyToE32 X) (polyToE32 R))
    rw [vecProd32_smul_left,vecProd32_poly _ _ (hasCap_mono (by decide) hasCap_X) (hasCap_mono (by decide) hRc)]
    have he:X*aN p 2 (2*(bCenterT8 u+u 14+1))
      (eplusPoly (2*(bCenterT4 u+(u 14+1)*bCenteredH4 u))
      (2*(bCenterT2 u+(u 14+1)*bCenteredH2 u)) (2*(bCenterT1 u+(u 14+1)*bCenteredH1 u)))=
      C 2*(X*R)+C (2*(bCenterT1 u+(u 14+1)*bCenteredH1 u))*S_poly := by
      unfold R aN eplusPoly S_poly
      simp only [map_mul,map_zero,zero_mul,add_zero,map_one,map_ofNat]
      ring
    rw [he,←poly_smul,←poly_smul]
    change gramAnn G (polyToE32 ((2:ℝ) • (X*R)+(2*(bCenterT1 u+(u 14+1)*bCenteredH1 u)) • S_poly))=_
    simp only [map_add,map_smul,hzero,smul_zero,add_zero]
  exact (edge_limit_coordinates_unique G (aEdgeCompFrame p false) ((2:ℝ) • edgeAxisVec false) _ hF K hY).symm

#print axioms aHalfK_exact
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart8

-- Source DropUnion.AActualRawNearby
section PhysicalPart9
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

/-- On the genuine regular A locus the raw terminal difference itself enters
the same bounded X-end chart with uniform neighborhood radius. -/
theorem aActualRaw_nearby (u0:Fin 25→ℝ) (v:Fin 5→ℝ)
    (hω:(bCenteredPrefix u0).h+aShiftA u0-(bCenteredPrefix u0).d0≠0)
    (hD:(bCenteredPrefix u0).D_guard (aShiftA u0) (aShiftB u0)≠0)
    (hD0:(bCenteredPrefix u0).D0_drop≠0)
    (hχ:2*(bCenteredPrefix u0).chi≠(bCenteredPrefix u0).h*(bCenteredPrefix u0).B) :
    ∀ ε>0,∃ δ>0,∀ u:Fin 25→ℝ,
      (bCenteredPrefix u).h+aShiftA u-(bCenteredPrefix u).d0≠0 →
      (bCenteredPrefix u).D_guard (aShiftA u) (aShiftB u)≠0 →
      (bCenteredPrefix u).D0_drop≠0 →
      dist (normProj25 .square16 u) (aHalfProj u0 v (aEdgeK u0) 0)<δ→
      dist (aRawHalfRead (aActualNCoords u)) (0,aHalfActualComp u0)<ε := by
  intro ε he
  obtain ⟨δ,hd,hnear⟩:=aActualHalf_nearby u0 v hω hD hD0 hχ ε he
  rw [aHalfK_exact u0 v hω hD hD0] at hnear
  exact ⟨δ,hd,fun u hu hd' h0 hh=>hnear u (aActualNCoords u) (aActualNCoords_valid _ hu hd' h0) hh⟩

#print axioms aActualRaw_nearby
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart9
