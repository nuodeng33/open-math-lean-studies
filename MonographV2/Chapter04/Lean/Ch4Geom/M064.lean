module
public import Ch4Geom.M063
public import Ch4Geom.M062
public import Ch4Geom.M061
public import Ch4Geom.M052

-- Source DropUnion.CForwardHalfContinuity
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

def cChartKVec (z:Fin 8→ℝ) (k:Fin 3→ℝ) : E32 :=
  edgeCompVec (cEdgeCompFrame (prefixCoords z) false) k
lemma cChartKVec_poly (z:Fin 8→ℝ) (k:Fin 3→ℝ) :
    cChartKVec z k=polyToE32 (cChartK (prefixCoords z) k) := by
  let x:Fin 4→ℝ:=![k 0,k 1,k 2,0]
  have hx:edgeCompVec (cSquareFullFrame (prefixCoords z)) x=
    edgeCompVec (cEdgeCompFrame (prefixCoords z) false) k := by
    unfold edgeCompVec
    rw [Fin.sum_univ_castSucc]
    have hz:x (Fin.last 3)=0:=rfl
    rw [hz,zero_smul,add_zero]
    apply Finset.sum_congr rfl;intro i _
    fin_cases i <;> rfl
  unfold cChartKVec
  rw [←hx,cSquareFullFrame_eq]
  rfl

def cChartPVec (z:Fin 8→ℝ) (m:Fin 4→ℝ) (τ:ℝ) (k:Fin 3→ℝ) : E32 :=
  let U:=centeredTVec z+edgeCompVec (cSquareFullFrame (prefixCoords z)) m
  let K:=cChartKVec z k
  vecProd32 U U-(2:ℝ) • vecProd32 (polyToE32 X) K-τ • vecProd32 K K

lemma cChartPVec_poly (z:Fin 8→ℝ) (m:Fin 4→ℝ) (τ:ℝ) (k:Fin 3→ℝ) :
    cChartPVec z m τ k=polyToE32 (cChartP (prefixCoords z) m τ k) := by
  unfold cChartPVec;dsimp only
  rw [cSquareFullFrame_eq,cChartKVec_poly,centeredTVec,←map_add]
  let p:=prefixCoords z
  let U:=T_drop p+cChartMean p m
  let K:=cChartK p k
  have hU:HasCap 32 U:=hasCap_mono (by decide) (hasCap_add (hasCap_T _) (hasCap_mono (by decide)
    (lowN_cap8 _ _ ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩))))
  have hK:HasCap 32 K:=hasCap_mono (by decide) (lowN_cap8 _ _ ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩))
  change vecProd32 (polyToE32 U) (polyToE32 U)-(2:ℝ) • vecProd32 (polyToE32 X) (polyToE32 K)-
    τ • vecProd32 (polyToE32 K) (polyToE32 K)=_
  rw [vecProd32_poly _ _ hU hU,vecProd32_poly _ _ (hasCap_mono (by decide) hasCap_X) hK,
    vecProd32_poly _ _ hK hK,←pow_two,←pow_two,←map_smul,←map_smul,←map_sub,←map_sub,poly_smul,poly_smul]
  rfl

def cChartWVec (z:Fin 8→ℝ) (w:Fin 3→ℝ) : E32 :=
  centeredHVec z+w 0 • polyToE32 Q_poly+w 1 • polyToE32 S_poly+w 2 • polyToE32 X
lemma cChartWVec_poly (z:Fin 8→ℝ) (w:Fin 3→ℝ) :
    cChartWVec z w=polyToE32 (H_drop (prefixCoords z)+eplusPoly (w 0) (w 1) (w 2)) := by
  unfold cChartWVec centeredHVec eplusPoly
  simp only [map_add,←poly_smul,map_smul,add_assoc]

def cChartZVec (z:Fin 8→ℝ) (m:Fin 4→ℝ) (τ:ℝ) (k w:Fin 3→ℝ) (u:Fin 5→ℝ) : E32 :=
  vecProd32 (cChartPVec z m τ k+edgeCompVec (aSquareFullFrame (prefixCoords z)) u) (cChartWVec z w)
lemma cChartZVec_poly (z:Fin 8→ℝ) (m:Fin 4→ℝ) (τ:ℝ) (k w:Fin 3→ℝ) (u:Fin 5→ℝ) :
    cChartZVec z m τ k w u=polyToE32 (cChartZ (prefixCoords z) m τ k w u) := by
  unfold cChartZVec
  rw [cChartPVec_poly,aSquareFullFrame_eq,cChartWVec_poly,←map_add]
  have hP:= (cChartP_top (prefixCoords z) m τ k).1
  have hU:=aN_cap (prefixCoords z) (u 0) (u 1) ((mem_EPlus_iff (eplusPoly (u 2) (u 3) (u 4))).mpr ⟨_,_,_,rfl⟩)
  rw [vecProd32_poly _ _ (hasCap_mono (by decide) (hasCap_add hP (hasCap_mono (by decide) hU)))
    (hasCap_mono (by decide) (hasCap_add (hasCap_H _) (hasCap_mono (by decide) (hasCap_eplus _ _ _))))]
  rfl

def cForwardFrame (w:CCompleteCoordComponents) : Fin 8→E32 :=
  let z:=w.2.1
  ![polyToE32 1,polyToE32 X,polyToE32 S_poly,polyToE32 Q_poly,centeredHVec z,centeredTVec z,
    cChartPVec z w.2.2.1 w.2.2.2.1 w.2.2.2.2.1,
    cChartZVec z w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2.1 w.2.2.2.2.2.2]

lemma cForwardFrame_eq (w:CCompleteCoordComponents) :
    cForwardFrame w=acCenteredFrame (prefixCoords w.2.1)
      (cChartP (prefixCoords w.2.1) w.2.2.1 w.2.2.2.1 w.2.2.2.2.1)
      (cChartZ (prefixCoords w.2.1) w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2.1 w.2.2.2.2.2.2) := by
  unfold cForwardFrame acCenteredFrame;dsimp only;rw [cChartPVec_poly,cChartZVec_poly];rfl

theorem continuous_cChartPVec :
    Continuous (fun w:CCompleteCoordComponents=>cChartPVec w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1) := by
  let z:=fun w:CCompleteCoordComponents=>w.2.1
  let m:=fun w:CCompleteCoordComponents=>w.2.2.1
  let τ:=fun w:CCompleteCoordComponents=>w.2.2.2.1
  let k:=fun w:CCompleteCoordComponents=>w.2.2.2.2.1
  have hz:Continuous z:=by unfold z;fun_prop
  have hm:Continuous m:=by unfold m;fun_prop
  have ht:Continuous τ:=by unfold τ;fun_prop
  have hk:Continuous k:=by unfold k;fun_prop
  have hM:Continuous (fun w=>edgeCompVec (cSquareFullFrame (prefixCoords (z w))) (m w)):=by
    change Continuous ((fun t:(Fin 4→E32)×(Fin 4→ℝ)=>edgeCompVec t.1 t.2) ∘
      (fun w:CCompleteCoordComponents=>(cSquareFullFrame (prefixCoords (z w)),m w)))
    exact edgeCompVec_continuous.comp ((continuous_cSquareFullFrame.comp hz).prodMk hm)
  have hK:Continuous (fun w=>cChartKVec (z w) (k w)):=by
    change Continuous ((fun t:(Fin 3→E32)×(Fin 3→ℝ)=>edgeCompVec t.1 t.2) ∘
      (fun w:CCompleteCoordComponents=>(cEdgeCompFrame (prefixCoords (z w)) false,k w)))
    exact edgeCompVec_continuous.comp (((continuous_cEdgeCompFrame false).comp hz).prodMk hk)
  have hU:Continuous (fun w=>centeredTVec (z w)+edgeCompVec (cSquareFullFrame (prefixCoords (z w))) (m w)):=
    (continuous_centeredTVec.comp hz).add hM
  exact ((continuous_vecProd32_comp hU hU).sub ((continuous_const : Continuous (fun _ => (2:ℝ))).smul (continuous_vecProd32_comp (continuous_const : Continuous (fun _=>polyToE32 X)) hK))).sub
    (ht.smul (continuous_vecProd32_comp hK hK))

lemma cForwardFrame_cont : Continuous cForwardFrame := by
  let z:=fun w:CCompleteCoordComponents=>w.2.1
  let v:=fun w:CCompleteCoordComponents=>w.2.2.2.2.2.1
  let u:=fun w:CCompleteCoordComponents=>w.2.2.2.2.2.2
  have hz:Continuous z:=by unfold z;fun_prop
  have hu:Continuous u:=by unfold u;fun_prop
  have hU:Continuous (fun w=>edgeCompVec (aSquareFullFrame (prefixCoords (z w))) (u w)):=by
    change Continuous ((fun t:(Fin 5→E32)×(Fin 5→ℝ)=>edgeCompVec t.1 t.2) ∘
      (fun w:CCompleteCoordComponents=>(aSquareFullFrame (prefixCoords (z w)),u w)))
    exact edgeCompVec_continuous.comp ((continuous_aSquareFullFrame.comp hz).prodMk hu)
  have hv(i:Fin 3):Continuous (fun w=>v w i):=by unfold v;fun_prop
  have hW:Continuous (fun w=>cChartWVec (z w) (v w)):=
    ((((continuous_centeredHVec.comp hz).add ((hv 0).smul continuous_const)).add ((hv 1).smul continuous_const)).add ((hv 2).smul continuous_const))
  have hZ:=continuous_vecProd32_comp (continuous_cChartPVec.add hU) hW
  apply continuous_pi;intro i;fin_cases i
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_centeredHVec.comp hz
  · exact continuous_centeredTVec.comp hz
  · exact continuous_cChartPVec
  · exact hZ

theorem cHalfForward_contOn :
    ContinuousOn cHalfForward {w:CCompleteCoordComponents|(prefixCoords w.2.1).D0_drop≠0} := by
  let S:Set CCompleteCoordComponents:={w|(prefixCoords w.2.1).D0_drop≠0}
  let G:=fun w:CCompleteCoordComponents=>fun i=>shiftVecLin (-w.1) (cForwardFrame w i)
  have hG:Continuous G:=by
    apply continuous_pi;intro i
    change Continuous (fun w:CCompleteCoordComponents=>shiftVec32 (-w.1) (cForwardFrame w i))
    change Continuous ((fun t:ℝ×E32=>shiftVec32 t.1 t.2) ∘ (fun w:CCompleteCoordComponents=>(-w.1,cForwardFrame w i)))
    exact continuous_shiftVec32.comp ((continuous_fst.neg).prodMk ((continuous_apply i).comp cForwardFrame_cont))
  have hli:∀ w∈S,LinearIndependent ℝ (cForwardFrame w):=by
    intro w hw
    rw [cForwardFrame_eq]
    exact acCenteredFrame_independent _ _ _ hw (by decide :12<24) (by decide)
      (cChartP_top _ _ _ _).1 (cChartP_top _ _ _ _).2 (cChartZ_top _ _ _ _ _ _).2
  have hli':∀ Q∈G '' S,LinearIndependent ℝ Q:=by
    rintro _ ⟨w,hw,rfl⟩
    exact (hli w hw).map' (shiftVecLin (-w.1)) (LinearMap.ker_eq_bot.mpr (shiftVecLin_inj _))
  have hC:ContinuousOn (fun w=>projOfFrame (gramSchmidt8 (G w))) S :=
    (cont_projOfFrame.continuousOn.comp (contOn_gramSchmidt8 hli') (mapsTo_univ _ _)).comp hG.continuousOn (fun w hw=>⟨w,hw,rfl⟩)
  exact hC.congr fun w hw=>by unfold cHalfForward acCenteredProj;dsimp only;rw [←cForwardFrame_eq,affineSpaceProj_basis _ _ (hli w hw)];rfl

#print axioms cHalfForward_contOn
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source DropUnion.CChartMeanRead
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

/-- The original finite mean inverse persists at the actual bounded boundary
by continuity.  The polynomial representative may vary by any fixed old
prefix element, not merely by the canonical pivot readback. -/
theorem cChartMeanRead_exact (z:Fin 8→ℝ) (hD:(prefixCoords z).D0_drop≠0)
    (m:Fin 4→ℝ) (k:Fin 3→ℝ) {r:ℝ[X]} (hr:r∈V_sub (prefixCoords z))
    {τ:ℝ} (ht:0≤τ) :
    cVecMeanRead (z,polyToE32 (cChartP (prefixCoords z) m τ k+r))=m := by
  let p:=prefixCoords z
  let w : ℝ→CCompleteCoordComponents := fun s=>(0,z,m,s,k,0,0)
  let h:=fun s:ℝ=>cVecMeanRead (z,cChartPVec z m s k+polyToE32 r)
  have hw:Continuous w:=by unfold w;fun_prop
  have hP:Continuous (fun s:ℝ=>cChartPVec z m s k+polyToE32 r):=
    (continuous_cChartPVec.comp hw).add continuous_const
  have hc:Continuous h:=by
    apply continuous_iff_continuousAt.mpr
    intro s
    let f:ℝ→(Fin 8→ℝ)×E32 := fun t=>(z,cChartPVec z m t k+polyToE32 r)
    have hf:Continuous f:=continuous_const.prodMk hP
    have hg:ContinuousAt cVecMeanRead (f s):=cVecMeanRead_contAt (f s) hD
    have hcomp:ContinuousAt (cVecMeanRead ∘ f) s:=hg.comp (hf.continuousAt)
    exact hcomp
  have hpos : Ioi (0:ℝ) ⊆ {s|h s=m}:=by
    intro s hs
    have hn:0<s:=hs
    have hF:eplusPoly (Real.sqrt s*k 1) (Real.sqrt s*k 2) (Real.sqrt s)⁻¹∈EPlus_sub:=
      (mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
    have hS:C (s⁻¹)*S_poly∈V_sub p:=by
      rw [←poly_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2,rfl⟩)
    have he:cChartP p m s k+r-
       cFifth p (lowN p (m 0) (eplusPoly (m 1) (m 2) (m 3)))
       (lowN p (Real.sqrt s*k 0)
         (eplusPoly (Real.sqrt s*k 1) (Real.sqrt s*k 2) (Real.sqrt s)⁻¹))
       ∈V_sub p:=by
      rw [←cFiniteHalfN_low,cFifth,cFiniteHalfN_square p k hn]
      have he':cChartP p m s k+r-
          ((T_drop p+lowN p (m 0) (eplusPoly (m 1) (m 2) (m 3)))^2-
            (cReducedSquare p s k+C (s⁻¹)*S_poly))=r+C (s⁻¹)*S_poly:=by
        unfold cChartP cChartMean cReducedSquare
        ring
      rw [he']
      exact Submodule.add_mem _ hr hS
    have hh:=cVecMeanRead_exact z _ hD (m 0) (m 1) (m 2) (m 3) _ hF he
    have hm:(![m 0,m 1,m 2,m 3]:Fin 4→ℝ)=m:=by funext i;fin_cases i <;> rfl
    rw [hm] at hh
    change cVecMeanRead (z,cChartPVec z m s k+polyToE32 r)=m
    rw [cChartPVec_poly,←map_add]
    exact hh
  have hclosed:IsClosed {s|h s=m}:=isClosed_eq hc continuous_const
  have htcl:τ∈closure (Ioi (0:ℝ)):=by rw [closure_Ioi];exact ht
  have htmem:=closure_mono hpos htcl
  rw [hclosed.closure_eq] at htmem
  change h τ=m at htmem
  unfold h at htmem
  rw [cChartPVec_poly,←map_add] at htmem
  exact htmem

#print axioms cChartMeanRead_exact
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source DropUnion.CForwardInjective
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

lemma cChartP_coeff23 (p:PrefixParams) (m:Fin 4→ℝ) (τ:ℝ) (k:Fin 3→ℝ) :
    (cChartP p m τ k).coeff 23=0 := by
  have hM:HasCap 8 (cChartMean p m):=lowN_cap8 _ _ ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩)
  have hK:HasCap 8 (cChartK p k):=lowN_cap8 _ _ ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩)
  have h0:HasCap 8 (0:ℝ[X]):=hasCap_zero 8
  have htop:((T_drop p+cChartMean p m)^2).coeff 23=0:=by
    simpa only [cFifth,zero_pow (by decide:2≠0),sub_zero] using (cFifth_top_generic p hM h0).2.2
  unfold cChartP
  have hX:=hasCap_mul hasCap_X hK
  have hsq:HasCap 16 ((cChartK p k)^2):=by rw [pow_two];exact hasCap_mul hK hK
  rw [coeff_sub,coeff_sub,htop,coeff_C_mul,coeff_C_mul,hX 23 (by decide),hsq 23 (by decide)]
  ring

lemma cChartU_injective (p:PrefixParams) : Function.Injective (cChartU p) := by
  intro a b hh
  have he:cChartU p (a-b)=cChartU p a-cChartU p b:=by
    unfold cChartU aN eplusPoly
    simp only [Pi.sub_apply,map_sub];ring
  rw [hh,sub_self] at he
  have hz:=aN_zero_coordinates p (a-b) he
  exact sub_eq_zero.mp hz

lemma eplusCoords_injective : Function.Injective (fun w:Fin 3→ℝ=>eplusPoly (w 0) (w 1) (w 2)) := by
  intro a b he
  have e4:=congrArg (fun P:ℝ[X]=>P.coeff 4) he
  have e2:=congrArg (fun P:ℝ[X]=>P.coeff 2) he
  have e1:=congrArg (fun P:ℝ[X]=>P.coeff 1) he
  simp [eplusPoly,Q_poly,S_poly,coeff_C_mul,coeff_X_pow] at e4 e2 e1
  funext i;fin_cases i <;> assumption

/-- True C forward map injectivity on the original nonnegative regular
half-chart. Both the moving fifth mean and independent terminal shifts are
recovered, with no abstract representation of the underlying projector. -/
theorem cHalfForward_injOn :
    Set.InjOn cHalfForward {w:CCompleteCoordComponents |
      let p:=prefixCoords w.2.1
      p.D0_drop≠0 ∧ 0≤w.2.2.2.1 ∧ 0<w.2.2.2.2.1 0 ∧
      cHalfGuard p w.2.2.2.1 w.2.2.2.2.1≠0 ∧
      K_drop p (eplusPoly (w.2.2.2.2.2.1 0) (w.2.2.2.2.2.1 1) (w.2.2.2.2.2.1 2))≠0} := by
  rintro ⟨t,z,m,τ,k,w,u⟩ h ⟨t',z',m',τ',k',w',u'⟩ h' he
  dsimp only at h h'
  let p:=prefixCoords z
  let q:=prefixCoords z'
  let P:=cChartP p m τ k
  let P':=cChartP q m' τ' k'
  let Y:=cChartZ p m τ k w u
  let Y':=cChartZ q m' τ' k' w' u'
  obtain ⟨hp0,hp1⟩:=cChartP_top p m τ k
  obtain ⟨hq0,hq1⟩:=cChartP_top q m' τ' k'
  obtain ⟨hy0,hy1⟩:=cChartZ_top p m τ k w u
  obtain ⟨hy'0,hy'1⟩:=cChartZ_top q m' τ' k' w' u'
  obtain ⟨ht,hz,hP,hY⟩:=acCenteredFlags_equal .product24 t t' p q P P' Y Y'
    h.1 h'.1 (by decide) (by decide) hp0 hp1 hq0 hq1 hy0 hy1 hy'0 hy'1 he
  have hz':z=z':=prefixCoords_injective hz
  subst t';subst z'
  have hPR:cChartP p m τ k=cChartP p m' τ' k'+(P-P'):=by unfold P P' q;ring
  have hm:=cChartMeanRead_exact z h.1 m k (r:=0) (Submodule.zero_mem _) h.2.1
  rw [add_zero] at hm
  have hm':=cChartMeanRead_exact z h.1 m' k' (r:=P-P') hP h'.2.1
  rw [←hPR] at hm'
  have hmm:m=m':=hm.symm.trans hm'
  clear hm hm'
  subst m'
  have hsq:cReducedSquare p τ k-cReducedSquare p τ' k'∈V_sub p:=by
    have hh:=Submodule.neg_mem _ hP
    convert hh using 1
    unfold P P' q cChartP cReducedSquare
    ring
  obtain ⟨hτ,hk⟩:=cReducedSquare_injective p h.1 h.2.1 h'.2.1 k k'
    h.2.2.1 h'.2.2.1 h.2.2.2.1 hsq
  change τ=τ' at hτ
  subst τ';subst k'
  have hu:cChartU p u∈VPlus_sub p:=(mem_VPlus_iff _ _).mpr ⟨_,_,_,_,_,rfl⟩
  have hu':cChartU p u'∈VPlus_sub p:=(mem_VPlus_iff _ _).mpr ⟨_,_,_,_,_,rfl⟩
  have hw:eplusPoly (w 0) (w 1) (w 2)∈EPlus_sub:=(mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  have hw':eplusPoly (w' 0) (w' 1) (w' 2)∈EPlus_sub:=(mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  obtain ⟨huE,hwE⟩:=cTerminal_unique p hp0 hp1 (cChartP_coeff23 p m τ k) hu hu' hw hw'
    h.2.2.2.2 hY
  have hU:=cChartU_injective p huE
  have hW:=eplusCoords_injective hwE
  subst u';subst w'
  rfl

#print axioms cHalfForward_injOn
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source DropUnion.CForwardHalfActual
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

def cCompleteBoundCoords (u:Fin 25→ℝ) : CCompleteCoordComponents :=
  let w:=cCompleteRawCoordsComponents u
  let P:=normProj25 .product24 u
  let z:=w.2.1
  let d:=polyToE32 (cProjectorFifthPoly P)-cChartPVec z w.2.2.1 w.2.2.2.1 w.2.2.2.2.1
  (w.1,w.2.1,w.2.2.1,w.2.2.2.1,w.2.2.2.2.1,w.2.2.2.2.2.1,
    w.2.2.2.2.2.2+acLowRead z d)

lemma cChartU_add (p:PrefixParams) (u v:Fin 5→ℝ) :
    cChartU p (u+v)=cChartU p u+cChartU p v := by
  unfold cChartU aN eplusPoly;simp only [Pi.add_apply,map_add];ring

theorem cBoundActualZ_diff (u:Fin 25→ℝ) (hD:(bCenteredPrefix u).D0_drop≠0)
    (hK:K_drop (bCenteredPrefix u) (cTermW u)≠0) (hc:cActualNCoords u 3≠0) :
    let P0:=normProj25 .product24 u
    let p:=bCenteredPrefix u
    let w:=cCompleteBoundCoords u
    let P:=cChartP p w.2.2.1 w.2.2.2.1 w.2.2.2.2.1
    let Z:=cChartZ p w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2.1 w.2.2.2.2.2.2
    cProjectorLastPoly P0-Z∈V_sub p⊔Submodule.span ℝ ({P}:Set ℝ[X]) := by
  intro P0 p w P Z
  let Pc:=cProjectorFifthPoly P0
  let Zc:=cProjectorLastPoly P0
  let z:=acProjectorPrefixCoords .product24 P0
  let Ua:=cProjectorTermURead P0
  let Wa:=cProjectorTermWRead P0
  let d:=acLowRead z (polyToE32 (Pc-P))
  have hp:=acCanonicalPrefix_actual .product24 u
  have hPdiff:Pc-P∈V_sub p := cChartActualP_diff u hD hc
  have hDrep:Pc-P=cChartU p d+C ((Pc-P).coeff 0) := by
    have he:=acLowRead_repr z (Pc-P) (by rw [hp];exact hPdiff)
    dsimp only at he
    rw [hp] at he
    exact he
  have hW:eplusPoly (Wa 0) (Wa 1) (Wa 2)=cTermW u:=cProjectorTermWRead_actual u
  have hEq:Zc-cTerminal p Pc (cChartU p Ua) (cTermW u)∈
      V_sub p⊔Submodule.span ℝ ({Pc}:Set ℝ[X]):=cProjectorTermURead_actual u hD hK
  have hOld:V_sub p⊔Submodule.span ℝ ({Pc}:Set ℝ[X])=V_sub p⊔Submodule.span ℝ ({P}:Set ℝ[X]) := by
    apply le_antisymm
    · apply sup_le le_sup_left
      apply Submodule.span_le.mpr;intro x hx;rw [Set.mem_singleton_iff] at hx;subst x
      have hPmem:P∈V_sub p⊔Submodule.span ℝ ({P}:Set ℝ[X]) :=
        Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
      have hh:=Submodule.add_mem _ (Submodule.mem_sup_left hPdiff) hPmem
      rwa [sub_add_cancel] at hh
    · apply sup_le le_sup_left
      apply Submodule.span_le.mpr;intro x hx;rw [Set.mem_singleton_iff] at hx;subst x
      have hPmem:Pc∈V_sub p⊔Submodule.span ℝ ({Pc}:Set ℝ[X]) :=
        Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
      have hh:=Submodule.sub_mem _ hPmem (Submodule.mem_sup_left hPdiff)
      rwa [sub_sub_cancel] at hh
  have hZ:Z=(P+cChartU p (Ua+d))*(H_drop p+cTermW u):=by
    unfold Z cChartZ w cCompleteBoundCoords
    dsimp only [cCompleteRawCoordsComponents]
    rw [hW]
    change (P+cChartU p (Ua+acLowRead z (polyToE32 Pc-cChartPVec z _ _ _)))*(H_drop p+cTermW u)=_
    rw [cChartPVec_poly,←map_sub]
    congr 2
    rw [hp]
    rfl
  rw [hOld] at hEq
  rw [hZ,cChartU_add]
  have hConst:cTerminal p Pc (cChartU p Ua) (cTermW u)-
      (P+(cChartU p Ua+cChartU p d))*(H_drop p+cTermW u)=
      C ((Pc-P).coeff 0)*(H_drop p+cTermW u):=by
    unfold cTerminal
    have he:Pc=P+cChartU p d+C ((Pc-P).coeff 0):=by rw [add_assoc,←hDrep];ring
    conv_lhs => rw [he]
    ring
  have hq:(C ((Pc-P).coeff 0)*(H_drop p+cTermW u))∈V_sub p:=by
    rw [←poly_smul]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.subset_span ⟨4,rfl⟩) (aEPlus_le_V _ (cTermW_mem u)))
  have hh:=Submodule.add_mem _ hEq (Submodule.mem_sup_left (hConst.symm ▸ hq))
  convert hh using 1
  ring

theorem cHalfForward_recovers_raw (u:Fin 25→ℝ)
    (hD:(bCenteredPrefix u).D0_drop≠0) (hK:K_drop (bCenteredPrefix u) (cTermW u)≠0)
    (hc:cActualNCoords u 3≠0) :
    cHalfForward (cCompleteBoundCoords u)=normProj25 .product24 u := by
  let P0:=normProj25 .product24 u
  let p:=bCenteredPrefix u
  let w:=cCompleteBoundCoords u
  let P:=cChartP p w.2.2.1 w.2.2.2.1 w.2.2.2.2.1
  let Y:=cChartZ p w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2.1 w.2.2.2.2.2.2
  let W:=Submodule.map (bShiftLin (bCenter u)) (Submodule.span ℝ (range (normPolyBasis25 .product24 u)))
  have hp:=acCanonicalPrefix_actual .product24 u
  have hcenter:=acProjectorCenter_cross .product24 _ u
    (acCanonical_cross_lower_diff .product24 .product24 u (actual_norm_pivot_det .product24 u))
  have hP:P0∈Gr8:=(normProj25_frame_fixes .product24 u).1
  have hS:subspaceOfProj (affineSpaceProj (bCenter u) P0)=Submodule.map polyToE32 W:=affine_normProj_span _ _ _
  have hV:V_sub p≤W:=actual_shifted_V_subset .product24 u
  have hdiff: cProjectorFifthPoly P0-P∈V_sub p := cChartActualP_diff u hD hc
  have hPcan:=actual_shifted_canonical_member .product24 u 6
  have hPcan':polyToE32 (cProjectorFifthPoly P0)∈subspaceOfProj (affineSpaceProj (bCenter u) P0):=by
    unfold cProjectorFifthPoly P0;rw [hcenter];exact hPcan
  rw [hS] at hPcan'
  have hPm:polyToE32 P∈Submodule.map polyToE32 W := by
    have hh:=Submodule.sub_mem _ hPcan' (Submodule.mem_map_of_mem (hV hdiff))
    rw [map_sub,sub_sub_cancel] at hh
    exact hh
  have hOld:Submodule.map polyToE32 (V_sub p⊔Submodule.span ℝ ({P}:Set ℝ[X]))≤Submodule.map polyToE32 W:=by
    rw [Submodule.map_sup,Submodule.map_span,Set.image_singleton]
    exact sup_le (Submodule.map_mono hV) (Submodule.span_le.mpr fun _ h=>by rw [Set.mem_singleton_iff] at h; rwa [h])
  have hZdiff:=hOld (Submodule.mem_map_of_mem (cBoundActualZ_diff u hD hK hc))
  have hZcan:=actual_shifted_canonical_member .product24 u 7
  have hZcan':polyToE32 (cProjectorLastPoly P0)∈subspaceOfProj (affineSpaceProj (bCenter u) P0):=by
    unfold cProjectorLastPoly P0;rw [hcenter];exact hZcan
  rw [hS] at hZcan'
  have hYm:polyToE32 Y∈Submodule.map polyToE32 W := by
    have hh:=Submodule.sub_mem _ hZcan' hZdiff
    rw [map_sub,sub_sub_cancel] at hh
    exact hh
  have hG:LinearIndependent ℝ (acCenteredFrame p P Y):=
    acCenteredFrame_independent _ _ _ hD (by decide :12<24) (by decide)
      (cChartP_top _ _ _ _).1 (cChartP_top _ _ _ _).2 (cChartZ_top _ _ _ _ _ _).2
  have hFix:∀ i,matVec33 (affineSpaceProj (bCenter u) P0) (acCenteredFrame p P Y i)=acCenteredFrame p P Y i:=by
    intro i;rw [←mem_subspaceOfProj_iff,hS]
    fin_cases i
    · exact Submodule.mem_map_of_mem (hV (Submodule.subset_span ⟨0,rfl⟩))
    · exact Submodule.mem_map_of_mem (hV (Submodule.subset_span ⟨1,rfl⟩))
    · exact Submodule.mem_map_of_mem (hV (Submodule.subset_span ⟨2,rfl⟩))
    · exact Submodule.mem_map_of_mem (hV (Submodule.subset_span ⟨3,rfl⟩))
    · exact Submodule.mem_map_of_mem (hV (Submodule.subset_span ⟨4,rfl⟩))
    · exact Submodule.mem_map_of_mem (hV (Submodule.subset_span ⟨5,rfl⟩))
    · exact hPm
    · exact hYm
  have hs:affineSpaceProj (bCenter u) P0=acCenteredProj p P Y :=
    (eq_projOfFrame_gramSchmidt8_of_fixes (affineSpaceProj_Gr8 _ hP) hG hFix).2
  have he:cHalfForward (cCompleteBoundCoords u)=affineSpaceProj (-bCenter u) (acCenteredProj p P Y) :=by
    unfold cHalfForward
    change affineSpaceProj (-acProjectorCenter .product24 P0)
      (acCenteredProj (prefixCoords (acProjectorPrefixCoords .product24 P0)) _ _) =_
    have hp':prefixCoords (cCompleteBoundCoords u).2.1=p:=hp
    rw [hcenter,hp,hp']
  rw [he,←hs,affineSpaceProj_inverse _ hP]

#print axioms cHalfForward_recovers_raw
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

-- Source DropUnion.CForwardHalfPositive
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

def cLiftMean (u:Fin 25→ℝ) (m:Fin 4→ℝ) : Fin 4→ℝ :=
  ![m 3,m 2-centeredT2 u,m 1-centeredT4 u,m 0-centeredT8 u]
def cLiftK (k:Fin 3→ℝ) : Fin 4→ℝ := ![0,k 2,k 1,k 0]
def cLiftW (w:Fin 3→ℝ) : Fin 3→ℝ := ![w 2,w 1,w 0]

lemma cLiftMean_exact (u:Fin 25→ℝ) (m:Fin 4→ℝ) (hu:u 0=0) :
    normT .product24 u+cLow8 u (cLiftMean u m)=
      T_drop (centeredPrefixOfNorm u)+cChartMean (centeredPrefixOfNorm u) m := by
  unfold cLow8 normLower3 cLiftMean cChartMean lowN eplusPoly
  rw [normX_eq,normS_eq,centered_normQ _ _ hu,centered_normH _ _ hu,centered_normT _ _ hu]
  simp only [Matrix.cons_val,map_sub]
  rw [S_poly,pow_two]
  ring

lemma cLiftK_exact (u:Fin 25→ℝ) (k:Fin 3→ℝ) (hu:u 0=0) :
    cLow8 u (cLiftK k)=cChartK (centeredPrefixOfNorm u) k := by
  unfold cLow8 normLower3 cLiftK cChartK lowN eplusPoly
  rw [normX_eq,normS_eq,centered_normQ _ _ hu,centered_normH _ _ hu]
  simp
  rw [S_poly,pow_two]
  ring

lemma cLiftW_exact (u:Fin 25→ℝ) (w:Fin 3→ℝ) (hu:u 0=0) :
    normH .product24 u+normLower3 .product24 u ((cLiftW w) 0) ((cLiftW w) 1) ((cLiftW w) 2)=
      H_drop (centeredPrefixOfNorm u)+eplusPoly (w 0) (w 1) (w 2) := by
  unfold normLower3 cLiftW eplusPoly
  rw [normX_eq,normS_eq,centered_normQ _ _ hu,centered_normH _ _ hu]
  simp
  rw [S_poly,pow_two]
  ring

lemma cLiftU_exact (u:Fin 25→ℝ) (v:Fin 5→ℝ) (hu:u 0=0) :
    cLow12 u (acChartLower5 u v)=cChartU (centeredPrefixOfNorm u) v := by
  unfold cLow12 normLower3 acChartLower5 cChartU aN eplusPoly
  rw [normX_eq,normS_eq,centered_normQ _ _ hu,centered_normH _ _ hu,centered_normT _ _ hu]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,map_sub,map_mul]
  unfold S_poly
  ring

lemma cChartLift_centered_forward (z:Fin 8→ℝ) (m:Fin 4→ℝ) (τ:ℝ) (k w:Fin 3→ℝ) (v:Fin 5→ℝ)
    (hD:(prefixCoords z).D0_drop≠0) :
    acCenteredProj (prefixCoords z) (cChartP (prefixCoords z) m τ k) (cChartZ (prefixCoords z) m τ k w v)=
      cHalfProj (genBPrefix (prefixCoords z)) (cLiftMean (genBPrefix (prefixCoords z)) m)
        (cLiftK k) (acChartLower5 (genBPrefix (prefixCoords z)) v) (cLiftW w) τ := by
  let p:=prefixCoords z
  let u:=genBPrefix p
  let m':=cLiftMean u m
  let k':=cLiftK k
  let v':=acChartLower5 u v
  let w':=cLiftW w
  let P:=cChartP p m τ k
  let Z:=cChartZ p m τ k w v
  let Q:=cHalfProj u m' k' v' w' τ
  have hu:u 0=0:=rfl
  have hp:centeredPrefixOfNorm u=p:=genBPrefix_inverse _ hD
  have hP:cHalfP u m' k' τ=P:=by
    unfold cHalfP P cChartP m' k'
    rw [cLiftMean_exact _ _ hu,cLiftK_exact _ _ hu,hp]
  have hZ:cHalfZ u m' k' v' w' τ=Z:=by
    unfold cHalfZ Z cChartZ
    rw [hP,cLiftU_exact _ _ hu,cLiftW_exact _ _ hu,hp]
  have hG:LinearIndependent ℝ (acCenteredFrame p P Z):=
    acCenteredFrame_independent _ _ _ hD (by decide:12<24) (by decide)
      (cChartP_top _ _ _ _).1 (cChartP_top _ _ _ _).2 (cChartZ_top _ _ _ _ _ _).2
  have hV:normPrefixPoly6 .product24 u=V_sub p:=by rw [centered_normPrefix_eq _ _ hu,hp]
  have hLow:Submodule.map polyToE32 (V_sub p)≤subspaceOfProj Q:=by
    rw [←hV,(cHalfProj_span u m' k' v' w' τ).2,normPrefixPoly6_eq_span,Submodule.map_span,←Set.range_comp]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨Fin.castLE (by decide) i,by fin_cases i <;> rfl⟩
  have hFix:∀ i,matVec33 Q (acCenteredFrame p P Z i)=acCenteredFrame p P Z i:=by
    intro i;rw [←mem_subspaceOfProj_iff]
    fin_cases i
    · exact hLow (Submodule.mem_map_of_mem (Submodule.subset_span ⟨0,rfl⟩))
    · exact hLow (Submodule.mem_map_of_mem (Submodule.subset_span ⟨1,rfl⟩))
    · exact hLow (Submodule.mem_map_of_mem (Submodule.subset_span ⟨2,rfl⟩))
    · exact hLow (Submodule.mem_map_of_mem (Submodule.subset_span ⟨3,rfl⟩))
    · exact hLow (Submodule.mem_map_of_mem (Submodule.subset_span ⟨4,rfl⟩))
    · exact hLow (Submodule.mem_map_of_mem (Submodule.subset_span ⟨5,rfl⟩))
    · change polyToE32 P∈subspaceOfProj Q
      rw [←hP,(cHalfProj_span u m' k' v' w' τ).2]
      exact Submodule.subset_span ⟨6,rfl⟩
    · change polyToE32 Z∈subspaceOfProj Q
      rw [←hZ,(cHalfProj_span u m' k' v' w' τ).2]
      exact Submodule.subset_span ⟨7,rfl⟩
  exact (eq_projOfFrame_gramSchmidt8_of_fixes (cHalfProj_span u m' k' v' w' τ).1 hG hFix).2.symm

theorem cHalfForward_positive_actual (w:CCompleteCoordComponents)
    (hD:(prefixCoords w.2.1).D0_drop≠0) (hτ:0<w.2.2.2.1) :
    cHalfForward w∈ActualSpacesC := by
  unfold cHalfForward
  dsimp only
  rw [cChartLift_centered_forward _ _ _ _ _ _ hD,cHalfProj_eq_actual_norm _ _ _ _ _ hτ]
  exact affineSpaceProj_actual_C _ (cNormProj_actual _)

#print axioms cHalfForward_positive_actual
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5

-- Source DropUnion.CForwardLocalImage
section PhysicalPart6
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial Metric
noncomputable section

def cForwardTau (w:CCompleteCoordComponents) (τ:ℝ) : CCompleteCoordComponents :=
  (w.1,w.2.1,w.2.2.1,τ,w.2.2.2.2.1,w.2.2.2.2.2.1,w.2.2.2.2.2.2)

theorem cHalfForward_nonneg_real (w:CCompleteCoordComponents)
    (hD:(prefixCoords w.2.1).D0_drop≠0) (hτ:0≤w.2.2.2.1) :
    cHalfForward w∈OmegaC := by
  by_cases h:w.2.2.2.1=0
  · have hc:Continuous (fun τ=>cHalfForward (cForwardTau w τ)) :=
      cHalfForward_contOn.comp_continuous (by unfold cForwardTau;fun_prop) (fun _=>hD)
    have ht:(0:ℝ)∈closure (Ioi 0):=by rw [closure_Ioi];exact le_rfl
    have hmem : cHalfForward (cForwardTau w 0)∈closure ((fun τ=>cHalfForward (cForwardTau w τ)) '' Ioi 0) :=
      image_closure_subset_closure_image hc ⟨0,ht,rfl⟩
    have hsub:(fun τ=>cHalfForward (cForwardTau w τ)) '' Ioi 0⊆ActualSpacesC := by
      rintro _ ⟨τ,hτ,rfl⟩
      exact cHalfForward_positive_actual _ hD hτ
    have he:cForwardTau w 0=w:=by unfold cForwardTau;rw [←h]
    rw [he] at hmem
    exact closure_mono hsub hmem
  · exact subset_closure (cHalfForward_positive_actual w hD (lt_of_le_of_ne hτ (Ne.symm h)))

/-- Continuous translation of the last shift from the bounded canonical fifth
representative to the literal original half-chart fifth polynomial. -/
def cBoundAdjust (q:CCompleteCoordComponents×E32) : CCompleteCoordComponents :=
  let w:=q.1
  let d:=q.2-cChartPVec w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1
  (w.1,w.2.1,w.2.2.1,w.2.2.2.1,w.2.2.2.2.1,w.2.2.2.2.2.1,
    w.2.2.2.2.2.2+acLowRead w.2.1 d)

lemma continuous_cBoundAdjust : Continuous cBoundAdjust := by
  have hd:Continuous (fun q:CCompleteCoordComponents×E32=>q.2-cChartPVec q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2.1):=
    continuous_snd.sub (continuous_cChartPVec.comp continuous_fst)
  have hZ:Continuous (fun q:CCompleteCoordComponents×E32=>q.1.2.1):=by fun_prop
  have hU:Continuous (fun q:CCompleteCoordComponents×E32=>q.1.2.2.2.2.2.2):=by fun_prop
  have hA:Continuous (fun q:CCompleteCoordComponents×E32=>acLowRead q.1.2.1
    (q.2-cChartPVec q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2.1)):=by
    exact continuous_acLowRead.comp (hZ.prodMk hd)
  unfold cBoundAdjust
  dsimp only
  exact continuous_fst.fst.prodMk (hZ.prodMk ((by fun_prop : Continuous (fun q:CCompleteCoordComponents×E32=>q.1.2.2.1)).prodMk
    ((by fun_prop : Continuous (fun q:CCompleteCoordComponents×E32=>q.1.2.2.2.1)).prodMk
    ((by fun_prop : Continuous (fun q:CCompleteCoordComponents×E32=>q.1.2.2.2.2.1)).prodMk
    ((by fun_prop : Continuous (fun q:CCompleteCoordComponents×E32=>q.1.2.2.2.2.2.1)).prodMk (hU.add hA))))))

def cHalfCanonicalCenter (u0:Fin 25→ℝ) (v:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ) : CCompleteCoordComponents :=
  let P0:=cHalfProj u0 v cEdgeK a b 0
  (acProjectorCenter .product24 P0,acProjectorPrefixCoords .product24 P0,cProjectorMeanRead P0,0,
    (![1,bCenteredH4 u0,bCenteredH2 u0]:Fin 3→ℝ),cProjectorTermWRead P0,cProjectorTermURead P0)

def cHalfCoordCenter (u0:Fin 25→ℝ) (v:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ) : CCompleteCoordComponents :=
  cBoundAdjust (cHalfCanonicalCenter u0 v a b,polyToE32 (cProjectorFifthPoly (cHalfProj u0 v cEdgeK a b 0)))

theorem cCompleteBoundCoords_limit (u0:Fin 25→ℝ) (v:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ)
    (hD:(bCenteredPrefix u0).D0_drop≠0)
    (hχ:2*(bCenteredPrefix u0).chi≠(bCenteredPrefix u0).h*(bCenteredPrefix u0).B)
    (hK:K_drop (bCenteredPrefix u0) (cHalfW u0 b)≠0)
    {u:ℕ→Fin 25→ℝ} (hP:Tendsto (fun n=>normProj25 .product24 (u n)) atTop (𝓝 (cHalfProj u0 v cEdgeK a b 0))) :
    Tendsto (fun n=>cCompleteBoundCoords (u n)) atTop (𝓝 (cHalfCoordCenter u0 v a b)) := by
  have h:=cCompleteRawCoords_components u0 v a b hD hχ hK hP
  have ht:Tendsto (fun n=>cCompleteRawCoordsComponents (u n)) atTop (𝓝 (cHalfCanonicalCenter u0 v a b)):=by
    exact h.1.prodMk_nhds (h.2.1.prodMk_nhds (h.2.2.1.prodMk_nhds (h.2.2.2.1.prodMk_nhds
      (h.2.2.2.2.1.prodMk_nhds (h.2.2.2.2.2.1.prodMk_nhds h.2.2.2.2.2.2)))))
  have hv:= (cProjectorTermInput_contAt (cHalfProj_pivot u0 v cEdgeK a b 0)).tendsto.comp hP
  have hPvec:Tendsto (fun n=>polyToE32 (cProjectorFifthPoly (normProj25 .product24 (u n)))) atTop
    (𝓝 (polyToE32 (cProjectorFifthPoly (cHalfProj u0 v cEdgeK a b 0)))) :=
    ((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hv)
  exact continuous_cBoundAdjust.continuousAt.tendsto.comp (ht.prodMk_nhds hPvec)

theorem cActualRelativeLocalImage (u0:Fin 25→ℝ) (v:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ)
    (hD:(bCenteredPrefix u0).D0_drop≠0)
    (hχ:2*(bCenteredPrefix u0).chi≠(bCenteredPrefix u0).h*(bCenteredPrefix u0).B)
    (hK:K_drop (bCenteredPrefix u0) (cHalfW u0 b)≠0) :
    let P0:=cHalfProj u0 v cEdgeK a b 0
    let x0:=cHalfCoordCenter u0 v a b
    ∃ r>0,∃ δ>0,OmegaC∩ball P0 δ=(cHalfForward '' (closedBall x0 r∩{w|0≤w.2.2.2.1}))∩ball P0 δ := by
  intro P0 x0
  let guard:=fun w:CCompleteCoordComponents=>(prefixCoords w.2.1).D0_drop
  have hg:Continuous guard:=by
    unfold guard PrefixParams.D0_drop PrefixParams.D_guard PrefixParams.delta PrefixParams.eps prefixCoords;fun_prop
  have hg0:guard x0≠0:=by
    change (prefixCoords (acProjectorPrefixCoords .product24 P0)).D0_drop≠0
    rw [cHalf_prefix_readback u0 v cEdgeK a b];exact hD
  have hN:{w|guard w≠0}∈𝓝 x0:= (hg.continuousAt.eventually_ne hg0)
  obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp hN
  let H:=closedBall x0 (r/2)∩{w:CCompleteCoordComponents|0≤w.2.2.2.1}
  have hGuard:H⊆{w|guard w≠0}:=by
    intro w hw
    apply hball
    change dist w x0<r
    have hd:dist w x0≤r/2:=hw.1
    exact lt_of_le_of_lt hd (by linarith)
  have hclosed:IsClosed {w:CCompleteCoordComponents|0≤w.2.2.2.1}:=isClosed_le continuous_const (by fun_prop)
  have hcompact:IsCompact H:= (isCompact_closedBall _ _).inter_right hclosed
  have hreal:cHalfForward '' H⊆closure ActualSpacesC:=by
    rintro _ ⟨w,hw,rfl⟩
    exact cHalfForward_nonneg_real w (hGuard hw) hw.2
  have hseq:∀ y:ℕ→Mat33,(∀ n,y n∈ActualSpacesC)→Tendsto y atTop (𝓝 P0)→
      ∀ᶠ n in atTop,y n∈cHalfForward '' H:=by
    intro y hy hyT
    have hR:∀ n,∃ u:Fin 25→ℝ,normProj25 .product24 u=y n:=by
      intro n;have h:=hy n;rw [cActualSpaces_eq_normProj_range] at h;exact h
    choose u hu using hR
    have hP:Tendsto (fun n=>normProj25 .product24 (u n)) atTop (𝓝 P0):=hyT.congr fun n=>(hu n).symm
    have hCoord:=cCompleteRawCoords_components u0 v a b hD hχ hK hP
    have ht:=cCompleteBoundCoords_limit u0 v a b hD hχ hK hP
    have hclose:=Metric.tendsto_nhds.mp ht (r/2) (by linarith)
    have hguards:=(cActualHalf_terminal_limit u0 v cEdgeK a b hD hK hP).1
    have hne:(![1,bCenteredH4 u0,bCenteredH2 u0]:Fin 3→ℝ)≠0:=by intro hh;have he:=congrFun hh 0;norm_num at he
    have hc:=scale_nonzero_eventually hCoord.2.2.2.2.1 hne
    filter_upwards [hclose,hguards,hc] with n hn hreg hc
    refine ⟨cCompleteBoundCoords (u n),⟨le_of_lt hn,?_⟩,?_⟩
    · change 0≤(cActualNCoords (u n) 3)⁻¹^2;exact sq_nonneg _
    · rw [cHalfForward_recovers_raw _ hreg.1 hreg.2 hc,hu]
  obtain ⟨δ,hδ,he⟩:=local_half_image_of_seq ActualSpacesC H cHalfForward P0 hcompact
    (cHalfForward_contOn.mono hGuard) hreal hseq
  exact ⟨r/2,by linarith,δ,hδ,he⟩

#print axioms cActualRelativeLocalImage
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart6
