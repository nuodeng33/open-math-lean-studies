module
public import Ch4Geom.M042
public import Ch4Geom.M039
public import Ch4Geom.M035
public import Ch4Geom.M053
public import Ch4Geom.M016
public import Ch4Geom.M038
public import Mathlib.Topology.ContinuousOn

-- Source BDivisorClosedCenter
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix
noncomputable section
set_option maxHeartbeats 500000

/-- The determinant-free literal chart is based at precisely the actual
source program crossing D0=0, not another convenient polynomial frame. -/
theorem divisorClosedCenter_exact :
    divisorFiniteProj (prefixCoords ![1,0,0,1,0,0,0,0]) 0 0 1 0
      ![0,0,1] 0 ![1,1,0,0]=normProj25 .product20 (bDivisorBridgeRaw 0) := by
  let n:=bDivisorBridgeRaw 0
  have h0:n 0=0:=rfl
  have hp:centeredPrefixOfNorm n=prefixCoords ![1,0,0,1,0,0,0,0]:=by
    dsimp [n,bDivisorBridgeRaw,centeredPrefixOfNorm,centeredT8,prefixCoords]
    norm_num
  have hρ:centeredBRho n=0:=by simp [centeredBRho,centeredT8,n,bDivisorBridgeRaw]
  have ha:centeredT4 n+n 14=0:=by simp [centeredT4,n,bDivisorBridgeRaw]
  have hs:centeredT2 n+n 13=1:=by simp [centeredT2,n,bDivisorBridgeRaw]
  have hx:n 12=0:=rfl
  have hl:(![n 11,n 10,n 9]:Fin 3→ℝ)=![0,0,1]:=by
    funext i;fin_cases i <;> rfl
  have hU:centeredB_Ucoeff n=0:=by
    funext i;fin_cases i <;> simp [centeredB_Ucoeff,centeredT2,centeredT4,centeredT8,n,bDivisorBridgeRaw]
  have hW:centeredB_Wcoeff n=![1,1,0,0]:=by
    funext i;fin_cases i <;> simp [centeredB_Wcoeff,centeredT2,centeredT4,centeredT8,n,bDivisorBridgeRaw]
  have he:=divisorFiniteProj_norm_actual n h0
  rw [hp,hρ,ha,hs,hx,hl,hU,hW] at he
  exact he

#print axioms divisorClosedCenter_exact
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source BRegularSignBridge
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 1000000

/-- Each genuine finite signed chart is contained in the actual regular
finite/seam chart locus, not just in the ordinary Grassmannian pivots. -/
theorem bPhysicalFiniteSigned_regular (s:ℝ):
    bPhysicalFiniteSigned s⊆bCenteredRegularReturn := by
  rintro P ⟨z,hz,rfl⟩
  let p:=prefixCoords z.1
  have hd:p.D0_drop≠0:=by
    rw [←bRawPrefixD0_exact]
    intro he
    have h:=hz.1
    rw [he,mul_zero] at h
    exact (lt_irrefl (0:ℝ)) h
  apply bFixedPrefix_regular p hd
  refine ⟨z.2,?_,rfl⟩
  exact hz.2

theorem bGuardedCentered_in_signed (n:Fin 25→ℝ) (h0:n 0=0) (s:ℝ)
    (hsg:0<s*(centeredPrefixOfNorm n).D0_drop)
    (hK:K_drop (centeredPrefixOfNorm n) (centeredBL n)≠0)
    (hWY:genSeamW (centeredPrefixOfNorm n) (centeredB_Wcoeff n)≠
      C (centeredBRho n)*H_drop (centeredPrefixOfNorm n)+centeredBPsi n):
    normProj25 .product20 n∈bPhysicalFiniteSigned s := by
  let p:=centeredPrefixOfNorm n
  let a:Fin 8→ℝ:=![p.h,p.B,p.chi,p.d0,p.f,p.t6,p.t5,p.t3]
  have hp:prefixCoords a=p:=by
    change prefixCoords ![p.h,p.B,p.chi,p.d0,p.f,p.t6,p.t5,p.t3]=p
    cases p
    rfl
  have hd:p.D0_drop≠0:=by
    intro he
    change 0<s*p.D0_drop at hsg
    rw [he,mul_zero] at hsg
    exact (lt_irrefl (0:ℝ)) hsg
  obtain ⟨z,hz,he⟩:=bFixedPrefixPhysicalRetained_contains_raw n h0 hd hK hWY
  refine ⟨(a,z),⟨?_,?_⟩,?_⟩
  · rw [bRawPrefixD0_exact,hp]; exact hsg
  · change z∈bFixedPrefixRetained (prefixCoords a).eps (prefixCoords a).delta
    rw [hp]
    exact hz
  · change bFixedPrefixProj (prefixCoords a) z=normProj25 .product20 n
    rw [hp]
    exact he

/-- The actual signed finite components attach to the verified physical
divisor-crossing arc. ALL non-central points of that arc already lie
in genuine relative chart domains. The only remaining point is the
actual fixed D0=0 center, not an arbitrary missing path hypothesis. -/
def bCenteredBridgeReturn : Set Mat33 := bCenteredRegularReturn∪{bDivisorPhysicalArc 0}

theorem bDivisorPhysicalArc_in_bridge (t:ℝ):
    bDivisorPhysicalArc t∈bCenteredBridgeReturn := by
  by_cases ht:t=0
  · subst t;exact Or.inr rfl
  · exact Or.inl (bPhysicalFiniteSigned_regular t
      (bDivisorPhysicalArc_signed t t (mul_self_pos.mpr ht)))

theorem bDivisorPhysicalArc_join_center (t:ℝ):
    JoinedIn bCenteredBridgeReturn (bDivisorPhysicalArc t) (bDivisorPhysicalArc 0) := by
  let f:ℝ→Mat33:=fun a=>bDivisorPhysicalArc (t*(1-a))
  have hf:Continuous f:=continuous_bDivisorPhysicalArc.comp
    (continuous_const.mul (continuous_const.sub continuous_id))
  have h0:f 0=bDivisorPhysicalArc t:=by simp [f]
  have h1:f 1=bDivisorPhysicalArc 0:=by simp [f]
  exact JoinedIn.ofLine hf.continuousOn h0 h1 (by
    rintro _ ⟨a,ha,rfl⟩
    exact bDivisorPhysicalArc_in_bridge (t*(1-a)))

/-- Every actual centered guarded finite B point reaches this one
explicit real bridge point. If its actual relative smooth chart is
established, the same paths join the two signs on that regular locus.
No general semialgebraic path-connectedness postulate is used. -/
theorem bGuardedCentered_reaches_bridge (n:Fin 25→ℝ) (h0:n 0=0)
    (hD:(centeredPrefixOfNorm n).D0_drop≠0)
    (hK:K_drop (centeredPrefixOfNorm n) (centeredBL n)≠0)
    (hWY:genSeamW (centeredPrefixOfNorm n) (centeredB_Wcoeff n)≠
      C (centeredBRho n)*H_drop (centeredPrefixOfNorm n)+centeredBPsi n):
    JoinedIn bCenteredBridgeReturn (normProj25 .product20 n) (bDivisorPhysicalArc 0) := by
  let s:ℝ:=(centeredPrefixOfNorm n).D0_drop
  have hs:s≠0:=hD
  have hn:=bGuardedCentered_in_signed n h0 s (mul_self_pos.mpr hs) hK hWY
  have ht:=bDivisorPhysicalArc_signed s s (mul_self_pos.mpr hs)
  have hjoin:JoinedIn (bPhysicalFiniteSigned s) (normProj25 .product20 n) (bDivisorPhysicalArc s):=
    (bPhysicalFiniteSigned_pathConnected s hs).joinedIn _ hn _ ht
  have hsub:bPhysicalFiniteSigned s⊆bCenteredBridgeReturn:=fun P hP=>Or.inl (bPhysicalFiniteSigned_regular s hP)
  exact (hjoin.mono hsub).trans (bDivisorPhysicalArc_join_center s)

#print axioms bGuardedCentered_reaches_bridge
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source BRegularDivisorChartBridge
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Metric Polynomial Filter Topology
noncomputable section

/-- The chart center is exactly the physical path's D0=0 crossing. -/
theorem actual_divisor_bridge_center :
    divisorRealCenter=bDivisorPhysicalArc 0 := divisorClosedCenter_exact

/-- Both signed finite components meet at a genuine relative chart crossing
of the physical B compactification, not at an arbitrary singular limit. -/
theorem actual_divisor_bridge_chart :
    ∃ r>0,∃ δ>0,
      (divisorCenteredOrdinary ∩ ball (bDivisorPhysicalArc 0) δ =
        (divisor24Proj '' closedBall divisor24Center r) ∩ ball (bDivisorPhysicalArc 0) δ) ∧
      Nonempty ((closedBall divisor24Center r) ≃ₜ (divisor24Proj '' closedBall divisor24Center r)) := by
  obtain ⟨r,hr,δ,hδ,he,hh⟩:=divisor24RelativeLocalHomeomorphism
  rw [actual_divisor_bridge_center] at he
  exact ⟨r,hr,δ,hδ,he,hh⟩

#print axioms actual_divisor_bridge_center
#print axioms actual_divisor_bridge_chart
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- The next source repeats a theorem already imported from M028.
namespace Ch4RecordedZeroAction
open MultiplicationBudget.DropUnion hiding affineSpaceProj_zero_Gr8

-- Source DropUnion.BCenteredZeroAction
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxHeartbeats 1000000

lemma affineSpaceProj_zero_Gr8 {P:Mat33} (hP:P∈Gr8) : affineSpaceProj 0 P=P := by
  have h0 : shiftVecLin 0=LinearMap.id := by
    apply LinearMap.ext
    intro x
    change shiftVec32 0 x=x
    conv_lhs => rw [←polyToE32_vecPoly32 x,shiftVec32_poly 0 (vecPoly32_cap x),map_zero,add_zero,comp_X,polyToE32_vecPoly32]
  rw [show affineSpaceProj 0 P=projOfSubspace8 (Submodule.map (shiftVecLin 0) (subspaceOfProj P)) from rfl,h0,Submodule.map_id]
  obtain ⟨F,hF,rfl⟩ := hP
  rw [subspaceOfProj_projOfFrame hF,projOfSubspace8_eq_of_basis (isFrame8_linearIndependent hF) rfl]
  obtain ⟨hG,hspan⟩ := span_gramSchmidt8 (isFrame8_linearIndependent hF)
  exact projOfFrame_eq_of_span_eq hG hF hspan

#print axioms affineSpaceProj_zero_Gr8
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

end Ch4RecordedZeroAction

-- Source BGenericIncidentGlobalBridge
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxHeartbeats 1000000

/-- The genuine ordinary B relative charts together with the actual
D0=0 crossing, extended by the original free-center action. -/
def bFullBridgeReturn : Set Mat33 :=
  {P|∃ t:ℝ,∃ Q∈bCenteredBridgeReturn,affineSpaceProj t Q=P}

theorem bCenteredBridgeReturn_exclusive :
    bCenteredBridgeReturn⊆bPhysicalExclusiveOrdinary := by
  intro P hP
  rcases hP with hR|hC
  · exact hR.1
  · have he:P=bDivisorPhysicalArc 0:=hC
    rw [he]
    exact bDivisorPhysicalArc_exclusive 0

theorem bFullRegularReturn_sub_bridge : bFullRegularReturn⊆bFullBridgeReturn := by
  rintro _ ⟨t,Q,hQ,rfl⟩
  exact ⟨t,Q,Or.inl hQ,rfl⟩

theorem bCenteredBridge_shift_joined (t:ℝ) {P Q:Mat33}
    (h:JoinedIn bCenteredBridgeReturn P Q) :
    JoinedIn bFullBridgeReturn (affineSpaceProj t P) (affineSpaceProj t Q) := by
  have hc:ContinuousOn (affineSpaceProj t) bCenteredBridgeReturn :=
    (affineSpaceProj_continuousOn t (shapePiv8 .product20)).mono
      (fun R hR=>by
        have hE:=bCenteredBridgeReturn_exclusive hR
        exact ⟨OmegaB_subset_Gr8 hE.1.1,hE.1.2⟩)
  exact (h.map hc).mono (by rintro _ ⟨R,hR,rfl⟩; exact ⟨t,R,hR,rfl⟩)

theorem bFixedPrefixPhysicalRetained_reaches_bridge (p:PrefixParams)
    (hD:p.D0_drop≠0) {P:Mat33} (hP:P∈bFixedPrefixPhysicalRetained p) :
    JoinedIn bCenteredBridgeReturn P (bDivisorPhysicalArc 0) := by
  obtain ⟨z,hz,rfl⟩:=hP
  let n:=bFixedPrefixParams p z
  obtain ⟨h0,hp,hK,hWY⟩:=bFixedPrefix_guards p hD z hz
  have hD':(centeredPrefixOfNorm n).D0_drop≠0:=by rw [hp];exact hD
  have hK':K_drop (centeredPrefixOfNorm n) (centeredBL n)≠0:=by rw [hp];exact hK
  have hWY':genSeamW (centeredPrefixOfNorm n) (centeredB_Wcoeff n)≠
      C (centeredBRho n)*H_drop (centeredPrefixOfNorm n)+centeredBPsi n:=by rw [hp];exact hWY
  exact bGuardedCentered_reaches_bridge n h0 hD' hK' hWY'

/-- The entire real center coordinate contracts at the actual verified
crossing; no singular artificial center point is inserted. -/
theorem bFullBridge_shift_center (t:ℝ) :
    JoinedIn bFullBridgeReturn (affineSpaceProj t (bDivisorPhysicalArc 0)) (bDivisorPhysicalArc 0) := by
  let Q:=bDivisorPhysicalArc 0
  have hQ:=bDivisorPhysicalArc_exclusive 0
  let q:BOrdinary:=⟨Q,hQ.1⟩
  let f:ℝ→Mat33:=fun a=>affineSpaceProj (t*(1-a)) Q
  have hF:Continuous (fun a:ℝ=>(t*(1-a),q)) :=
    (continuous_const.mul (continuous_const.sub continuous_id)).prodMk continuous_const
  have hf:Continuous f :=
    continuous_subtypeVal.comp (continuous_BOrdinaryShift.comp hF)
  have h0:f 0=affineSpaceProj t Q:=by simp [f]
  have h1:f 1=Q:=by
    change affineSpaceProj (t*(1-1)) Q=Q
    rw [sub_self,mul_zero]
    exact affineSpaceProj_zero_Gr8 (OmegaB_subset_Gr8 hQ.1.1)
  exact JoinedIn.ofLine hf.continuousOn h0 h1 (by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨t*(1-a),Q,Or.inr rfl,rfl⟩)

/-- Every original algebraically generic physical B incident point reaches
one and the same true relative divisor chart, in the actual full 25D
regular bridge locus. No sign or connected-component hypothesis remains. -/
theorem bGenericIncident_reaches_same_bridge (u:Fin 25→ℝ) {p:E32}
    (hi:AlgebraicIndependent ℚ p)
    (hfix:matVec33 (normProj25 .product20 u) p=p) :
    JoinedIn bFullBridgeReturn (normProj25 .product20 u) (bDivisorPhysicalArc 0) := by
  obtain ⟨t,q,r,hr,hD,hreach,_,_⟩:=bGenericIncident_regular_return u hi hfix
  let v:Fin 3→ℝ:=![0,0,1]
  have hv:v≠0:=by intro he;have hh:=congrFun he 2;norm_num [v] at hh
  have hτ:(-r:ℝ)≠0:=neg_ne_zero.mpr hr.ne'
  have hW:(0:Fin 4→ℝ) 2≠1/(-r):=Ne.symm (one_div_ne_zero hτ)
  have hmem:=genSeamProj_finite_retained q hD 0 0 0 (-r) hτ v hv 0 0 hW
  have hcenter:=bFixedPrefixPhysicalRetained_reaches_bridge q hD hmem
  have hlink:=bCenteredBridge_shift_joined (-t) hcenter
  exact ((hreach.mono bFullRegularReturn_sub_bridge).trans hlink).trans
    (bFullBridge_shift_center (-t))

theorem bGenericIncidents_joined (u v:Fin 25→ℝ) {p:E32} (hi:AlgebraicIndependent ℚ p)
    (hu:matVec33 (normProj25 .product20 u) p=p)
    (hv:matVec33 (normProj25 .product20 v) p=p) :
    JoinedIn bFullBridgeReturn (normProj25 .product20 u) (normProj25 .product20 v) :=
  (bGenericIncident_reaches_same_bridge u hi hu).trans
    (bGenericIncident_reaches_same_bridge v hi hv).symm

#print axioms bGenericIncident_reaches_same_bridge
#print axioms bGenericIncidents_joined
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5

-- Source ActualGuardedPairContinuous
section PhysicalPart6
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Topology

/-- Typed product composition, factored before instantiating the very
large actual Grassmannian projector and frame definitions. -/
theorem guarded_pair_continuousOn {X Y Z W:Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
    (K:Set X) (G:Set (Y×Z)) (P:X→Y) (Q:X→Z) (f:Y×Z→W)
    (hP:ContinuousOn P K) (hQ:ContinuousOn Q K) (hf:ContinuousOn f G)
    (hG:∀ x∈K,(P x,Q x)∈G):
    ContinuousOn (fun x=>f (P x,Q x)) K :=
  hf.comp (hP.prodMk hQ) hG

#print axioms guarded_pair_continuousOn
end MultiplicationBudget.DropUnion

end
end PhysicalPart6
