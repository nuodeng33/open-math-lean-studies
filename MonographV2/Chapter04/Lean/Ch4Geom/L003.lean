import Ch4Geom.L002
import Ch4Geom.M042
import Ch4Geom.L001

-- Source BCommonCoordinatePhysicalCharts
section PhysicalPart1
namespace MultiplicationBudget.DropUnion
open Set Metric Topology
noncomputable section
set_option maxRecDepth 1600
set_option maxHeartbeats 900000

/-- One fixed physical seam chart uses exactly the original transition
ordering and covers every original exclusive point satisfying its true
source guard. -/
theorem actualSeam_common_chart (e:SeamTransitionSpace≃L[ℝ] FlatLocal25)
    (Q:FlatActualUnionPoint) (hQ:Q.val∈bPhysicalExclusiveOrdinary)
    (hQV:(⟨Q.val,hQ.1⟩:BOrdinary)∈Seam25RelativeRange):
    ∃ C:ActualPivotOpenChart Q,C.s=.product20 ∧
      (∀ z∈C.U,(C.P z).val=seamTransitionPhysical (e.symm z)) ∧
      ∀ v:SeamTransitionSpace,(transSeamEquiv v).2∈Seam24OpenDomain→
        seamTransitionPhysical v∈bPhysicalExclusiveOrdinary→e v∈C.U := by
  let U:Set (ℝ×Seam24):=(Set.univ:Set ℝ)×ˢSeam24OpenDomain
  have hU:IsOpen U:=isOpen_univ.prod Seam24OpenDomain_open
  let f:U≃ₜ Seam25RelativeRange:=(Homeomorph.Set.prod _ _).trans
    ((Homeomorph.prodCongr (Homeomorph.Set.univ ℝ) (Homeomorph.refl _)).trans seam25RelativeHomeo)
  have hf (a:U):(f a).val.val=seam25Proj a.val:=rfl
  let E: (ℝ×Seam24)≃L[ℝ] FlatLocal25:=transSeamEquiv.symm.trans e
  obtain ⟨C,hs,hforward,hcover⟩:=from_BOrdinary_homeo_to_actual_chart_explicit_range
    E U hU Seam25RelativeRange Seam25RelativeRange_open f Q hQ hQV
  refine ⟨C,hs,?_,?_⟩
  · intro z hz
    obtain ⟨hu,hp⟩:=hforward z hz
    rw [hp,hf]
    change seam25Proj (transSeamEquiv (e.symm z))=_
    exact transSeamEquiv_physical _
  · intro v hv hve
    let a:U:=⟨transSeamEquiv v,mem_univ _,hv⟩
    have hpa:(f a).val.val=seamTransitionPhysical v:=(hf a).trans (transSeamEquiv_physical v)
    have hne:(f a).val.val∉OmegaA∪OmegaC:=by rw [hpa];exact fun h=>h.elim hve.2.1 hve.2.2
    have h:=hcover a hne
    have he:E a.val=e v:=by change e (transSeamEquiv.symm (transSeamEquiv v))=e v;rw [transSeamEquiv.symm_apply_apply]
    exact he ▸ h

/-- The original finite-return chart uses exactly the same common
transition basis, including finite c=0 points. -/
theorem actualFinite_common_chart (e:SeamTransitionSpace≃L[ℝ] FlatLocal25)
    (Q:FlatActualUnionPoint) (hQ:Q.val∈bPhysicalExclusiveOrdinary)
    (hQV:(⟨Q.val,hQ.1⟩:BOrdinary)∈Finite25RelativeRange):
    ∃ C:ActualPivotOpenChart Q,C.s=.product20 ∧
      (∀ z∈C.U,(C.P z).val=finiteTransitionPhysical (e.symm z)) ∧
      ∀ v:SeamTransitionSpace,(transFiniteEquiv v).2∈Finite24Domain→
        finiteTransitionPhysical v∈bPhysicalExclusiveOrdinary→e v∈C.U := by
  let U:Set (ℝ×BFinite24):=(Set.univ:Set ℝ)×ˢFinite24Domain
  have hU:IsOpen U:=isOpen_univ.prod Finite24Domain_open
  let f:U≃ₜ Finite25RelativeRange:=(Homeomorph.Set.prod _ _).trans
    ((Homeomorph.prodCongr (Homeomorph.Set.univ ℝ) (Homeomorph.refl _)).trans finite25RelativeHomeo)
  have hf (a:U):(f a).val.val=affineSpaceProj (-(a.val.1)) (finite24Forward a.val.2):=by
    let z:Finite24Domain:=⟨a.val.2,a.property.2⟩
    change affineSpaceProj (-a.val.1) (finite24RelativeHomeo z).val.val.val=_
    have he:(finite24RelativeHomeo z).val.val.val=finite24Forward z:=by
      change (Classical.choose (finite24_forward_centered z)).val.val=finite24Forward z
      exact Classical.choose_spec (finite24_forward_centered z)
    rw [he]
  let E: (ℝ×BFinite24)≃L[ℝ] FlatLocal25:=transFiniteEquiv.symm.trans e
  obtain ⟨C,hs,hforward,hcover⟩:=from_BOrdinary_homeo_to_actual_chart_explicit_range
    E U hU Finite25RelativeRange Finite25RelativeRange_open f Q hQ hQV
  refine ⟨C,hs,?_,?_⟩
  · intro z hz
    obtain ⟨hu,hp⟩:=hforward z hz
    rw [hp,hf]
    change affineSpaceProj (-(transFiniteEquiv (e.symm z)).1)
      (finite24Forward (transFiniteEquiv (e.symm z)).2)=_
    exact transFiniteEquiv_physical _
  · intro v hv hve
    let a:U:=⟨transFiniteEquiv v,mem_univ _,hv⟩
    have hpa:(f a).val.val=finiteTransitionPhysical v:=(hf a).trans (transFiniteEquiv_physical v)
    have hne:(f a).val.val∉OmegaA∪OmegaC:=by rw [hpa];exact fun h=>h.elim hve.2.1 hve.2.2
    have h:=hcover a hne
    have he:E a.val=e v:=by change e (transFiniteEquiv.symm (transFiniteEquiv v))=e v;rw [transFiniteEquiv.symm_apply_apply]
    exact he ▸ h

#print axioms actualSeam_common_chart
#print axioms actualFinite_common_chart
end
end MultiplicationBudget.DropUnion

end PhysicalPart1

-- Source DropUnion.ActualCollarDualTransverse
section PhysicalPart2
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Matrix
noncomputable section

/-- At a generic actual zero the dual complement coordinates are genuinely
transverse; their strict derivative is the original residual isomorphism
multiplied by a nonzero negative scalar. The Gram change of coordinates
from the canonical ordered complement frame has strictly positive determinant. -/
theorem actual_collar_dual_transverse (s:Rank32.Shape) (p:Point33)
    (hp:0<p (Fin.last 32)) (hi:AlgebraicIndependent ℚ p)
    (u:GatePoint25) (hz:collarSection p (normProj25 s u)=0):
    ∃ A:GatePoint25 ≃L[ℝ] (Nonpivot25 s→ℝ),
      HasStrictFDerivAt (normResidual25 s p) A.toContinuousLinearMap u ∧
      HasStrictFDerivAt
        (fun v=>actualPerpDualRead25 s (normProj25 s v) (collarSection p (normProj25 s v)))
        ((-(p (Fin.last 32))⁻¹) • A.toContinuousLinearMap) u ∧
      0<(actualPerpGram25 s (normProj25 s u)).det := by
  have hG:normProj25 s u∈Gr8:=by
    obtain ⟨hf,_⟩:=span_gramSchmidt8 (linearIndependent_normBasis25 s u)
    exact ⟨gramSchmidt8 (normBasis25 s u),hf,rfl⟩
  have hsep:2*collarDelta p≤normProj25 s u (Fin.last 32) (Fin.last 32):=
    (collarSection_zero_iff hp hG).2 hz
  have hlt:collarDelta p<normProj25 s u (Fin.last 32) (Fin.last 32):=by
    linarith [collarDelta_pos p]
  have hc:Continuous (fun v:GatePoint25=>normProj25 s v (Fin.last 32) (Fin.last 32)):=
    (continuous_apply (Fin.last 32)).comp ((continuous_apply (Fin.last 32)).comp (continuous_normProj25 s))
  have hnear:∀ᶠ v in 𝓝 u,collarDelta p<normProj25 s v (Fin.last 32) (Fin.last 32):=
    continuousAt_const.eventually_lt hc.continuousAt hlt
  obtain ⟨A,hA⟩:=normResidual25_transverse s p u hi ((normResidual25_collar_iff s p u hp).mpr hz)
  refine ⟨A,hA,?_,actualPerpGram_det_positive s _⟩
  apply (hA.const_smul (-(p (Fin.last 32))⁻¹)).congr_of_eventuallyEq
  filter_upwards [hnear] with v hv
  exact (collarDual_eq_residual s p v hv.le).symm

#print axioms actualPerpGram_det_positive
#print axioms actual_collar_dual_transverse

end
end MultiplicationBudget.DropUnion

end PhysicalPart2

-- Source DropUnion.ActualPerpDualDecode
section PhysicalPart3
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Matrix
noncomputable section

/-- Inverse of the actual ordered dual frame, not an assumed local trivialization. -/
def actualPerpDualDecode25 (s:Rank32.Shape) (P:Mat33) (q:Nonpivot25 s→ℝ):E32 :=
  actualPerpDecode25 s P ((actualPerpGram25 s P)⁻¹ *ᵥ q)

theorem actualPerpDualDecode_read (s:Rank32.Shape) {P:Mat33} (hP:P∈Gr8)
    (hd:(pivotBlock8 (normPivotIndex s) P).det≠0) {x:E32} (hx:matVec33 P x=0):
    actualPerpDualDecode25 s P (actualPerpDualRead25 s P x)=x := by
  let c:Nonpivot25 s→ℝ:=fun j=>x j.val
  have he:actualPerpDecode25 s P c=x:=actualPerpDecode_read s hP hd hx
  have hr:actualPerpDualRead25 s P x=actualPerpGram25 s P *ᵥ c:=
    (congrArg (actualPerpDualRead25 s P) he.symm).trans (actualPerpDualRead_decode s P c)
  have hn:IsUnit (actualPerpGram25 s P).det:=isUnit_iff_ne_zero.mpr (ne_of_gt (actualPerpGram_det_positive s P))
  unfold actualPerpDualDecode25
  rw [hr,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hn,Matrix.one_mulVec]
  exact he

theorem actualPerpDualRead_dualDecode (s:Rank32.Shape) (P:Mat33) (q:Nonpivot25 s→ℝ):
    actualPerpDualRead25 s P (actualPerpDualDecode25 s P q)=q := by
  have hn:IsUnit (actualPerpGram25 s P).det:=isUnit_iff_ne_zero.mpr (ne_of_gt (actualPerpGram_det_positive s P))
  rw [actualPerpDualDecode25,actualPerpDualRead_decode,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hn,Matrix.one_mulVec]

theorem actualPerpDualDecode_perp (s:Rank32.Shape) {P:Mat33} (hP:P∈Gr8)
    (hd:(pivotBlock8 (normPivotIndex s) P).det≠0) (q:Nonpivot25 s→ℝ):
    matVec33 P (actualPerpDualDecode25 s P q)=0:=
  actualPerpDecode_perp s hP hd _

theorem actualPerpDualDecode_zero_iff (s:Rank32.Shape) (P:Mat33) (q:Nonpivot25 s→ℝ):
    actualPerpDualDecode25 s P q=0↔q=0 := by
  constructor
  · intro h
    have he:=actualPerpDualRead_dualDecode s P q
    rw [h] at he
    have hzero:actualPerpDualRead25 s P (0:E32)=0:=by
      funext j
      change (∑ k:Fin 33,(0:ℝ)*actualPerpFrame25 s P j k)=0
      simp
    rw [hzero] at he
    exact he.symm
  · intro h
    rw [h,actualPerpDualDecode25,Matrix.mulVec_zero]
    exact (actualPerpDecode_zero_iff s P 0).mpr rfl

/-- The true inverse dual coordinates are continuous throughout each actual pivot
chart. No smooth projection or local-frame hypothesis is added. -/
theorem actualPerpDualDecode_continuousAt (s:Rank32.Shape) {P:Mat33}
    (hd:(pivotBlock8 (normPivotIndex s) P).det≠0) (q:Nonpivot25 s→ℝ):
    ContinuousAt (fun z:Mat33×(Nonpivot25 s→ℝ)=>actualPerpDualDecode25 s z.1 z.2) (P,q):=by
  have hGram:ContinuousAt (actualPerpGram25 s) P:=by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    let f:=fun Q:Mat33=>actualPerpFrame25 s Q i
    let g:=fun Q:Mat33=>actualPerpFrame25 s Q j
    have hf:ContinuousAt f P:=actualPerpFrame_continuousAt s hd i
    have hg:ContinuousAt g P:=actualPerpFrame_continuousAt s hd j
    have ht (k:Fin 33):ContinuousAt (fun Q=>f Q k*g Q k) P:=
      ((continuousAt_pi.mp hf) k).mul ((continuousAt_pi.mp hg) k)
    have hs (t:Finset (Fin 33)):ContinuousAt (fun Q=>∑ k∈t,f Q k*g Q k) P:=by
      classical
      induction t using Finset.induction_on with
      | empty=>simpa using continuousAt_const
      | @insert k t hk ih=>
        simp only [Finset.sum_insert hk]
        exact (ht k).add ih
    exact hs Finset.univ
  have hInv:ContinuousAt (fun Q:Mat33=>(actualPerpGram25 s Q)⁻¹) P:=by
    apply ContinuousAt.comp (continuousAt_matrix_inv _ ?_) hGram
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (ne_of_gt (actualPerpGram_det_positive s P))
  let F:=fun z:Mat33×(Nonpivot25 s→ℝ)=>(actualPerpGram25 s z.1)⁻¹ *ᵥ z.2
  have hF:ContinuousAt F (P,q):=by
    apply continuousAt_pi.mpr
    intro i
    let J:=fun z:Mat33×(Nonpivot25 s→ℝ)=>(actualPerpGram25 s z.1)⁻¹
    have hfst:ContinuousAt (fun z:Mat33×(Nonpivot25 s→ℝ)=>z.1) (P,q):=continuous_fst.continuousAt
    have hsnd:ContinuousAt (fun z:Mat33×(Nonpivot25 s→ℝ)=>z.2) (P,q):=continuous_snd.continuousAt
    have hJ:ContinuousAt J (P,q):=ContinuousAt.comp' (f:=fun z:Mat33×(Nonpivot25 s→ℝ)=>z.1)
      (g:=fun Q:Mat33=>(actualPerpGram25 s Q)⁻¹) (x:=(P,q)) hInv hfst
    have hi:ContinuousAt (fun z=>J z i) (P,q):=(continuousAt_pi.mp hJ) i
    have ht (j:Nonpivot25 s):ContinuousAt (fun z=>J z i j*z.2 j) (P,q):=
      ((continuousAt_pi.mp hi) j).mul ((continuousAt_pi.mp hsnd) j)
    have hs (t:Finset (Nonpivot25 s)):ContinuousAt (fun z=>∑ j∈t,J z i j*z.2 j) (P,q):=by
      classical
      induction t using Finset.induction_on with
      | empty=>simpa using continuousAt_const
      | @insert j t hj ih=>
        simp only [Finset.sum_insert hj]
        exact (ht j).add ih
    exact hs Finset.univ
  let G:Mat33×(Nonpivot25 s→ℝ)→E32:=fun z=>actualPerpDecode25 s z.1 z.2
  let H:Mat33×(Nonpivot25 s→ℝ)→Mat33×(Nonpivot25 s→ℝ):=fun z=>(z.1,F z)
  have hG:ContinuousAt G (H (P,q)):=actualPerpDecode_continuousAt s hd (F (P,q))
  have hH:ContinuousAt H (P,q):=continuous_fst.continuousAt.prodMk hF
  change ContinuousAt (fun z=>G (H z)) (P,q)
  exact ContinuousAt.comp' (f:=H) (g:=G) (x:=(P,q)) hG hH

#print axioms actualPerpDualDecode_read
#print axioms actualPerpDualDecode_continuousAt
end
end MultiplicationBudget.DropUnion

end PhysicalPart3

-- Source ActualPivotDualCoordinateDefs
section PhysicalPart4
namespace MultiplicationBudget.DropUnion
open Set Metric Topology
noncomputable section
set_option maxHeartbeats 250000
def dualLocalIndex (s:Rank32.Shape):Nonpivot25 s≃Fin 25 :=
  Fintype.equivFinOfCardEq (normNonpivot_card s)

def dualLocalRead (s:Rank32.Shape) (P:Mat33) (w:E32) : FlatLocal25 :=
  actualPerpDualRead25 s P w ∘ (dualLocalIndex s).symm

def dualLocalDecode (s:Rank32.Shape) (P:Mat33) (q:FlatLocal25):E32 :=
  actualPerpDualDecode25 s P (q ∘ dualLocalIndex s)

#print axioms dualLocalRead
#print axioms dualLocalDecode
end
end MultiplicationBudget.DropUnion

end PhysicalPart4

-- Source ActualPivotDualReadDecode
section PhysicalPart5
namespace MultiplicationBudget.DropUnion
open Set Metric Topology
noncomputable section
set_option maxHeartbeats 250000
theorem dualLocalRead_decode (s:Rank32.Shape) (P:Mat33) (q:FlatLocal25):
    dualLocalRead s P (dualLocalDecode s P q)=q := by
  let e:=dualLocalIndex s
  have h:=actualPerpDualRead_dualDecode s P (q ∘ e)
  change (actualPerpDualRead25 s P (actualPerpDualDecode25 s P (q ∘ e))) ∘ e.symm=q
  rw [h]
  funext i
  exact congrArg q (e.apply_symm_apply i)

#print axioms dualLocalRead_decode
end
end MultiplicationBudget.DropUnion

end PhysicalPart5

-- Source ActualPivotDualDecodeRead
section PhysicalPart6
namespace MultiplicationBudget.DropUnion
open Set Metric Topology
noncomputable section
set_option maxHeartbeats 50000

private theorem comp_reindex_cancel {α β γ:Type*} (e:α≃β) (f:α→γ):
    (f ∘ e.symm) ∘ e=f:=by
  funext x
  exact congrArg f (e.symm_apply_apply x)

/-- Reindex the previously established physical inverse identity, without
elaborating the heavy Gr8 and physical residual hypotheses inside the
coordinate congruence. The caller uses actualPerpDualDecode_read. -/
theorem dualLocalDecode_read_of (s:Rank32.Shape) (P:Mat33) (w:E32)
    (h:actualPerpDualDecode25 s P (actualPerpDualRead25 s P w)=w):
    dualLocalDecode s P (dualLocalRead s P w)=w := by
  unfold dualLocalDecode dualLocalRead
  rw [comp_reindex_cancel]
  exact h

#print axioms dualLocalDecode_read_of
end
end MultiplicationBudget.DropUnion

end PhysicalPart6

-- Source ActualPivotDualCoordinates
section PhysicalPart7
namespace MultiplicationBudget.DropUnion
open Set Metric Topology
noncomputable section
set_option maxHeartbeats 250000

theorem dualLocalDecode_perp (s:Rank32.Shape) {P:Mat33} (hP:P∈Gr8)
    (hdet:(pivotBlock8 (normPivotIndex s) P).det≠0) (q:FlatLocal25):
    matVec33 P (dualLocalDecode s P q)=0:=
  actualPerpDualDecode_perp s hP hdet (q ∘ dualLocalIndex s)

theorem dualLocalDecode_zero_iff (s:Rank32.Shape) (P:Mat33) (q:FlatLocal25):
    dualLocalDecode s P q=0↔q=0 := by
  let e:=dualLocalIndex s
  have h:=actualPerpDualDecode_zero_iff s P (q ∘ e)
  change actualPerpDualDecode25 s P (q ∘ e)=0↔q=0
  refine h.trans ?_
  constructor
  · intro h
    funext i
    have hh:=congrFun h (e.symm i)
    simpa only [Function.comp_apply,Equiv.apply_symm_apply,Pi.zero_apply] using hh
  · intro h
    rw [h]
    rfl

theorem dualLocalRead_zero_iff (s:Rank32.Shape) {P:Mat33} (hP:P∈Gr8)
    (hdet:(pivotBlock8 (normPivotIndex s) P).det≠0) {w:E32} (hperp:matVec33 P w=0):
    dualLocalRead s P w=0↔w=0 := by
  have he:=dualLocalDecode_read_of s P w (@actualPerpDualDecode_read s P hP hdet w hperp)
  have hz:=dualLocalDecode_zero_iff s P (dualLocalRead s P w)
  exact hz.symm.trans (congrArg (fun q:E32=>q=0) he).to_iff

#print axioms dualLocalRead_zero_iff
end
end MultiplicationBudget.DropUnion

end PhysicalPart7

-- Source ActualPivotDualReadPointContinuous
section PhysicalPart8
namespace MultiplicationBudget.DropUnion
open Set Metric Topology
noncomputable section
set_option maxHeartbeats 60000

/-- One ordered dual coordinate is a continuous scalar pairing of the
already verified continuous actual perpendicular frame and the physical
vector. Use the prior finite dot continuity theorem, not expansion of
the large Gram/projection expression. -/
theorem actualDualRead_point_continuousAt (s:Rank32.Shape) (P:Mat33) (w:E32)
    (hd:(pivotBlock8 (normPivotIndex s) P).det≠0) (j:Nonpivot25 s):
    ContinuousAt (fun q:Mat33×E32=>actualPerpDualRead25 s q.1 q.2 j) (P,w) := by
  have hF:ContinuousAt (fun Q:Mat33=>actualPerpFrame25 s Q j) P:=
    @actualPerpFrame_continuousAt s P hd j
  have hf:ContinuousAt (fun q:Mat33×E32=>q.1) (P,w):=continuous_fst.continuousAt
  have hF':ContinuousAt (fun q:Mat33×E32=>actualPerpFrame25 s q.1 j) (P,w):=
    ContinuousAt.comp (f:=fun q:Mat33×E32=>q.1) (g:=fun Q:Mat33=>actualPerpFrame25 s Q j) hF hf
  have hd':Continuous (fun q:E32×E32=>dot33 q.1 q.2):=cont_dot33 continuous_fst continuous_snd
  have hpair:ContinuousAt (fun q:Mat33×E32=>(q.2,actualPerpFrame25 s q.1 j)) (P,w):=
    (show ContinuousAt (fun q:Mat33×E32=>q.2) (P,w) from continuous_snd.continuousAt).prodMk hF'
  change ContinuousAt (fun q:Mat33×E32=>dot33 q.2 (actualPerpFrame25 s q.1 j)) (P,w)
  exact ContinuousAt.comp (f:=fun q:Mat33×E32=>(q.2,actualPerpFrame25 s q.1 j))
    (g:=fun q:E32×E32=>dot33 q.1 q.2) hd'.continuousAt hpair

#print axioms actualDualRead_point_continuousAt
end
end MultiplicationBudget.DropUnion

end PhysicalPart8

-- Source ActualPerpDualReadVectorContinuous
section PhysicalPart9
namespace MultiplicationBudget.DropUnion
open Set Topology
noncomputable section
set_option maxHeartbeats 60000

theorem actualPerpDualRead_vector_continuousOn (s:Rank32.Shape):
    ContinuousOn (fun q:Mat33×E32=>actualPerpDualRead25 s q.1 q.2)
      {q:Mat33×E32|(pivotBlock8 (normPivotIndex s) q.1).det≠0} := by
  intro q hq
  apply continuousWithinAt_pi.mpr
  intro j
  have hd:(pivotBlock8 (normPivotIndex s) q.1).det≠0:=hq
  have h:ContinuousAt (fun x:Mat33×E32=>actualPerpDualRead25 s x.1 x.2 j) (q.1,q.2):=
    actualDualRead_point_continuousAt s q.1 q.2 hd j
  exact h.continuousWithinAt

#print axioms actualPerpDualRead_vector_continuousOn
end
end MultiplicationBudget.DropUnion

end PhysicalPart9
