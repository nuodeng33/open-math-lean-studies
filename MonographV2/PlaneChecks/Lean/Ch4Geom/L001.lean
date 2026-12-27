import Ch4Geom.M001
import DropUnion.ProjectorPivotChart
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Real.Sqrt

-- Source DropUnion.ActualComplementFrames
section PhysicalPart1
namespace MultiplicationBudget.DropUnion
open Set
noncomputable section

/-- The actual complement frame in canonical nonpivot coordinates for each
of the three original eight-plane pivot charts. No choice of frame along a
path is made. -/
def actualPerpFrame25 (s:Rank32.Shape) (P:Mat33) (j:Nonpivot25 s):E32 :=
  ebasis j.val - ∑ i:Fin 8,
    pivotReadBasis8 (normPivotIndex s) P i j.val • ebasis (normPivotIndex s i)

theorem actualPerpFrame_coords (s:Rank32.Shape) (P:Mat33) (j k:Nonpivot25 s):
    actualPerpFrame25 s P j k.val=if k=j then 1 else 0 := by
  classical
  have hdis (i:Fin 8):k.val≠normPivotIndex s i:=fun h=>k.property ⟨i,h.symm⟩
  unfold actualPerpFrame25
  simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,ebasis,hdis,
    ite_false,mul_zero,Finset.sum_const_zero,sub_zero]
  by_cases h:k=j
  · subst k
    simp
  · have hne:k.val≠j.val:=fun he=>h (Subtype.ext he)
    simp [h,hne]

theorem actualPerpFrame_orthogonal (s:Rank32.Shape) {P:Mat33}
    (hd:(pivotBlock8 (normPivotIndex s) P).det≠0) (j:Nonpivot25 s) (k:Fin 8):
    dot33 (actualPerpFrame25 s P j) (pivotReadBasis8 (normPivotIndex s) P k)=0 := by
  let d:=normPivotIndex s
  let B:=pivotReadBasis8 d P
  change dot33 (ebasis j.val - ∑ i:Fin 8,B i j.val • ebasis (d i)) (B k)=0
  rw [dot33_sub_left,dot33_ebasis_left]
  have hsum (U:Finset (Fin 8)):
      dot33 (∑ i∈U,B i j.val • ebasis (d i)) (B k)=
      ∑ i∈U,B i j.val * B k (d i) := by
    induction U using Finset.induction_on with
    | empty=>simp [dot33]
    | @insert i U hi ih=>rw [Finset.sum_insert hi,Finset.sum_insert hi,dot33_add_left,ih,dot33_smul_left,dot33_ebasis_left]
  rw [hsum,Finset.sum_eq_single k]
  · change B k j.val-B k j.val*pivotReadBasis8 d P k (d k)=0
    rw [pivotReadBasis8_coords _ hd]
    simp
  · intro i _ hi
    change B i j.val*pivotReadBasis8 d P k (d i)=0
    rw [pivotReadBasis8_coords _ hd,ite_eq_right hi,mul_zero]
  · simp

theorem actualPerpFrame_mem (s:Rank32.Shape) {P:Mat33} (hP:P∈Gr8)
    (hd:(pivotBlock8 (normPivotIndex s) P).det≠0) (j:Nonpivot25 s):
    actualPerpFrame25 s P j∈perpOfProj P := by
  have hp:∀ y∈subspaceOfProj P,dot33 (actualPerpFrame25 s P j) y=0:=by
    rw [←pivotReadBasis8_span _ hP hd]
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy=>obtain ⟨k,rfl⟩:=hy;exact actualPerpFrame_orthogonal s hd j k
    | zero=>simp [dot33]
    | add a b _ _ ha hb=>rw [dot33_add_right,ha,hb,add_zero]
    | smul a b _ h=>rw [dot33_smul_right,h,mul_zero]
  obtain ⟨F,hF,hEq⟩:=hP
  rw [mem_perpOfProj_iff,←hEq,matVec33_projOfFrame_eq_zero_iff hF,←subspaceOfProj_projOfFrame hF,hEq]
  exact hp

theorem actualPerpFrame_independent (s:Rank32.Shape) (P:Mat33):
    LinearIndependent ℝ (actualPerpFrame25 s P) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c h i
  have he:=congrFun h i.val
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,actualPerpFrame_coords] at he
  rw [Finset.sum_eq_single i] at he
  · simpa only [ite_true,mul_one] using he
  · intro j _ hj
    rw [ite_eq_right (Ne.symm hj),mul_zero]
  · simp

theorem actual_perp_finrank {P:Mat33} (hP:P∈Gr8):
    Module.finrank ℝ (perpOfProj P)=25 := by
  have h8:=finrank_subspaceOfProj_eq_8 hP
  obtain ⟨F,hF,hEq⟩:=hP
  have hrange:LinearMap.range (matVec33Lin P)=subspaceOfProj P:=by
    apply le_antisymm
    · rintro x ⟨y,rfl⟩
      rw [mem_subspaceOfProj_iff,matVec33Lin_apply,←hEq,←matVec33_matMul33,projOfFrame_idem hF]
    · intro x hx
      exact ⟨x,(mem_subspaceOfProj_iff _ _).mp hx⟩
  have hr:=(matVec33Lin P).finrank_range_add_finrank_ker
  rw [hrange,h8] at hr
  change 8+Module.finrank ℝ (perpOfProj P)=Module.finrank ℝ E32 at hr
  have h33:Module.finrank ℝ E32=33:=by simp [E32]
  omega

theorem actualPerpFrame_span (s:Rank32.Shape) {P:Mat33} (hP:P∈Gr8)
    (hd:(pivotBlock8 (normPivotIndex s) P).det≠0):
    Submodule.span ℝ (Set.range (actualPerpFrame25 s P))=perpOfProj P := by
  have hle:Submodule.span ℝ (Set.range (actualPerpFrame25 s P))≤perpOfProj P:=
    Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩;exact actualPerpFrame_mem s hP hd j)
  apply Submodule.eq_of_le_of_finrank_le hle
  rw [finrank_span_eq_card (actualPerpFrame_independent s P),actual_perp_finrank hP,normNonpivot_card]

def actualPerpDecode25 (s:Rank32.Shape) (P:Mat33) (q:Nonpivot25 s→ℝ):E32 :=
  ∑ j:Nonpivot25 s,q j • actualPerpFrame25 s P j

theorem actualPerpDecode_coords (s:Rank32.Shape) (P:Mat33) (q:Nonpivot25 s→ℝ):
    ∀ k:Nonpivot25 s,actualPerpDecode25 s P q k.val=q k:=by
  classical
  intro k
  unfold actualPerpDecode25
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,actualPerpFrame_coords]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hi
    rw [ite_eq_right (Ne.symm hi),mul_zero]
  · simp

theorem actualPerpDecode_perp (s:Rank32.Shape) {P:Mat33} (hP:P∈Gr8)
    (hd:(pivotBlock8 (normPivotIndex s) P).det≠0) (q:Nonpivot25 s→ℝ):
    matVec33 P (actualPerpDecode25 s P q)=0 := by
  rw [←mem_perpOfProj_iff,actualPerpDecode25]
  exact Submodule.sum_mem _ fun j _=>Submodule.smul_mem _ _ (actualPerpFrame_mem s hP hd j)

theorem actualPerpDecode_zero_iff (s:Rank32.Shape) (P:Mat33) (q:Nonpivot25 s→ℝ):
    actualPerpDecode25 s P q=0↔q=0 := by
  constructor
  · intro h
    funext k
    rw [←actualPerpDecode_coords s P q k,h]
    rfl
  · intro h
    rw [h]
    simp [actualPerpDecode25]

theorem actualPerpDecode_read (s:Rank32.Shape) {P:Mat33} (hP:P∈Gr8)
    (hd:(pivotBlock8 (normPivotIndex s) P).det≠0) {x:E32} (hx:matVec33 P x=0):
    actualPerpDecode25 s P (fun j=>x j.val)=x := by
  have hm:x∈Submodule.span ℝ (Set.range (actualPerpFrame25 s P)):=by
    rw [actualPerpFrame_span s hP hd,mem_perpOfProj_iff]
    exact hx
  obtain ⟨c,hc⟩:=(Submodule.mem_span_range_iff_exists_fun ℝ).mp hm
  have he:actualPerpDecode25 s P c=x:=hc
  have hr:(fun j:Nonpivot25 s=>x j.val)=c:=by
    funext j
    rw [←he,actualPerpDecode_coords]
  rw [hr,he]

theorem actualPerpFrame_continuousAt (s:Rank32.Shape) {P:Mat33}
    (hd:(pivotBlock8 (normPivotIndex s) P).det≠0) (j:Nonpivot25 s):
    ContinuousAt (fun Q:Mat33=>actualPerpFrame25 s Q j) P := by
  apply continuousAt_pi.mpr
  intro k
  simp only [actualPerpFrame25,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have hread:ContinuousAt (pivotReadBasis8 (normPivotIndex s)) P:=pivotReadBasis8_continuousAt _ hd
  have ht (i:Fin 8):ContinuousAt (fun Q:Mat33=>
      pivotReadBasis8 (normPivotIndex s) Q i j.val * ebasis (normPivotIndex s i) k) P:=by
    have hi:ContinuousAt (fun Q:Mat33=>pivotReadBasis8 (normPivotIndex s) Q i) P:=
      (continuousAt_pi.mp hread) i
    have hj:ContinuousAt (fun Q:Mat33=>pivotReadBasis8 (normPivotIndex s) Q i j.val) P:=
      (continuousAt_pi.mp hi) j.val
    exact hj.mul continuousAt_const
  have hs (t:Finset (Fin 8)):ContinuousAt (fun Q:Mat33=>
      ∑ i∈t,pivotReadBasis8 (normPivotIndex s) Q i j.val * ebasis (normPivotIndex s i) k) P:=by
    classical
    induction t using Finset.induction_on with
    | empty=>simpa only [Finset.sum_empty] using continuousAt_const
    | @insert i t hi ih=>
      simp only [Finset.sum_insert hi]
      exact (ht i).add ih
  exact continuousAt_const.sub (hs Finset.univ)

theorem actualPerpDecode_continuousAt (s:Rank32.Shape) {P:Mat33}
    (hd:(pivotBlock8 (normPivotIndex s) P).det≠0) (q:Nonpivot25 s→ℝ):
    ContinuousAt (fun z:Mat33×(Nonpivot25 s→ℝ)=>actualPerpDecode25 s z.1 z.2) (P,q):=by
  apply continuousAt_pi.mpr
  intro k
  simp only [actualPerpDecode25,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  let T:=Mat33×(Nonpivot25 s→ℝ)
  have hfst:ContinuousAt (fun z:T=>z.1) (P,q):=continuous_fst.continuousAt
  have hsnd:ContinuousAt (fun z:T=>z.2) (P,q):=continuous_snd.continuousAt
  have ht (j:Nonpivot25 s):ContinuousAt (fun z:T=>z.2 j * actualPerpFrame25 s z.1 j k) (P,q):=by
    have h1:ContinuousAt (fun z:T=>z.2 j) (P,q):=(continuousAt_pi.mp hsnd) j
    have hf:ContinuousAt (fun Q:Mat33=>actualPerpFrame25 s Q j k) P:=
      (continuousAt_pi.mp (actualPerpFrame_continuousAt s hd j)) k
    have h2:ContinuousAt (fun z:T=>actualPerpFrame25 s z.1 j k) (P,q):=by
      let F:Mat33→ℝ:=fun Q=>actualPerpFrame25 s Q j k
      have hF:ContinuousAt F P:=hf
      change ContinuousAt (fun z:T=>F z.1) (P,q)
      exact ContinuousAt.comp' (f:=fun z:T=>z.1) (g:=F) (x:=(P,q)) hF hfst
    exact h1.mul h2
  have hs (t:Finset (Nonpivot25 s)):ContinuousAt (fun z:T=>
      ∑ j∈t,z.2 j * actualPerpFrame25 s z.1 j k) (P,q):=by
    classical
    induction t using Finset.induction_on with
    | empty=>simpa only [Finset.sum_empty] using continuousAt_const
    | @insert j t hj ih=>
      simp only [Finset.sum_insert hj]
      exact (ht j).add ih
  exact hs Finset.univ

#print axioms actualPerpFrame_span
#print axioms actualPerpDecode_read
#print axioms actualPerpDecode_continuousAt
end
end MultiplicationBudget.DropUnion

end PhysicalPart1

-- Source DropUnion.ActualPerpGramData
section PhysicalPart2
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Matrix
noncomputable section

theorem actualDual_dot33_finset_smul_sum {ι:Type*} (t:Finset ι)
    (a:ι→ℝ) (F:ι→E32) (x:E32):
    dot33 (∑ i∈t,a i • F i) x=∑ i∈t,a i*dot33 (F i) x := by
  classical
  induction t using Finset.induction_on with
  | empty=>simp [dot33]
  | @insert i t hi ih=>rw [Finset.sum_insert hi,Finset.sum_insert hi,dot33_add_left,ih,dot33_smul_left]

def actualPerpGram25 (s:Rank32.Shape) (P:Mat33):Matrix (Nonpivot25 s) (Nonpivot25 s) ℝ :=
  fun i j=>dot33 (actualPerpFrame25 s P i) (actualPerpFrame25 s P j)

def actualPerpDualRead25 (s:Rank32.Shape) (P:Mat33) (x:E32):Nonpivot25 s→ℝ :=
  fun j=>dot33 x (actualPerpFrame25 s P j)

theorem actualPerpDualRead_decode (s:Rank32.Shape) (P:Mat33) (q:Nonpivot25 s→ℝ):
    actualPerpDualRead25 s P (actualPerpDecode25 s P q)=actualPerpGram25 s P *ᵥ q := by
  funext i
  unfold actualPerpDualRead25 actualPerpDecode25
  rw [actualDual_dot33_finset_smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change q j*dot33 (actualPerpFrame25 s P j) (actualPerpFrame25 s P i)=
    dot33 (actualPerpFrame25 s P i) (actualPerpFrame25 s P j)*q j
  rw [dot33_comm]
  exact mul_comm _ _

#print axioms actualPerpDualRead_decode

end
end MultiplicationBudget.DropUnion

end PhysicalPart2

-- Source DropUnion.ActualPerpGramAbstract
section PhysicalPart3
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Matrix
noncomputable section

/-- The finite real Gram argument is elaborated with a genuinely symbolic
frame, avoiding reduction of the rational pivot-frame expressions. -/
theorem finiteFrameGram_posDef {ι:Type*} [Fintype ι] (F:ι→E32)
    (hF:Function.Injective (fun q:ι→ℝ=>∑ j:ι,q j • F j)):
    Matrix.PosDef (Matrix.of (fun i j:ι=>dot33 (F i) (F j))) := by
  classical
  let _ :StarOrderedRing ℝ:=StarOrderedRing.of_nonneg_iff' add_le_add_right fun r=>by
    refine ⟨fun hr=>⟨Real.sqrt r,(Real.mul_self_sqrt hr).symm⟩,?_⟩
    rintro ⟨a,rfl⟩
    exact mul_self_nonneg a
  let B:Matrix (Fin 33) ι ℝ:=fun i j=>F j i
  have hBdecode (q:ι→ℝ):B *ᵥ q=∑ j:ι,q j • F j:=by
    funext i
    unfold Matrix.mulVec dotProduct
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    change F j i*q j=q j*F j i
    exact mul_comm _ _
  have hBinj:Function.Injective B.mulVec:=by
    intro q q' h
    change B *ᵥ q=B *ᵥ q' at h
    rw [hBdecode q,hBdecode q'] at h
    exact hF h
  have hGram:Bᴴ*B=Matrix.of (fun i j:ι=>dot33 (F i) (F j)):=by
    ext i j
    change (∑ k:Fin 33,star (B k i)*B k j)=∑ k:Fin 33,F i k*F j k
    simp only [star_trivial,B]
  rw [←hGram]
  exact Matrix.PosDef.conjTranspose_mul_self B hBinj

#print axioms finiteFrameGram_posDef
end
end MultiplicationBudget.DropUnion

end PhysicalPart3

-- Source DropUnion.ActualPerpGramPositive
section PhysicalPart4
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Matrix
noncomputable section

theorem actualPerpGram_positive (s:Rank32.Shape) (P:Mat33):
    (actualPerpGram25 s P).PosDef := by
  classical
  have hInj:Function.Injective (actualPerpDecode25 s P):=by
    intro q q' h
    funext j
    have he:=congrFun h j.val
    simpa only [actualPerpDecode_coords] using he
  exact finiteFrameGram_posDef (actualPerpFrame25 s P) hInj

theorem actualPerpGram_det_positive (s:Rank32.Shape) (P:Mat33):
    0<(actualPerpGram25 s P).det :=
  (actualPerpGram_positive s P).det_pos

#print axioms actualPerpGram_det_positive
end
end MultiplicationBudget.DropUnion

end PhysicalPart4

-- Source DropUnion.PhysicalResidualProjector
section PhysicalPart5
namespace MultiplicationBudget.DropUnion
open Set Polynomial
noncomputable section

/-- Actual quotient residual determined by the physical projector alone.
The pivot-normalized basis is independent of any parameter representation. -/
def physicalResidual25 (s:Rank32.Shape) (p:Point33) (P:Mat33):Nonpivot25 s→ℝ :=
  fun k=> (∑ j:Fin 8,p (normPivotIndex s j)*pivotReadBasis8 (normPivotIndex s) P j k.val)-p k.val

theorem normProj25_pivotBlock_ne (s:Rank32.Shape) (u:GatePoint25) :
    (pivotBlock8 (normPivotIndex s) (normProj25 s u)).det≠0 := by
  have hG:normProj25 s u∈Gr8 := by
    obtain ⟨hfr,_⟩:=span_gramSchmidt8 (linearIndependent_normBasis25 s u)
    exact ⟨gramSchmidt8 (normBasis25 s u),hfr,rfl⟩
  have hfix (j:Fin 8):matVec33 (normProj25 s u) (normBasis25 s u j)=normBasis25 s u j:=by
    rw [←mem_subspaceOfProj_iff,normProj25_subspace]
    exact Submodule.subset_span ⟨j,rfl⟩
  have hmat:pivotEvalBasis8 (normPivotIndex s) (normBasis25 s u)=normPivotMatrix s u := by
    ext i j
    change (normPolyBasis25 s u j).coeff (normPivotIndex s i).val =
      (normBasis25R s u j).coeff (normPivotIndex s i).val
    rw [normBasis25R_real]
  refine pivotBlock8_det_ne_of_basis _ hG hfix ?_
  rw [hmat,normPivotMatrix_det]
  exact one_ne_zero

theorem physicalResidual25_eq (s:Rank32.Shape) (p:Point33) (u:GatePoint25) :
    physicalResidual25 s p (normProj25 s u)=normResidual25 s p u := by
  let P:=normProj25 s u
  let d:=normPivotIndex s
  let Y:=normIncidence33 s (normCanonicalInput s u p)
  have hG:P∈Gr8 := by
    obtain ⟨hf,_⟩:=span_gramSchmidt8 (linearIndependent_normBasis25 s u)
    exact ⟨gramSchmidt8 (normBasis25 s u),hf,rfl⟩
  have hd:(pivotBlock8 d P).det≠0:=normProj25_pivotBlock_ne s u
  have hY:Y∈subspaceOfProj P := by
    change normIncidence33 s (Fin.append u (normPivotRead s u p))∈subspaceOfProj (normProj25 s u)
    rw [normIncidence33_span,normProj25_subspace]
    exact Submodule.sum_mem _ fun j _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  rw [←pivotReadBasis8_span d hG hd] at hY
  obtain ⟨c,hc⟩:=(Submodule.mem_span_range_iff_exists_fun ℝ).mp hY
  have hc' (j:Fin 8):c j=p (d j):=by
    have h:=congrFun hc (d j)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,pivotReadBasis8_coords d hd] at h
    rw [Finset.sum_eq_single j] at h
    · simpa [Y,d,show normIncidence33 s (normCanonicalInput s u p) (normPivotIndex s j)=p (normPivotIndex s j) from congrFun (normCanonical_pivot s u p) j] using h
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  funext k
  have h:=congrFun hc k.val
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hc'] at h
  exact congrArg (fun a:ℝ=>a-p k.val) h

theorem physicalResidual25_continuousAt (s:Rank32.Shape) (p:Point33) {P:Mat33}
    (hd:(pivotBlock8 (normPivotIndex s) P).det≠0):
    ContinuousAt (physicalResidual25 s p) P := by
  apply continuousAt_pi.mpr
  intro k
  unfold physicalResidual25
  have he:ContinuousAt (pivotReadBasis8 (normPivotIndex s)) P:=pivotReadBasis8_continuousAt _ hd
  have hterm (j:Fin 8):ContinuousAt (fun Q:Mat33=>
      p (normPivotIndex s j)*pivotReadBasis8 (normPivotIndex s) Q j k.val) P:=by
    have h1:ContinuousAt (fun Q:Mat33=>pivotReadBasis8 (normPivotIndex s) Q j) P:=
      (continuousAt_pi.mp he) j
    have h2:ContinuousAt (fun Q:Mat33=>pivotReadBasis8 (normPivotIndex s) Q j k.val) P:=
      (continuousAt_pi.mp h1) k.val
    exact continuousAt_const.mul h2
  have hsum (t:Finset (Fin 8)):ContinuousAt (fun Q:Mat33=>
      ∑ j∈t,p (normPivotIndex s j)*pivotReadBasis8 (normPivotIndex s) Q j k.val) P:=by
    classical
    induction t using Finset.induction_on with
    | empty=>simpa using continuousAt_const
    | @insert j t hj ih=>
      simp only [Finset.sum_insert hj]
      exact (hterm j).add ih
  exact (hsum Finset.univ).sub continuousAt_const

/-- Actual physical recovery on a local source neighborhood of every generic
zero. Local parameter injectivity is proved from the projector itself, not
from an assumed inverse parametrization. Global other-sheet incidence is
not asserted by this result. -/
theorem actual_normalized_zero_projector_recovery (s:Rank32.Shape) (p:Point33)
    (hp:0<p (Fin.last 32)) (hi:AlgebraicIndependent ℚ p)
    (u:GatePoint25) (hz:collarSection p (normProj25 s u)=0) :
    ∃ O:Set GatePoint25,IsOpen O ∧ u∈O ∧ Set.InjOn (normProj25 s) O ∧
      ∃ g:Mat33→GatePoint25,
        (∀ v∈O,g (normProj25 s v)=v) ∧
        (∀ v∈O,ContinuousAt g (normProj25 s v)) := by
  -- Exact local part of ActualGenericResidual.actual_normalized_zero_local_residual;
  -- no global generic-target existence is needed here.
  have hr := (normResidual25_collar_iff s p u hp).mpr hz
  obtain ⟨A,hA⟩:=normResidual25_transverse s p u hi hr
  let L:=hA.toOpenPartialHomeomorph (normResidual25 s p)
  have hL : (L:GatePoint25→(Nonpivot25 s→ℝ))=normResidual25 s p := rfl
  have hu : u∈L.source := hA.mem_toOpenPartialHomeomorph_source
  let g:Mat33→GatePoint25:=fun P=>L.symm (physicalResidual25 s p P)
  have hcoord (v:GatePoint25):physicalResidual25 s p (normProj25 s v)=L v:=by
    rw [physicalResidual25_eq,show L v=normResidual25 s p v from congrFun hL v]
  have hg (v:GatePoint25) (hv:v∈L.source):g (normProj25 s v)=v:=by
    unfold g
    rw [hcoord]
    exact L.left_inv hv
  refine ⟨L.source,L.open_source,hu,?_,g,hg,?_⟩
  · intro x hx y hy h
    rw [←hg x hx,←hg y hy,h]
  · intro v hv
    have hm:L v∈L.target:=L.map_source hv
    have hc:ContinuousAt (fun z=>L.symm z) (L v):=
      L.symm.continuousOn_toFun.continuousAt (L.open_target.mem_nhds hm)
    unfold g
    have hh:=physicalResidual25_continuousAt s p (normProj25_pivotBlock_ne s v)
    rw [←hcoord] at hc
    exact hc.comp hh

#print axioms physicalResidual25_eq
#print axioms actual_normalized_zero_projector_recovery
end
end MultiplicationBudget.DropUnion

end PhysicalPart5

-- Source DropUnion.ActualCollarDualResidual
section PhysicalPart6
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Matrix
noncomputable section

theorem normResidual33_dot_perpFrame (s:Rank32.Shape) (p:Point33) (u:GatePoint25)
    (j:Nonpivot25 s):
    dot33 (normResidual33 s p u) (actualPerpFrame25 s (normProj25 s u) j)=normResidual25 s p u j := by
  rw [dot33_comm]
  unfold actualPerpFrame25
  rw [dot33_sub_left,dot33_ebasis_left,actualDual_dot33_finset_smul_sum]
  have hz: (∑ i:Fin 8,pivotReadBasis8 (normPivotIndex s) (normProj25 s u) i j.val *
    dot33 (ebasis (normPivotIndex s i)) (normResidual33 s p u))=0:=by
    apply Finset.sum_eq_zero
    intro i _
    rw [dot33_ebasis_left,normResidual33_pivot_zero,mul_zero]
  rw [hz,sub_zero]
  rfl

theorem collarDual_eq_residual (s:Rank32.Shape) (p:Point33) (u:GatePoint25)
    (hc:collarDelta p≤normProj25 s u (Fin.last 32) (Fin.last 32)):
    actualPerpDualRead25 s (normProj25 s u) (collarSection p (normProj25 s u))=
      (-(p (Fin.last 32))⁻¹) • normResidual25 s p u := by
  let P:=normProj25 s u
  have hG:P∈Gr8:=by
    obtain ⟨hf,_⟩:=span_gramSchmidt8 (linearIndependent_normBasis25 s u)
    exact ⟨gramSchmidt8 (normBasis25 s u),hf,rfl⟩
  have hd:(pivotBlock8 (normPivotIndex s) P).det≠0:=normProj25_pivotBlock_ne s u
  have hY:matVec33 P (normIncidence33 s (normCanonicalInput s u p))=
      normIncidence33 s (normCanonicalInput s u p):=by
    rw [←mem_subspaceOfProj_iff]
    change normIncidence33 s (Fin.append u (normPivotRead s u p))∈subspaceOfProj (normProj25 s u)
    rw [normIncidence33_span,normProj25_subspace]
    exact Submodule.sum_mem _ fun j _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  have hs:matTr33 P=P:=(mem_Gr8_symm_idem hG).1
  funext j
  let F:=actualPerpFrame25 s P j
  have hF:matVec33 P F=0:=(mem_perpOfProj_iff _ _).mp (actualPerpFrame_mem s hG hd j)
  have hYF:dot33 (normIncidence33 s (normCanonicalInput s u p)) F=0:=by
    rw [←hY,dot33_matVec33_symm hs,hF]
    simp [dot33]
  have hR:=normResidual33_dot_perpFrame s p u j
  change dot33 (normIncidence33 s (normCanonicalInput s u p)-p) F=normResidual25 s p u j at hR
  rw [dot33_sub_left,hYF,zero_sub] at hR
  change dot33 (collarSection p P) F=(-(p (Fin.last 32))⁻¹)*normResidual25 s p u j
  rw [collarSection_eq_away_collar p hc,dot33_sub_left,dot33_matVec33_symm hs,hF]
  have hzero:dot33 (normTopTarget p) 0=0:=by simp [dot33]
  rw [hzero,sub_zero]
  rw [normTopTarget,dot33_smul_left,←hR]
  ring

#print axioms collarDual_eq_residual

end
end MultiplicationBudget.DropUnion

end PhysicalPart6
