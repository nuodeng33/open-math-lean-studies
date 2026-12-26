import PrefixIndex
import PrefixReverseBasis
import CutRanks.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLin
open Polynomial Matrix MultiplicationBudget.ReverseBounds
set_option maxHeartbeats 1600000

namespace MF25.PrefixFreedom
noncomputable section
open scoped Classical
 theorem scalar_mem_of_duals {K:Type} [Field K] [CharZero K] {S:IntermediateField ℚ K} {x:K}
    (h:∀ d:Module.Dual S K,d 1=0→(d x:K)=0) : x∈S := by
  have hh : Over S (C x) := over_of_killed (by
    intro d hd
    ext j
    rw [coeff_act,coeff_zero]
    cases j with
    | zero => simpa using h d hd
    | succ j => simp)
  simpa using hh 0
 theorem matrix_solve_over {K:Type} [Field K] [CharZero K] {S:IntermediateField ℚ K}
    {p:ℕ} (A:Matrix (Fin p) (Fin p) K) (c y:Fin p→K)
    (hA:∀ i j,A i j∈S) (hy:∀ i,y i∈S)
    (hinj:Function.Injective A.mulVec) (he:∀ i,A.mulVec c i=y i) : ∀ j,c j∈S := by
  intro j
  apply scalar_mem_of_duals
  intro d hd
  let v:Fin p→K:=fun i=>d (c i)
  have hv : A.mulVec v=A.mulVec 0 := by
    funext i
    have h:=congrArg (fun x:K=>(d x:K)) (he i)
    change (d (∑ a:Fin p,A i a*c a):K)=(d (y i):K) at h
    rw [map_sum] at h
    change S.val (∑ a:Fin p,d (A i a*c a))=(d (y i):K) at h
    rw [map_sum S.val,scalar_zero d hd (hy i)] at h
    change (∑ a:Fin p,A i a*v a)=(∑ a:Fin p,A i a*0)
    simp only [mul_zero,Finset.sum_const_zero]
    calc
      _ = ∑ a:Fin p,(d (A i a*c a):K) := by apply Finset.sum_congr rfl;intro a _;exact (scale_scalar d (hA i a) (c a)).symm
      _ = 0 := h
  exact congrFun (hinj hv) j
 theorem symmetric_record {K:Type} [Field K] [CharZero K] {n p q:ℕ}
    (s:Finset K) (M:Matrix (Fin n) (Fin n) K) (hsym:∀ i j,M i j=M j i)
    (f:Fin p↪Fin n) (g:Fin q↪Fin n) (hcover:∀ i,(∃ a,f a=i)∨∃ b,g b=i)
    (hinj:Function.Injective (M.submatrix f f).mulVec)
    (hspan:∀ j,∃ c:Fin p→K,∀ i,M i j=∑ a,M i (f a)*c a) :
    ∃ t:Finset K,t.card≤(MultiplicationBudget.CutRanks.triangle p).card+q*p ∧
      (0<p → (∃ i, M i i=0 ∧ (i ∈ Set.range f ∨ M.col i=0)) →
        t.card+1≤(MultiplicationBudget.CutRanks.triangle p).card+q*p) ∧
      ∀ i j,M i j∈generated (s∪t) := by
  classical
  let T:=MultiplicationBudget.CutRanks.triangle p
  let A:=T.image (fun ij=>M (f ij.1) (f ij.2))
  let B:=(Finset.univ:Finset (Fin q×Fin p)).image (fun ij=>M (g ij.1) (f ij.2))
  let t:=(A∪B).erase 0
  let S:=generated (s∪t)
  have hA:A.card≤T.card:=Finset.card_image_le
  have hB:B.card≤q*p:=by exact Finset.card_image_le.trans_eq (by simp)
  have ht0:(A∪B).card≤T.card+q*p:=(Finset.card_union_le A B).trans (Nat.add_le_add hA hB)
  have ht:t.card≤T.card+q*p := (Finset.card_le_card (Finset.erase_subset ..)).trans ht0
  have hsaving : 0<p → (∃ i, M i i=0 ∧ (i ∈ Set.range f ∨ M.col i=0)) →
      t.card+1≤T.card+q*p := by
    rintro pos ⟨i,hii,hcol⟩
    have zero : (0:K) ∈ A ∪ B := by
      rcases hcover i with ⟨a,rfl⟩|⟨b,hb⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(a,a),by simp [T,MultiplicationBudget.CutRanks.triangle],hii⟩)
      · rcases hcol with ⟨a,rfl⟩|hcol
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(a,a),by simp [T,MultiplicationBudget.CutRanks.triangle],hii⟩)
        have hz : M (g b) (f ⟨0,pos⟩) = 0 := by
          rw [hb,hsym]
          exact congrFun hcol (f ⟨0,pos⟩)
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(b,⟨0,pos⟩),Finset.mem_univ _,hz⟩)
    exact (Finset.card_erase_add_one zero).trans_le ht0
  have hsel (i:Fin n) (j:Fin p) : M i (f j)∈S := by
    by_cases hzero : M i (f j)=0
    · rw [hzero]
      exact S.zero_mem
    apply in_generated
    apply Finset.mem_union_right
    apply Finset.mem_erase.mpr
    refine ⟨hzero,?_⟩
    rcases hcover i with ⟨a,rfl⟩|⟨b,rfl⟩
    · apply Finset.mem_union_left
      rcases le_total a j with h|h
      · exact Finset.mem_image_of_mem _ (show (a,j)∈T by simp [T,MultiplicationBudget.CutRanks.triangle,h])
      · rw [hsym (f a) (f j)]
        exact Finset.mem_image_of_mem _ (show (j,a)∈T by simp [T,MultiplicationBudget.CutRanks.triangle,h])
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (b,j)))
  refine ⟨t,ht,hsaving,?_⟩
  intro i j
  obtain ⟨c,hc⟩:=hspan j
  have hcS:∀ a,c a∈S:=matrix_solve_over (M.submatrix f f) c (fun a=>M (f a) j)
    (fun a b=>hsel (f a) b) (fun a=>by rw [hsym (f a) j];exact hsel j a) hinj (fun a=>(hc (f a)).symm)
  rw [hc]
  exact S.sum_mem fun a _=>S.mul_mem (hsel i a) (hcS a)
 def quadFee (n p:ℕ):ℕ := (MultiplicationBudget.CutRanks.triangle p).card+(n-p)*p
 theorem symmetric_finite_record {K:Type} [Field K] [CharZero K] {n:ℕ} (s:Finset K)
    (M:Matrix (Fin n) (Fin n) K) (hsym:∀ i j,M i j=M j i) :
    let p:=Module.finrank K (Submodule.span K (Set.range M.col))
    ∃ t:Finset K,t.card≤quadFee n p ∧
      (0<p → (∃ i, M i i=0) → t.card+1≤quadFee n p) ∧
      ∀ i j,M i j∈generated (s∪t) := by
  classical
  let p:=Module.finrank K (Submodule.span K (Set.range M.col))
  obtain ⟨W,hW,pick⟩ : ∃ W:Set (Fin n), LinearIndepOn K M.col W ∧
      ((∃ i, M i i=0) → ∃ i, M i i=0 ∧ (i∈W ∨ M.col i=0)) := by
    by_cases hz : ∃ i,M i i=0
    · obtain ⟨i,hi⟩ := hz
      by_cases hc : M.col i=0
      · exact ⟨∅,linearIndepOn_empty _ _,fun _ => ⟨i,hi,Or.inr hc⟩⟩
      exact ⟨{i},(linearIndepOn_singleton_iff K).mpr hc,fun _ => ⟨i,hi,Or.inl rfl⟩⟩
    exact ⟨∅,linearIndepOn_empty _ _,fun h => (hz h).elim⟩
  obtain ⟨f,hinc,hspan,hinj⟩:=symmetric_principal M hsym hW
  let I:Finset (Fin n):=Finset.univ.image f
  let J:Finset (Fin n):=Finset.univ \ I
  have hi:I.card=p:=by unfold I; rw [Finset.card_image_of_injective _ f.injective,Finset.card_univ,Fintype.card_fin]
  have hj:J.card=n-p:=by unfold J; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),hi,Finset.card_univ,Fintype.card_fin]
  let e:Fin (n-p)≃↥J:=(Finset.equivFinOfCardEq hj).symm
  let g:Fin (n-p)↪Fin n:=⟨fun a=>(e a).val,Subtype.val_injective.comp e.injective⟩
  have hcover (i:Fin n): (∃ a,f a=i)∨∃ a,g a=i:=by
    by_cases h:i∈I
    · obtain ⟨a,_,ha⟩:=Finset.mem_image.mp h
      exact Or.inl ⟨a,ha⟩
    · have hj':i∈J:=Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩
      obtain ⟨a,ha⟩:=e.surjective ⟨i,hj'⟩
      exact Or.inr ⟨a,congrArg Subtype.val ha⟩
  obtain ⟨t,ht,save,mem⟩ := symmetric_record s M hsym f g hcover hinj hspan
  refine ⟨t,ht,?_,mem⟩
  intro pos hz
  obtain ⟨i,hi,hc⟩ := pick hz
  exact save pos ⟨i,hi,hc.imp_left (fun hm => hinc hm)⟩
#print axioms symmetric_finite_record
end
end MF25.PrefixFreedom
