import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring

namespace MF25.PrefixFreedom
open Matrix
noncomputable section

/-- A prescribed independent subset can be retained in a principal set of
columns. A nonzero selected column therefore exposes its diagonal entry. -/
theorem symmetric_principal {K:Type} [Field K] {n:ℕ} (M:Matrix (Fin n) (Fin n) K)
    (hsym:∀ i j,M i j=M j i) {W:Set (Fin n)} (hW:LinearIndepOn K M.col W) :
    let p:=Module.finrank K (Submodule.span K (Set.range M.col))
    ∃ f:Fin p↪Fin n, W ⊆ Set.range f ∧ (∀ j,∃ c:Fin p→K,∀ i,M i j=∑ a,M i (f a)*c a) ∧
      Function.Injective (M.submatrix f f).mulVec := by
  classical
  let p:=Module.finrank K (Submodule.span K (Set.range M.col))
  let U := hW.extend (Set.subset_univ W)
  have hs : Submodule.span K (M.col '' U) = Submodule.span K (Set.range M.col) := by
    simpa only [U,Set.image_univ] using hW.span_image_extend_eq_span_image (Set.subset_univ W)
  have lin : LinearIndependent K (fun i : U => M.col i.val) :=
    hW.linearIndepOn_extend (Set.subset_univ W)
  have en : Set.range (fun i : U => M.col i.val) = M.col '' U := by
    ext v
    constructor
    · rintro ⟨i,rfl⟩; exact ⟨i.val,i.property,rfl⟩
    · rintro ⟨i,hi,rfl⟩; exact ⟨⟨i,hi⟩,rfl⟩
  have hu : Fintype.card U = p := by
    have h := finrank_span_eq_card lin
    rw [en,hs] at h
    exact h.symm
  let q : Fin p ≃ U := (Fintype.equivFinOfCardEq hu).symm
  let f : Fin p → Fin n := fun i => (q i).val
  let emb : Fin p ↪ Fin n := ⟨f,Subtype.val_injective.comp q.injective⟩
  have hLI : LinearIndependent K (fun i:Fin p => M.col (f i)) := lin.comp q q.injective
  have hinclude : W ⊆ Set.range emb := by
    intro i hi
    have ui : i ∈ U := hW.subset_extend (Set.subset_univ W) hi
    obtain ⟨j,hj⟩ := q.surjective ⟨i,ui⟩
    exact ⟨j,congrArg Subtype.val hj⟩
  have hrange : Submodule.span K (Set.range (fun i:Fin p => M.col (f i))) =
      Submodule.span K (Set.range M.col) := by
    rw [← hs,← en]
    congr 1
    ext v
    constructor
    · rintro ⟨i,rfl⟩; exact ⟨q i,rfl⟩
    · rintro ⟨i,rfl⟩
      obtain ⟨j,rfl⟩ := q.surjective i
      exact ⟨j,rfl⟩
  have hsp (j:Fin n):∃ c:Fin p→K,∀ i,M i j=∑ a,M i (f a)*c a:=by
    have hm : M.col j ∈ Submodule.span K (Set.range (fun i:Fin p => M.col (f i))) := by
      rw [hrange]
      exact Submodule.subset_span ⟨j,rfl⟩
    obtain ⟨c,hc⟩:=(Submodule.mem_span_range_iff_exists_fun K).mp hm
    refine ⟨c,fun i=>?_⟩
    have heq:=congrFun hc i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.col_apply] at heq
    simpa only [mul_comm] using heq.symm
  refine ⟨emb,hinclude,hsp,?_⟩
  intro x y heq
  have hv0 (a:Fin p):∑ b,M (f a) (f b)*(x b-y b)=0:=by
    have he:=congrFun heq a
    change (∑ b,M (f a) (f b)*x b)=(∑ b,M (f a) (f b)*y b) at he
    rw [show (∑ b,M (f a) (f b)*(x b-y b))=(∑ b,M (f a) (f b)*x b)-(∑ b,M (f a) (f b)*y b) by simp only [mul_sub,Finset.sum_sub_distrib],he,sub_self]
  have ha (j:Fin n):∑ b,M j (f b)*(x b-y b)=0:=by
    obtain ⟨c,hc⟩:=hsp j
    calc
      _ = ∑ b,(∑ a,M (f b) (f a)*c a)*(x b-y b) := by apply Finset.sum_congr rfl;intro b _;rw [hsym j (f b),hc]
      _ = ∑ a,c a*(∑ b,M (f a) (f b)*(x b-y b)) := by
        simp only [Finset.sum_mul,Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl;intro a _;apply Finset.sum_congr rfl;intro b _
        rw [hsym (f b) (f a)];ring
      _ = 0 := by simp only [hv0,mul_zero,Finset.sum_const_zero]
  have hsum:∑ b,(x b-y b) • M.col (f b)=0:=by
    ext j
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.col_apply,mul_comm,Pi.zero_apply] using ha j
  have hz:=Fintype.linearIndependent_iff.mp hLI _ hsum
  exact funext fun i=>sub_eq_zero.mp (hz i)

end
end MF25.PrefixFreedom
