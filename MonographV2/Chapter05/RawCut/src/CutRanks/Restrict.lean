module

public import CutRanks.Reverse

@[expose] public section
namespace MultiplicationBudget.CutRanks
open Polynomial
noncomputable section

open Module Submodule ReverseBounds

variable {K : Type} [Field K] [CharZero K] {V : Space K} {p : K[X]}
  {D : Finset ℕ} {s : Finset K} {l N : ℕ}

def observe (s : Finset K) : Diff K →ₗ[K] (s → K) where
  toFun d := fun i => d i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Select linearly a derivation agreeing with the given derivation on
the named coefficients. No independence of that list is assumed. -/
lemma recover (s : Finset K) : ∃ G : (s → K) →ₗ[K] Diff K,
    ∀ d : Diff K, observe s (G (observe s d)) = observe s d := by
  let f := observe s
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨G,hG⟩ := g.exists_extend
  refine ⟨G,fun d => ?_⟩
  have hg' := LinearMap.congr_fun hg (f.rangeRestrict d)
  have hG' := LinearMap.congr_fun hG (f.rangeRestrict d)
  change G (f d) = g (f.rangeRestrict d) at hG'
  change f (G (f d)) = f d
  rw [hG']
  exact congrArg Subtype.val hg'

lemma response_remainder (df : Defined (generated s) V) (piv : Pivots V D)
    (R v : Fin N → K[X]) (hv : ∀ i, v i ∈ V) :
    ∃ F : Space K, Bound F s.card ∧
      ∀ d : Diff K, response R v d ∈ V * span K (Set.range R) ⊔ F := by
  obtain ⟨G,hG⟩ := recover s
  let L := responseMap R v
  let P := L.comp G
  refine ⟨P.range,⟨inferInstance,P.finrank_range_le.trans_eq (by simp)⟩,?_⟩
  intro d
  let d' := G (observe s d)
  have hd (x : K) (hx : x ∈ s) : (d-d') x = 0 := by
    have h : d' x = d x := congrFun (hG d) ⟨x,hx⟩
    change d x - d' x = 0
    rw [h,sub_self]
  have main : L (d-d') ∈ V * span K (Set.range R) := by
    change ∑ i, R i * vary (d-d') (v i) ∈ V * span K (Set.range R)
    apply Submodule.sum_mem
    intro i _
    exact Submodule.mul_mem_mul_rev (fixed_prefix df piv hd (hv i))
      (subset_span (Set.mem_range_self _))
  have correction : L d' ∈ P.range := ⟨observe s d,rfl⟩
  exact Submodule.mem_sup.mpr ⟨_,main,_,correction,by rw [map_sub,sub_add_cancel];rfl⟩

/-- At a cut after a recorded prefix, the response has one product
space and at most s.card+l² other directions. -/
theorem sweep_image (h : Sweep l V p) (df : Defined (generated s) V) (piv : Pivots V D) :
    ∃ U E : Space K, Bound U (2*l+1) ∧ Bound E (s.card+l^2) ∧
      ∀ d : Diff K, vary d p ∈ V*U ⊔ E := by
  obtain ⟨R,v,hv,E,rk,he⟩ := h.data
  obtain ⟨F,rf,hf⟩ := response_remainder df piv R v hv
  refine ⟨span K (Set.range R),F ⊔ E,(columns R).weaken (by simp),rf.sup rk,?_⟩
  intro d
  rw [←sup_assoc]
  exact Submodule.mem_sup.mpr ⟨_,hf d,_,he d,by abel⟩

end
end MultiplicationBudget.CutRanks
