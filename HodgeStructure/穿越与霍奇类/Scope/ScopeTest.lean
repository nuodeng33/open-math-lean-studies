import ScopeLine

namespace SignedBlocks
open Matrix Finset
noncomputable section
variable {I : Type*} [Fintype I]
variable {J : Submodule ℝ (Matrix I I ℝ)}
variable {A B C : Matrix I I ℝ}
variable {x y z : I → ℝ}

theorem invisible {W : Submodule ℝ (I → ℝ)} (hw : W ≠ ⊤) :
    ∃ v : I → ℝ, v ⬝ᵥ v = 1 ∧ ∀ w ∈ W, v ⬝ᵥ w = 0 := by
  classical
  obtain ⟨f,hf,hker⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hw)
  obtain ⟨v,rfl⟩ := (dotProductEquiv ℝ I).surjective f
  have hv : v ≠ 0 := by
    rintro rfl
    exact hf (map_zero _)
  obtain ⟨s,hs⟩ := unitRay hv
  refine ⟨_,hs,?_⟩
  intro w h
  have h0 : v ⬝ᵥ w = 0 := hker h
  rw [smul_dotProduct,h0,smul_zero]

theorem testPair (ht : tells J) (hs : selfAdj J)
    (hz : z ⬝ᵥ z = 1) (hy : y ⬝ᵥ y = 1) (h : y ⬝ᵥ z = 0) :
    ∃ B ∈ J, y ⬝ᵥ (B *ᵥ z) ≠ 0 := by
  have ho := (dotProduct_comm z y).trans h
  have h₁ : (z+y) ⬝ᵥ (z+y) = 2 := by
    rw [add_dotProduct,dotProduct_add,dotProduct_add,hz,hy,ho,h]
    norm_num
  have h₂ : (z-y) ⬝ᵥ (z-y) = 2 := by
    rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,hz,hy,ho,h]
    norm_num
  have h₃ : (z+y) ⬝ᵥ (z-y) = 0 := by
    rw [add_dotProduct,dotProduct_sub,dotProduct_sub,hz,hy,ho,h]
    norm_num
  have hn : z+y ≠ 0 := by
    intro he
    rw [he,zero_dotProduct] at h₁
    norm_num at h₁
  obtain ⟨B,hb,hb'⟩ := ht _ _ hn (h₁.trans h₂.symm) h₃
  refine ⟨B,hb,fun hx => hb' ?_⟩
  have hzy : z ⬝ᵥ (B *ᵥ y) = 0 := by
    rw [symmetricEval (hs _ hb),dotProduct_comm,hx]
  rw [mulVec_add,mulVec_sub,add_dotProduct,sub_dotProduct,
    dotProduct_add,dotProduct_add,dotProduct_sub,dotProduct_sub,hx,hzy]
  ring

theorem generated (ht : tells J) (hs : selfAdj J)
    (hz : z ⬝ᵥ z = 1) (x : I → ℝ) : cyclic J z x := by
  intro W hw hh
  by_cases h : W=⊤
  · rw [h]
    trivial
  obtain ⟨y,hy,ho⟩ := invisible h
  obtain ⟨B,hb,hb'⟩ := testPair ht hs hz hy (ho z hw)
  exact (hb' (ho _ (hh B hb (hs _ hb) z hw))).elim

theorem independentRays (hj : jordan J) (hs : selfAdj J) (ht : tells J)
    (hj0 : ∃ A ∈ J, A ≠ 0) (x y : I → ℝ) :
    brace x y ∈ J := by
  obtain ⟨z,hz,h⟩ := findRay hj hs ht hj0
  exact allPairs hj (show z ⬝ᵥ z ≠ 0 by rw [hz]; exact one_ne_zero) h
    (generated ht hs hz x) (generated ht hs hz y)

end
end SignedBlocks
