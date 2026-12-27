module

public import LogRank.ProductResolution

/-!
The inner list in the two factorizations has length r times m
even after restricting the first table to a non-principal block.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Masking

open Paired ProductGrowth Matrix Module Finset
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]

omit [Fintype X] [Fintype I] [Fintype J] in
theorem reindex_span (l : I → X) (u : J → X → ℝ) :
    family (fun j => u j ∘ l) = pull l (family u) := by
  rw [pull,family,family,Submodule.map_span,← Set.range_comp]
  rfl

theorem joint (M : Matrix X Y ℝ) (l : I → X) (r : J → Y) (N : Matrix I J ℝ) :
    dim (pull l (space M)*space N) + dim (pull r (space Mᵀ)*space Nᵀ) ≤
      M.rank*N.rank + (times (M.submatrix l r) N).rank := by
  obtain ⟨u,v,hu,hv,he⟩ := resolution M
  obtain ⟨a,b,ha,hb,hd⟩ := resolution N
  let p := fun i => u i ∘ l
  let q := fun i => v i ∘ r
  let T := times (M.submatrix l r) N
  have hp : family p = pull l (space M) := by rw [← hu,← reindex_span]
  have hq : family q = pull r (space Mᵀ) := by rw [← hv,← reindex_span]
  have ht (x : I) (y : J) :
      blend (pairs p a) (pairs q b) x y = T x y + (0 : I → J → ℝ) x y := by
    rw [blend_product,hd]
    change blend u v (l x) (r y) * N x y = M (l x) (r y) * N x y + 0
    rw [he,add_zero]
  have hm := rank_mod _ _ (space T) ⊥ T 0
    (fun y => Submodule.subset_span (Set.mem_range_self y)) (fun _ => Submodule.zero_mem _) ht
  rw [pairs_span,pairs_span,hp,hq,ha,hb,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    inc,inc,sup_of_le_right bot_le,dim_bot,space_rank] at hm
  have hx := ProductGrowth.mono (le_sup_right :
    pull l (space M)*space N ≤ space T ⊔ (pull l (space M)*space N))
  change _ ≤ _ + T.rank
  omega

end LogRank.Masking
