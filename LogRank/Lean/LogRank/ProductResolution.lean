module

public import LogRank.CouplingCriterion

/-!
A lower rank bound for an entrywise product over the reals. Both
function spaces of the multiplier are relevant, and the two rank
factorizations need not use any of the same coordinates.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Masking

open Paired ProductGrowth Matrix Module Finset
variable {X Y I J : Type} [Fintype X] [Fintype Y]

def space (M : Matrix X Y ℝ) := family M.col

def times (M N : Matrix X Y ℝ) := Matrix.of fun x y => M x y * N x y

omit [Fintype X] [Fintype Y] in
theorem space_rank (M : Matrix X Y ℝ) : dim (space M) = M.rank :=
  finrank_span_range_col _

omit [Fintype X] [Fintype Y] in
theorem space_sub (M : Matrix X Y ℝ) (l : I → X) (r : J → Y) :
    space (M.submatrix l r) ≤ pull l (space M) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact ⟨M.col (r j),Submodule.subset_span (Set.mem_range_self _),rfl⟩

omit [Fintype X] [Fintype Y] in
theorem space_times (M N : Matrix X Y ℝ) :
    space (times M N) ≤ space M * space N := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact Submodule.mul_mem_mul (show M.col j ∈ space M from
    Submodule.subset_span (Set.mem_range_self _))
    (show N.col j ∈ space N from Submodule.subset_span (Set.mem_range_self _))

omit [Fintype Y] in
theorem upper (M N : Matrix X Y ℝ) : (times M N).rank ≤ M.rank * N.rank := by
  rw [← space_rank,← space_rank M,← space_rank N]
  exact (ProductGrowth.mono (space_times _ _)).trans (dim_mul _ _)

theorem resolution (M : Matrix X Y ℝ) :
    ∃ (u : Fin M.rank → X → ℝ) (v : Fin M.rank → Y → ℝ),
      family u = space M ∧ family v = space Mᵀ ∧ ∀ x y, blend u v x y = M x y := by
  rw [← space_rank M]
  obtain ⟨u,v,hu,he⟩ := describe (space M) (fun x y => M x y)
    (fun y => Submodule.subset_span (Set.mem_range_self y))
  have hx : space Mᵀ ≤ family v := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    have hh : Mᵀ.col x = fun y => blend v u y x := by
      funext y
      change M x y = _
      simpa only [blend,mul_comm] using (he x y).symm
    rw [hh]
    exact blend_mem _ _ _
  refine ⟨u,v,hu,(Submodule.eq_of_le_of_finrank_le hx ?_).symm,he⟩
  change dim (family v) ≤ dim (space Mᵀ)
  rw [space_rank,rank_transpose]
  exact (finrank_range_le_card v).trans ((Fintype.card_fin _).trans_le (space_rank M).le)

end LogRank.Masking
