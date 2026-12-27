module

public import LogRank.RelationCriterion

/-! Elementary dimension estimates for restrictions and products
of function spaces. All products use pointwise multiplication. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.ProductGrowth

open Submodule Module
variable {X Y : Type} [Fintype X]

def pullAlg (l : Y → X) : (X → ℝ) →ₐ[ℝ] (Y → ℝ) where
  toFun u := u ∘ l
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def pull (l : Y → X) (U : Space X) : Space Y := U.map (pullAlg l).toLinearMap

omit [Fintype X] in
theorem pull_le {l : Y → X} {U V : Space X} (h : U ≤ V) : pull l U ≤ pull l V :=
  Submodule.map_mono h

omit [Fintype X] in
theorem pull_sup (l : Y → X) (U V : Space X) : pull l (U ⊔ V) = pull l U ⊔ pull l V :=
  Submodule.map_sup _ _ _

omit [Fintype X] in
theorem pull_one (l : Y → X) : pull l 1 = 1 := Submodule.map_one _

omit [Fintype X] in
theorem pull_mul (l : Y → X) (U V : Space X) : pull l (U*V) = pull l U * pull l V :=
  Submodule.map_mul _ _ _

omit [Fintype X] in
theorem pull_pow (l : Y → X) (U : Space X) (n : ℕ) : pull l (U^n) = pull l U ^ n :=
  Submodule.map_pow _ _ _

omit [Fintype X] in
theorem pull_comp {Z : Type} (l : Y → X) (j : Z → Y) (U : Space X) :
    pull j (pull l U) = pull (l ∘ j) U := by
  apply le_antisymm
  · rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
    exact ⟨u,hu,rfl⟩
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨u ∘ l,⟨u,hu,rfl⟩,rfl⟩

omit [Fintype X] in
theorem pull_columns {Z : Type} (l : Y → X) (f : X → Z → Bool) :
    pull l (columns f) = columns (fun y => f (l y)) := by
  rw [pull,columns,Submodule.map_span,← Set.range_comp]
  rfl

theorem dim_pull (l : Y → X) (U : Space X) : dim (pull l U) ≤ dim U :=
  Submodule.finrank_map_le _ _

theorem plus (U V : Space X) :
    dim (U ⊔ V) + dim (U ⊓ V) = dim U + dim V :=
  Submodule.finrank_sup_add_finrank_inf_eq _ _

theorem dim_sup (U V : Space X) : dim (U ⊔ V) ≤ dim U + dim V :=
  (Nat.le_add_right _ _).trans_eq (plus U V)

omit [Fintype X] in
theorem dim_bot : dim (⊥ : Space X) = 0 := by simp [dim]

omit [Fintype X] in
theorem dim_one : dim (1 : Space X) ≤ 1 := by
  rw [Submodule.one_eq_span]
  unfold dim
  simpa using finrank_span_le_card (R := ℝ) ({(1 : X → ℝ)} : Set (X → ℝ))

theorem dim_pos [Nonempty X] {U : Space X} (h : 1 ≤ U) : 0 < dim U :=
  Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨1,Submodule.one_le.mp h⟩,fun h =>
    one_ne_zero (congrArg Subtype.val h)⟩

omit [Fintype X] in
theorem prod_le {U V A B : Space X} (h : U ≤ A) (e : V ≤ B) : U*V ≤ A*B :=
  Submodule.mul_le.mpr fun _ hx _ hy => Submodule.mul_mem_mul (h hx) (e hy)

theorem basis_span (U : Space X) :
    Submodule.span ℝ (Set.range (U.subtype ∘ finBasis ℝ U)) = U := by
  rw [Set.range_comp,← Submodule.map_span,Module.Basis.span_eq,Submodule.map_subtype_top]

open scoped Pointwise in
theorem dim_mul (U V : Space X) : dim (U*V) ≤ dim U * dim V := by
  let u := U.subtype ∘ finBasis ℝ U
  let v := V.subtype ∘ finBasis ℝ V
  let w := fun t : Fin (finrank ℝ U) × Fin (finrank ℝ V) => u t.1 * v t.2
  have h : U * V ≤ Submodule.span ℝ (Set.range w) := by
    calc
      _ = Submodule.span ℝ (Set.range u) * Submodule.span ℝ (Set.range v) :=
        congrArg₂ (· * ·) (basis_span U).symm (basis_span V).symm
      _ ≤ _ := by
        rw [Submodule.span_mul_span]
        apply Submodule.span_mono
        rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
        exact ⟨(i,j),rfl⟩
  exact (mono h).trans ((finrank_range_le_card w).trans (by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]; exact le_rfl))

theorem difference {U V : Space X} (h : U ≤ V) :
    ∃ W : Space X, U ⊔ W = V ∧ dim U + dim W = dim V := by
  obtain ⟨A,hA⟩ := Submodule.exists_isCompl U
  have he : U ⊔ (A ⊓ V) = V := by
    rw [← sup_inf_assoc_of_le A h,hA.sup_eq_top,top_inf_eq]
  refine ⟨A ⊓ V,he,(plus U _).symm.trans ?_⟩
  rw [he,← inf_assoc,hA.inf_eq_bot,bot_inf_eq,dim_bot,add_zero]

end LogRank.ProductGrowth
