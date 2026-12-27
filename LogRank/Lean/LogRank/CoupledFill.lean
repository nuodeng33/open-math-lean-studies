module

public import LogRank.CoordinateLaw

/-!
For one minimum-dimensional choice on the first side, the
annihilator cut on the other side generates its entire square.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Paired

open ProductGrowth Matrix Module Submodule
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {C L V : Space X} {D : Y → X → ℝ} {W Z : Space Y}

theorem remove_cut (f : X → Y → Bool) (hc : C ≤ columns f) :
    ∃ D : Y → X → ℝ, (∀ y, D y ∈ C) ∧
      ∀ x, (fun y => bitMatrix f x y - D y x) ∈ cut f C := by
  obtain ⟨T,ht,hd⟩ := difference hc
  obtain ⟨a,b,he⟩ := split ht
  rw [dim_columns] at hd
  have hcut := cut_family hc (coords T) a b he (by rw [Fintype.card_fin]; exact hd)
  refine ⟨fun y x => blend (coords C) a x y,
    fun y => (coords_span C).le (blend_mem _ _ y),fun x => ?_⟩
  rw [hcut,show (fun y => bitMatrix f x y - blend (coords C) a x y) =
    (fun y => blend b (coords T) y x) by
      funext y; rw [he,add_sub_cancel_left]; simp [blend,mul_comm]]
  exact blend_mem _ _ _

omit [Fintype X] [Fintype Y] in
theorem original_row (f : X → Y → Bool) (x : X) :
    (fun y => bitMatrix f x y) ∈ columns (Function.swap f) :=
  Submodule.subset_span (Set.mem_range_self x)

omit [Fintype X] [Fintype Y] in
theorem row_upper (f : X → Y → Bool)
    (hr : ∀ x, (fun y => bitMatrix f x y - D y x) ∈ Z) :
    columns (Function.swap f) ≤ Z ⊔ rows D := by
  apply span_le.mpr
  rintro _ ⟨x,rfl⟩
  refine mem_sup.mpr ⟨_,hr x,_,(show (fun y => D y x) ∈ rows D from
    subset_span (Set.mem_range_self x)),?_⟩
  funext y
  change bitMatrix f x y - D y x + D y x = bitMatrix f x y
  ring

omit [Fintype X] [Fintype Y] in
theorem residual_law (f : X → Y → Bool) (hl : columns f ≤ L)
    (hz : Z ≤ columns (Function.swap f))
    (hr : ∀ x, (fun y => bitMatrix f x y - D y x) ∈ Z) :
    SquareLaw L (Z * columns (Function.swap f)) D := by
  let R (x : X) (y : Y) :=
    (bitMatrix f x y - D y x) * (bitMatrix f x y - D y x - 2*bitMatrix f x y)
  refine ⟨fun x y => bitMatrix f x y,R,fun y => hl (subset_span (Set.mem_range_self y)),
    fun x => ?_,fun x y => ?_⟩
  · exact mul_mem_mul (hr x) (Submodule.sub_mem _ (hz (hr x))
      (Submodule.smul_mem _ (2:ℝ) (original_row f x)))
  have h : bitMatrix f x y ^ 2 = bitMatrix f x y := by simp
  unfold R
  linear_combination h

omit [Fintype X] [Fintype Y] in
theorem product_from_residual (hz : Z ≤ W) (ha : W ≤ Z ⊔ rows D)
    (hb : rows D * rows D ≤ Z * W) (hd : rows D ≤ W) : Z * W = W*W := by
  apply le_antisymm (prod_le hz le_rfl)
  apply (prod_le ha ha).trans
  rw [Submodule.sup_mul,Submodule.mul_sup (rows D),mul_comm (rows D) Z]
  exact sup_le (prod_le le_rfl (sup_le hz hd)) (sup_le (prod_le le_rfl hd) hb)

omit [Fintype X] [Fintype Y] in
theorem residual_le (f : X → Y → Bool) (hz : Z ≤ columns (Function.swap f))
    (hr : ∀ x, (fun y => bitMatrix f x y - D y x) ∈ Z) :
    rows D ≤ columns (Function.swap f) := by
  apply span_le.mpr
  rintro _ ⟨x,rfl⟩
  change (fun y => D y x) ∈ columns (Function.swap f)
  convert Submodule.sub_mem _ (original_row f x) (hz (hr x)) using 1
  funext y
  exact (sub_sub_cancel _ _).symm

/-- The two generating spaces are chosen on the same factorization.
The left-hand background L may contain any other controls too. -/
theorem coupled_fill (f : X → Y → Bool) (hl : columns f ≤ L) :
    ∃ C, Least L (columns f) C ∧
      cut f C * columns (Function.swap f) =
        columns (Function.swap f) * columns (Function.swap f) ∧
      dim C + dim (cut f C) = (bitMatrix f).rank := by
  rcases pivot_exists L (columns f) with h|⟨P,u,h⟩
  · have he := (budget_cut f h.1).1
    refine ⟨⊥,h,?_,he⟩
    have hh : cut f ⊥ = columns (Function.swap f) := by
      apply Submodule.eq_of_le_of_finrank_le (cut_le _ _)
      change dim _ ≤ dim _
      rw [dim_columns,swap_rank]
      rw [dim_bot,zero_add] at he
      exact he.ge
    rw [hh]
  let C := P ⊔ line u
  have hs : Least L (columns f) C := h.2.2.1
  refine ⟨C,hs,?_,(budget_cut f hs.1).1⟩
  obtain ⟨D,hd,hr⟩ := remove_cut f hs.1
  have hz := cut_le f C
  exact product_from_residual hz (row_upper f hr)
    (h.product (residual_law f hl hz hr) hd) (residual_le f hz hr)

end LogRank.Paired
