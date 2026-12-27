module

public import LogRank.GeneratorCriterion

/-!
A lower bound on generating dimension in a hypothetical obstruction.
It applies to arbitrary multiplier subspaces meeting the size
threshold, even when the generators lie outside the subspace.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Paired

open ProductGrowth
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {C U : Space X} {H i : ℕ}

omit [Fintype X] [Fintype Y] in
theorem powers_filtered (hu : U ≤ columns f) (i : ℕ) : U^i ≤ filtered f i := by
  induction i with
  | zero => rw [pow_zero]; exact filtered_unit _ _
  | succ i hi => rw [pow_succ']; exact (prod_le hu hi).trans (filtered_step _ _)

omit [Fintype Y] in
theorem nonzero_power (h : 0 < dim U) (hn : 0 < i) : 0 < dim (U^i) := by
  obtain ⟨w,hw⟩ := Module.finrank_pos_iff_exists_ne_zero.mp h
  have ht : w.val^i ∈ U^i := by
    induction i with
    | zero => rw [pow_zero,pow_zero]; exact Submodule.one_le.mp le_rfl
    | succ i ih =>
      cases i with
      | zero => rw [pow_one,pow_one]; exact w.property
      | succ i =>
        rw [pow_succ' w.val (i+1),pow_succ' U (i+1)]
        exact Submodule.mul_mem_mul w.property (ih (Nat.succ_pos i))
  have hm : w.val^i ≠ 0 := by
    intro he
    apply hw
    apply Subtype.ext
    funext x
    have hh : w.val x ^ i = 0 := congrFun he x
    exact by_contra fun hx => pow_ne_zero _ hx hh
  exact Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨_,ht⟩,fun he => hm (congrArg Subtype.val he)⟩

omit [Fintype Y] in
theorem generator_lower (hx : Expanding f H) (hH : 0 < H) (hu : U ≤ columns f)
    (hd : (bitMatrix f).rank + H ≤ H*dim U) (hg : Generates C U) :
    H*(H-1)+1 < dim C := by
  have hm : 0 < dim U :=
    Nat.pos_of_mul_pos_left ((Nat.add_pos_right _ hH).trans_le hd)
  have hn := nonzero_power hm hH
  have hl := hx U hu hd (U^H) (powers_filtered hu H) hn
  rw [← pow_succ'] at hl
  have he := hg.consecutive 1 (H-1)
  rw [show H-1+2 = H+1 by omega,show H-1+1=H by omega,mul_one,mul_one] at he
  have ht := (Nat.mul_lt_mul_of_pos_left hl hH).trans_le he
  rw [← Nat.mul_assoc] at ht
  have hk := Nat.lt_of_mul_lt_mul_right ht
  have := Nat.le_mul_of_pos_left H hH
  rw [Nat.mul_sub,mul_one]
  omega

omit [Fintype X] [Fintype Y] in
theorem rank_meets (hr : 2 ≤ (bitMatrix f).rank) (hh : 2 ≤ H) :
    (bitMatrix f).rank + H ≤ H*dim (columns f) := by
  rw [dim_columns]
  nlinarith

/-- Both strict inequalities constrain the same least dimension.
No optimality assumption is imposed on the annihilator cut. -/
theorem joint_interval (hx : Joint f H) (hy : Joint (Function.swap f) H)
    (hr : 2 ≤ (bitMatrix f).rank) (hh : 2 ≤ H) :
    let V := columns f
    let W := columns (Function.swap f)
    ∃ C, Least V V C ∧ Generates (cut f C) W ∧
      H*(H-1) < dim C ∧ dim C + H*(H-1)+1 < (bitMatrix f).rank ∧
      2*inc V (C*C) = dim C * dim C + dim C := by
  let V := columns f
  have hz (C : Space X) (hc : Least V V C) : H*(H-1) < dim C := by
    have hl := generator_lower hx.1 (by omega) le_rfl (rank_meets hr hh)
      (hc.2.1.generates hc.1 (columns_square f))
    have hs := (dim_sup C 1).trans (Nat.add_le_add_left dim_one _)
    omega
  rcases pivot_exists V V with h | ⟨P,u,h⟩
  · have ht := hz _ h
    rw [dim_bot] at ht
    omega
  let C := P ⊔ line u
  have hc : Least V V C := h.2.2.1
  obtain ⟨D,hd,hD⟩ := remove_cut f hc.1
  have hl := cut_le f C
  have hg : Generates (cut f C) (columns (Function.swap f)) :=
    product_from_residual hl (row_upper f hD)
      (h.product (residual_law f le_rfl hl hD) hd) (residual_le f hl hD)
  have hi := generator_lower hy.1 (by omega) le_rfl
    (rank_meets (by rwa [swap_rank]) hh) hg
  have ht := (budget_cut f hc.1).1
  exact ⟨C,hc,hg,hz C hc,by omega,h.free⟩

end LogRank.Paired
