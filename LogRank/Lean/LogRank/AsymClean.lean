module

public import LogRank.AbundantClasses
public import LogRank.Criteria

/-! On all rows with few disagreements, a common half of the given columns agrees. -/

@[expose] public section
set_option autoImplicit false
namespace LogRank.Asym

open Finset Abundant LogRankConjecture
open scoped Classical

theorem clean {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool} {r : ℕ}
    (hr : (commMatrix f).rank ≤ r) (T : Finset Y) (w : Bool) :
    ∃ U : Finset Y, T.card ≤ 2*U.card ∧
      ∀ x ∈ bad f T (2*(r+1)) w, ∀ y ∈ U, f x y = w := by
  let S := bad f T (2*(r+1)) w
  let M : Matrix Y ↥S ℝ := (colorMatrix f (!w)).transpose.submatrix id Subtype.val
  have hm : M.rank ≤ r+1 := by
    rw [matrix_eq] at hr
    exact (Matrix.rank_submatrix_le _ _ _).trans ((Matrix.rank_transpose _).trans_le
      ((color_rank_le f (!w)).trans (Nat.add_le_add_right hr 1)))
  obtain ⟨c,_,he⟩ := code_columns M
  let E (i : Fin M.rank) := T.filter fun y => f (c i).val y ≠ w
  let B := univ.biUnion E
  have hB : 2*B.card ≤ T.card := by
    have hi (i : Fin M.rank) : 2*(r+1)*(E i).card ≤ T.card :=
      (show 2*(r+1)*missed f T w (c i).val < T.card from
        (mem_filter.mp (c i).property).2).le
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos r)
    rw [← Nat.mul_assoc,Nat.mul_comm (r+1) 2]
    calc
      _ ≤ 2*(r+1) * ∑ i, (E i).card :=
        Nat.mul_le_mul_left _ card_biUnion_le
      _ ≤ ∑ _ : Fin M.rank, T.card := by
        rw [mul_sum]
        exact sum_le_sum (fun i _ => hi i)
      _ ≤ _ := by
        rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
        exact Nat.mul_le_mul_right _ hm
  refine ⟨T \ B,?_,?_⟩
  · have h : T.card ≤ (T \ B).card + B.card := card_le_card_sdiff_add_card
    omega
  intro x hx y hy
  obtain ⟨hyT,hyB⟩ := mem_sdiff.mp hy
  have hz : Submodule.span ℝ (Set.range M.col) ≤
      (LinearMap.proj y : (Y → ℝ) →ₗ[ℝ] ℝ).ker := by
    rw [← he]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hw : f (c i).val y = w := by
      by_contra hn
      exact hyB (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hyT,hn⟩⟩)
    change colorMatrix f (!w) (c i).val y = 0
    simp [hw]
  have h : colorMatrix f (!w) x y = 0 :=
    hz (Submodule.subset_span (Set.mem_range_self (⟨x,hx⟩ : ↥S)))
  cases w <;> cases e : f x y <;> simp [e] at h ⊢

end LogRank.Asym
