module

public import RankCompetition.NR01.TransferSurface

/-! The interaction of two rays in different blocks is nonnegative.
Marked supports pairwise annihilate the interaction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer
open RankCompetition.NR01.Odd Odd.Slice Quadratic

variable {n r : ℕ} [NeZero n] {p : Pair n r} {S : Finset (Finset (Fin r))}

namespace SimplexBlocks

variable (hs : SimplexBlocks p S) (x : LiftVertices p)

lemma two_endpoints {i j} (h : hs.owner i ≠ hs.owner j) :
    ∃ z, hs.rayWeight x z i ≠ 0 ∧ hs.rayWeight x z j ≠ 0 ∧
      ∀ k, k ∈ act p x → k ≠ i → k ≠ j → hs.rayWeight x z k = 0 := by
  obtain ⟨z,hz⟩ := hs.mix (hs.endpoint x i) (hs.endpoint x j)
    (hs.owner_mem j) (hs.owner_mem j)
  rw [union_self] at hz
  have hi : i ∉ hs.owner j :=
    disjoint_left.mp (hs.disjoint (hs.owner_mem i) (hs.owner_mem j) h) (hs.mem_owner i)
  refine ⟨z,(hs.weight_ne x z i).mpr ?_,(hs.weight_ne x z j).mpr ?_,?_⟩
  · rw [hz]
    intro he
    exact (mem_union.mp he).elim (fun he =>
      (hs.endpoint_pos x i).ne' (mem_active.mp (mem_sdiff.mp he).1))
      (fun he => hi (mem_inter.mp he).2)
  · rw [hz]
    intro he
    exact (mem_union.mp he).elim (fun he => (mem_sdiff.mp he).2 (hs.mem_owner j))
      (fun he => (hs.endpoint_pos x j).ne' (mem_active.mp (mem_inter.mp he).1))
  intro k hk hki hkj
  by_contra he
  apply (hs.weight_ne x z k).mp he
  rw [hz]
  by_cases ht : k ∈ hs.owner j
  · exact mem_union_right _ (mem_inter.mpr ⟨hs.endpoint_keeps x hk hkj,ht⟩)
  exact mem_union_left _ (mem_sdiff.mpr ⟨hs.endpoint_keeps x hk hki,ht⟩)

lemma cost_restrict (y : LiftVertices p) :
    form (hs.cost x) (hs.rayWeight x y) =
      form (hs.cost x) (fun i => if i ∈ act p x then hs.rayWeight x y i else 0) := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hi : i ∈ act p x
  · by_cases hj : j ∈ act p x
    · simp [hi,hj]
    simp [hs.cost_symm x i j,hs.cost_zero x hj]
  simp [hs.cost_zero x hi]

lemma cost_nonneg (hn : 3 ≤ n) (hu : UnitStar p x) {i j} (h : hs.owner i ≠ hs.owner j) :
    0 ≤ hs.cost x i j := by
  by_cases hi : i ∈ act p x
  · by_cases hj : j ∈ act p x
    · obtain ⟨z,hi',hj',hz⟩ := hs.two_endpoints x h
      have hne : i ≠ j := fun e => h (congrArg _ e)
      let u := fun i => if i ∈ act p x then hs.rayWeight x z i else 0
      have h₀ (k) (hki : k ≠ i) (hkj : k ≠ j) : u k = 0 := by
        unfold u
        split
        · exact hz _ (by assumption) hki hkj
        rfl
      have hv := deficit_nonneg hn p z
      rw [← hs.cost_formula x hu.center,hs.cost_restrict,
        two hne (hs.cost_symm x) (hs.cost_diag x hu) h₀] at hv
      have hu₁ : 0 < u i := by simpa [u,hi] using (hs.weight_nonneg x z i).lt_of_ne hi'.symm
      have hu₂ : 0 < u j := by simpa [u,hj] using (hs.weight_nonneg x z j).lt_of_ne hj'.symm
      exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left
        (nonneg_of_mul_nonneg_left hv hu₂) hu₁) (by norm_num : (0:ℝ) < 2)
    rw [hs.cost_symm x i j,hs.cost_zero x hj]
  rw [hs.cost_zero x hi]

lemma owner_unique (y : LiftVertices p) {i j} (h : hs.owner i = hs.owner j)
    (hi : hs.rayWeight x y i ≠ 0) (hj : hs.rayWeight x y j ≠ 0) : i = j := by
  have hj' : j ∈ hs.owner i := h.symm ▸ hs.mem_owner j
  by_contra e
  exact (hs.weight_ne x y i).mp hi (hs.other_active y (hs.owner_mem i) hj'
    ((hs.weight_ne x y j).mp hj) (hs.mem_owner i) e)

lemma cost_vanish (hn : 3 ≤ n) (hu : UnitStar p x) {y} (hy : deficit p y = 0)
    {i j} (hi : hs.rayWeight x y i ≠ 0) (hj : hs.rayWeight x y j ≠ 0) :
    hs.cost x i j = 0 := by
  have hnn (k l) : 0 ≤ hs.cost x k l * hs.rayWeight x y k * hs.rayWeight x y l := by
    by_cases hk : hs.rayWeight x y k = 0
    · simp [hk]
    by_cases hl : hs.rayWeight x y l = 0
    · simp [hl]
    by_cases ho : hs.owner k = hs.owner l
    · rw [hs.owner_unique x y ho hk hl,hs.cost_diag x hu,zero_mul,zero_mul]
    exact mul_nonneg (mul_nonneg (hs.cost_nonneg x hn hu ho)
      (hs.weight_nonneg _ _ _)) (hs.weight_nonneg _ _ _)
  have he := (hs.cost_formula x hu.center y).trans hy
  have h₁ := (sum_eq_zero_iff_of_nonneg (fun a _ => sum_nonneg (s := univ)
    (fun b _ => hnn a b))).mp he i (mem_univ _)
  have h₂ := (sum_eq_zero_iff_of_nonneg (fun b _ => hnn i b)).mp h₁ j (mem_univ _)
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_right hj)).resolve_right hi

end SimplexBlocks
end RankCompetition.NR01.Transfer
