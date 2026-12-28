module

public import Variations.Budget

@[expose] public section
namespace MultiplicationBudget.Variations
open Polynomial CutRanks
noncomputable section

open Module Submodule ReverseBounds

variable {K : Type} [Field K] [CharZero K] {b n i j z : ℕ}
  {P : Route K} {S : Directions K} {D : Finset ℕ} {v : K[X]} {d : Diff K}

lemma degree_vary (d : Diff K) (v : K[X]) : (vary d v).natDegree ≤ v.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_vary,coeff_eq_zero_of_natDegree_lt hj,map_zero]

lemma vary_sub (d : Diff K) (f g : K[X]) : vary d (f-g) = vary d f - vary d g := by
  ext j
  rw [coeff_vary,coeff_sub,coeff_sub,coeff_vary,coeff_vary,map_sub]

namespace Route

lemma Valid.first_rows (h : P.Valid b n) (hi : i < n) (piv : Pivots (P.V i) D)
    (S : Directions K) :
    finrank K (P.first S i) ≤ (firstRows D (P.f i).natDegree).card := by
  obtain ⟨Q,hq,eq⟩ := finite_pivots (h.bound_first hi S).finite
  rw [←eq]
  apply Finset.card_le_card
  intro j hj
  obtain ⟨x,hx,nz,rfl⟩ := (hq _).mp hj
  have mem := piv.mem (h.first_le hi S hx) nz
  refine Finset.mem_filter.mpr ⟨mem,?_⟩
  obtain ⟨d,_,rfl⟩ := hx
  exact degree_vary ..

lemma Valid.second_rows (h : P.Valid b n) (hi : i < n) (piv : Pivots (P.V i) D)
    (hv : v ∈ P.V i) (cap : (P.product i-v).natDegree ≤ z) (S : Directions K) :
    finrank K (P.second S i) ≤ (freeRows D (P.f i).natDegree z).card := by
  obtain ⟨Q,hq,eq⟩ := finite_pivots (h.bound_second hi S).finite
  rw [←eq]
  apply Finset.card_le_card
  intro j hj
  obtain ⟨x,hx,nz,rfl⟩ := (hq _).mp hj
  have mem := piv.mem (h.second_le hi S hx) nz
  obtain ⟨d,⟨hd,hf⟩,rfl⟩ := hx
  have gate := h.gate i hi
  change vary d (P.f i) = 0 at hf
  change vary d (P.g i) ≠ 0 at nz
  have fn : P.f i ≠ 0 := by
    intro he
    apply gate.fresh
    rw [product,he,zero_mul]
    exact (P.V i).zero_mem
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨mem,(degree_vary ..).trans gate.ord⟩,?_⟩
  change (P.f i).natDegree + (vary d (P.g i)).natDegree ≤ z ∨
    (P.f i).natDegree + (vary d (P.g i)).natDegree ∈ D
  rw [←natDegree_mul fn nz]
  rcases le_or_gt (P.f i * vary d (P.g i)).natDegree z with small|big
  · exact Or.inl small
  have low := (degree_vary d _).trans cap
  rw [vary_sub,product,vary_mul,hf,mul_zero,add_zero] at low
  have eq : (vary d v).natDegree = (P.f i*vary d (P.g i)).natDegree := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt|lt
    · rw [natDegree_sub_eq_left_of_natDegree_lt lt] at low
      omega
    rw [natDegree_sub_eq_right_of_natDegree_lt lt] at low
    omega
  have nv : vary d v ≠ 0 := by
    intro he
    rw [he,natDegree_zero] at eq
    omega
  rw [←eq]
  exact Or.inr (piv.mem (h.preserve hi.le hd hv) nv)

theorem Valid.cost_le (h : P.Valid b n) (hi : i < n) (piv : Pivots (P.V i) D)
    (hv : v ∈ P.V i) (cap : (P.product i-v).natDegree ≤ z) (S : Directions K) :
    cost D (P.f i).natDegree z ≤ P.loss S i := by
  have card := pivot_card piv (history_bound (h.history hi.le)).finite
  rw [history_dim (h.history hi.le)] at card
  have h₁ := h.first_rows hi piv S
  have h₂ := h.second_rows hi piv hv cap S
  have h₃ := cost_balance D (P.f i).natDegree z
  have h₄ := h.loss_eq hi S
  omega

end Route

end
end MultiplicationBudget.Variations
