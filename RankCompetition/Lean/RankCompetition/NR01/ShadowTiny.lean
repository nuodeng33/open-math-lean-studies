module

public import RankCompetition.NR01.ShadowTiling

/-!
# Counting visible points with one or two nonzero coordinates
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Slice

namespace Joint

variable {r d : ℕ} [NeZero n] (F : Joint n r d) {i j a b x y : Fin n} {s t : Fin r}


include F in
theorem overlap_one (h : r ≤ d+1) : n ≤ r := by
  have hu : (F.A 0)ᶜ.Nonempty := by
    apply card_pos.mp
    rw [card_compl,F.cols.1,Fintype.card_fin]
    by_contra! e
    have hall (i : Fin n) : F.A i = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,Fintype.card_fin,F.cols.1]; omega)
    have := F.A_inj ((hall 0).trans (hall (0+1)).symm)
    exact (cyclic_step F.size _).1 this
  have hsize (i : Fin n) : ((F.A i)ᶜ).card = 1 := by
    have h' := card_pos.mpr hu
    rw [card_compl,F.cols.1,Fintype.card_fin] at h' ⊢
    omega
  have hsub : univ.image (fun i => (F.A i)ᶜ) ⊆ (univ : Finset (Fin r)).powersetCard 1 := by
    intro S hS
    obtain ⟨i,_,rfl⟩ := mem_image.mp hS
    exact mem_powersetCard.mpr ⟨subset_univ _,hsize i⟩
  have hi : Function.Injective (fun i => (F.A i)ᶜ) := fun _ _ e => F.A_inj (compl_injective e)
  have he := card_le_card hsub
  rw [card_image_of_injective _ hi,card_powersetCard,card_univ,card_univ,
    Fintype.card_fin,Fintype.card_fin,Nat.choose_one_right] at he
  exact he

omit [NeZero n] in
theorem neighbor_count (i : Fin n) :
    ((univ : Finset (Fin n)).filter fun j => ((F.A i) \ (F.A j)).card = 1).card ≤ d := by
  let V := (univ : Finset (Fin n)).filter fun j => ((F.A i) \ (F.A j)).card = 1
  have hsub : V.image (fun j => (F.A i) \ (F.A j)) ⊆ (F.A i).powersetCard 1 := by
    intro S hS
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hS
    exact mem_powersetCard.mpr ⟨sdiff_subset,(mem_filter.mp hj).2⟩
  have hinj : Set.InjOn (fun j => (F.A i) \ (F.A j)) (↑V : Set (Fin n)) := by
    intro j hj k _ he
    change F.A i \ F.A j = F.A i \ F.A k at he
    obtain ⟨t,ht⟩ := card_eq_one.mp (mem_filter.mp hj).2
    have hm : t ∈ F.A i := (mem_sdiff.mp (show t ∈ F.A i \ F.A j by rw [ht];simp)).1
    have hp (z : Fin n) (hz : F.A i \ F.A z = {t}) :
        t ∉ F.A z ∧ (F.A i).erase t ⊆ F.A z := by
      refine ⟨(mem_sdiff.mp (show t ∈ F.A i \ F.A z by rw [hz];simp)).2,?_⟩
      intro s hs
      by_contra hn
      have h' : s ∈ F.A i \ F.A z := mem_sdiff.mpr ⟨(mem_erase.mp hs).2,hn⟩
      rw [hz] at h'
      exact (mem_erase.mp hs).1 (mem_singleton.mp h')
    exact (F.move hm).unique (hp _ ht) (hp _ (he.symm.trans ht))
  have hle := card_le_card hsub
  rw [card_image_of_injOn hinj,card_powersetCard,F.cols.1,Nat.choose_one_right] at hle
  exact hle

omit [NeZero n] in
include F in
theorem overlap_two (h : r = d+2) : 4*n ≤ r*r := by
  let S := fun i => (F.A i)ᶜ
  let deg := fun k => ((univ : Finset (Fin n)).filter fun i => k ∈ S i).card
  have hsz (i : Fin n) : (S i).card = 2 := by
    unfold S
    rw [card_compl,F.cols.1,Fintype.card_fin]
    omega
  have hsm (i : Fin n) : ∑ k ∈ S i, deg k ≤ r := by
    have hv (j : Fin n) (_ : j ∈ (univ : Finset (Fin n))) :
        ∑ k ∈ S i, (if k ∈ S j then 1 else 0 : ℕ) ≤
          (if (F.A i \ F.A j).card = 1 then 1 else 0) + (if j = i then 2 else 0) := by
      by_cases he : j = i
      · subst j
        rw [← card_filter,filter_true_of_mem (fun _ h => h),hsz]
        simp
      have eq : S j \ S i = F.A i \ F.A j := by
        ext k
        simp [S,and_comm]
      have he' : (S j \ S i).Nonempty := by
        by_contra! hn
        have hh := sdiff_eq_empty_iff_subset.mp hn
        exact he (F.A_inj (compl_injective (eq_of_subset_of_card_le hh
          (by rw [hsz,hsz]))))
      have h0 : (S j \ S i).card + (S i ∩ S j).card = 2 := by
        rw [inter_comm,card_sdiff_add_card_inter,hsz]
      rw [← card_filter,show (S i).filter (fun k => k ∈ S j) = S i ∩ S j by
        ext; simp,← eq]
      have := card_pos.mpr he'
      split_ifs <;> omega
    have he := sum_le_sum hv
    rw [sum_comm,sum_add_distrib,← card_filter,sum_ite_eq',ite_eq_left (mem_univ _)] at he
    unfold deg
    simp only [card_filter] at *
    have hv' := F.neighbor_count i
    rw [card_filter] at hv'
    omega
  have ht : ∑ k, deg k = n*2 := by
    unfold deg
    simp only [card_filter]
    rw [sum_comm]
    have he (i : Fin n) (_ : i ∈ (univ : Finset (Fin n))) :
        ∑ k, (if k ∈ S i then 1 else 0 : ℕ) = 2 := by
      rw [← card_filter,show univ.filter (fun k => k ∈ S i) = S i by ext; simp,hsz]
    rw [sum_congr rfl he,sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
  have hsq : ∑ k, (deg k)^2 ≤ n*r := by
    have hv (i : Fin n) (_ : i ∈ (univ : Finset (Fin n))) :
        ∑ k, (if k ∈ S i then deg k else 0 : ℕ) ≤ r := by
      rw [← sum_filter,show univ.filter (fun k => k ∈ S i) = S i by ext;simp]
      exact hsm i
    have he := sum_le_sum hv
    rw [sum_comm,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at he
    apply le_trans _ he
    apply sum_le_sum
    intro k _
    rw [← sum_filter,sum_const,smul_eq_mul,sq]
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin r)) (fun _ => 1) deg
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,ht] at hcs
  have hle := hcs.trans (Nat.mul_le_mul_left _ hsq)
  have hp := F.size
  apply le_of_mul_le_mul_left _ (by omega : 0 < n)
  nlinarith

end Joint

end RankCompetition.NR01.Odd.Cubic
