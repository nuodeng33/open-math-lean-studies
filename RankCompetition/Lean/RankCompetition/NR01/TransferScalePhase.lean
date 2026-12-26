module

public import RankCompetition.NR01.TransferScaleLinks

/-! A finite collection of planar vectors summing to a
positive real number has a positive real summand or two
vectors bracketing the positive ray by less than a half-turn. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Scale

variable {I : Type*} [Fintype I]

def Aligned (z : ℂ) := 0 < z.re ∧ z.im = 0

def Bracket (z w : ℂ) := 0 < z.im ∧ w.im < 0 ∧ z.re*w.im < w.re*z.im

theorem bracket (z : I → ℂ) (ha : 0 < ∑ i, (z i).re) (hb : ∑ i, (z i).im = 0) :
    (∃ i, Aligned (z i)) ∨ ∃ i j, Bracket (z i) (z j) := by
  by_cases h : ∃ i, Aligned (z i)
  · exact Or.inl h
  have hr (i) (hi : (z i).im = 0) : (z i).re ≤ 0 :=
    le_of_not_gt fun he => h ⟨i,he,hi⟩
  let S := univ.filter fun i => 0 < (z i).im
  have hs : S.Nonempty := by
    by_contra! he
    have hh (i) (_ : i ∈ univ) : (z i).im ≤ 0 := by
      by_contra! ht
      have hm : i ∈ S := mem_filter.mpr ⟨mem_univ _,ht⟩
      rw [he] at hm
      exact notMem_empty i hm
    have ht := (sum_eq_zero_iff_of_nonpos hh).mp hb
    exact ha.not_ge (sum_nonpos fun i hi => hr i (ht i hi))
  obtain ⟨i,hi,hm⟩ := exists_max_image S (fun i => (z i).re/(z i).im) hs
  have hi' := (mem_filter.mp hi).2
  right
  by_contra hh
  have ht (j) : (z j).re*(z i).im ≤ (z i).re*(z j).im := by
    rcases lt_trichotomy 0 (z j).im with hp|hp|hp
    · exact (div_le_div_iff₀ hp hi').mp (hm _ (mem_filter.mpr ⟨mem_univ _,hp⟩))
    · rw [← hp,mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (hr j hp.symm) hi'.le
    exact le_of_not_gt fun hd => hh ⟨i,j,hi',hp,hd⟩
  have hd := sum_le_sum (s := univ) fun j _ => ht j
  rw [← sum_mul,← mul_sum,hb,mul_zero] at hd
  exact (mul_pos ha hi').not_ge hd

end RankCompetition.NR01.Transfer.Scale
