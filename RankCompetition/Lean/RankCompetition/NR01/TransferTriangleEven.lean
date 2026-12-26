module

public import RankCompetition.NR01.TransferParity
public import RankCompetition.NR01.TransferTriangle

/-! If the total budget is even, a single triangular block forces
either an odd singleton block with a better cardinal bound, or an odd
number of variable three-label colors. Either saving pays for the triangle. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer

variable {I V : Type*} [DecidableEq I] [Fintype I] [Fintype V] {A : V → Finset I}
  {S : Finset (Finset I)} {D : Finset I}

theorem Reversible.triangular_even (h : Reversible A) (hs : Partition S)
    (hd : D ∈ S) (hm : D.card = 3) (he : ∀ x, (A x ∩ D).card = 2)
    (hc : ∀ B ∈ S, B ≠ D → ∀ x, (A x ∩ B).card = 1)
    (hr : (Fintype.card I)%2 = 0) :
    Fintype.card V ^ 2 ≤ 2^(Fintype.card I) := by
  let U := S.erase D
  let t := triples U
  have h₀ : Disjoint D t := by
    apply disjoint_left.mpr
    intro i hi hu
    obtain ⟨B,hB,he'⟩ := mem_biUnion.mp hu
    obtain ⟨hne,hB⟩ := mem_erase.mp (mem_filter.mp hB).1
    exact disjoint_left.mp (hs.2 hd hB hne.symm) hi he'
  have hu (B) (hB : B ∈ U) :
      (B.card = 3 ∧ B ⊆ t) ∨ (B.card ≠ 3 ∧ Disjoint B t) := by
    obtain ⟨_,hB'⟩ := mem_erase.mp hB
    by_cases h₃ : B.card = 3
    · exact Or.inl ⟨h₃,fun _ hi => mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨hB,h₃⟩,hi⟩⟩
    right
    refine ⟨h₃,disjoint_left.mpr ?_⟩
    intro i hi hz
    obtain ⟨Z,hZ,hz'⟩ := mem_biUnion.mp hz
    obtain ⟨hZ,hZ₃⟩ := mem_filter.mp hZ
    exact disjoint_left.mp (hs.2 hB' (mem_erase.mp hZ).2 (by rintro rfl; contradiction)) hi hz'
  have h₁ (B) (hB : B ∈ U) :=
    singleton_capacity (hc B (mem_erase.mp hB).2 (mem_erase.mp hB).1) (hu B hB)
  let d := ∑ B ∈ U, tripleDim B
  have hdim (x : V) : (A x ∩ t).card = d := by
    rw [← Partition.sum S hs, ← add_sum_erase _ _ hd, inter_assoc,
      disjoint_iff_inter_eq_empty.mp h₀.symm,inter_empty,card_empty,zero_add]
    exact sum_congr rfl fun B hB => (h₁ B hB).1 x
  let f := fun B => (restriction (codes A t) B).card ^ 2
  let g := fun B : Finset I => 2^(B.card + tripleDim B)
  have hp (B) (hB : B ∈ U) : f B ≤ g B := (h₁ B hB).2
  have hD : f D ≤ 9 := by
    have hb := erase_fixed h₀ he
    rw [hm] at hb
    exact (Nat.pow_le_pow_left hb 2).trans (by decide)
  have hcode : (codes A t).card ^ 2 ≤ 9 * ∏ B ∈ U, f B := by
    have hw := restrict_family (codes A t) S
    rw [hs.1, show restriction (codes A t) univ = codes A t by simp [restriction]] at hw
    have he' := Nat.pow_le_pow_left hw 2
    rw [← prod_pow,← Finset.mul_prod_erase _ _ hd] at he'
    exact he'.trans (Nat.mul_le_mul_right _ hD)
  have hsum : 3 + ∑ B ∈ U, B.card = Fintype.card I := by
    rw [← Partition.total S hs,← add_sum_erase S _ hd,hm]
  have hg : 8 * ∏ B ∈ U, g B = 2^(Fintype.card I)*2^d := by
    unfold g d
    rw [prod_pow_eq_pow_sum, sum_add_distrib,← hsum,pow_add,pow_add]
    ring
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^d)
  by_cases ho : ∃ B ∈ U, B.card ≠ 3 ∧ B.card%2 = 1
  · obtain ⟨B,hB,h₃,ho⟩ := ho
    have ht : 9*f B ≤ 8*g B := by
      have hb := (hu B hB).resolve_left (fun e => h₃ e.1)
      have hw := erase_fixed hb.2 (hc B (mem_erase.mp hB).2 (mem_erase.mp hB).1)
      simp only [Nat.choose_one_right] at hw
      unfold g
      rw [show tripleDim B = 0 by simp [tripleDim,h₃],add_zero]
      exact (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left hw 2)).trans (odd_tax h₃ ho)
    have hv : 9 * (∏ B ∈ U, f B) ≤ 8 * ∏ B ∈ U, g B := by
      rw [← mul_prod_erase U f hB, ← mul_prod_erase U g hB, ← mul_assoc, ← mul_assoc]
      exact Nat.mul_le_mul ht (prod_le_prod fun j hj => hp j (mem_erase.mp hj).2)
    exact (h.uniform t hdim).trans (hcode.trans (hv.trans_eq hg))
  have hpar : d%2 = 1 := by
    have hq : d%2 = (∑ B ∈ U, B.card)%2 := by
      apply same_sum_mod
      intro B hB
      by_cases ht : B.card = 3
      · simp [tripleDim,ht]
      have hu' : B.card%2 ≠ 1 := fun hj => ho ⟨B,hB,ht,hj⟩
      simp only [tripleDim,ite_eq_right ht]
      omega
    omega
  have hw := h.odd_count t hdim hpar
  have hprod : (∏ B ∈ U, f B) ≤ ∏ B ∈ U, g B := prod_le_prod hp
  linarith only [hw,hcode,hprod,hg]

end RankCompetition.NR01.Transfer
