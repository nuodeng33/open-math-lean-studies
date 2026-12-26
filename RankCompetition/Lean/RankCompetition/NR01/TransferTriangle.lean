module

public import RankCompetition.NR01.TransferColor

/-! A single exceptional three-label block may have any fixed two
active entries, giving the odd-budget factor of three. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer

variable {I V : Type*} [DecidableEq I] [Fintype I] [Fintype V] {A : V → Finset I}
  {S : Finset (Finset I)} {D : Finset I}

theorem Reversible.triangular (h : Reversible A) (hs : Partition S)
    (hd : D ∈ S) (hm : D.card = 3) (he : ∀ x, (A x ∩ D).card = 2)
    (hc : ∀ B ∈ S, B ≠ D → ∀ x, (A x ∩ B).card = 1) :
    8 * Fintype.card V ^ 2 ≤ 9 * 2^(Fintype.card I) := by
  let U := S.erase D
  let t := triples U
  let d := fun B => if B = D then 0 else tripleDim B
  have h₀ : Disjoint D t := by
    apply disjoint_left.mpr
    intro i hi hu
    obtain ⟨B,hB,he'⟩ := mem_biUnion.mp hu
    obtain ⟨hne,hB⟩ := mem_erase.mp (mem_filter.mp hB).1
    exact disjoint_left.mp (hs.2 hd hB hne.symm) hi he'
  have hu (B) (hB : B ∈ U) :
      (∀ x, (A x ∩ t ∩ B).card = d B) ∧
      (restriction (codes A t) B).card ^ 2 ≤ 2^(B.card+d B) := by
    obtain ⟨hne,hB'⟩ := mem_erase.mp hB
    have h₁ : (B.card = 3 ∧ B ⊆ t) ∨ (B.card ≠ 3 ∧ Disjoint B t) := by
      by_cases h₃ : B.card = 3
      · exact Or.inl ⟨h₃,fun _ hi => mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨hB,h₃⟩,hi⟩⟩
      right
      refine ⟨h₃,disjoint_left.mpr ?_⟩
      intro i hi hz
      obtain ⟨Z,hZ,hz'⟩ := mem_biUnion.mp hz
      obtain ⟨hZ,hZ₃⟩ := mem_filter.mp hZ
      exact disjoint_left.mp (hs.2 hB' (mem_erase.mp hZ).2 (by rintro rfl; contradiction)) hi hz'
    simpa [d,hne] using singleton_capacity (hc B hB' hne) h₁
  apply h.capacity t hs d
  · intro B hB x
    by_cases eq : B = D
    · subst B
      rw [inter_assoc,disjoint_iff_inter_eq_empty.mp h₀.symm,inter_empty,card_empty]
      simp [d]
    exact (hu B (mem_erase.mpr ⟨eq,hB⟩)).1 x
  · have ht : (restriction (codes A t) D).card ^ 2 ≤ 9 := by
      have hp := erase_fixed h₀ he
      rw [hm] at hp
      exact (Nat.pow_le_pow_left hp 2).trans (by decide)
    have hp := Finset.prod_le_prod (s := U) fun B hB => (hu B hB).2
    rw [← Finset.mul_prod_erase _ _ hd, ← Finset.mul_prod_erase S (fun B => 2^(B.card+d B)) hd,
      ← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul (by simpa [d,hm] using Nat.mul_le_mul_left 8 ht) hp

end RankCompetition.NR01.Transfer
