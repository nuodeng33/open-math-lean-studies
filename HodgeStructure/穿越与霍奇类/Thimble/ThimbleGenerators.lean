import ThimbleBlocks
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

noncomputable section
namespace Thimble


variable {E P V W J C : Type*} [AddCommGroup E] [AddCommGroup P]
  [AddCommGroup V] [AddCommGroup W] [AddCommGroup J] [AddCommGroup C]


variable (D : Period E P V W J) (B : Comparison D C)
variable {ι : Type*} [Fintype ι] (z : ι → C) (orders : ι → ℕ)

/-- Exact integer relations in each given torsion slot. -/
def IndependentMod (a : ι → P) (d : ι → ℕ) : Prop :=
  ∀ k : ι → ℤ, (∑ i, k i • a i) = 0 ↔ ∀ i, (d i : ℤ) ∣ k i

theorem period_relation (k : ι → ℤ) :
    (∑ i, k i • B.AJ (z i)) = 0 ↔ (∑ i, k i • B.decoded (z i)) = 0 := by
  have h := same_reads D B (∑ i, k i • z i) 0
  simpa only [map_sum,map_zsmul,map_zero] using h

theorem all_relations (rel : IndependentMod (fun i => B.decoded (z i)) orders) :
    IndependentMod (fun i => B.AJ (z i)) orders :=
  fun k => (period_relation D B z k).trans (rel k)

theorem separated (rel : IndependentMod (fun i => B.decoded (z i)) orders)
    (k l : ι → ℤ) :
    (∑ i, k i • B.AJ (z i)) = (∑ i, l i • B.AJ (z i)) ↔
    ∀ i, (orders i : ℤ) ∣ k i - l i := by
  have hs := all_relations D B z orders rel (k-l)
  simp only [Pi.sub_apply,sub_smul,Finset.sum_sub_distrib,sub_eq_zero] at hs
  exact hs

theorem no_extra_chow (rel : IndependentMod (fun i => B.decoded (z i)) orders)
    (orders_hold : ∀ i, (orders i : ℤ) • z i = 0) :
    IndependentMod z orders := by
  intro k
  constructor
  · intro hk
    apply (all_relations D B z orders rel k).mp
    simpa only [map_sum,map_zsmul,map_zero] using congrArg B.AJ hk
  · intro h
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨b,hb⟩ := h i
    rw [hb,mul_comm,mul_smul,orders_hold,smul_zero]

end Thimble
