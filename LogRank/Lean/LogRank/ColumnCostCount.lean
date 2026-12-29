module

public import LogRank.ColumnCostLoss

/-! A rowwise error bound survives the later selection of the rows. Then choose a column and trim both populations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ColumnCost

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BinaryGrowth StatePick
variable {ε : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

def scale (q n : ℕ) := 4*2^q*(2*2^n)
variable {T S : Finset X} {E : X → Finset Y}

omit [Fintype X] in
theorem few (ht : T.Nonempty) (he : ∀ x ∈ T, scale q n*(E x).card ≤ Fintype.card Y) :
    ∃ D : Finset Y, 4*2^q*D.card ≤ Fintype.card Y ∧
      ∀ y ∉ D, 2*2^n*(T.filter (fun x => y ∈ E x)).card ≤ T.card := by
  let c := fun y => (T.filter (fun x => y ∈ E x)).card
  let D := univ.filter fun y => T.card < 2*2^n*c y
  refine ⟨D,?_,fun y hy => le_of_not_gt fun h => hy (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  have ha : D.card*T.card ≤ 2*2^n*∑ y, c y := by
    rw [← smul_eq_mul,← sum_const,Finset.mul_sum]
    exact (sum_le_sum (s := D) (f := fun _ => T.card) (g := fun y => 2*2^n*c y)
      (fun _ h => (mem_filter.mp h).2.le)).trans (sum_le_sum_of_subset (subset_univ D))
  have hb : ∑ y, c y = ∑ x ∈ T, (E x).card := by
    simp only [c,card_filter]
    rw [sum_comm]
    simp
  have hc := sum_le_sum he
  rw [← Finset.mul_sum,sum_const,smul_eq_mul,mul_comm T.card] at hc
  apply le_of_mul_le_mul_right _ ht.card_pos
  rw [mul_assoc]
  have hv := Nat.mul_le_mul_left (4*2^q) ha
  rw [← mul_assoc _ (2*2^n),hb] at hv
  exact hv.trans hc

omit [Fintype X] [Fintype Y] in
theorem trim {W : Finset X} (h : T.card ≤ 2^n*S.card) (he : 2*2^n*W.card ≤ T.card) :
    T.card ≤ 2^(n+1)*(S\W).card := by
  have h₀ : S.card ≤ (S\W).card + W.card := card_le_card_sdiff_add_card
  have hx := h.trans (Nat.mul_le_mul_left _ h₀)
  rw [mul_add] at hx
  rw [mul_assoc] at he
  rw [pow_succ',mul_assoc]
  omega

end LogRank.ColumnCost
