import EndsParity

open Finset
noncomputable section
namespace EndCosts
open scoped Classical
variable {ι α : Type*} [Fintype α] {v : α → Row ι}

theorem matched {i : ι} (p : Equiv.Perm α)
    (h : ∀ a, off i (v a) (-v (p a))) : Match v i := by
  intro f hf
  exact Fintype.sum_equiv p _ _ (fun a => hf _ _ (h a))

theorem not_balanced (a : α) (h : ∀ b, -v b ≠ v a) : ¬ Balanced v := by
  intro hp
  have hh := hp (fun x => if x = v a then 1 else 0)
  simp [h] at hh
  exact hh rfl

theorem by_multiplicity (v : α → Row ι) :
    Balanced v ↔ ∀ x, mass v x = 0 := by
  constructor
  · intro h x
    exact sub_eq_zero.mpr (h (fun y => if y = x then 1 else 0))
  · intro h f
    exact sub_eq_zero.mp (by rw [← pair_sum]; simp [h])

theorem column (h : Hidden v) (i j : ι) (hne : j ≠ i) :
    ∑ a, v a j = 0 := by
  have hs : ∑ a, v a j = ∑ a, -v a j :=
    h.each i (fun x => x j) (fun _ _ ht => ht j hne)
  rw [sum_neg_distrib] at hs
  omega

variable [Fintype ι]

theorem zero_column (h : Hidden v) (hc : 2 ≤ Fintype.card ι) (j : ι) :
    ∑ a, v a j = 0 := by
  have hu : 1 < #(univ : Finset ι) := by rw [card_univ]; omega
  obtain ⟨i,_,k,_,hki⟩ := one_lt_card.mp hu
  by_cases hij : j = i
  · exact column h k j (by rwa [hij])
  exact column h i j hij

theorem lower (h : Hidden v) (hc : 1 ≤ Fintype.card ι) :
    2^(Fintype.card ι - 1) ≤ Fintype.card α := by
  have hk := (many (has_live h) (across h univ)).trans (total v)
  rw [card_univ] at hk
  have hh : 2^Fintype.card ι = 2*2^(Fintype.card ι - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hc]
  omega

theorem lower_even (h : Hidden v) (hc : 2 ≤ Fintype.card ι)
    (hp : Even (Fintype.card ι)) :
    3*2^(Fintype.card ι - 2) ≤ Fintype.card α := by
  obtain ⟨i,hi⟩ := third h hp
  have hk := (factor (across h univ) i (mem_univ i)).trans (total v)
  rw [card_univ] at hk
  have hr := (Nat.mul_le_mul_right (2^(Fintype.card ι - 1)) hi).trans hk
  rw [show Fintype.card ι - 1 = Fintype.card ι - 2 + 1 by omega,pow_succ] at hr
  omega

end EndCosts
end