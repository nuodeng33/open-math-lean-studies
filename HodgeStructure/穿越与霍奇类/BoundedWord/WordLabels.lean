import WordGroup

namespace WordOperator
open MonoidAlgebra
noncomputable section

variable {G : Type*} [Group G] [Fintype G] (g : G) {m c : ℤ}

abbrev Label (d : ℕ) := Option (Fin (d+1))

def weights (g : G) (m c : ℤ) (d : ℕ) (i : Fin (d+1)) : ℤ[G] :=
  (m : ℤ[G])^(d-i.val) * ray g m c ^ i.val

def relation (g : G) (m c : ℤ) (d : ℕ) (T : Label d → ℤ[G]) : Prop :=
  (∑ i : Fin (d+1), weights g m c d i * T (some i)) +
      (-(∑ i : Fin (d+1), weights g m c d i)) * T none = 0

theorem weighted (hm : 0 < m) {L : ℤ} (hL : 0 ≤ L) (hc : 2*L < c)
    (d : ℕ) (T : Label d → ℤ[G])
    (ht : ∀ i a, |(T i).coeff a| ≤ L) :
    relation g m c d T ↔ ∀ i, T i = T none := by
  let t : ℕ → ℤ[G] := fun j => if h : j < d+1 then T (some ⟨j,h⟩) else 0
  have hbound : ∀ j ≤ d, ∀ i, |(t j).coeff i| ≤ L := by
    intro j hj i
    simp only [t, dite_eq_left (show j < d+1 by omega)]
    exact ht _ _
  have hre : relation g m c d T ↔ score g m c d t = score g m c d (fun _ => T none) := by
    unfold relation score
    rw [neg_mul, ← sub_eq_add_neg, sub_eq_zero, Finset.sum_mul,
        ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    simp only [weights, mul_assoc, t, dite_eq_left (Fin.isLt _)]
  rw [hre, direct g hm hL hc d t _ hbound (ht none)]
  constructor
  · rintro hh (_|i)
    · rfl
    have h := hh i.val (Nat.le_of_lt_succ i.isLt)
    simpa only [t, dite_eq_left i.isLt, Fin.eta] using h
  · intro hh j hj
    simp only [t, dite_eq_left (show j < d+1 by omega)]
    exact hh _

theorem fixed_three (hm : 0 < m) (d : ℕ) (T : Label d → ℤ[G])
    (ht : ∀ i a, |(T i).coeff a| ≤ 1) :
    relation g m 3 d T ↔ ∀ i, T i = T none :=
  weighted g hm (by decide : (0 : ℤ) ≤ 1) (by decide) d T ht

end
end WordOperator
