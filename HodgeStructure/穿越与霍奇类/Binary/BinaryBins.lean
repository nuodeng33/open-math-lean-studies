import BinaryLoad
import Mathlib.Data.Fintype.Prod

namespace Binary
variable {I L : Type} [Fintype I] [Fintype L] {N c : ℕ}

theorem distribute {r : I → ℕ} (h : (∑ i, r i) ≤ N*c) :
    Nonempty (UnitsOf r ↪ Fin N × Fin c) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa only [UnitsOf,Fintype.card_sigma,Fintype.card_fin,Fintype.card_prod] using h

abbrev bin (e : L ↪ Fin N × Fin c) (t : Fin N) := {x : L // (e x).1 = t}

theorem bin_fit (e : L ↪ Fin N × Fin c) (t : Fin N) : Fintype.card (bin e t) ≤ c := by
  have h : Function.Injective (fun x : bin e t => (e x.val).2) := by
    intro x y he
    apply Subtype.ext
    exact e.injective (Prod.ext (x.property.trans y.property.symm) he)
  simpa using Fintype.card_le_of_injective _ h

variable [DecidableEq I]

def row (e : L ↪ Fin N × Fin c) (label : L → I) (t : Fin N) (i : I) :=
  ∑ x : L, if (e x).1 = t then packet 1 (label x) i else 0

theorem row_total (e : L ↪ Fin N × Fin c) (label : L → I) (t : Fin N) :
    (∑ i, row e label t i) = Fintype.card (bin e t) := by
  unfold row
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_irrel,mass, Finset.sum_const_zero]
  rw [Finset.sum_boole]
  simp [bin,Fintype.card_subtype]

theorem read_bins (e : L ↪ Fin N × Fin c) {r : I → ℕ} (a : L ≃ UnitsOf r) (i : I) :
    (∑ t, row e (fun x => (a x).1) t i) = r i := by
  unfold row
  rw [Finset.sum_comm]
  simp only [Fintype.sum_ite_eq]
  have he := Equiv.sum_comp a (fun x => packet 1 x.1 i)
  exact he.trans ((sum_packets _ _ _).trans (one_mul _))

theorem same_bins (e : L ↪ Fin N × Fin c) (f g : L → I) (t : Fin N) (q : ℕ) :
    valid q (fun i => q * row e f t i) (fun i => q * row e g t i) := by
  constructor
  · intro i
    simp only [Nat.ModEq,Nat.mul_mod_right]
  · rw [← Finset.mul_sum,← Finset.mul_sum,row_total,row_total]

theorem bins_width (e : L ↪ Fin N × Fin c) (f g : L → I) (t : Fin N) (q : ℕ) :
    (∑ i, q * row e f t i) + (∑ i, q * row e g t i) ≤ 2*q*c := by
  rw [← Finset.mul_sum,← Finset.mul_sum,row_total,row_total,← two_mul, ← mul_assoc]
  exact Nat.mul_le_mul_left _ (bin_fit e t)

end Binary
