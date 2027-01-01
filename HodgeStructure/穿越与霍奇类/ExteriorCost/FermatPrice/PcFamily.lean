import PcComplement

namespace FermatPrice

open Finset

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [Fintype κ] in
theorem floor_fit (v n) {s h : ℕ} (hh : 0 < h)
    (capacity : ∀ j : κ, packed (ι := ι) v n j ≤ s) :
    ∀ j, packed v (fun i => n i / h) j ≤ s / h := by
  intro j
  apply (Nat.le_div_iff_mul_le hh).mpr
  refine le_trans ?_ (capacity j)
  unfold packed
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self (n i) h)

theorem lower {u d w D : ℕ} (pd : 0 < d)
    (total : D*w ≤ (D+1)*d) (h : (u+1)*d ≤ u*w) : D ≤ u := by
  have a := Nat.mul_le_mul_left D h
  have b := Nat.mul_le_mul_left u total
  rw [Nat.mul_left_comm D u w, ← Nat.mul_assoc, Nat.mul_succ] at a
  rw [← Nat.mul_assoc u (D+1), Nat.mul_succ, Nat.mul_comm u D] at b
  have c := Nat.le_of_mul_le_mul_right (a.trans b) pd
  omega

theorem mandatory (a w : κ → ℕ) (v : ι → κ → ℕ) (n : ι → ℕ)
    {m d s D p k e N : ℕ} (pd : 0 < d) (ps : 0 < s)
    (total : m ∣ ∑ j, a j)
    (price : D * (∑ j, w j) ≤ (D+1)*d)
    (hit : ∀ y : κ → ℕ, (∃ j, 0 < y j) → m ∣ dot a y → d ≤ dot w y)
    (nonnull : ∀ i, ∃ j, 0 < v i j)
    (orth : ∀ i, m ∣ dot a (v i))
    (capacity : ∀ j, packed v n j ≤ s)
    (mass : ∑ i, n i = s)
    (sep : ∀ z : ι → ℕ, (∀ i, z i ≤ n i) → 0 < ∑ i, z i →
      ∃ j, packed v z j < ∑ i, z i)
    (pp : p.Prime) (pk : p^k ≤ D) (ep : e < p)
    (amount : s.factorial = N * e.factorial * ∏ i, (n i).factorial) :
    D ≤ s ∧ p^k ∣ N := by
  have sn := sep n (fun _ => le_rfl) (mass ▸ ps)
  rw [mass] at sn
  have ds := lower pd price
    (supplement a w v n total hit nonnull orth mass capacity sn)
  refine ⟨ds,priced mass ds pp pk ep amount ?_⟩
  intro h hh lo hi
  apply lt_of_le_of_ne (floor_bound mass hh)
  intro eq
  have sz := sep (fun i => n i / h) (fun i => Nat.div_le_self _ _) (eq ▸ lo)
  rw [eq] at sz
  exact Nat.not_le_of_lt hi (lower pd price
    (supplement a w v _ total hit nonnull orth eq (floor_fit v n hh capacity) sz))

end FermatPrice
