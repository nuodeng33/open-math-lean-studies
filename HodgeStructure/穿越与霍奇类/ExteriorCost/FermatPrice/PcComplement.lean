import PcPower

namespace FermatPrice

open Finset

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def dot (a v : κ → ℕ) := ∑ j, a j * v j

def packed (v : ι → κ → ℕ) (z : ι → ℕ) (j : κ) : ℕ :=
  ∑ i, z i * v i j

theorem pack_dot (a : κ → ℕ) (v : ι → κ → ℕ) (z : ι → ℕ) :
    dot a (packed v z) = ∑ i, z i * dot a (v i) := by
  unfold dot packed
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => Nat.mul_left_comm _ _ _))

theorem supplement (a w : κ → ℕ) (v : ι → κ → ℕ) (z : ι → ℕ)
    {m d u : ℕ} (total : m ∣ ∑ j, a j)
    (hit : ∀ y : κ → ℕ, (∃ j, 0 < y j) → m ∣ dot a y → d ≤ dot w y)
    (nonnull : ∀ i, ∃ j, 0 < v i j)
    (orth : ∀ i, m ∣ dot a (v i))
    (size : ∑ i, z i = u)
    (fit : ∀ j, packed v z j ≤ u)
    (sep : ∃ j, packed v z j < u) :
    (u+1)*d ≤ u * ∑ j, w j := by
  let y := fun j => u - packed v z j
  have balance (b : κ → ℕ) : dot b (packed v z) + dot b y = u * ∑ j, b j := by
    unfold dot
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    exact sum_congr rfl fun j _ => by
      rw [← Nat.mul_add,Nat.add_sub_of_le (fit j),Nat.mul_comm]
  have ha : m ∣ dot a (packed v z) := by
    rw [pack_dot]
    exact dvd_sum fun i _ => dvd_mul_of_dvd_right (orth i) _
  have hy : m ∣ dot a y := by
    apply (Nat.dvd_add_right ha).mp
    rw [balance]
    exact dvd_mul_of_dvd_right total _
  have sy : d ≤ dot w y :=
    hit y (by obtain ⟨j,jh⟩ := sep; exact ⟨j,Nat.sub_pos_of_lt jh⟩) hy
  have sz : u*d ≤ dot w (packed v z) := by
    rw [pack_dot,← size, Finset.sum_mul]
    exact sum_le_sum fun i _ =>
      Nat.mul_le_mul_left (z i) (hit (v i) (nonnull i) (orth i))
  rw [Nat.succ_mul,← balance w]
  exact Nat.add_le_add sz sy

end FermatPrice
