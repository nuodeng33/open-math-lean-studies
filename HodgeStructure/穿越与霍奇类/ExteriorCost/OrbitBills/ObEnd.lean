import ObTop

namespace FullRows
open Finset

def total (a : ℕ) (h : ℤ) := 2*(a:ℤ)+2 + 4*h*∑ j ∈ range a, h^j

theorem formula (a : ℕ) (h : ℤ) :
    rate a h + Fintype.card (Slots a) - 2 = total a h := by
  have hm : mass (column a h 1) = ∑ j ∈ range a, h^j := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp [mass,column]
  rw [rate,hm,total]
  simp [Slots,Dim]
  ring

def optimum {a : ℕ} (P : Tab a) (b : ℤ) : Prop :=
  (∃ z : Slots a → Word a,
    clear (fun i t => scores P (z i) t) ∧ (∃ i j, z i ≠ z j) ∧
    ∑ i, price (z i) = b) ∧
  ∀ z : Slots a → Word a,
    clear (fun i t => scores P (z i) t) → (∃ i j, z i ≠ z j) →
    b ≤ ∑ i, price (z i)

theorem solve {a : ℕ} {P : Tab a} {h : ℤ} (hp : Square P h)
    (ha : 0<a) (hh : 1≤h) : optimum P (total a h) := by
  rw [← formula]
  refine ⟨realize hp ha hh,?_⟩
  rintro z hz ⟨i,j,hij⟩
  exact lower (bounds hp ha hh) hz hij

theorem actual (k : ℕ) (hk : 2≤k) :
    ∃ e : Dim (2^k-2) ≃ Mark k,
          optimum (corners e) (total (2^k-2) ((2:ℤ)^(k-2))) := by
  have hq : (2:ℕ)^k=4*2^(k-2) := by
    calc
      _ = 2^(2+(k-2)) := by rw [show 2+(k-2)=k by omega]
      _ = _ := by rw [pow_add]; ring
  have hpos : (0:ℕ)<2^(k-2) := pow_pos (by decide) _
  have he : Fintype.card (Dim (2^k-2)) = Fintype.card (Mark k) := by
    rw [num_marks]
    simp only [Dim,Fintype.card_fin]
    omega
  let e := Fintype.equivOfCardEq he
  refine ⟨e,?_⟩
  have hs := rows e hq
  rw [Nat.cast_pow,Nat.cast_ofNat] at hs
  exact solve hs (by omega) (one_le_pow₀ (by decide))

end FullRows
