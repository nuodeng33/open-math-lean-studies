import ParityGrid
namespace MAIS.CoinLine.Parity.DownCheck
open Finset

theorem clip_eq (u b n : ℕ) (hb : 0 < b) :
    clipped u b n = 2 * ∑ j ∈ range n, (u - b*j) := by
  let k := min n ((u+b-1)/b)
  let f := fun j : ℕ => u-b*j
  have cut : ∑ j ∈ range k, f j = ∑ j ∈ range n, f j := by
    refine sum_subset (range_mono (min_le_left ..)) ?_
    intro i hi hni
    have h : (u+b-1)/b < i+1 := by
      simp only [mem_range,k] at hi hni
      omega
    have h' := (Nat.div_lt_iff_lt_mul hb).mp h
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm i b] at h'
    exact Nat.sub_eq_zero_of_le (by omega)
  have hk (i : ℕ) (hi : i < k) : b*i < u := by
    have h : i+1 ≤ (u+b-1)/b := hi.trans_le (min_le_right ..)
    have h' := (Nat.le_div_iff_mul_le hb).mp h
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm i b] at h'
    omega
  change k*(2*u - b*(k-1)) = 2 * ∑ j ∈ range n, f j
  rw [← cut, two_mul (∑ j ∈ range k, f j)]
  conv => rhs; rhs; rw [← sum_range_reflect f k]
  rw [← sum_add_distrib]
  symm
  have hs : ∀ i ∈ range k, f i + f (k - 1 - i) = 2*u-b*(k-1) := by
    intro i hi
    have h := mem_range.mp hi
    have h1 := hk i h
    have h2 := hk (k-1-i) (by omega)
    have hh : b*i+b*(k-1-i) = b*(k-1) := by
      rw [← Nat.mul_add,show i+(k-1-i)=k-1 by omega]
    unfold f
    omega
  exact (sum_congr rfl hs).trans (by rw [sum_const,card_range,smul_eq_mul])

def H (s : Fr) (p c : ℕ) := 414 * s.2 - s.1*c - s.2*p

theorem row_eq (s : Fr) (side : Bool) (c : ℕ) (hb : 0 < s.2) :
    row s side c = 2 * ∑ j ∈ range (if side then c else 827),
      H s (if side then j else c+1+j) c := by
  cases side <;> simp only [row,Bool.false_eq_true,if_false,if_true,clip_eq _ _ _ hb,H]
  simp only [Nat.mul_add, Nat.sub_sub,Nat.add_assoc]

theorem total_eq (s : Fr) (side : Bool) (k : ℕ) :
    total s side k = ∑ j ∈ range k, row s side (j+1) := by
  induction k with
  | zero => simp [total]
  | succ k ih => rw [total,ih,sum_range_succ]

theorem total_anti {s t : Fr} (hs : 0 < s.2) (ht : 0 < t.2)
    (hst : s.1*t.2 ≤ t.1*s.2) (side : Bool) :
    total t side 414 * s.2 ≤ total s side 414 * t.2 := by
  rw [total_eq,total_eq,sum_mul,sum_mul]
  apply sum_le_sum
  intro j _
  rw [row_eq _ _ _ ht,row_eq _ _ _ hs, Nat.mul_assoc,Nat.mul_assoc,sum_mul,sum_mul]
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro i _
  generalize (if side then i else j+1+1+i) = p
  unfold H
  rw [Nat.sub_mul,Nat.sub_mul,Nat.sub_mul,Nat.sub_mul]
  rw [show 414*t.2*s.2 = 414*s.2*t.2 by ring,
      show t.2*p*s.2 = s.2*p*t.2 by ring]
  have : s.1*(j+1)*t.2 ≤ t.1*(j+1)*s.2 := by
    linarith [Nat.mul_le_mul_right (j+1) hst]
  omega

end MAIS.CoinLine.Parity.DownCheck
