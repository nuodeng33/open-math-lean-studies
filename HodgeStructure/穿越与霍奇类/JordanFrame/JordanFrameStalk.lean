import JordanFrameFactor

namespace JordanFrame

variable {m a k l i j L s d r r' : ℕ}

def visible (a l s j : ℕ) := s-l ≤ j ∧ j < s ∧ j < a-l

theorem through_free (hf : l=a ∨ s=a) : ¬ visible a l s j := by
  unfold visible
  omega

theorem one_slot (hl : l<a) (hs : l=1 ∨ l=a-1) (hp : 0<l) :
    visible a l l j ↔ j=0 := by
  unfold visible
  omega

theorem slot_two (hl : 2 ≤ l) (ha : l+2 ≤ a) : visible a l l 1 := by
  unfold visible
  omega

theorem complementary (hm : 2≤m) (ha : m+2 ≤ a) (hk : 2≤k) (hg : k+2 ≤ a) :
    let x := min (k-1) (m-1)
    0<x ∧ x<m ∧ x<k ∧ m-x < a-k := by
  dsimp
  omega

theorem extra (hs : s<k) (hd : s≤d) :
    s*(d+1) ≤ k*d := by
  nlinarith [Nat.mul_le_mul_right d hs]

theorem product_total (hs : s≤m) (hk : k≤a)
    (he : s*(d+1) ≤ k*d) (hg : (m-s)*(d+1) ≤ (a-k)*d)
    (hr : r = k*d-s*(d+1)) (hr' : r' = (a-k)*d-(m-s)*(d+1)) :
    r+r'+(d+1)*m = d*a := by
  have u : r+s*(d+1) = k*d := by omega
  have v : r'+(m-s)*(d+1) = (a-k)*d := by omega
  rw [Nat.sub_mul] at v
  have e₀ := Nat.mul_le_mul_right (d+1) hs
  have e₁ := Nat.mul_le_mul_right d hk
  rw [Nat.sub_mul] at v
  rw [Nat.mul_comm (d+1),Nat.mul_comm d]
  omega

theorem chosen_product (hm : 2≤m) (ha : m+2 ≤ a) (hk : 2≤k) (hg : k+2 ≤ a)
    (hx : s=min (k-1) (m-1)) (hd : d=max s (m-s)) :
    k*d-s*(d+1)+((a-k)*d-(m-s)*(d+1))+(d+1)*m=d*a := by
  have u := complementary hm ha hk hg
  dsimp at u
  apply product_total (by omega) (by omega) _ _ rfl rfl
  · apply extra <;> omega
  · apply extra <;> omega

theorem chain_sizes (hk : k<m) :
    (i+k*m < k*(m+1) ↔ i<k) ∧ k*(m+1) ≤ i+(k+1)*m := by
  rw [Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.one_mul]
  omega

theorem return_slot (hl : d < L) (h : L ≤ i+d) :
    i+d-L+(L-d-1) = i-1 := by omega

end JordanFrame
