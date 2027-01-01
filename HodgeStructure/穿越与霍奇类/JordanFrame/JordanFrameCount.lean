import JordanFrameDegree

namespace JordanFrame

variable {m a i j : ℕ}

def loss (a m i v : ℕ) := m*i - a*v
def height (a m i v : ℕ) := m*(a-1-i)+a*v
def residual (m j a : ℕ) := a*j-m

theorem max_iff_min (v H : ℕ) (hi : i < a) (hH : H≤m*(a-1)) :
    loss a m i v ≤ m*(a-1)-H ↔ H ≤ height a m i v := by
  have z : m*(a-1-i)+m*i=m*(a-1) := by
    rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
  unfold loss height
  omega

theorem room {W H : ℕ} (ha : 1 ≤ a) (hW : W+H=m*(a-1)) (h : residual m j a < H) :
    a*j+W < a*m ∧ W+m < a*m ∧ H+m+W=a*m := by
  unfold residual at *
  have h₁ : m*(a-1)+m=a*m := by rw [← Nat.mul_succ,Nat.succ_eq_add_one,
    Nat.sub_add_cancel ha,Nat.mul_comm]
  omega

theorem lower {r H q : ℕ} (hr : 2≤r) (hq : 0<q) (h : q < H → H < r*q) :
    H < r*q := by
  rcases lt_or_ge q H with g|g
  · exact h g
  · have := Nat.mul_le_mul_right q hr
    omega

theorem critical_budget {k r j : ℕ} (hk : 2≤k) (hj : 0<j)
    (hm : m < a*j) (he : r=k*j-1) (h : a ≤ k*(a*j-m)) : k*m ≤ a*r := by
  have eq : a*r+a=k*(a*j-m)+k*m := by
    rw [← Nat.mul_add,Nat.sub_add_cancel hm.le,
      show a*r+a=a*(r+1) by ring,he,Nat.sub_add_cancel (by nlinarith)]
    ring
  omega

theorem hidden_first {k j : ℕ} (hk : 2≤k) (hj : 0<j) (h : j≤i) :
    k*j-1 + (k*(i-j)+1)=k*i := by
  calc
    _ = k*j + k*(i-j) := by have : 1≤k*j := by nlinarith
                            omega
    _ = _ := by rw [← Nat.mul_add,Nat.add_sub_of_le h]

end JordanFrame
