import ResidueFrameRead

namespace ResidueFrame

variable {R : Type*} [Ring R] {m a j i b q r h : ℕ}

theorem room (hj : 2≤j) (hm : m<a*j) (ha : 2≤a) :
    a ≤ a*j-1 ∧ a*m ≤ a*(a*j-1) := by
  have u := Nat.mul_le_mul_left a hj
  exact ⟨by omega,Nat.mul_le_mul_left a (by omega)⟩

theorem raise {x n : R} (ha : 2≤a) (hj : 2≤j) (hm : m<a*j)
    (hx : x^(a*m)=0) (hc : Commute x n) :
    (x^(a*j-1)*n)^a=0 ∧ ∃ y, x^(a*j-1)*n=x^a*y := by
  obtain ⟨u,v⟩ := room hj hm ha
  constructor
  · rw [(hc.pow_left _).mul_pow,← pow_mul,mul_comm (a*j-1) a,
      ← Nat.add_sub_of_le v,pow_add,hx,zero_mul,zero_mul]
  · use x^(a*j-1-a)*n
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le u]

def depth (b m j : ℕ) := (b-1)/(m/j)+1

theorem depth_exact (hb : 0<b) (hj : 0<j) (hm : j<m) :
    m/j*j≤m ∧ (depth b m j-1)*(m/j)<b ∧ b ≤ depth b m j * (m/j) := by
  have e := Nat.div_mul_le_self m j
  have hq : 0<m/j := Nat.div_pos hm.le hj
  simp only [depth,Nat.add_sub_cancel]
  have h₀ := Nat.div_mul_le_self (b-1) (m/j)
  have h₁ := Nat.mod_add_div (b-1) (m/j)
  have h₂ := Nat.mod_lt (b-1) hq
  rw [mul_comm (m/j)] at h₁
  rw [add_mul,one_mul]
  omega

theorem depth_mono (hb : 0<b) (hj : 0<j) (hm : j<m) (hi : depth b m j ≤ i) :
    b ≤ i*(m/j) :=
  le_trans (depth_exact hb hj hm).2.2 (Nat.mul_le_mul_right _ hi)

theorem exponent {z : R} (hz : z^b=0) (hb : 0<b)
    (hj : 0<j) (hm : j<m) (hi : depth b m j ≤ i) :
    (z^i)^(m/j)=0 ∧ m/j*j≤m := by
  have v := depth_mono hb hj hm hi
  rw [← pow_mul,← Nat.add_sub_of_le v,pow_add,hz,zero_mul]
  exact ⟨rfl,(depth_exact hb hj hm).1⟩

end ResidueFrame
