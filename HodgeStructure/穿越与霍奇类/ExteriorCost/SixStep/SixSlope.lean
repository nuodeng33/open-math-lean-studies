import SixGroups

namespace SixStep

theorem lag {n l i s a b : ℕ} (hi : n < i*l) (hs : s≤1)
    (hv : n*s+a ≥ i*l+b) : b<a := by
  have h := Nat.mul_le_mul_left n hs
  omega

theorem six_intervals {n l i a : ℕ} (hm : 6*(i*l-n)>(n-1)*l) (ha : a≤(n-1)*l) : a/(i*l-n)<6 := by
  exact (Nat.div_lt_iff_lt_mul (by omega : 0<i*l-n)).mpr (ha.trans_lt hm)

theorem width {n i : ℕ} : n≤6*i ↔ (n-1)/6<i ∨ n=0 := by
  omega

theorem split {i : ℕ} (hi : 0<i) :
    (4*i+1)+2*i=6*i+1 ∧ 3*i<4*i+1 ∧ 2*i-1<2*i ∧
    (6*i+1-1)/6=i ∧ (6*i-1)/6=i-1 := by omega

end SixStep
