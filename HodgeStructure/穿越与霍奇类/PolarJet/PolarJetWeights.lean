import PolarJetSpecialize
import Mathlib.Algebra.Order.Ring.Int

namespace PolarJet

theorem two_weights {a b d t : ℕ} (ha : a ≤ t) (hb : b ≤ t)
    (hc : Nat.Coprime a b) (hd : t*t ≤ d) :
    ∃ x y : ℕ, x*a + y*b = d := by
  apply Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le
  · rw [show a.gcd b = 1 from hc]
    exact one_dvd d
  · exact (Nat.mul_le_mul ((Nat.pred_le a).trans ha)
      ((Nat.pred_le b).trans hb)).trans hd

theorem uniform_weights {I K : Type*} [Field K]
    (w : I → ℕ) (x : I → K) (t d : ℕ) (hd : t*t ≤ d)
    (ht : ∀ i, w i ≤ t) (cop : ∀ i j, i ≠ j → Nat.Coprime (w i) (w j))
    (outside : ∃ i j, i ≠ j ∧ x i ≠ 0 ∧ x j ≠ 0) :
    ∃ i j a b, i ≠ j ∧ a*w i+b*w j = d ∧ x i^a * x j^b ≠ 0 := by
  obtain ⟨i,j,h,hi,hj⟩ := outside
  obtain ⟨a,b,eq⟩ := two_weights (ht i) (ht j) (cop i j h) hd
  exact ⟨i,j,a,b,h,eq,mul_ne_zero (pow_ne_zero _ hi) (pow_ne_zero _ hj)⟩

theorem kan_index {n q i t : ℕ} (hq : q < n) (hi : i ≤ t) (ht : t ≤ q) :
    q-t+i < n := by omega

theorem axis_loss {n k : ℕ} (hk : k < n) :
    k+1 + (n-k) = n+1 ∧ (k+2 > n ∨ k+2+(n-k-1) = n+1) := by omega

end PolarJet
