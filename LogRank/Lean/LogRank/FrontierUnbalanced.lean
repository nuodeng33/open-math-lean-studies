module

public import LogRank.FrontierImbalance

/-! If one strip is very short, either the long strip is cheap or the rank of the short strip is much smaller still. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frontier

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Sample
variable {a j s u v N L D : ℕ}


theorem Window.long_fit (hw : Window n k t) (hk : 0 < k) (hv : v ≤ k)
    (h : 4*max 1 v + t ≤ 4*k) (he : lost n u ≤ 2*width n) :
    Fits n k v (lost n u+11) := by
  have ht := linear_gain hk hv
  have ha : 4*((max 1 v : ℕ):ℝ)+t ≤ 4*k := by exact_mod_cast h
  have hb : (64:ℝ)*k*width n ≤ slope n k*t := by exact_mod_cast hw.lower
  have hc : ((lost n u+11:ℕ):ℝ)+3*width n ≤ 8*width n := by
    exact_mod_cast (show lost n u+11+3*width n ≤ 8*width n by have := width_lb n;omega)
  have hd : (t:ℝ) ≤ 4*k*(ell k-ell v) := by linarith only [ht,ha]
  unfold Fits
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < k)
  linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) (slope n k)),hb,
    mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) k)]

theorem Window.short_pay (hw : Window n k t) (ha : t ≤ a) (hj : 4*j ≤ 3*t)
    (hs : 4 ≤ t) : Pay n k a j := by
  have ht := hw.short
  have he := ell_gain (r := k) (b := 8) (j := j) (by norm_num;omega)
  have h₁ := shift_loss (n := n) (hw.near.trans (Nat.mul_le_mul_left _ ha))
  have hu := width_lb n
  have hv : height n + 10 ≤ width n := by unfold width;omega
  have hh : 2*(4*(lost n a+5)+3*width n) ≤ slope n k*8 := by unfold slope;omega
  refine ⟨hw.big.trans ha,by omega,by omega,4*(lost n a+5),by unfold cap lost;omega,?_,?_⟩
  · apply le_trans (Nat.mul_le_mul_left (lost n a+5) (by omega : a ≤ 4*(a-j)))
    exact le_of_eq (by ring)
  exact le_trans (by exact_mod_cast hh) (mul_le_mul_of_nonneg_left he
    (Nat.cast_nonneg (α := ℝ) (slope n k)))

end LogRank.Frontier
