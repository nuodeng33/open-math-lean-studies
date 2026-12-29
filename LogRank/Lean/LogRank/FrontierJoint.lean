module

public import LogRank.FrontierWindow

/-! When neither strip is short the two prices together fit into the combined rank drop. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frontier

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Sample
variable {a j s u v N L D : ℕ}


theorem Window.fits (hw : Window n k t) (hk : 0 < k) (ht : 4 ≤ t)
    (hj : 2*(j+v) ≤ 2*k+t) (hc : c+d+6*width n + 256*width n ≤ slope n k) :
    Fits n k j c ∨ Fits n k v d := by
  have he := joint_gain hk ht hj
  have hu : (slope n k:ℝ)*t ≤ 128*k*width n := by exact_mod_cast hw.upper
  have hp : (c:ℝ)+d+6*width n + 256*width n ≤ slope n k := by exact_mod_cast hc
  have hq := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (slope n k))
  have hi := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) k)
  unfold Fits
  by_contra! h
  have hx := mul_lt_mul_of_pos_left (add_lt_add h.1 h.2) (show (0:ℝ)<k by positivity)
  linarith only [hx,hq,hi,hu]

theorem Window.large (hw : Window n k (2^b)) (hk : 0 < k) (hk' : k ≤ 2^n) (ha : a ≤ 2^n) (hu : u ≤ 2^n)
    (hm : 2^n*2^b ≤ a*u) (hj : 2*(j+v) ≤ 2*k+2^b) (hj' : j ≤ k) (hv : v ≤ k)
    (hs : (n+2)*k ≤ a) (hp : (n+2)*k ≤ u) :
    Pay n k a j ∨ Pay n k u v := by
  have hh := width_lb n
  have hl := sum_loss ha hu hm
  have hg := miss (n := n) hw.near
  have he := hw.big
  have hn : 4 ≤ 2^b := by
    by_contra! hh
    have hz : n ≤ 2 := by omega
    have hm' : 2^n ≤ 2^2 := Nat.pow_le_pow_right (by decide) hz
    have := hw.short
    omega
  have hg' : height n + 10 ≤ width n := by unfold width;omega
  have hm'' : lost n a+11+(lost n u+11)+6*width n+256*width n ≤ slope n k := by
    unfold slope
    omega
  exact (hw.fits (c := lost n a + 11) (d := lost n u + 11) hk hn hj hm'').imp
    (pay_large (by rw [add_mul] at hs;nlinarith) hs hj' hk)
    (pay_large (by rw [add_mul] at hp;nlinarith) hp hv hk)

end LogRank.Frontier
