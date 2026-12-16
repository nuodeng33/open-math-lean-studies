import ParityFuel

noncomputable section
namespace MAIS.CoinLine.Parity
open Finset Real

def phiA (x : ℝ) := x*|x|

theorem phiA_upper (x y : ℝ) :
    |phiA (x+y)-phiA x| ≤ 2*|x*y| + y^2 := by
  unfold phiA
  rw [show (x+y)*|x+y|-x*|x|=y*|x+y| + x*(|x+y|-|x|) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_abs]
  have hn : abs (|x+y|-|x|) ≤ |y| := by simpa only [add_sub_cancel_left] using
    (abs_abs_sub_abs_le_abs_sub (x+y) x)
  linarith only [mul_le_mul_of_nonneg_left (abs_add_le x y) (abs_nonneg y),
    mul_le_mul_of_nonneg_left hn (abs_nonneg x),sq_abs y]

theorem phiA_lower (x y : ℝ) :
    |x| * |y-x| ≤ 2*|phiA y-phiA x| := by
  have hu := le_abs_self (phiA y-phiA x)
  have hl := neg_le_abs (phiA y-phiA x)
  unfold phiA at *
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy <;>
    (first | rw [abs_of_nonneg hx] at * | rw [abs_of_nonpos hx] at *) <;>
    (first | rw [abs_of_nonneg hy] at * | rw [abs_of_nonpos hy] at *) <;>
    rcases le_total x y with h|h
  all_goals first | rw [abs_of_nonneg (sub_nonneg.mpr h)] | rw [abs_of_nonpos (sub_nonpos.mpr h)]
  all_goals nlinarith [sq_nonneg (x+y),sq_nonneg x,sq_nonneg y]

variable {η M₀ K W k M s σ T : ℝ} {Y : ℕ → State} {i j l r : ℕ}

theorem fuel_phi (he : 0 < η) (ht : η ≤ 1) (hy : motion η Y) (hl : l ≤ i) (hr : i ≤ r)
    (hl' : l ≤ j) (hr' : j ≤ r) :
    |phiA (a (Y i))-phiA (a (Y j))| ≤ 4*η*(running fuel Y r-running fuel Y l) := by
  have hh : ∀ n, |phiA (a (Y (n+1)))-phiA (a (Y n))| ≤ 4*η*(running fuel Y (n+1)-running fuel Y n) := by
    intro n
    rw [hy,G_step,running_step,fuel]
    refine (phiA_upper _ _).trans ?_
    rw [mul_left_comm,abs_mul,abs_of_pos he]
    linarith only [mul_nonneg he.le (abs_nonneg (a (Y n)*G (Y n))),
      mul_le_mul_of_nonneg_right ht (mul_nonneg he.le (sq_nonneg (G (Y n))))]
  have hu := running_mono fuel_nn Y
  have bd (m n : ℕ) (h1 : l ≤ m) (h2 : m ≤ n) (h3 : n ≤ r) :
      |phiA (a (Y n))-phiA (a (Y m))| ≤ 4*η*(running fuel Y r-running fuel Y l) :=
    (dominated_increment (x:=fun t => phiA (a (Y t))) (by positivity : 0 ≤ 4*η) hh m n h2).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub (hu h3) (hu h1)) (by positivity))
  rcases le_total j i with h|h
  · exact bd j i hl' h hr
  · rw [abs_sub_comm];exact bd i j hl h hr'

structure Flat (σ M s : ℝ) (Y : ℕ → State) (l r : ℕ) : Prop where
  signs : Signs s
  band : Band s M Y l r
  near : ∀ i j, l ≤ i → i < r → l ≤ j → j < r → |a (Y i)-a (Y j)| ≤ 2*σ*M

theorem Flat.sub (h : Flat σ M s Y l r) (hi : l ≤ i) (hj : j ≤ r) :
    Flat σ M s Y i j where
  signs := h.signs
  band := h.band.sub hi hj
  near _ _ hn hn' hm hm' := h.near _ _ (hi.trans hn) (hn'.trans_le hj)
    (hi.trans hm) (hm'.trans_le hj)

theorem flat_of_peak (hs : Align s (Y j)) (hm : M = |a (Y j)|) (hM : 0 < M)
    (hb : Ceiling M Y l r) (hs' : σ ≤ 1/2)
    (hd : ∀ i, l ≤ i → i < r → |a (Y i)-a (Y j)| ≤ σ*M) :
    Flat σ M s Y l r where
  signs := hs.1
  band := by
    intro i hi hi'
    have hu := (abs_le.mp (hd i hi hi'))
    have hh : M/2 ≤ s*a (Y i) := by
      have h0 := mul_le_mul_of_nonneg_right hs' hM.le
      have h1 := hs.read
      rcases hs.1 with h|h <;> rw [h] at h1 ⊢ <;> linarith only [hu.1,hu.2,h0,hm,h1]
    have h2 := hs.1.align_of_pos (show 0 < s*a (Y i) by linarith)
    exact ⟨h2,h2.read ▸ hh,hb _ hi hi'⟩
  near := by
    intro i m hi hi' hh hh'
    linarith only [abs_sub_le (a (Y i)) (a (Y j)) (a (Y m)),hd i hi hi',hd m hh hh',
      abs_sub_comm (a (Y j)) (a (Y m))]

end MAIS.CoinLine.Parity
