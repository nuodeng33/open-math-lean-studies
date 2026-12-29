module

public import LogRank.FrontierTangents

/-! Charge a strip only for the reduction of rank it actually achieves. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frontier

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Sample
variable {a j s u v N L D : ℕ}


def width (n : ℕ) := height n+12

def cap (n : ℕ) := 8*(n+11)

def slope (n k : ℕ) := lost n k + 32768*width n

def base (n : ℕ) := 1024*(n+1)^2

def Fits (n k j c : ℕ) :=
  2*((c:ℝ)+3*width n) ≤ slope n k * (ell k - ell j)

def Pay (n k a j : ℕ) :=
  n+1 ≤ a ∧ j < a ∧ j < k ∧ ∃ c ≤ cap n,
    (lost n a+5)*a ≤ c*(a-j) ∧ Fits n k j c

theorem width_lb (n : ℕ) : 13 ≤ width n := by
  have := height_pos n
  unfold width
  omega

theorem slope_lb (n k : ℕ) : 0 < slope n k := by
  have := width_lb n
  unfold slope
  omega

theorem smaller (hh : Fits n k j c) : j < k := by
  by_contra! hk
  have hu := mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ slope n k by positivity)
    (sub_nonpos.mpr (ell_mono hk))
  have hw : (0:ℝ)<width n := by exact_mod_cast (show 0 < width n by have := width_lb n;omega)
  have hp : (0:ℝ)<2*((c:ℝ)+3*width n) := by positivity
  exact hp.not_ge (le_trans hh hu)

theorem pay_large (hn : n+1 ≤ a) (hk : (n+2)*k ≤ a) (hj : j ≤ k) (hp : 0 < k)
    (hh : Fits n k j (lost n a+11)) : Pay n k a j := by
  have ha : j < a := by rw [add_mul] at hk;omega
  refine ⟨hn,ha,smaller hh,_,by unfold cap lost;omega,?_,hh⟩
  rw [Nat.mul_sub]
  have hs : (lost n a+11)*j ≤ 6*a := calc
    _ ≤ (6*(n+2))*k := Nat.mul_le_mul (by unfold lost;omega) hj
    _ ≤ 6*a := by rw [mul_assoc];exact Nat.mul_le_mul_left _ hk
  rw [add_mul,add_mul]
  omega

end LogRank.Frontier
