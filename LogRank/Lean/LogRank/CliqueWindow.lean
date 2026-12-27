module

public import LogRank.FrequentRank

/-! Price a fixed forbidden clique in terms of its own height.
The size threshold for using the graph result never enters the
communication cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grid

open Finset LogRank.Positive Correlation
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {b : Bool} {n m k D R : ℕ}

variable {t s N : ℕ}

variable {q d a p : ℕ}

theorem height_prod {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    height (u*v) ≤ height u + height v := by
  have h := Nat.mul_lt_mul_of_lt_of_lt (lt_two_height u) (lt_two_height v)
  rw [← pow_add] at h
  exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (Nat.mul_pos hu hv).ne' h)

def priceFactor (a k : ℕ) := 4*a*(k+8)^k

def window (a k R : ℕ) := priceFactor a k * height R^(k+1)

theorem window_pos (ha : 0 < a) (k R : ℕ) : 0 < window a k R := by
  have := height_pos R
  unfold window priceFactor
  positivity

theorem window_size (ha : 0 < a) (hR : 0 < R) (hc : priceFactor a k ≤ R) :
    height (side R (window a k R)) ≤ (k+8)*height R := by
  have hh := height_pos R
  have hb := height_prod (by decide : 0 < 16) hR
  rw [show height 16 = 5 by decide] at hb
  have hs := height_prod (Nat.mul_pos (by decide : 0 < 16) hR) (window_pos ha k R)
  have hm := height_prod (show 0 < priceFactor a k by unfold priceFactor; positivity)
    (pow_pos hh (k+1))
  have he : height (height R) ≤ height R := Nat.log_lt_self _ hh.ne'
  have ht := (Dilute.height_power hh (Nat.succ_pos k)).trans (Nat.mul_le_mul_left _ he)
  have := height_mono hc
  unfold side window at *
  rw [Nat.succ_mul k] at ht
  change height (height R ^ (k+1)) ≤ k*height R+height R at ht
  rw [Nat.add_mul]
  omega

theorem window_price (ha : 0 < a) (hR : 0 < R) (hc : priceFactor a k ≤ R) :
    4*height R*(a*height (side R (window a k R))^k) ≤ window a k R := by
  apply (Nat.mul_le_mul_left (4*height R)
    (Nat.mul_le_mul_left a (Nat.pow_le_pow_left (window_size ha hR hc) k))).trans
  unfold window priceFactor
  rw [mul_pow,pow_succ]
  exact le_of_eq (by ring)

theorem window_large (ha : 0 < a) (k R : ℕ) : R ≤ side R (window a k R) :=
  (Nat.le_mul_of_pos_left _ (by decide : 0 < 16)).trans
    (Nat.le_mul_of_pos_right _ (window_pos ha k R))

theorem protocol_of_often (ha : 0 < a) (hR : 0 < R) (hc : priceFactor a k ≤ R)
    (e : Often (side R (window a k R)) (a*height (side R (window a k R))^k)) :
    AllBelow R ((16*priceFactor a k+9)*height R^(k+2)) := by
  have hn := window_pos ha k R
  obtain ⟨t,ht,he⟩ := e.shared hn (window_price ha hR hc)
  intro X Y _ _ f hf
  apply (he.protocol hR hn ht (by omega) X Y f hf).weaken
  have hb := depth_poly (A := priceFactor a k) (R := R) (p := k+1) le_rfl
  rw [max_eq_left (by omega : 1 ≤ k+1)] at hb
  exact hb

end LogRank.Grid
