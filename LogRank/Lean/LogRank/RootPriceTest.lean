module

public import LogRank.RootPriceDual

/-! An untruncated moment estimate with a single scale for the whole spectrum. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RootPrice

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairLaw
variable {t c s ε δ l : ℝ}

variable [Fintype I] [Fintype U] [Fintype Y]
  {a : I → ℝ} {b : Matrix Y I ℝ} {P : Matrix I U ℝ}
variable [Fintype X] {R : X → Matrix I U ℝ} {v : X → Matrix Y I ℝ}

def soft (a : I → ℝ) (R : X → Matrix I U ℝ) (t : ℝ)
    (b : Matrix Y I ℝ) (v : X → Matrix Y I ℝ) :=
  mean fun x => cost a (R x) t b (v x)

def total (a : I → ℝ) (R : X → Matrix I U ℝ) := mean fun x => energy a (R x)

def bill (a : I → ℝ) (R : X → Matrix I U ℝ) (t : ℝ) :=
  t * mean (fun x => first a (R x)) + mean (fun x => second a (R x))

theorem tests (h : Aligned a b) (ha : ∀ i, 0 ≤ a i) (ht : 0 < t)
    (R : X → Matrix I U ℝ) (v : X → Matrix Y I ℝ) (s : ℝ) :
    2*s*total a R ≤ soft a R t b v + s^2*bill a R t := by
  rw [total,soft,bill,← times,← times,← plus,← times,← plus]
  exact PairLaw.mono fun x => h.test ha ht (R x) (v x) s

theorem cost_nn (ha : ∀ i, 0 ≤ a i) (ht : 0 < t) (b v : Matrix Y I ℝ)
    (P : Matrix I U ℝ) : 0 ≤ cost a P t b v := by
  apply nn_of
  intro y
  dsimp only [price]
  exact add_nonneg (mul_nonneg (by positivity) (sum_nonneg fun _ _ => mul_self_nonneg _))
    (sum_nonneg fun i _ => mul_nonneg (ha i) (sq_nonneg _))

theorem quadratic {x y z : ℝ} (hy : 0 ≤ y)
    (h : ∀ s : ℝ, 2*s*x ≤ y+s^2*z) : x^2 ≤ y*z := by
  by_cases hx : x = 0
  · have hz : 0 ≤ z := by
      by_contra! hn
      have hs := h ((y+1-z)/z)
      simp only [hx,mul_zero] at hs
      rw [div_pow,div_mul_eq_mul_div] at hs
      have hm := mul_nonneg hs (sq_nonneg z)
      rw [add_mul,div_mul_cancel₀ _ (pow_ne_zero 2 hn.ne)] at hm
      have hk : y*z+(y+1-z)^2 > 0 := by nlinarith
      nlinarith only [hm,mul_neg_of_neg_of_pos hn hk]
    simpa only [hx,zero_pow (by decide : 2 ≠ 0)] using mul_nonneg hy hz
  have hp : 0 < z := by
    by_contra! hn
    have hs := h ((y+1)/x)
    rw [mul_assoc,div_mul_cancel₀ _ hx] at hs
    linarith only [hs,hy,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ((y+1)/x)) hn]
  have hs := h (x/z)
  field_simp at hs
  nlinarith

end LogRank.RootPrice
