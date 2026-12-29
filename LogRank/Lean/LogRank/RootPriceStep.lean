module

public import LogRank.RootPriceOutput

/-! A single test suffices for the full spectrum. No distributional assumptions enter the correction vectors. -/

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
variable [Fintype V] {Q : X → Matrix I V ℝ}

theorem decrease (h : Aligned a b) (ha : ∀ i, 0 ≤ a i) (ht : 0 < t)
    (hs : t * ∑ i, a i ≤ budget a ∨
      t * mean (fun x => first a (R x)) ≤ budget a) (hc : 0 ≤ c)
    (hm : ∀ i, mean (fun x => Q x i ⬝ᵥ Q x i) ≤ 1)
    (hp : mean (fun x => ∑ v, ∑ u, (diagProbe a (Q x) u v)^2) ≤ c * budget a)
    (hw : ∀ x, Weaker (R x) (Q x)) (hsoft : soft a R t b v ≤ ε * budget a)
    (hδ : 0 < δ) (he : ε * (1+c) ≤ δ^6) :
    budget (next a R) ≤ δ^2*budget a := by
  apply shrink ha hδ
  have hh := transfer h ha ht hs hc hm hp hw hsoft
  have hh' : (total a R)^2 ≤ (δ^3 * budget a)^2 := by
    rw [mul_pow,← pow_mul]
    exact hh.trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))
  exact le_of_sq_le_sq hh' (mul_nonneg (by positivity) (budget_nn _))

theorem cost_floor (h : Aligned a b) (ha : ∀ i, 0 ≤ a i) (ht : 0 < t)
    (hs : t * ∑ i, a i ≤ budget a ∨
      t * mean (fun x => first a (R x)) ≤ budget a) (hc : 0 ≤ c)
    (hm : ∀ i, mean (fun x => Q x i ⬝ᵥ Q x i) ≤ 1)
    (hp : mean (fun x => ∑ v, ∑ u, (diagProbe a (Q x) u v)^2) ≤ c * budget a)
    (hw : ∀ x, Weaker (R x) (Q x)) (hδ : 0 < δ)
    (stall : δ^2*budget a < budget (next a R))
    (v : X → Matrix Y I ℝ) :
    (δ^6/(1+c))*budget a < soft a R t b v := by
  by_contra! hn
  exact stall.not_ge (decrease h ha ht hs hc hm hp hw hn hδ
    (div_mul_cancel₀ _ (show (1:ℝ)+c ≠ 0 by positivity)).le)

end LogRank.RootPrice
