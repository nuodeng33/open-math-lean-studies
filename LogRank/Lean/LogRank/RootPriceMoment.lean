module

public import LogRank.RootPriceTest

/-! A contraction follows from the first moment and one fixed entangled second-moment test. -/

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

theorem interpolation (h : Aligned a b) (ha : ∀ i, 0 ≤ a i) (ht : 0 < t)
    (R : X → Matrix I U ℝ) (v : X → Matrix Y I ℝ) :
    (total a R)^2 ≤ soft a R t b v * bill a R t :=
  quadratic (nn_of fun x => cost_nn ha ht _ _ (R x)) (tests h ha ht R v)

theorem first_cap (ha : ∀ i, 0 ≤ a i)
    (hm : ∀ i, mean (fun x => R x i ⬝ᵥ R x i) ≤ 1) :
    mean (fun x => first a (R x)) ≤ ∑ i, a i := by
  unfold first
  rw [sum_out]
  apply sum_le_sum
  intro i _
  rw [times]
  exact mul_le_of_le_one_right (ha i) (hm i)

theorem bill_cap (ha : ∀ i, 0 ≤ a i) (ht : 0 < t)
    (hs : t * ∑ i, a i ≤ budget a ∨
      t * mean (fun x => first a (R x)) ≤ budget a)
    (hm : ∀ i, mean (fun x => R x i ⬝ᵥ R x i) ≤ 1)
    (htwo : mean (fun x => second a (R x)) ≤ c * budget a) :
    bill a R t ≤ (1+c)*budget a := by
  rw [bill,add_mul,one_mul]
  exact add_le_add (hs.elim (fun h =>
    (mul_le_mul_of_nonneg_left (first_cap ha hm) ht.le).trans h) id) htwo

theorem recovery (h : Aligned a b) (ha : ∀ i, 0 ≤ a i) (ht : 0 < t)
    (hs : t * ∑ i, a i ≤ budget a ∨
      t * mean (fun x => first a (R x)) ≤ budget a)
    (hm : ∀ i, mean (fun x => R x i ⬝ᵥ R x i) ≤ 1)
    (htwo : mean (fun x => second a (R x)) ≤ c * budget a)
    (hsoft : soft a R t b v ≤ ε * budget a) (hc : 0 ≤ c) :
    (total a R)^2 ≤ ε * (1+c) * (budget a)^2 := by
  have hp : 0 ≤ soft a R t b v := nn_of fun x => cost_nn ha ht _ _ (R x)
  refine (interpolation h ha ht R v).trans ?_
  calc
    _ ≤ soft a R t b v * ((1+c)*budget a) :=
      mul_le_mul_of_nonneg_left (bill_cap ha ht hs hm htwo) hp
    _ ≤ (ε * budget a) * ((1+c)*budget a) :=
      mul_le_mul_of_nonneg_right hsoft (mul_nonneg (by positivity) (budget_nn a))
    _ = _ := by ring

end LogRank.RootPrice
