module

public import LogRank.EntropyPair

/-! Every Hilbert-space factorization supplies charges arbitrarily
close to the arithmetic mean of its two average squared norms. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {W : X → Y → ℝ} {p u : X → ℝ} {q v : Y → ℝ}
    {f : X → Y → Bool} {b : Bool} {H : ℕ}

variable {I : Type} [Fintype I] {d : ℝ}

omit [Nonempty X] [Nonempty Y] [Fintype I] in
theorem Pays.over {A : I → X → Y → ℝ} {C : I → ℝ} (s : Finset I)
    (h : ∀ i, Pays p q (A i) (C i)) :
    Pays p q (∑ i ∈ s, A i) (∑ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Pays.zero _ _
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i).add ih

theorem quadratic_fee (hp : Law p) (hq : Law q) (h : ∀ x, 0 < p x) (k : ∀ y, 0 < q y)
    (A : I → X → ℝ) (B : I → Y → ℝ) (hd : 0 < d) :
    Pays p q (∑ i, pair (A i) (B i))
      ((1+d)/2 * ((∑ i, second p (A i)) + ∑ i, second q (B i))) := by
  rw [← sum_add_distrib,mul_sum]
  exact Pays.over _ (fun i => product_fee hp hq h k (A i) (B i) hd)

theorem remove_slack {a b : ℝ} (h : ∀ d : ℝ, 0 < d → a ≤ (1+d)*b) :
    a ≤ b := by
  by_contra! he
  rcases le_or_gt b 0 with hn|hp
  · linarith only [h 1 zero_lt_one,hn,he]
  have hx := h ((a-b)/b/2) (by have := sub_pos.mpr he; positivity)
  have hz : (1+(a-b)/b/2)*b = (a+b)/2 := by field_simp; ring
  linarith only [he,hx,hz]

theorem Restrained.factor (e : Restrained f b p q H)
    (hp : Law p) (hq : Law q) (h : ∀ x, 0 < p x) (k : ∀ y, 0 < q y)
    (hi : 0 < interaction (bad f b) p q) (A : I → X → ℝ) (B : I → Y → ℝ) :
    2*(H:ℝ)*expectation ((∑ i, pair (A i) (B i)) * residual (bad f b) p q) p q ≤
      interaction (bad f b) p q * ((∑ i, second p (A i)) + ∑ i, second q (B i)) := by
  apply remove_slack
  intro d hd
  have hh := e.test hp hq h k hi (quadratic_fee hp hq h k A B hd)
  linarith only [hh]

end LogRank.Signal
