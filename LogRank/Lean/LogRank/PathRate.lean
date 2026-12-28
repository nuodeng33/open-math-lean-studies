module

public import LogRank.PathEntropy

/-! Multiplicative contributions along an orthogonal path.
Any admissible local probability rule gives a log-loss bound,
even if joint inputs fail to be independent. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Paths

open Finset Matrix
variable {X Y I : Type} {n m k r d : ℕ}

open Real

def jointScore (μ : X × Y → ℝ) (p : X → ℝ) (q : Y → ℝ) (z : X × Y) :=
  log (p z.1) + log (q z.2) - 2*log (μ z)

def loss {n : ℕ} (B : Fin n → X → Y → ℝ) (z : X × Y) :=
  -(∑ i, log (B i z.1 z.2))

variable [Fintype I] {A : Stages I n} {μ : Word I n × Word I n → ℝ}
    {p q : Word I n → ℝ} {M : Matrix (Word I n) (Word I n) ℝ}
    {B : Fin n → Word I n → Word I n → ℝ}

theorem path_rate (hc : Causal A) (ha : ∀ i x y, Iso (A i x y))
    (hp : Mass p) (hq : Mass q) (he : Mass μ)
    (hm : ∀ x y, M x y ^2 ≤ 1)
    (hxy : ∀ x y, 0 < μ (x,y) → 0 < p x ∧ 0 < q y ∧ M x y ^2 = 1)
    (hs : ∀ x y, 0 ≤ path A x y * M x y)
    (hb : ∀ i x y, B i x y = (A i x y (x i) (y i))^2)
    (hl : ∀ x y, 0 < μ (x,y) → ∀ i, 0 < B i x y) :
    (∑ z, μ z * jointScore μ p q z) - (∑ z, μ z * loss B z) ≤ log (M.rank : ℝ) := by
  classical
  have hprod x y (h : 0 < μ (x,y)) :
      (path A x y*M x y)^2 = ∏ i, B i x y := by
    rw [mul_pow,(hxy x y h).2.2,mul_one,path,← prod_pow]
    exact prod_congr rfl fun i _ => (hb _ _ _).symm
  have ht x y (h : 0 < μ (x,y)) : 0 < p x ∧ 0 < q y ∧ 0 < path A x y * M x y := by
    refine ⟨(hxy x y h).1,(hxy x y h).2.1,(hs x y).lt_of_ne ?_⟩
    intro hz
    have hh := hprod x y h
    rw [← hz,zero_pow (by decide : 2 ≠ 0)] at hh
    exact (prod_pos fun i _ => hl x y h i).ne hh
  apply le_trans _ ((isometry hc ha).log_bound hp hq he hm hs ht)
  rw [← sum_sub_distrib]
  apply sum_le_sum
  rintro ⟨x,y⟩ _
  rcases (he.1 (x,y)).eq_or_lt with h|h
  · simp [← h]
  simp only [loss,jointScore,hprod x y h,Real.log_prod (fun i _ => (hl x y h i).ne')]
  apply le_of_eq
  ring

end LogRank.Paths
