module

public import AHistory.First

/-! Two products from one three-gate space force the second alternative, including equal-degree cancellation. -/
@[expose] public section
namespace MultiplicationBudget.ABCCommon
open Polynomial
noncomputable section

variable {P Q D F G M N H T f g p q x y w : ℝ[X]} {n m j k : ℕ} {V W : Space ℝ}
  {a b c d e : ℝ}

theorem two_old (run : Grow 3 V) (hf : f ∈ V) (hg : g ∈ V) (hx : x ∈ V) (hy : y ∈ V)
    (hM : M ∈ addRow (addRow V (f*g)) (x*y)) (hD : D ∈ addRow (addRow V (f*g)) (x*y))
    (hm : M.Monic) (hd : D.Monic) (em : M.natDegree = 16) (ed : D.natDegree = 12) :
    Second M D := by
  rcases third_cases run with small|⟨b,H,t⟩
  · have h₁ : Cap (addRow V (f*g)) 12 := small.step hf hg
    have h₂ : (x*y).natDegree ≤ 12 :=
      natDegree_mul_le.trans (Nat.add_le_add (small _ hx) (small _ hy))
    have h := h₁.add h₂ M hM
    omega
  have hs : addRow (addRow V (f*g)) (x*y) ≤ upper b H :=
    extendRow (t.product_le hx hy) (extendRow (t.product_le hf hg) t.base_le)
  exact t.second hm hd em ed (hs hM) (hs hD)

theorem fourth_bounds (hv : Cap V 8)
    (hM : M ∈ addRow (addRow V p) q) (hD : D ∈ addRow (addRow V p) q)
    (em : M.natDegree = 16) (ed : D.natDegree = 12) :
    (p.natDegree = 12 ∧ q.natDegree = 16) ∨ p.natDegree = 16 := by
  rcases high_assign hv hM hD (by omega) (by omega) with ⟨h,_,e⟩|⟨h,_⟩ <;> omega

theorem second_gate (run : Grow 4 W) (hx : x ∈ W) (hy : y ∈ W)
    (dx : x.natDegree = 8) (dy : y.natDegree = 8)
    (hM : M ∈ addRow W (x*y)) (hD : D ∈ addRow W (x*y))
    (hm : M.Monic) (hd : D.Monic) (em : M.natDegree = 16) (ed : D.natDegree = 12) :
    Second M D := by
  cases run with
  | @step _ V f g h3 hf hg =>
    have cap : Cap V 8 := h3.cap
    have := fourth_bounds cap hM hD em ed
    exact two_old h3 hf hg (cut cap (by omega) hx (by omega))
      (cut cap (by omega) hy (by omega)) hM hD hm hd em ed

end
end MultiplicationBudget.ABCCommon
