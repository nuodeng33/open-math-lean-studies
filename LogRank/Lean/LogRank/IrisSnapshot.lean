module

public import LogRank.IrisClock

/-! At each chosen time, the genuine selected residual bounds the corresponding marked field. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Iris

open Finset Matrix Jet Compression Moment Square Square.Fast Brook
open scoped Classical
open Real
variable {Z L H : Type} [Fintype Z] [Fintype L] [Fintype H]
    {d N j : ℕ} {u g : Coef Z d}
    {A : Matrix (Key Z d) L ℝ} {B : Matrix (Key Z d) H ℝ}
    {P Q₀ : Op Z d} {α r κ₀ κ₁ ε δ s : ℝ}
variable {X : Type} [Fintype X] {τ : X → ℝ} {old F : X → Op Z d}
    {n N₀ : ℕ} {z : Fin n → Mica.Ray u N₀ j} {a D ξ t : ℝ}

open Mica

def tail (N : ℕ) (t : ℝ) := 8 * exp (-4 * (bandTime (N+1) - t))

theorem clock_covered (A : Matrix (Key Z d) L ℝ) (B : Matrix (Key Z d) H ℝ)
    (h₀ : 0 < κ₀) (h₁ : 0 < κ₁) (ht : t ≤ bandTime (N+1)) (hts : t ≤ s)
    (i : Axis Z d) :
    weights N (schedule A B κ₀ κ₁ N) t i ^ 2 ≤
      5*Sum.elim (AxisFlow.j A 1 κ₀ s) (AxisFlow.j B 2 κ₁ s) i + tail N t / 2 := by
  rw [tail,show ∀ y : ℝ, 8*y/2 = 4*y from fun y => by ring]
  rcases i with i|i
  · exact AxisFlow.W_sq_le A (Or.inl rfl) h₀ ht hts i
  exact AxisFlow.W_sq_le B (Or.inr rfl) h₁ ht hts i

theorem selected_clock (h : Selected u g P α ε N₀ j ξ D τ old F z a)
    (ho : Fixed old) (i : X) (hD : 0 < D)
    (hA : Shrink A (AxisFlow.ridge 1 κ₀ s) (old i))
    (hB : Shrink B (AxisFlow.ridge 2 κ₁ s) (F i))
    (h₀ : 0 < κ₀) (h₁ : 0 < κ₁) (ht : t ≤ bandTime (N+1)) (hts : t ≤ s)
    (he : tail N t ≤ 1) (ha : 1 ≤ α) (hf : en (dilate ((d:ℝ)*α) g) ≤ 1)
    (x : Coef Z d) (hx : en x ≤ 1) (hfix : Arc.G u N₀ j *ᵥ x = x) :
    let l := schedule A B κ₀ κ₁ N
    let R := √(d:ℝ)*α
    R^2 * sqMean d (slot g R (AxisFlow.axes A) (AxisFlow.axes B)
        (weights N l t) (tones l t) (x - F i *ᵥ x)) ≤
      2^(15*d) * (5^d * (4 * budget X d ξ * τ i *
        Mica.score d ξ (physicalPacket R g) (old i + F i) / D) +
        d*tail N t * (d * (2*5+1)^d * exp (2*(d:ℝ)))) := by
  intro l R
  exact selected_axes h ho i hD hf (AxisFlow.axes_right_of A) (AxisFlow.axes_left_of A)
    (AxisFlow.axes_right_of B) (AxisFlow.axes_left_of B) (weights_ok l ht) (tones_ok l t)
    ha (by norm_num : (1:ℝ) ≤ 5) (by unfold tail; positivity) he
    (AxisFlow.shrink_diagonal hA) (AxisFlow.shrink_diagonal hB)
    (clock_covered A B h₀ h₁ ht hts) x hx hfix rfl

end LogRank.Iris
