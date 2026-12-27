import FirstPeakOcticMidPrimaryProject10
import FirstPeakOcticMidRefinedProject8

/-! Transfer the whole original equation system to the first and second homogeneous orders. Only the two high quotient rows require an integral rescaled x. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
noncomputable section
set_option maxHeartbeats 16500000
set_option maxRecDepth 62000

open Residual.Paired
variable {K Γ : Type} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {x : ℕ → K} {d : Gauge K} {F : Frame Γ} {δ : K}

theorem SourceData.mul54 (h : SourceData v x) {z : K} (u : v z<1) : v (54*z)<1 := by
  have e : v 54≤1 := by simpa using h.rational 54
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le e).trans_lt u

namespace Primary
def lowOrder (i : Fin 14) := i.val=0 ∨ (4 ≤ i.val ∧ i.val≤10)
def highOrder (i : Fin 14) := i.val=1 ∨ i.val=2

structure Applied (v : Valuation K Γ) (x : ℕ → K) (d : Gauge K) : Prop where
  lower : ∀ i : Fin 14, lowOrder i → v (eval (point d x) i.val)<1
  upper : v (d.m*x 5)≤1 → ∀ i : Fin 14, highOrder i → v (eval (point d x) i.val)<1

theorem apply_orders (h : SourceData v x) (g : d.Valid x)
    (z : FitExcept F v x primary) (m : F.m=v d.m)
    (c : ∀ i : Fin 14, lowOrder i ∨ highOrder i → v (mass d i.val)≤F.cost (primaryScale i.val)) :
    Applied v x d := by
  constructor
  · intro i hi
    have t := c i (.inl hi)
    fin_cases i
    · change v (eval (point d x) 0)<1
      rw [←project0 g]
      exact h.mul54 (check0.low h t omit5d0 omit7d0 z)
    · norm_num [lowOrder] at hi
    · norm_num [lowOrder] at hi
    · norm_num [lowOrder] at hi
    · change v (eval (point d x) 4)<1
      rw [←project4 g]
      exact h.mul54 (check4.low h t omit5d4 omit7d4 z)
    · change v (eval (point d x) 5)<1
      rw [←project5 g]
      exact h.mul54 (check5.low h t omit5d5 omit7d5 z)
    · change v (eval (point d x) 6)<1
      rw [←project6 g]
      exact h.mul54 (check6.low h t omit5d6 omit7d6 z)
    · change v (eval (point d x) 7)<1
      rw [←project7 g]
      exact h.mul54 (check7.low h t omit5d7 omit7d7 z)
    · change v (eval (point d x) 8)<1
      rw [←project8 g]
      exact h.mul54 (check8.low h t omit5d8 omit7d8 z)
    · change v (eval (point d x) 9)<1
      rw [←project9 g]
      exact h.mul54 (check9.low h t omit5d9 omit7d9 z)
    · change v (eval (point d x) 10)<1
      rw [←project10 g]
      exact h.mul54 (check10.low h t omit5d10 omit7d10 z)
    · norm_num [lowOrder] at hi
    · norm_num [lowOrder] at hi
    · norm_num [lowOrder] at hi
  intro u i hi
  have b : v (x 5)≤F.cost (primary.letters 5) := by
    norm_num [Frame.cost,primary,primaryLetters,m]
    rw [map_mul] at u
    rw [inv_eq_one_div,le_div_iff₀ (v.pos_iff.mpr g.hm),mul_comm]
    exact u
  have t := c i (.inr hi)
  rcases hi with j|j
  · rw [j] at t ⊢
    rw [←project1 g]
    exact h.mul54 (check1.free h t omit7d1 z b)
  rw [j] at t ⊢
  rw [←project2 g]
  exact h.mul54 (check2.free h t omit7d2 z b)

#print axioms apply_orders
end Primary

namespace Refined
def selected (i : Fin 14) : Prop := i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=7 ∨
  i.val=8 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13

theorem apply_orders (h : SourceData v x) (g : d.Valid x) (nz : δ≠0) (q : d.q=1)
    (z : Criterion.Fits F v x refined)
    (c : ∀ i : Fin 14, selected i → v (refineMass d δ i.val)≤F.cost (refinedScale i.val))
    (i : Fin 14) (hi : selected i) :
    v (eval (bend (point d x) d.m δ) i.val)<1 := by
  have t := c i hi
  fin_cases i
  · norm_num [selected] at hi
  · norm_num [selected] at hi
  · norm_num [selected] at hi
  · change v (eval (bend (point d x) d.m δ) 3)<1
    rw [←project3 g nz q]
    exact h.mul54 (check3.error h t z rfl)
  · change v (eval (bend (point d x) d.m δ) 4)<1
    rw [←project4 g nz q]
    exact h.mul54 (check4.error h t z rfl)
  · change v (eval (bend (point d x) d.m δ) 5)<1
    rw [←project5 g nz q]
    exact h.mul54 (check5.error h t z rfl)
  · norm_num [selected] at hi
  · change v (eval (bend (point d x) d.m δ) 7)<1
    rw [←project7 g nz q]
    exact h.mul54 (check7.error h t z rfl)
  · change v (eval (bend (point d x) d.m δ) 8)<1
    rw [←project8 g nz q]
    exact h.mul54 (check8.error h t z rfl)
  · norm_num [selected] at hi
  · norm_num [selected] at hi
  · change v (eval (bend (point d x) d.m δ) 11)<1
    rw [←project11 g nz q]
    exact h.mul54 (check11.error h t z rfl)
  · change v (eval (bend (point d x) d.m δ) 12)<1
    rw [←project12 g nz q]
    exact h.mul54 (check12.error h t z rfl)
  · change v (eval (bend (point d x) d.m δ) 13)<1
    rw [←project13 g nz q]
    exact h.mul54 (check13.error h t z rfl)

#print axioms apply_orders
end Refined
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
