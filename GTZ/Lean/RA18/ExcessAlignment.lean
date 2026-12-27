module

public import RA18.ExcessMaximum
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Strict concavity after passing to the image aligns every pair detected together. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Excess
open Matrix Finset Filter Topology Universal
open scoped Classical
variable {ι : Type} [Fintype ι] {r : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ}


variable {T : Finset (Finset ι)}

namespace Chart
variable (P : Chart T A w)

theorem average (J : T) (a b : ι → ℝ) :
    4 * P.score J ((1/2 : ℝ) • (a+b)) = 2 * P.score J a + 2 * P.score J b +
      sq (P.B *ᵥ a - P.B *ᵥ b) := by
  have he (x y : ↥T → ℝ) :
      4 * sq ((1/2 : ℝ) • (x+y)) = 2 * sq x + 2 * sq y - sq (x-y) := by
    simp only [sq,mul_sum,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,
      ← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  unfold score
  rw [mulVec_smul,mulVec_add,Pi.smul_apply,smul_eq_mul,Pi.add_apply]
  linarith only [he (P.B *ᵥ a) (P.B *ᵥ b)]

def Aligned : Prop := ∀ (J : T) (i j : ι), P.F J i ≠ 0 → P.F J j ≠ 0 →
  ∀ S : T, P.B S i * P.F J i = P.B S j * P.F J j

theorem aligned (hm : Few T A w) (hc : T.card ≤ Fintype.card ι)
    (hn : P.Unit) : P.Aligned := by
  intro J i j hi hj S
  let a := P.sample J i
  let b := P.sample J j
  have h (k) (hk : P.F J k ≠ 0) : P.score J ((1/2:ℝ) • (a+b)) ≤
      P.score J (P.sample J k) := by
    rw [P.attained hm hc hn J k]
    exact P.highest hm hc hn J hk _
  have hf : sq (P.B *ᵥ a - P.B *ᵥ b) ≤ 0 := by
    have h₁ : P.score J ((1/2:ℝ) • (a+b)) ≤ P.score J a := h i hi
    have h₂ : P.score J ((1/2:ℝ) • (a+b)) ≤ P.score J b := h j hj
    linarith only [P.average J a b,h₁,h₂]
  have he := congrFun (sub_eq_zero.mp ((sq_zero_iff _).mp
    (le_antisymm hf (sq_nonnegative _)))) S
  exact (P.sample_apply J i S).symm.trans (he.trans (P.sample_apply J j S))

end Chart

end RA18.Weight.Excess
