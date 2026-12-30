import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

namespace TiltChoice
open Matrix Finset
noncomputable section

variable {I : Type*} [Fintype I] {Q : Matrix I I ℝ} {x y : I → ℝ}

def cost (Q : Matrix I I ℝ) (x : I → ℝ) := x ⬝ᵥ Q *ᵥ x

def Around (Q : Matrix I I ℝ) (x : I → ℝ) : Prop :=
  ∀ y : I → ℝ, ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, |t| < d → 0 ≤ cost Q (x + t • y)

theorem polarize (Q : Matrix I I ℝ) (x y : I → ℝ) (t : ℝ) :
    cost Q (x + t • y) = cost Q x + t * (x ⬝ᵥ Q *ᵥ y + y ⬝ᵥ Q *ᵥ x) + t^2 * cost Q y := by
  unfold cost
  simp only [Matrix.mulVec_add,Matrix.mulVec_smul,add_dotProduct,dotProduct_add,
    smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

theorem local_coeff {b c d : ℝ} (hd : 0 < d)
    (h : ∀ t : ℝ, |t| < d → 0 ≤ t*b + t^2*c) : b = 0 ∧ 0 ≤ c := by
  have hline (t : ℝ) (ht : 0 < t) (hdt : t < d) : -t*c ≤ b ∧ b ≤ t*c := by
    have ha := h t (by rwa [abs_of_pos ht])
    have hb := h (-t) (by rwa [abs_neg,abs_of_pos ht])
    constructor
    · apply le_of_mul_le_mul_left _ ht
      nlinarith only [ha]
    · apply le_of_mul_le_mul_left _ ht
      nlinarith only [hb]
  obtain ⟨ha,hb⟩ := hline (d/2) (by linarith) (by linarith)
  have hc : 0 ≤ c := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < d/2 by linarith)
    nlinarith only [ha,hb]
  refine ⟨?_,hc⟩
  have small (ε : ℝ) (he : 0 < ε) : -ε ≤ b ∧ b ≤ ε := by
    let t := min (d/2) (ε/(c+1))
    have ht : 0 < t := by unfold t; positivity
    have hm := hline t ht ((min_le_left _ _).trans_lt (by linarith))
    have he' : t*(c+1) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    constructor <;> linarith
  have hb1 : b ≤ 0 := le_of_forall_pos_le_add fun ε he => by simpa using (small ε he).2
  have hb2 : 0 ≤ b := le_of_forall_pos_le_add fun ε he => by linarith [(small ε he).1]
  exact le_antisymm hb1 hb2

theorem all_lines (ha : Around Q x) (hx : cost Q x = 0) (y : I → ℝ) :
    x ⬝ᵥ Q *ᵥ y + y ⬝ᵥ Q *ᵥ x = 0 ∧ 0 ≤ cost Q y := by
  obtain ⟨d,hd,h⟩ := ha y
  apply local_coeff hd
  intro t ht
  simpa only [polarize,hx,zero_add] using h t ht

end
end TiltChoice
