import WindowCore
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical
noncomputable section
namespace OrderWindow

variable {K : Type*} [NormedField K]

def mass (s : Finset K) (w : K → K) (n : ℕ) := ∑ x ∈ s, w x * x^n
def price (s : Finset K) : ℝ := ∏ x ∈ s, (1 + ‖x⁻¹‖)

/-- Eliminate one of the modes by one shifted difference. -/
theorem eliminate (s : Finset K) (w : K → K) {a : K} (ha : a ∉ s) (hz : a ≠ 0)
    (j : ℕ) :
    mass s (fun x => w x * (1 - a⁻¹*x)) j =
        mass (insert a s) w j - a⁻¹ * mass (insert a s) w (j+1) := by
  unfold mass
  rw [Finset.sum_insert ha,Finset.sum_insert ha,mul_add,
      show a⁻¹ * (w a * a ^ (j+1)) = w a * a^j by
        rw [pow_succ]
        calc
          _ = a⁻¹ * a * (w a * a^j) := by ring
          _ = _ := by rw [inv_mul_cancel₀ hz,one_mul],
      add_sub_add_left_eq_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [pow_succ]
  ring

/-- The stability price depends on the distance to zero; there is no spectral-gap
    denominator between two distinct modes in this one-step estimate. -/
theorem quantitative (s : Finset K) (h0 : (0 : K) ∉ s)
    (w : K → K) (n : ℕ) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ j < s.card, ‖mass s w (n+1+j)‖ ≤ B) :
    ‖mass s w n‖ ≤ (price s - 1)*B := by
  induction s using Finset.induction_on generalizing B w with
  | empty => simp [price,mass]
  | @insert a s ha ih =>
    have hz : a ≠ 0 := fun e => h0 (e ▸ Finset.mem_insert_self _ _)
    have hs : (0:K) ∉ s := fun h' => h0 (Finset.mem_insert_of_mem h')
    have step : ∀ j < s.card, ‖mass s (fun x => w x * (1-a⁻¹*x)) (n+1+j)‖ ≤
        (1+‖a⁻¹‖)*B := by
      intro j hj
      rw [eliminate _ _ ha hz, add_assoc (n+1) j 1]
      have hd := Finset.card_insert_of_notMem ha
      apply (norm_sub_le _ _).trans
      rw [norm_mul,add_mul,one_mul]
      exact add_le_add (h j (by omega)) (mul_le_mul_of_nonneg_left
         (h (j+1) (by omega)) (norm_nonneg _))
    have hh := ih hs (fun x => w x * (1-a⁻¹*x)) (by positivity) step
    rw [eliminate _ _ ha hz] at hh
    have h1 : ‖mass (insert a s) w (n+1)‖ ≤ B :=
      h 0 (by rw [Finset.card_insert_of_notMem ha];omega)
    have he := mul_le_mul_of_nonneg_left h1 (norm_nonneg a⁻¹)
    rw [← norm_mul] at he
    have he' := add_le_add hh he
    have hh' := (norm_add_le _ _).trans he'
    rw [sub_add_cancel] at hh'
    refine hh'.trans_eq ?_
    rw [show price (insert a s) = (1+‖a⁻¹‖)*price s by
      simp only [price,Finset.prod_insert ha]]
    ring

end OrderWindow
end
