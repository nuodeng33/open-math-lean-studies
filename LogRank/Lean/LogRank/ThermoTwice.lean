module

public import LogRank.ThermoCold

/-! Successive applications with one heat interval after each word series. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Thermo

open Real Finset Square Square.Fast Square.Fast.Brook
open scoped Classical
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V]
    {d h m : ℕ} {C : ℝ} {q : FieldOf I}
variable {M : Matrix I (I × I) ℝ} {w ρ κ g σ b : I → ℝ}
    {r ε a : ℝ} {Q : FieldOf I} {H : I → FieldOf I}
open Celsius

theorem Run.fire_twice (x : Run M w ρ κ g d m r ε)
    (hs : Valid σ) {τ : I → ℝ} (ht : Valid τ)
    (hd : 2 ≤ d) (ha : 0 < a) {H : I → I → FieldOf I}
    (hw : ∀ i j, Within (d-2) (H i j)) :
    sqMean d (Celsius.heat (-a) g (fire M d w (nozzle r σ) σ
        (fun i => Celsius.heat (-a) g (fire M d w (nozzle r τ) τ (H i))))) ≤
      (2^12 * (1 + a⁻¹))^2 * ∑ i, (κ i)⁻¹ * ∑ j, (κ j)⁻¹ * sqMean d (H i j) := by
  let X (i : I) := heat (-a) g (fire M d w (nozzle r τ) τ (H i))
  have hx (i) : Within (d-1) (X i) :=
    within_heat _ _ ((within_fire M d w τ r (hw i)).mono (by omega))
  refine (x.fire_cool hs ha hx).trans ?_
  rw [sq,mul_assoc (2^12 * (1 + a⁻¹)) (2^12 * (1 + a⁻¹))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (x.fire_cool ht ha (fun j => (hw i j).mono (by omega))) (inv_pos.mpr (x.pos i)).le

end LogRank.Thermo
