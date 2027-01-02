module

public import LogRank.ThermoShift
public import LogRank.ThermoError

/-! One and two undamped operator compositions between arbitrary heat levels. -/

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

theorem Run.fire_between (x : Run M w ρ κ g d m r ε)
    {s t : ℝ} (hs : Valid (warm t g σ)) (hst : s < t)
    (hw : ∀ i, Within (d-1) (H i)) :
    sqMean d (heat s g (fire M d w (nozzle r σ) σ H)) ≤
      2^12 * (1 + (t-s)⁻¹) * ∑ i, (κ i)⁻¹ * sqMean d (heat t g (H i)) := by
  have he := x.fire_cool hs (sub_pos.mpr hst) (fun i => within_heat t g (hw i))
  rw [← heat_fire M d w σ g r t hw,heat_add,show -(t-s)+t=s by ring] at he
  exact he

theorem Run.twice_between (x : Run M w ρ κ g d m r ε)
    {s t u : ℝ} (ht : Valid (warm t g σ)) (hu : Valid (warm u g σ))
    (hd : 2 ≤ d) (hst : s < t) (htu : t < u) {H : I → I → FieldOf I}
    (hw : ∀ i j, Within (d-2) (H i j)) :
    sqMean d (heat s g (fire M d w (nozzle r σ) σ
        (fun i => fire M d w (nozzle r σ) σ (H i)))) ≤
      (2^12 * (1 + (t-s)⁻¹)) * (2^12 * (1 + (u-t)⁻¹)) *
        ∑ i, (κ i)⁻¹ * ∑ j, (κ j)⁻¹ * sqMean d (heat u g (H i j)) := by
  have hx (i) : Within (d-1) (fire M d w (nozzle r σ) σ (H i)) :=
    (within_fire M d w σ r (hw i)).mono (by omega)
  refine (x.fire_between ht hst hx).trans ?_
  rw [mul_assoc (2^12 * (1 + (t-s)⁻¹)) (2^12 * (1 + (u-t)⁻¹))]
  have hp := sub_pos.mpr hst
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (x.fire_between hu htu (fun j => (hw i j).mono (by omega))) (inv_pos.mpr (x.pos i)).le

end LogRank.Thermo
