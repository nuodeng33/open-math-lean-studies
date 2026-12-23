module

public import StructureCompetition.BinaryForms.VerticalWindow

/-! The derivative is uniformly exponentially small throughout the central angular interval. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d m : ℕ} {P : ℝ[X]} {S : Finset ℝ} {b t x : ℝ}

theorem LightEnergy.decay (h : LightEnergy d P) (hd : 0<d) (hb : Balanced d P)
    (hm : 280*m<d) :
    d*BinaryForms.energy d P*(93/100:ℝ)^(d-m)≤exp (-69*d/1000) := by
  have hp := zero_lt_one.trans_le hb.energy_one
  have hn : 280*(m:ℝ)<d := by exact_mod_cast hm
  have hl : log (93/100)≤ -7/100 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<93/100)]
  rw [←Real.log_le_iff_le_exp (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow]
  have hv := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (d-m) : 0≤((d-m:ℕ):ℝ))
  rw [Nat.cast_sub (by omega : m≤d)] at hv ⊢
  linarith only [hn,h.energy hd hb,hv,Nat.cast_nonneg m (α := ℝ)]

theorem interval_product (S : Finset ℝ) (hx : x∈verticalWindow t) :
    ∏ s∈S, |sin (x-s)|≤(93/100:ℝ)^(S.card-(outsideAngles S t (π/8)).card) := by
  have hh := Finset.prod_le_prod₀ (s := S) (f := fun s => |sin (x-s)|)
    (g := fun s => if π/8≤centerDist t s then 1 else 93/100) (fun _ _ => abs_nonneg _)
    (fun s _ => by
      split
      · exact abs_sin_le_one _
      rename_i h
      exact vertical_sine (not_le.mp h) hx)
  rw [Finset.prod_ite,Finset.prod_const,one_pow,one_mul,Finset.prod_const] at hh
  have hc := Finset.card_filter_add_card_filter_not (s := S) (fun s => π/8≤centerDist t s)
  rw [outsideAngles,←hc,Nat.add_sub_cancel_left]
  exact hh

theorem CriticalFrame.window_derivative (h : CriticalFrame d P b S) (hb : Balanced d P)
    (ht : 2/π≤|traceForm d (rotor d P) t|) (hl : LightEnergy d P) (hx : x∈verticalWindow t) :
    |traceForm d (rotor d P) x|≤exp (-69*d/1000) := by
  have hd : 0<d := h.size ▸ Finset.card_pos.mpr ⟨_,h.end_mem⟩
  have hh := interval_product S hx
  rw [h.size] at hh
  exact (h.product_energy hb x).trans
    ((mul_le_mul_of_nonneg_left hh (mul_nonneg (Nat.cast_nonneg _) (energy_nonneg _ _))).trans
      (hl.decay hd hb (h.concentrated hb ht hl)))

end
end StructureCompetition.BinaryForms
