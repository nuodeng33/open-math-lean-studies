module

public import StructureCompetition.BinaryForms.LowFrequency

/-! A large derivative at a real angle bounds the number of critical directions outside any specified vertical sector. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {S : Finset ℝ} {a b t x : ℝ}

theorem log_cos_quadratic (hx : x∈Ioo (0:ℝ) (π/2)) : log (cos x)≤ -(x^2/2) := by
  let f (t : ℝ) := log (cos t)+t^2/2
  have hd (t) (ht : t∈Icc 0 x) : HasDerivAt f (t-tan t) t := by
    have hc := cos_positive ht.1 (ht.2.trans_lt hx.2)
    convert ((Real.hasDerivAt_cos t).log hc.ne').add
      (((hasDerivAt_id' t).fun_pow 2).div_const 2) using 1
    norm_num [Real.tan_eq_sin_div_cos]
    ring
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f (fun t => t-tan t) hx.1
    (fun _ h => (hd _ h).continuousAt.continuousWithinAt)
    (fun _ h => hd _ (Ioo_subset_Icc_self h))
  have hh := sub_nonpos.mpr (Real.le_tan ht.1.le (ht.2.trans hx.2))
  rw [he,show f 0=0 by simp [f],sub_zero,sub_zero,div_le_iff₀ hx.1,zero_mul] at hh
  unfold f at hh
  linarith only [hh]

theorem CriticalFrame.product_energy (h : CriticalFrame d P b S)
    (hb : Balanced d P) (t : ℝ) :
    |traceForm d (rotor d P) t| ≤ d*energy d P*∏ x∈S, |sin (t-x)| := by
  have hd : 0<d := h.size ▸ Finset.card_pos.mpr ⟨_,h.end_mem⟩
  rw [h.product,Finset.prod_mul_distrib,Finset.prod_const,h.size,
    show (2:ℝ)^d=2^(d-1)*2 by rw [←pow_succ,Nat.sub_add_cancel hd],←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
  have ht := hb.top_test
  rw [le_div_iff₀ (by positivity)] at ht
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg d : 0≤(d:ℝ))]

def outsideAngles (S : Finset ℝ) (t a : ℝ) := S.filter (fun x => a≤centerDist t x)

theorem outside_product (S : Finset ℝ) (t : ℝ) (ha : a∈Ioo (0:ℝ) (π/2)) :
    ∏ x∈S, |sin (t-x)| ≤ cos a^(outsideAngles S t a).card := by
  have he := Finset.prod_le_prod₀ (s := S) (f := fun x => |sin (t-x)|)
    (g := fun x => if a≤centerDist t x then cos a else 1) (fun _ _ => abs_nonneg _)
    (fun x _ => by
      split
      · rename_i hx
        rw [←neg_sub,Real.sin_neg,abs_neg,centered_sine]
        exact cos_le_cos_of_nonneg_of_le_pi ha.1.le
          ((center_bounds _ _).2.trans (by linarith only [pi_pos])) hx
      exact abs_sin_le_one _)
  rw [←Finset.prod_filter,Finset.prod_const] at he
  exact he

theorem CriticalFrame.expense (h : CriticalFrame d P b S) (hb : Balanced d P)
    (ht : 2/π≤|traceForm d (rotor d P) t|) (ha : a∈Ioo (0:ℝ) (π/2)) :
    (outsideAngles S t a).card*(a^2/2)≤log (π*d*energy d P/2) := by
  have hd : 0<d := h.size ▸ Finset.card_pos.mpr ⟨_,h.end_mem⟩
  have hp := zero_lt_one.trans_le hb.energy_one
  have hc := cos_positive ha.1.le ha.2
  have hv := (ht.trans (h.product_energy hb t)).trans
    (mul_le_mul_of_nonneg_left (outside_product S t ha) (by positivity))
  have hi : 1≤π*d*energy d P/2*cos a^(outsideAngles S t a).card := by
    rw [div_le_iff₀ pi_pos] at hv
    linarith only [hv]
  have hh := Real.log_nonneg hi
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left (log_cos_quadratic ha)
    (Nat.cast_nonneg (outsideAngles S t a).card : (0:ℝ)≤_)]

end
end StructureCompetition.BinaryForms
