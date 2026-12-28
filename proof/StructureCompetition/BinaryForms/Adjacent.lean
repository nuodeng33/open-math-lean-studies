module

public import StructureCompetition.BinaryForms.Normalize

/-! Strict log-concavity of the binomial coefficients gives a local quadratic estimate. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

variable {d i : ℕ}

theorem choose_strict (hi : i+2≤d) :
    (d.choose i:ℝ) * (d.choose (i+2):ℝ) < (d.choose (i+1):ℝ)^2 := by
  have hp := Nat.choose_pos (show i+1≤d by omega)
  have h : d.choose i*d.choose (i+2) < d.choose (i+1)^2 := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le ((d-i)*(i+2)))
    calc
      _ = (d.choose i*(d-i))*(d.choose (i+2)*(i+2)) := by ring
      _ = d.choose (i+1)^2*((i+1)*(d-(i+1))) := by
        rw [←Nat.choose_succ_right_eq d i,Nat.choose_succ_right_eq d (i+1)]
        ring
      _ < _ := by
        apply Nat.mul_lt_mul_of_pos_left _ (pow_pos hp _)
        exact (Nat.mul_le_mul_left _ (show d-(i+1)≤d-i by omega)).trans_lt
          ((Nat.mul_lt_mul_of_pos_right (show i+1 < i+2 by omega) (show 0<d-i by omega)).trans_eq
            (Nat.mul_comm _ _))
  exact_mod_cast h

theorem adjacent_gap {a b c x y : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (h : a*c<b^2) (hx : x≠0) : 2*(y*x/b)<x^2/a+y^2/c := by
  have hp := div_pos (mul_pos (sq_pos_of_ne_zero hx) (sub_pos.mpr h))
    (show 0<a*b^2 by positivity)
  have hn : 0≤ (b*y-c*x)^2/(c*b^2) := by positivity
  apply sub_pos.mp
  calc
    _ < x^2*(b^2-a*c)/(a*b^2)+(b*y-c*x)^2/(c*b^2) := add_pos_of_pos_of_nonneg hp hn
    _ = _ := by field_simp;ring

def slot (d : ℕ) (P : ℝ[X]) (i : ℕ) := P.coeff i^2/(d.choose i:ℝ)

theorem slot_nonneg (d : ℕ) (P : ℝ[X]) (i : ℕ) : 0≤slot d P i :=
  div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

theorem slot_sum (d : ℕ) (P : ℝ[X]) : ∑ i ∈ Finset.range (d+1), slot d P i = energy d P :=
  (energy_eq d P).symm

theorem shifted_slot (d : ℕ) (P : ℝ[X]) :
    ∑ i ∈ Finset.range d, (slot d P i + slot d P (i+2)) ≤ 2*energy d P := by
  have h₁ : ∑ i ∈ Finset.range d, slot d P i ≤ energy d P := by
    rw [←slot_sum,Finset.sum_range_succ]
    exact le_add_of_nonneg_right (slot_nonneg _ _ _)
  have h₂ : ∑ i ∈ Finset.range d, slot d P (i+2) ≤ energy d P := by
    have h : ∑ i ∈ Finset.range (d+2), slot d P i = energy d P := by
      rw [Finset.sum_range_succ,slot_sum]
      simp [slot]
    rw [Finset.sum_range_succ',Finset.sum_range_succ'] at h
    linarith only [h,slot_nonneg d P 0,slot_nonneg d P 1]
  rw [Finset.sum_add_distrib]
  linarith only [h₁,h₂]

end
end StructureCompetition.BinaryForms
