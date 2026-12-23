module

public import StructureCompetition.BinaryForms.ModeShare

/-! Choose a largest summand of the normalized energy and control its frequency weight on both sides. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d k : ℕ} {P : ℝ[X]} {A : ℕ → ℂ}

structure Dominant (d : ℕ) (A : ℕ → ℂ) (k : ℕ) : Prop where
  member : k∈Finset.range (d/2+1)
  order : ∀ j∈Finset.range (d/2+1), share d A j≤share d A k

theorem dominant_exists (d : ℕ) (A : ℕ → ℂ) : ∃ k, Dominant d A k := by
  obtain ⟨k,hk,he⟩ := Finset.exists_max_image (Finset.range (d/2+1))
    (share d A) ⟨0,Finset.mem_range.mpr (by omega)⟩
  exact ⟨k,hk,he⟩

theorem Dominant.half (h : Dominant d A k) : 2*k≤d := by
  have ht := Finset.mem_range.mp h.member
  omega

theorem Dominant.share_lower (g : Dominant d A k) (h : FourierData d P A) (hd : 0<d) :
    relativeEnergy d P/(d+1)≤share d A k := by
  have hh := Finset.sum_le_sum g.order
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range] at hh
  rw [relativeEnergy,h.energy_formula hd,div_le_iff₀ (by positivity),mul_comm]
  exact hh.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show d/2+1≤d+1 by omega))
    (div_nonneg (power_nonnegative ..) (Nat.cast_nonneg _)))

theorem Dominant.amplitude_lower (g : Dominant d A k) (h : FourierData d P A) (hd : 0<d)
    (hb : Balanced d P) : 1/((d:ℝ)+1)≤realAmplitude d A k := by
  have hk : k≤d := by have := g.half;omega
  have hh := (g.share_lower h hd).trans (h.share_le hd hb hk)
  exact (mul_le_mul_iff_right₀ (relative_positive hb)).mp (by rw [←mul_div_assoc,mul_one];exact hh)

theorem Dominant.weight_window (g : Dominant d A k) (h : FourierData d P A) (hd : 0<d)
    (hb : Balanced d P) :
    1/((d:ℝ)+1)≤relativeEnergy d P*d.choose k ∧
      relativeEnergy d P*d.choose k≤2*(d+1:ℝ) := by
  have hk : k≤d := by have := g.half;omega
  refine ⟨(g.amplitude_lower h hd hb).trans (h.raw_le hd hb hk),?_⟩
  have hh := g.share_lower h hd
  have hp : (0:ℝ)<d.choose k := Nat.cast_pos.mpr (Nat.choose_pos hk)
  rw [share,div_le_div_iff₀ (by positivity) hp] at hh
  have hf := (supporting_iff.mpr hb).2.1.le
  exact hh.trans (mul_le_mul_of_nonneg_right (h.power_bound hd hf g.member) (by positivity))

end
end StructureCompetition.BinaryForms
