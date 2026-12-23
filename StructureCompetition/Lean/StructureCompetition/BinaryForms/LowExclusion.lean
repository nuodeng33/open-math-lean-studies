module

public import StructureCompetition.BinaryForms.RadialLower

/-! Exclude the central dominant modes by comparing upper and lower radial difference bounds. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d k : ℕ} {P : ℝ[X]} {A : ℕ → ℂ} {S : Finset ℝ} {b : ℝ}

theorem CriticalFrame.heavy (h : CriticalFrame d P b S) (hd : 10^6≤d) (hb : Balanced d P)
    (hc : d<2*(contacts d P).ncard) :
    26*d/100000<log (π*d*energy d P/2) := by
  by_contra! hl
  obtain ⟨t,ht⟩ := h.large_derivative hc
  have hm : 280*(outsideAngles S t (π/8)).toList.length<d := by
    rw [Finset.length_toList]
    exact h.concentrated hb ht hl
  have he := radial_lower hd hm (t+π/4)
  exact (not_lt_of_ge (h.radial_upper hb ht hl hc)) (he.trans_le (le_abs_self _))

theorem Dominant.low_excluded (g : Dominant d A k) (ha : FourierData d P A)
    (h : CriticalFrame d P b S) (hd : 10^6≤d) (hb : Balanced d P)
    (hc : d<2*(contacts d P).ncard) : 1/48<relativeMode d k := by
  by_contra! hl
  exact (not_lt_of_ge (g.low_energy ha hd hb hl)) (h.heavy hd hb hc)

end
end StructureCompetition.BinaryForms
