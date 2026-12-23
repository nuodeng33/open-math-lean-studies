module

public import StructureCompetition.PrefixFamilies.Twelve
public import StructureCompetition.PrefixFamilies.Square

/-! PREFIX-CONTACT §§2–3. Exact evaluation at degrees 10–12 and elimination in both directions. -/
@[expose] public section
namespace StructureCompetition.PrefixFamilies
open Polynomial PencilSelection
open scoped Polynomial
noncomputable section

variable {θ : Parameters} {Y : ℝ[X]}

theorem exact_monic (θ : Parameters) (lo : 10 ≤ Y.natDegree) (hi : Y.natDegree ≤ 12)
    (mon : Y.Monic) : runs θ 1 Y := by
  rcases (show Y.natDegree = 10 ∨ Y.natDegree = 11 ∨ Y.natDegree = 12 by omega) with h|h|h
  · exact exact_ten θ h mon
  · exact exact_eleven θ h mon
  exact exact_twelve θ h mon

theorem exact_one (θ : Parameters) (lo : 10 ≤ Y.natDegree) (hi : Y.natDegree ≤ 12) :
    runs θ 1 Y := by
  have nz : Y ≠ 0 := by intro eq;rw [eq,natDegree_zero] at lo;omega
  obtain ⟨hm,hd⟩ := monicAt_row (p := Y) rfl (by omega)
  obtain ⟨U,p,h⟩ := exact_monic θ (lo.trans_eq hd.symm) (hd.le.trans hi) hm
  have prod := mul_C_mem Y.leadingCoeff h
  rw [monicAt,coeff_natDegree,←mul_assoc,←map_mul,
    mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr nz),map_one,one_mul] at prod
  exact ⟨U,p,prod⟩

theorem elimination (θ : Parameters) (high : 18 < Y.natDegree) (mon : Y.Monic) :
    runs θ 2 Y ↔ ∃ M N, squareData θ Y M N := by
  constructor
  · intro h
    obtain ⟨M,N,d,_⟩ := h.square high mon
    exact ⟨M,N,d⟩
  rintro ⟨M,N,d⟩
  exact d.runs_two (exact_monic θ d.2.1 d.2.2.1 d.1)

theorem menu_elimination (Θ : Set Parameters) (high : 18 < Y.natDegree) (mon : Y.Monic) :
    attainable Θ 2 Y ↔ ∃ θ ∈ Θ, ∃ M N, squareData θ Y M N := by
  simp only [attainable,elimination _ high mon]

end
end StructureCompetition.PrefixFamilies
