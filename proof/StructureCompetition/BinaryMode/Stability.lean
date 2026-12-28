module

public import StructureCompetition.BinaryMode.OddClamp

/-! Uniform stability at the minimizing set in ordinary and odd square formats. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {n m : ℕ}

theorem odd_stability {T : Tensor n n} (ho : Odd n) (hs : spectral T=1) :
    ∃ U : Tensor n n, spectral U=1 ∧ GlobalMinimum U ∧
      frobenius (T-U)^2 ≤ 9*(2*(n:ℝ)-1-energy T) := by
  obtain ⟨k,D,hw⟩ := whole_of_spectral ho.pos hs
  obtain ⟨d,hd⟩ := ho
  obtain ⟨P⟩ := select_planes (cross_alt hw) (cross_contraction hw) (show 2*d≤n by omega)
  obtain ⟨U,z,hz,hu,he⟩ := P.odd_clamp hw hd
  have h := defect_global (show Odd n from ⟨d,hd⟩) hz hu
  refine ⟨U,h.1,h.2,?_⟩
  rw [frobenius_sq]
  linarith only [he,defect_energy hz hu,whole_energy hw]

/-- A slightly stronger odd-square constant than (7), with no cardinality loss on ties. -/
theorem stability_nine {T : Tensor m n} (hn : 0<n) (hm : n≤m) (hs : spectral T=1) :
    ∃ U : Tensor m n, spectral U=1 ∧ GlobalMinimum U ∧
      frobenius (T-U)^2 ≤ (if m=n ∧ Odd n then (9:ℝ) else 5)*(capacity m n-energy T) := by
  by_cases he : m=n ∧ Odd n
  · rw [capacity,ite_eq_left he,ite_eq_left he]
    obtain ⟨rfl,h⟩ := he
    exact odd_stability h hs
  rw [capacity,ite_eq_right he,ite_eq_right he]
  exact ordinary_stability hn hm he hs

/-- The constants of (7). The input and the comparison minimizer both have spectral norm one. -/
theorem stability {T : Tensor m n} (hn : 0<n) (hm : n≤m) (hs : spectral T=1) :
    ∃ U : Tensor m n, spectral U=1 ∧ GlobalMinimum U ∧
      frobenius (T-U)^2 ≤ (if m=n ∧ Odd n then (24:ℝ) else 5)*(capacity m n-energy T) := by
  obtain ⟨U,hu,hg,he⟩ := stability_nine hn hm hs
  have h := energy_capacity T
  rw [hs,one_pow,mul_one] at h
  refine ⟨U,hu,hg,he.trans (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr h))⟩
  split <;> norm_num

end
end StructureCompetition.BinaryMode
