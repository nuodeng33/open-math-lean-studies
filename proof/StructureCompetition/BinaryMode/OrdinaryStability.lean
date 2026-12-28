module

public import StructureCompetition.BinaryMode.KernelFloor

/-! Stability with squared distance at most five times the deficit in all ordinary formats. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {m n k d : ℕ} {T : Tensor m n} {D : Tensor k n}

theorem whole_of_spectral (hn : 0<n) (hs : spectral T=1) :
    ∃ k, ∃ D : Tensor k n, Whole T D := by
  obtain ⟨r,Z,h⟩ := (feasible_iff_completion hn).mp hs.le
  exact ⟨r,Z,fun x y => (h x y).trans (by rw [one_mul])⟩

theorem plane_count (hm : n≤m) (he : ¬(m=n ∧ Odd n)) :
    ∃ d : ℕ, 2*d≤n ∧ 2*n≤2*d+m ∧ (0<d → 2*d+m≤2*n+1) := by
  refine ⟨(2*n-m+1)/2,?_,by omega,by omega⟩
  by_cases h : n=m
  · have ho : ¬Odd n := fun a => he ⟨h.symm,a⟩
    obtain ⟨d,hd⟩ := Nat.not_odd_iff_even.mp ho
    omega
  omega

theorem ordinary_stability (hn : 0<n) (hm : n≤m) (he : ¬(m=n ∧ Odd n))
    (hs : spectral T=1) :
    ∃ U : Tensor m n, spectral U=1 ∧ GlobalMinimum U ∧
      frobenius (T-U)^2 ≤ 5*(2*(n:ℝ)-energy T) := by
  obtain ⟨r,Z,hw⟩ := whole_of_spectral hn hs
  obtain ⟨q,hq,h₁,h₂⟩ := plane_count hm he
  obtain ⟨P⟩ := select_planes (cross_alt hw) (cross_contraction hw) hq
  obtain ⟨U,hu,hb⟩ := P.clamp hw h₁ hn
  have h := orthogonal_spectral hn hu
  refine ⟨U,h,(ordinary_classification hn hm he h).mpr hu,?_⟩
  rw [frobenius_sq]
  linarith only [hb,P.ordinary_cost hw h₂,whole_energy hw]

end
end StructureCompetition.BinaryMode
