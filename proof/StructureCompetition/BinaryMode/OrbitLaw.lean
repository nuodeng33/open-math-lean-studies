module

public import StructureCompetition.BinaryMode.Orbit

/-! Converse orbit characterization and exact contact sets on the odd model. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {n d : ℕ} {T U : Tensor n n}

theorem orbit_energy (h : SameOrbit T U) : energy U = energy T := by
  obtain ⟨D,E,F,eq⟩ := h
  rw [energy_products U ((standard 2).map D) ((standard n).map E),
    energy_products T (standard 2) (standard n)]
  simp only [OrthonormalBasis.map_apply,eq,LinearIsometryEquiv.norm_map]

theorem orbit_spectral (hn : 0<n) (h : SameOrbit T U) : spectral U = spectral T := by
  obtain ⟨D,E,F,eq⟩ := h
  apply le_antisymm
  · apply (spectral_le_iff hn _ _).mpr
    intro x hx y hy
    have h₁ : ‖D.symm x‖=1 := (D.symm.norm_map _).trans hx
    have h₂ : ‖E.symm y‖=1 := (E.symm.norm_map _).trans hy
    have he := eq (D.symm x) (E.symm y)
    rw [LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply] at he
    rw [he,F.norm_map]
    exact test_le T h₁ h₂
  apply (spectral_le_iff hn _ _).mpr
  intro x hx y hy
  rw [← F.norm_map,←eq]
  exact test_le U ((D.norm_map _).trans hx) ((E.norm_map _).trans hy)

theorem orbit_local (hn : 0<n) (h : SameOrbit T U) (hu : LocalMinimum U) :
    LocalMinimum T := by
  have ht : T≠0 := by
    intro ht
    have hs := orbit_energy h
    rw [(energy_zero_iff T).mpr ht] at hs
    exact hu.1 ((energy_zero_iff U).mp hs)
  rw [local_iff_value hn le_rfl ht,ratio_sq,←orbit_energy h,←orbit_spectral hn h,
    ←ratio_sq]
  exact (local_iff_value hn le_rfl hu.1).mp hu

theorem odd_orbit_iff (h : n=2*d+1) (ht : spectral T=1) :
    LocalMinimum T ↔ SameOrbit T (oddTensor h) :=
  ⟨odd_representative h ht,fun ho => orbit_local (by omega) ho (oddTensor_local h)⟩

theorem model_contacts (h : n=2*d+1) {x : Vec 2} {y : Vec n} (hx : ‖x‖=1) (hy : ‖y‖=1) :
    Contact (oddTensor h) x y ↔ x 1=0 ∨ ⟪axis h,y⟫=0 := by
  have he := oddTensor_sq h x y
  rw [hx,hy,one_pow,mul_one] at he
  constructor
  · intro hc
    rw [hc.2.2,oddTensor_spectral,one_pow] at he
    exact mul_eq_zero.mp (sq_eq_zero_iff.mp (show (x 1 * ⟪axis h,y⟫)^2=0 by linarith))
  intro ho
  refine ⟨hx,hy,?_⟩
  rw [oddTensor_spectral]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [he,mul_eq_zero.mpr ho]
  ring

end
end StructureCompetition.BinaryMode
