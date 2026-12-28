module

public import StructureCompetition.BinaryForms.Existence

/-! Complete local and global classification on the spectral ball and the sharp ratio for every nonzero binary form. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P Q : ℝ[X]}

def Harmonic (d : ℕ) (P : ℝ[X]) := ∃ a, P=wave d a

def RadialPoint (d : ℕ) (P : ℝ[X]) :=
  ∃ n : ℕ, d=2*n ∧ (P=radial n ∨ P= -radial n)

theorem wave_global (hd : 3≤d) (a : ℝ) : GlobalMaximum d (wave d a) := by
  obtain ⟨Q,h⟩ := global_exists d
  obtain ⟨b,rfl⟩ := h.is_wave hd
  refine ⟨wave_form _ _,wave_feasible _ _,fun R hr hf => (h.2.2 R hr hf).trans_eq ?_⟩
  rw [wave_energy (by omega : 0<d),wave_energy (by omega : 0<d)]

theorem global_iff (hd : 3≤d) : GlobalMaximum d P ↔ Harmonic d P := by
  refine ⟨fun h => h.is_wave hd,?_⟩
  rintro ⟨a,rfl⟩
  exact wave_global hd a

theorem radial_class (hd : 3≤d) (h : RadialPoint d P) :
    StrictMaximum d P ∧ ¬GlobalMaximum d P := by
  obtain ⟨n,rfl,hp⟩ := h
  have he := radial_exception (by omega : 2≤n)
  rcases hp with rfl|rfl
  · exact he.1
  exact he.2

theorem local_iff (hd : 3≤d) :
    LocalMaximum d P ↔ Harmonic d P ∨ RadialPoint d P := by
  refine ⟨fun h => ?_,fun h => ?_⟩
  · by_cases hn : Nonconstant d P
    · exact .inl (h.is_wave hn hd)
    exact .inr (constant_maximum h hn)
  exact h.elim (fun hh => ((global_iff hd).mpr hh).localMax)
    (fun hh => (radial_class hd hh).1.localMax)

theorem local_nonglobal_iff (hd : 3≤d) :
    LocalMaximum d P ∧ ¬GlobalMaximum d P ↔ RadialPoint d P := by
  refine ⟨fun h => ((local_iff hd).mp h.1).resolve_left
    (fun hh => h.2 ((global_iff hd).mpr hh)),fun hh => ?_⟩
  exact ⟨(radial_class hd hh).1.localMax,(radial_class hd hh).2⟩

theorem ratio_classification (hd : 3≤d) (hp : Form d P) (hn : P≠0) :
    LocalMinimum d P ↔
      Harmonic d ((spectral d P)⁻¹ • P) ∨ RadialPoint d ((spectral d P)⁻¹ • P) :=
  (normalize_iff hp hn).trans (local_iff hd)

theorem sharp_energy (hd : 3≤d) (hp : Form d P) (hf : Feasible d P) :
    energy d P ≤ 2^(d-1) := by
  rw [←wave_energy (by omega : 0<d) 0]
  exact (wave_global hd 0).2.2 P hp hf

theorem sharp_energy_iff (hd : 3≤d) (hp : Form d P) (hf : Feasible d P) :
    energy d P = 2^(d-1) ↔ Harmonic d P := by
  refine ⟨fun he => (global_iff hd).mp ⟨hp,hf,fun Q hq hv =>
    (sharp_energy hd hq hv).trans_eq he.symm⟩,?_⟩
  rintro ⟨a,rfl⟩
  exact wave_energy (by omega) _

theorem sharp_ratio (hd : 3≤d) (hp : Form d P) (hn : P≠0) :
    1/2^(d-1) ≤ ratio d P^2 ∧
      (ratio d P^2=1/2^(d-1) ↔ Harmonic d ((spectral d P)⁻¹ • P)) := by
  let Q := (spectral d P)⁻¹ • P
  have hq : Form d Q := hp.scale _
  have hv : spectral d Q=1 := normalized_spectral hp hn
  have he : 0<energy d Q := energy_pos hq (spectral_unit_ne hv)
  rw [←ratio_scale d P (inv_ne_zero (spectral_pos hp hn).ne')]
  change 1/2^(d-1) ≤ ratio d Q^2 ∧ (ratio d Q^2=1/2^(d-1) ↔ Harmonic d Q)
  rw [ratio_sq,hv,one_pow,←sharp_energy_iff hd hq hv.le]
  refine ⟨one_div_le_one_div_of_le he (sharp_energy hd hq hv.le),?_⟩
  rw [one_div,one_div,inv_inj]

end
end StructureCompetition.BinaryForms
