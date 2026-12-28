module

public import StructureCompetition.BinaryForms.Projection

/-! Nearest symmetric powers at each harmonic and radial point on the Frobenius sphere. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P Q : ℝ[X]}

theorem projection_bijection (hd : 0<d) (hp : Form d P) (hn : P≠0) :
    Set.BijOn (projection d P) (bestLines d P) (closest d P) := by
  rw [closest_image]
  exact (projection_injective hd hp hn).bijOn_image

theorem wave_varies (hd : 0<d) (a : ℝ) : Nonconstant d (wave d a) := by
  refine ⟨-a/d,(π-a)/d,?_⟩
  rw [wave_trace,wave_trace,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne'),
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne'),add_neg_cancel,add_sub_cancel,
    cos_zero,cos_pi]
  norm_num

theorem harmonic_closest (hd : 3≤d) (hp : Form d P) (hn : P≠0)
    (hh : Harmonic d ((spectral d P)⁻¹ • P)) :
    (closest d P).ncard=d ∧ ∃ a : ℝ, Set.BijOn (projection d P)
      {t ∈ period | ∃ j : ℤ, (j:ℝ)*π=a+d*t} (closest d P) := by
  obtain ⟨a,ha⟩ := hh
  have hd' : 0<d := by omega
  constructor
  · rw [closest_card hd' hp hn,normalized_lines hp hn,ha]
    exact (wave_global hd a).localMax.contact_count_eq (wave_varies hd' a) hd
  have hv := projection_bijection hd' hp hn
  rw [normalized_lines hp hn,ha] at hv
  exact ⟨a,by simpa only [contacts,wave_contacts] using hv⟩

theorem radial_closest (hd : 0<d) (hp : Form d P) (hn : P≠0)
    (hr : RadialPoint d ((spectral d P)⁻¹ • P)) :
    Set.BijOn (projection d P) period (closest d P) ∧ (closest d P).Infinite := by
  have he : bestLines d P=period := by
    rw [normalized_lines hp hn]
    obtain ⟨n,rfl,h⟩ := hr
    rcases h with he|he
    · ext t; simp [he,contacts,Active,radial_trace]
    ext t
    simp [he,contacts,Active,trace_neg,radial_trace]
  have hv := projection_bijection hd hp hn
  rw [he] at hv
  refine ⟨hv,?_⟩
  rw [closest_image,he]
  exact Set.Infinite.image hv.injOn (Set.Ioc_infinite (by linarith [pi_pos]))

def errorSq (d : ℕ) (P : ℝ[X]) := energy d P-spectral d P^2

theorem error_minimum (d : ℕ) (P : ℝ[X]) :
    IsLeast ((fun Q => energy d (P-Q)) '' {Q | RankOne d Q}) (errorSq d P) := by
  obtain ⟨s,_,hs⟩ := spectral_contact d P
  obtain ⟨hv,he⟩ := projection_nearest d P hs
  refine ⟨⟨_,hv.1,he⟩,?_⟩
  rintro _ ⟨Q,hq,rfl⟩
  exact cone_bound _ _ hq

theorem error_unit (hu : energy d P=1) : errorSq d P=1-ratio d P^2 := by
  rw [errorSq,ratio_sq,hu,div_one]

theorem Nearest.unit_error (hu : energy d P=1) (h : Nearest d P Q) :
    energy d (P-Q)=1-ratio d P^2 :=
  h.distance.trans (error_unit hu)

end
end StructureCompetition.BinaryForms
