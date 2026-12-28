module

public import StructureCompetition.BinaryForms.ModeVariation

/-! A uniform order at each fixed nonminimum, apart from the orbit of a diagonal cubic. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d k : ℕ} {P : ℝ[X]}

def CubicException (d : ℕ) (P : ℝ[X]) :=
  d=3 ∧ DoubleAxis d ((spectral d P)⁻¹ • P)

theorem grid_rate (h : GridPoint d P) (hn : ¬LocalMinimum d P) : Improves d P 2 := by
  obtain ⟨k,e,s,a,hk,ha,rfl⟩ := h
  have hb := abs_ne_zero.mp (ha.trans_ne one_ne_zero)
  refine Improves.scale (a := a) (EnergyGain.improves ?_ (regular_form _ _ _ _)
    (regular_spectral hk _)) hb
  rcases eq_or_eq_neg_of_abs_eq hk.abs with rfl|rfl
  · exact even_grid_gain hk s
  by_cases he : regular d k (-1) s=paddedWave d k s
  case neg => exact mixed_grid_gain hk he
  rcases hk.degree.eq_or_lt with rfl|hd
  · exfalso
    apply hn
    rw [he,paddedWave,Nat.sub_self,Nat.zero_div,radial,pow_zero,mul_one]
    exact ((wave_global hk.1 _).localMax.minimum (wave_spectral hk.grid_pos _)).scale hb
  exact low_mode_gain hk hd he

theorem normalized_rate (hd : 3≤d) (hp : Form d P) (hu : spectral d P=1)
    (hn : ¬LocalMinimum d P) (he : ¬(d=3 ∧ DoubleAxis d P)) : Improves d P 2 := by
  by_cases hb : Balanced d P
  case neg => exact (noncritical_gain hp hu hb).improves hp hu
  rcases (balance_iff hd).mp hb with hr|hs|ht|hg
  · exact (hn ((radial_class hd hr).1.localMax.minimum hu)).elim
  · exact (hs.gain (by omega)).improves hp hu
  · have hv : d≠3 := fun eq => he ⟨eq,ht⟩
    exact (ht.gain (by omega)).improves hp hu
  exact grid_rate hg hn

theorem quadratic_rate (hd : 3≤d) (hp : Form d P) (hn : P≠0)
    (hm : ¬LocalMinimum d P) (he : ¬CubicException d P) : Improves d P 2 := by
  have hs := (spectral_pos hp hn).ne'
  have h : ¬LocalMinimum d ((spectral d P)⁻¹ • P) := by
    intro h
    exact hm (by simpa only [smul_inv_smul₀ hs] using h.scale hs)
  have hv := (normalized_rate hd (hp.scale _) (normalized_spectral hp hn) h he).scale hs
  rwa [smul_inv_smul₀ hs] at hv

theorem cubic_rate (hp : Form d P) (hn : P≠0) (he : CubicException d P) : Improves d P 3 := by
  obtain ⟨rfl,he⟩ := he
  have hs := (spectral_pos hp hn).ne'
  have h := (he.cubic_gain.improves (hp.scale _) (normalized_spectral hp hn)).scale hs
  rwa [smul_inv_smul₀ hs] at h

end
end StructureCompetition.BinaryForms
