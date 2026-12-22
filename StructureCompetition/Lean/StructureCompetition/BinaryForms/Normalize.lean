module

public import StructureCompetition.BinaryForms.Local

/-! Radial normalization on the spectral sphere for real binary forms. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

variable {d e : ℕ} {P Q : ℝ[X]}

theorem LocalMaximum.minimum (h : LocalMaximum d P) (hs : spectral d P=1) :
    LocalMinimum d P := by
  obtain ⟨hp,_,r,hr,hm⟩ := h
  have hn := spectral_unit_ne hs
  have he := energy_nonneg d P
  have hb : 0<8*(1+energy d P) := by positivity
  refine ⟨hp,hn,min (1/4) (r/(8*(1+energy d P))),lt_min (by norm_num) (div_pos hr hb),
    fun Q hq hne hd => ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hd
  have hd' : bombieri d (Q-P)<1/2 := by
    apply (sq_lt_sq₀ (show 0≤bombieri d (Q-P) from Real.sqrt_nonneg _) (by norm_num)).mp
    rw [bombieri_sq]
    linarith only [h₁]
  have hv := (spectral_distance d Q P).trans_lt hd'
  rw [hs] at hv
  have hq' : 1/2≤spectral d Q := by linarith only [(abs_lt.mp hv).1]
  let Y := (spectral d Q)⁻¹ • Q
  have hy : spectral d Y=1 := normalized_spectral hq hne
  have hc : energy d (Y-P)<r := by
    exact (normalize_distance hs hq').trans_lt (by rw [mul_comm];exact (lt_div_iff₀ hb).mp h₂)
  have hY : Form d Y := hq.scale _
  have hm' := hm Y hY hy.le hc
  have hi := spectral_unit_ne hy
  have eq : ratio d Y=ratio d Q := ratio_scale _ _ (inv_ne_zero (spectral_pos hq hne).ne')
  rw [←eq]
  apply (sq_le_sq₀ (ratio_pos hp hn).le (ratio_pos hY hi).le).mp
  rw [ratio_sq,ratio_sq,hs,hy,one_pow]
  exact one_div_le_one_div_of_le (energy_pos hY hi) hm'

theorem normalized_equivalence (h : spectral d P=1) :
    LocalMinimum d P ↔ LocalMaximum d P :=
  ⟨fun a => a.maximum h,fun a => a.minimum h⟩

theorem normalize_iff (hp : Form d P) (hne : P≠0) :
    LocalMinimum d P ↔ LocalMaximum d ((spectral d P)⁻¹ • P) := by
  have hs := spectral_pos hp hne
  rw [←normalized_equivalence (normalized_spectral hp hne)]
  constructor
  · exact fun h => h.scale (inv_ne_zero hs.ne')
  intro h
  have h' := h.scale hs.ne'
  rwa [smul_inv_smul₀ hs.ne'] at h'

def RankOne (d : ℕ) (P : ℝ[X]) :=
  ∃ a b c : ℝ, a^2+b^2=1 ∧ P=c • atom d a b

def Nearest (d : ℕ) (P Q : ℝ[X]) :=
  RankOne d Q ∧ ∀ U, RankOne d U → energy d (P-Q)≤energy d (P-U)

def projection (d : ℕ) (P : ℝ[X]) (t : ℝ) :=
  traceForm d P t • atom d (Real.cos t) (Real.sin t)

theorem cone_bound (d : ℕ) (P : ℝ[X]) (h : RankOne d Q) :
    energy d P-spectral d P^2 ≤ energy d (P-Q) := by
  obtain ⟨x,y,c,hu,rfl⟩ := h
  rw [atom_distance _ _ hu]
  have hs := pow_le_pow_left₀ (abs_nonneg _) (hom_le d P hu) 2
  rw [sq_abs] at hs
  linarith only [hs,sq_nonneg (c-hom d P x y)]

theorem projection_nearest (d : ℕ) (P : ℝ[X]) {t : ℝ}
    (h : |traceForm d P t|=spectral d P) :
    Nearest d P (projection d P t) ∧
      energy d (P-projection d P t)=energy d P-spectral d P^2 := by
  have e : energy d (P-projection d P t)=energy d P-spectral d P^2 := by
    rw [projection,atom_distance _ _ (Real.cos_sq_add_sin_sq t),←h,sq_abs]
    unfold traceForm
    ring
  exact ⟨⟨⟨_,_,_,Real.cos_sq_add_sin_sq t,rfl⟩,
    fun _ hu => e.trans_le (cone_bound _ _ hu)⟩,e⟩

end
end StructureCompetition.BinaryForms
