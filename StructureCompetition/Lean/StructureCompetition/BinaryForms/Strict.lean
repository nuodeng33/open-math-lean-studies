module

public import StructureCompetition.BinaryForms.Sphere

/-! Strictness away from the scaling ray gives a punctured neighborhood on the unit sphere. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P Q : ℝ[X]}

def StrictUpToScale (d : ℕ) (P : ℝ[X]) :=
  Form d P ∧ P≠0 ∧ ∃ r : ℝ, 0<r ∧ ∀ Q, Form d Q → Q≠0 →
    (∀ c : ℝ, 0<c → Q≠c • P) → energy d (Q-P)<r → ratio d P<ratio d Q

def StrictlyWorst (d : ℕ) (P : ℝ[X]) :=
  Form d P ∧ energy d P=1 ∧ ∃ r : ℝ, 0<r ∧ ∀ Q, Form d Q → energy d Q=1 →
    Q≠P → energy d (Q-P)<r → errorSq d Q<errorSq d P

theorem StrictUpToScale.scale (h : StrictUpToScale d P) {a : ℝ} (ha : a≠0) :
    StrictUpToScale d (a • P) := by
  obtain ⟨hp,hn,r,hr,hm⟩ := h
  refine ⟨hp.scale _,smul_ne_zero ha hn,a^2*r,mul_pos (sq_pos_of_ne_zero ha) hr,
    fun Q hq hne hu hd => ?_⟩
  have b := inv_ne_zero ha
  have hv : energy d (a⁻¹ • Q-P)<r := by
    apply (mul_lt_mul_iff_right₀ (sq_pos_of_ne_zero ha)).mp
    rwa [←energy_scale,smul_sub,smul_inv_smul₀ ha]
  rw [ratio_scale _ _ ha,←ratio_scale d Q b]
  refine hm _ (hq.scale _) (smul_ne_zero b hne) (fun c hc eq => hu c hc ?_) hv
  rw [←smul_inv_smul₀ ha Q,eq,smul_comm]

theorem StrictMaximum.strict (hm : StrictMaximum d P) (hu : spectral d P=1) :
    StrictUpToScale d P := by
  obtain ⟨hp,_,r,hr,h⟩ := hm
  have hn := spectral_unit_ne hu
  have he := energy_nonneg d P
  have hb : 0<8*(1+energy d P) := by positivity
  refine ⟨hp,hn,min (1/4) (r/(8*(1+energy d P))),lt_min (by norm_num) (div_pos hr hb),
    fun Q hq hne hc hd => ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hd
  have hv : bombieri d (Q-P)<1/2 := by
    apply (sq_lt_sq₀ (bombieri_nonneg _ _) (by norm_num)).mp
    rw [bombieri_sq]
    linarith only [h₁]
  have hi := (spectral_distance d Q P).trans_lt hv
  rw [hu] at hi
  have hq' : 1/2≤spectral d Q := by linarith only [(abs_lt.mp hi).1]
  have hs := spectral_pos hq hne
  have hy := normalized_spectral hq hne
  have hz : (spectral d Q)⁻¹ • Q≠P := fun e => hc _ hs (by rw [←e,smul_inv_smul₀ hs.ne'])
  have hg := h _ (hq.scale _) hy.le hz
    ((normalize_distance hu hq').trans_lt (by rw [mul_comm];exact (lt_div_iff₀ hb).mp h₂))
  rw [←ratio_scale d Q (inv_ne_zero hs.ne')]
  apply (sq_lt_sq₀ (ratio_pos hp hn).le
    (ratio_pos (hq.scale _) (spectral_unit_ne hy)).le).mp
  rw [ratio_sq,ratio_sq,hu,hy,one_pow]
  exact one_div_lt_one_div_of_lt (energy_pos (hq.scale _) (spectral_unit_ne hy)) hg

theorem radial_strict_ratio (hd : 3≤d) (hp : Form d P) (hn : P≠0)
    (hr : RadialPoint d ((spectral d P)⁻¹ • P)) : StrictUpToScale d P := by
  have h := ((radial_class hd hr).1.strict (normalized_spectral hp hn)).scale
    (spectral_pos hp hn).ne'
  rwa [smul_inv_smul₀ (spectral_pos hp hn).ne'] at h

theorem StrictUpToScale.worst (h : StrictUpToScale d P) (hu : energy d P=1) :
    StrictlyWorst d P := by
  obtain ⟨hp,hn,r,hr,hm⟩ := h
  refine ⟨hp,hu,r,hr,fun Q hq hv he hd => ?_⟩
  have hc : ∀ c : ℝ, 0<c → Q≠c • P := by
    rintro c hc rfl
    rw [energy_scale,hu,mul_one] at hv
    have eq := (sq_eq_sq₀ hc.le zero_le_one).mp (hv.trans (one_pow _).symm)
    exact he (by rw [eq,one_smul])
  rw [error_unit hu,error_unit hv,sub_lt_sub_iff_left,
    sq_lt_sq₀ (ratio_pos hp hn).le (ratio_pos hq (unit_nonzero hq hv)).le]
  exact hm Q hq (unit_nonzero hq hv) hc hd

end
end StructureCompetition.BinaryForms
