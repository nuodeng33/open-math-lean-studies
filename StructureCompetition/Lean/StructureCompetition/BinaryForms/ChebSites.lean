module

public import StructureCompetition.BinaryForms.Chebyshev

/-! Locate and order all internal Chebyshev extrema before the axis of the scaled argument. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d i j : ℕ} {b s : ℝ}

def chebSite (d : ℕ) (b s : ℝ) (j : ℕ) := s-arccos (cos (j*step d)/b)
def chebSites (d : ℕ) (b s : ℝ) := (Finset.Ico 1 d).image (chebSite d b s)

theorem cos_step_pos (hd : 3≤d) : 0<cos (step d) := by
  have hp := step_positive (by omega : 0<d)
  refine cos_pos_of_mem_Ioo ⟨by linarith only [pi_pos,hp],?_⟩
  have hv : (2:ℝ)<d := by exact_mod_cast (by omega : 2<d)
  linarith only [mul_lt_mul_of_pos_right hv hp,turns (by omega : 0<d)]

theorem internal_angle (hj : j∈Finset.Ico 1 d) :
    j*step d∈Icc (step d) (π-step d) := by
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hj
  have hd : 0<d := by omega
  have hv : (1:ℝ)≤j := by exact_mod_cast hl
  have hh : (j:ℝ)+1≤d := by exact_mod_cast hu
  exact ⟨le_mul_of_one_le_left (step_positive hd).le hv,
    by linarith only [mul_le_mul_of_nonneg_right hh (step_positive hd).le,turns hd]⟩

theorem internal_cos (hj : j∈Finset.Ico 1 d) (hb : cos (step d)<b) :
    cos (j*step d)/b∈Ioo (-1:ℝ) 1 := by
  have hd : 0<d := (Finset.mem_Ico.mp hj).1.trans (Finset.mem_Ico.mp hj).2.le
  obtain ⟨hl,hu⟩ := internal_angle hj
  have hp := step_positive hd
  have h₁ := cos_le_cos_of_nonneg_of_le_pi hp.le (by linarith only [hu,hp]) hl
  have h₂ := cos_le_cos_of_nonneg_of_le_pi (hp.le.trans hl) (by linarith only [hp]) hu
  rw [cos_pi_sub] at h₂
  have he : 0<b := by linarith only [h₁,h₂,hb]
  exact ⟨(lt_div_iff₀ he).mpr (by linarith only [h₂,hb]),
    (div_lt_iff₀ he).mpr (by linarith only [h₁,hb])⟩

theorem cheb_position (hb : cos (step d)<b) (hj : j∈Finset.Ico 1 d) (s : ℝ) :
    chebSite d b s j∈Ioo (s-π) s :=
  ⟨sub_lt_sub_left (arccos_lt_pi.mpr (internal_cos hj hb).1) _,
    sub_lt_self _ (arccos_pos.mpr (internal_cos hj hb).2)⟩

theorem cheb_order (hd : 3≤d) (hb : cos (step d)<b) (s : ℝ) :
    StrictAntiOn (chebSite d b s) (↑(Finset.Ico 1 d) : Set ℕ) := by
  intro i hi j hj h
  have hp := step_positive (by omega : 0<d)
  have h₁ := (internal_angle hi).1
  have h₂ := (internal_angle hj).2
  have hc := cos_lt_cos_of_nonneg_of_le_pi (hp.le.trans h₁) (by linarith only [h₂,hp])
    (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) hp)
  exact sub_lt_sub_left (arccos_lt_arccos (internal_cos hj hb).1.le
    (div_lt_div_of_pos_right hc ((cos_step_pos hd).trans hb)) (internal_cos hi hb).2.le) _

end
end StructureCompetition.BinaryForms
