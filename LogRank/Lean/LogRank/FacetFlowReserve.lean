module

public import LogRank.FacetFlowSignal

/-! A weighted energy reserve keeps the original signed responses throughout the deletions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FacetFlow

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {I J H L Z Y : Type} [Fintype I] [Fintype J] [Fintype H] [Fintype L] [Fintype Z]
    {U V T : Finset Y} {k s a m : ℝ}


variable {b u M : ℝ} {P : Matrix I J ℝ} {Q : Matrix Z I ℝ}

theorem pay (ha : 0 < a) (hu : 0 ≤ u) (hb : 0 < b) (hp : Contractive P)
    (hq : Angle.mass Q / b ≤ 1 / (100 * a))
    (hg : b * u ≤ Angle.mass (Q * P)) :
    Angle.mass (Q * drain P) / b + u ≤ Angle.mass Q / b ∧
    a * (100 * u^2) ≤ u := by
  have hl : Angle.mass (Q * drain P) / b + u ≤ Angle.mass Q / b := by
    have hd := drain_mass hp Q
    field_simp
    nlinarith only [hg,hd]
  refine ⟨hl,?_⟩
  have h := (le_add_of_nonneg_left (div_nonneg (Angle.mass_nn _) hb.le)).trans (hl.trans hq)
  have hw := (le_div_iff₀ (by positivity : 0 < 100 * a)).mp h
  nlinarith only [mul_le_mul_of_nonneg_right hw hu]

def guarded (a b s : ℝ) (Q : Matrix Z I ℝ) (z : Z → ℝ) (v : I → ℝ) : Prop :=
  s/2 + test Qᵀ z / a + Angle.mass Q / b ≤ z ⬝ᵥ Q *ᵥ v

theorem guarded.step {v : I → ℝ} {z : Z → ℝ} (h : guarded a b s Q z v)
    (ha : 0 < a) (hu : 0 ≤ u) (hb : 0 < b) (hp : Contractive P)
    (hq : Angle.mass Q / b ≤ 1 / (100 * a))
    (hg : b * u ≤ Angle.mass (Q * P)) (hv : test Pᵀ v ≤ 100 * u^2) :
    guarded a b s (Q * drain P) z v := by
  obtain ⟨hl,hw⟩ := pay ha hu hb hp hq hg
  have he := drain_signal hp Q z v ha
  rw [sub_div] at he
  have hh := (mul_le_mul_of_nonneg_left hv ha.le).trans hw
  unfold guarded at h ⊢
  linarith only [h,hl,he,hh]

theorem guarded.keep {v : I → ℝ} {z : Z → ℝ} (h : guarded a b s Q z v)
    (ha : 0 < a) (hb : 0 < b) : s / 2 ≤ z ⬝ᵥ Q *ᵥ v :=
  (le_add_of_nonneg_right (div_nonneg (test_nonneg _ _) ha.le)).trans
    ((le_add_of_nonneg_right (div_nonneg (Angle.mass_nn _) hb.le)).trans h)

end LogRank.FacetFlow
