module

public import LogRank.PhaseGramFactors
public import LogRank.PhaseGramCompact

/-! Bounding product atoms by their trace. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PhaseGram

open Matrix Finset
variable {X Y : Type} [Fintype X] [Fintype Y]

def mass (A : CellMatrix X Y) : ℝ := ∑ p, (A p p).re
def energy (u : X → ℂ) : ℝ := ∑ i, ‖u i‖ ^ 2
def unitPart (u : X → ℂ) : X → ℂ := (Real.sqrt (energy u))⁻¹ • u

theorem energy_nonneg (u : X → ℂ) : 0 ≤ energy u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem unitPart_le (u : X → ℂ) : ‖unitPart u‖ ≤ 1 := by
  have hu : ‖u‖ ≤ Real.sqrt (energy u) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    apply Real.le_sqrt_of_sq_le
    exact single_le_sum (f := fun j => ‖u j‖^2) (fun j _ => sq_nonneg _) (mem_univ i)
  unfold unitPart
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans inv_mul_le_one

theorem restore (u : X → ℂ) : Real.sqrt (energy u) • unitPart u = u := by
  rcases (energy_nonneg u).eq_or_lt with h | h
  · have hu : u = 0 := by
      ext i
      have hh : ‖u i‖^2 ≤ energy u :=
        single_le_sum (f := fun j => ‖u j‖^2) (fun j _ => sq_nonneg _) (mem_univ i)
      rw [← h] at hh
      exact norm_eq_zero.mp (by nlinarith)
    simp [hu, unitPart]
  · rw [unitPart, smul_inv_smul₀ (Real.sqrt_pos.mpr h).ne']

theorem mass_atom (u : X → ℂ) (v : Y → ℂ) :
    mass (atom u v) = energy u * energy v := by
  simp only [mass, atom, Matrix.of_apply, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq, norm_mul, mul_pow,
    Fintype.sum_prod_type, energy, sum_mul_sum]

omit [Fintype X] [Fintype Y] in
theorem atom_scale (u : X → ℂ) (v : Y → ℂ) (s t : ℝ) :
    atom (s • u) (t • v) = (s^2 * t^2) • atom u v := by
  ext i j
  simp [atom, Complex.real_smul]
  ring

theorem atom_unitPart (u : X → ℂ) (v : Y → ℂ) :
    mass (atom u v) • atom (unitPart u) (unitPart v) = atom u v := by
  have h := atom_scale (unitPart u) (unitPart v) (Real.sqrt (energy u)) (Real.sqrt (energy v))
  rw [restore, restore, Real.sq_sqrt (energy_nonneg u), Real.sq_sqrt (energy_nonneg v)] at h
  rw [mass_atom, ← h]

theorem mass_decomp {J : Type} [Fintype J] (w : J → ℝ)
    (u : J → X → ℂ) (v : J → Y → ℂ) :
    mass (∑ i, w i • atom (u i) (v i)) =
      ∑ i, w i * mass (atom (u i) (v i)) := by
  simp only [mass, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, Complex.re_sum,
    Complex.re_ofReal_mul, mul_sum]
  rw [sum_comm]

end LogRank.PhaseGram
