module

public import LogRank.SquareAdvVanish
public import LogRank.SquareAdvBase

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

variable {X Z L : Type} [Fintype Z] {d k : ℕ} {q f : Key Z d → ℝ}
    {c u ε : ℝ}

theorem scalarColumn_mass (q : Key Z d → ℝ) (a : ℝ) :
    Angle.mass (a • scalarColumn q) = a^2 * en q := by
  rw [mass_cols,Fintype.sum_unique]
  exact en_factor a q

theorem normalize_column (hc : 0 < c) (hq : en q ≤ c^2) :
    Angle.mass (c⁻¹ • scalarColumn q) ≤ 1 := by
  rw [scalarColumn_mass,inv_pow,inv_mul_le_iff₀ (sq_pos_of_pos hc),mul_one]
  exact hq

theorem normalize_quadratic (hf : en f ≤ 1) {a : ℝ} (ha : |a| ≤ 1)
    (hc : 0 < c) (hc' : 2*((d:ℝ)+2) ≤ c^2) :
    Angle.mass (c⁻¹ • scalarColumn (concat f f + a • f)) ≤ 1 :=
  normalize_column hc ((correction_energy hf ha le_rfl).trans hc')

theorem scalarColumn_measure [Fintype L] (H : Matrix (Key Z d) L ℝ)
    (q : Key Z d → ℝ) (s : ℕ) (a : ℝ) :
    measure H (a • scalarColumn q) s = a^2 * en (read H q s) := by
  rw [measure_smul,scalarColumn,measure_single]

theorem monitored_of_scalar (z : X → Z → ℝ) (x : X)
    (hc : 0 < c) (hu : c^2 * u ≤ ε^2)
    (hm : ∀ s, 1 ≤ s → s ≤ k → ∀ H : Op Z d, Moment.Contractive H →
      (∀ i, H.col i ∈ positive z x) →
      measure H (c⁻¹ • scalarColumn q) (s+s) ≤ u * Angle.mass H) :
    Monitored z x q k ε := by
  intro s hs hsk H hh hp
  have ht := hm s hs hsk H hh hp
  rw [scalarColumn_measure,inv_pow,inv_mul_le_iff₀ (sq_pos_of_pos hc),← mul_assoc] at ht
  have hb : 0 ≤ Angle.mass H := by rw [Angle.mass_sum]; positivity
  exact ht.trans (mul_le_mul hu (le_add_of_nonneg_left zero_le_one) hb (sq_nonneg _))

end LogRank.Square
