module

public import LogRank.TileVolBall
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Count a finite subset of a lattice by translates of one fundamental domain. -/

@[expose] public section
set_option autoImplicit false

namespace LogRank.Tile

open MeasureTheory Module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}

section Volume

variable [MeasurableSpace E] [BorelSpace E]

/-- The fundamental domain has volume equal to the square root of the Gram determinant. -/
theorem volume_fundamentalDomain_eq_sqrt_gram (b : Basis (Fin n) ℝ E) :
    volume.real (ZSpan.fundamentalDomain b) =
      Real.sqrt (Matrix.det (Matrix.of fun i j => inner ℝ (b i) (b j))) := by
  have hd : finrank ℝ E = n := (finrank_eq_card_basis b).trans (Fintype.card_fin _)
  let q := (stdOrthonormalBasis ℝ E).reindex (finCongr hd)
  rw [ZSpan.measureReal_fundamentalDomain b volume q.toBasis,
    measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped q.toBasis volume),
    q.coe_toBasis, measureReal_def, q.volume_parallelepiped, ENNReal.toReal_one, mul_one,
    Basis.det_apply]
  change |(q.toBasis.toMatrix b).det| = Real.sqrt (Matrix.gram ℝ b).det
  rw [Matrix.gram_eq_conjTranspose_mul q, Matrix.det_mul, Matrix.det_conjTranspose,
    star_trivial, ← sq, Real.sqrt_sq_eq_abs]
  congr 2

/-- Translate the same half-open parallelotope once for each lattice point. -/
theorem card_mul_fundamentalDomain_le (b : Basis (Fin n) ℝ E)
    (S : Finset E) {R : ℝ} (hR : ∑ i, ‖b i‖ ≤ R)
    (hS : ∀ x ∈ S, x ∈ Submodule.span ℤ (Set.range b) ∧ ‖x‖ ≤ R) :
    (S.card : ℝ) * volume.real (ZSpan.fundamentalDomain b) ≤
      volume.real (Metric.closedBall (0 : E) (2 * R)) := by
  let F (x : E) := (fun z => x + z) ⁻¹' ZSpan.fundamentalDomain b
  have hf : MeasurableSet (ZSpan.fundamentalDomain b) := ZSpan.fundamentalDomain_measurableSet b
  have hm (x : E) : MeasurableSet (F x) := hf.preimage (measurable_const.add measurable_id)
  have hv (x : E) : volume.real (F x) = volume.real (ZSpan.fundamentalDomain b) :=
    (measurePreserving_add_left volume x).measureReal_preimage hf.nullMeasurableSet
  have hfin (x : E) : volume (F x) ≠ ⊤ := by
    unfold F
    rw [(measurePreserving_add_left volume x).measure_preimage hf.nullMeasurableSet]
    exact (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne
  have hd : (↑S : Set E).PairwiseDisjoint F := by
    intro x hx y hy hxy
    apply Set.disjoint_left.mpr
    intro z hxz hyz
    have ex : x + z = ZSpan.fract b z :=
      (ZSpan.fract_eq_self.mpr hxz).symm.trans (ZSpan.fract_zSpan_add b z (hS x hx).1)
    have ey : y + z = ZSpan.fract b z :=
      (ZSpan.fract_eq_self.mpr hyz).symm.trans (ZSpan.fract_zSpan_add b z (hS y hy).1)
    exact hxy (add_right_cancel (ex.trans ey.symm))
  have hsub : (⋃ x ∈ S, F x) ⊆ Metric.closedBall (0 : E) (2 * R) := by
    intro z hz
    obtain ⟨x, hx, hxz⟩ := Set.mem_iUnion₂.mp hz
    have hxz' := ZSpan.norm_fract_le b (x + z)
    rw [ZSpan.fract_eq_self.mpr hxz] at hxz'
    apply mem_closedBall_zero_iff.mpr
    calc
      ‖z‖ ≤ ‖x + z‖ + ‖x‖ := by simpa using norm_sub_le (x + z) x
      _ ≤ R + R := add_le_add (hxz'.trans hR) (hS x hx).2
      _ = _ := (two_mul R).symm
  have hp := measureReal_mono (μ := volume) hsub measure_closedBall_lt_top.ne
  rw [measureReal_biUnion_finset hd (fun x _ => hm x) (fun x _ => hfin x)] at hp
  simpa only [hv, Finset.sum_const, nsmul_eq_mul] using hp

end Volume

/-- A bound at every radius at least the sum of the lengths of the basis vectors. -/
theorem card_mul_basis_gram_le (b : Basis (Fin n) ℝ E)
    (S : Finset E) {R : ℝ} (hR : 0 < R) (hb : ∑ i, ‖b i‖ ≤ R)
    (hS : ∀ x ∈ S, x ∈ Submodule.span ℤ (Set.range b) ∧ ‖x‖ ≤ R) :
    (S.card : ℝ) * Real.sqrt (Matrix.det (Matrix.of fun i j => inner ℝ (b i) (b j))) *
      (Real.sqrt n) ^ n ≤ (12 * R) ^ n := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hd : finrank ℝ E = n := (finrank_eq_card_basis b).trans (Fintype.card_fin _)
  rw [← volume_fundamentalDomain_eq_sqrt_gram b]
  apply (mul_le_mul_of_nonneg_right (card_mul_fundamentalDomain_le b S hb hS)
    (pow_nonneg (Real.sqrt_nonneg _) n)).trans
  rw [show 12 * R = 6 * (2 * R) by ring]
  exact volume_closedBall_mul_sqrt_le hd (by positivity)

end LogRank.Tile

