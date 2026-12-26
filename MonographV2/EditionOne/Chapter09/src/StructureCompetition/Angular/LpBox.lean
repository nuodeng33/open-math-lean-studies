module
public import StructureCompetition.Angular.SexticProductError
public import Mathlib.Analysis.Normed.Lp.PiLp

/-! Distance to a finite product of closed component outputs in genuine ℓᵖ norm. -/
@[expose] public section
namespace StructureCompetition.Angular
open Real Set
open scoped ENNReal
noncomputable section

def lpBox {s : ℕ} (p : ℝ≥0∞) (A : Fin s → Set ℂ) :
    Set (PiLp p (fun _ : Fin s => ℂ)) := {z | ∀ i, z i ∈ A i}

theorem lpBox_infDist {s : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 0 < p.toReal)
    (A : Fin s → Set ℂ) (hc : ∀i, IsClosed (A i)) (hn : ∀i, (A i).Nonempty)
    (z : PiLp p (fun _ : Fin s => ℂ)) :
    Metric.infDist z (lpBox p A) =
      (∑ i, (Metric.infDist (z i) (A i)) ^ p.toReal) ^ (1 / p.toReal) := by
  classical
  choose y hy heq using fun i => (hc i).exists_infDist_eq_dist (hn i) (z i)
  let u : PiLp p (fun _ : Fin s => ℂ) := WithLp.toLp p y
  have hu : u ∈ lpBox p A := hy
  apply le_antisymm
  · calc
      _ ≤ dist z u := Metric.infDist_le_dist_of_mem hu
      _ = _ := by rw [PiLp.dist_eq_sum hp];simp only [u, ← heq]
  · apply (Metric.le_infDist ⟨u,hu⟩).2
    intro v hv
    rw [PiLp.dist_eq_sum hp]
    apply Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (Metric.infDist_nonneg) _)
      (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow Metric.infDist_nonneg
        (Metric.infDist_le_dist_of_mem (hv i)) hp.le) (by positivity)

#print axioms lpBox_infDist
end
end StructureCompetition.Angular
