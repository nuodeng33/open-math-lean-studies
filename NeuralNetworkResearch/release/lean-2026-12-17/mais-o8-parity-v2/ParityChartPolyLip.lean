import ParityChartPolyWords

/-! A verified one-pair stretch bound is paid only once per pair in a
long fixed block, not re-estimated on each branch separately. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace Classical
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

namespace WeakBlocks
variable {ι : Type} [Fintype ι] (Q : WeakBlocks ι)

theorem word_lipschitz {L : ℝ} (hL : 0≤L)
    (hl : ∀ a x, x∈Q.cell a → ∀ y∈Q.cell a, dist (Q.move a x) (Q.move a y)≤L*dist x y)
    (w : List ι) {x y : Plane} (hx : x∈Q.wordCell w) (hy : y∈Q.wordCell w) :
    dist (projMap (Q.wordMat w).toContinuousLinearMap x)
        (projMap (Q.wordMat w).toContinuousLinearMap y) ≤ L^w.length*dist x y := by
  induction w generalizing x y with
  | nil => simp [wordMat,projMap,projDen,projNum,hpoint]
  | cons a w IH =>
    rw [Q.wordMat_map_cons _ _ hx,Q.wordMat_map_cons _ _ hy]
    calc
      _ ≤ L^w.length * dist (Q.move a x) (Q.move a y) := IH hx.2 hy.2
      _ ≤ L^w.length * (L*dist x y) :=
        mul_le_mul_of_nonneg_left (hl a x hx.1 y hy.1) (pow_nonneg hL _)
      _ = _ := by rw [List.length_cons,pow_succ,mul_assoc]

theorem folded_lipschitz {L : ℝ} (hL : 0≤L)
    (hl : ∀ a x, x∈Q.cell a → ∀ y∈Q.cell a, dist (Q.move a x) (Q.move a y)≤L*dist x y)
    {k : ℕ} (w : Fin k → ι) {x y : Plane}
    (hx : x∈(Q.folded k).cell w) (hy : y∈(Q.folded k).cell w) :
    dist ((Q.folded k).F w x) ((Q.folded k).F w y) ≤ L^k*dist x y := by
  simpa [folded] using Q.word_lipschitz hL hl (List.ofFn w) hx hy

end WeakBlocks

#print axioms WeakBlocks.folded_lipschitz


end MAIS.CoinLine.ParityChart
