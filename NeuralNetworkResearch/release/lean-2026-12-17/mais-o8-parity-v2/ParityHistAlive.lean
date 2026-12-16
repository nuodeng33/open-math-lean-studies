import ParityHistNarrow
/-! Genuine longitudinal marginals and the infinite survivor. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset
variable {ι : Type} {D : Dynamics ι} {n : ℕ} {r s : ℝ} {y : Plane}
  {w : Fin n → ι} {z : ListOf n}

open MeasureTheory Filter
open scoped ENNReal NNReal Classical
variable [Fintype ι] {P : Guard ι} {T U : Set ℝ}

def alive (D : Dynamics ι) (P : Guard ι) (r : ℝ) (n : ℕ) : Set Base :=
  {v | ∃ w : Fin n → ι, (∀ i, run D w r v i ∈ slab D) ∧ keep D P w r v 0}

def forever (D : Dynamics ι) (P : Guard ι) (r : ℝ) : Set Base := ⋂ n, alive D P r n

theorem alive_m (M : BorelData D P) (r : ℝ) (n : ℕ) : MeasurableSet (alive D P r n) := by
  rw [alive,Set.setOf_exists]
  exact MeasurableSet.iUnion fun w => (all_m M w r).inter (keep_m M w r 0)

theorem forever_m (M : BorelData D P) (r : ℝ) : MeasurableSet (forever D P r) :=
  MeasurableSet.iInter (alive_m M r)

theorem cut_keep {j : ℕ} (hj : j ≤ n) {v : Base} (h : keep D P w r v 0) :
    keep D P (cut w hj) r v 0 := by
  intro i _
  rw [cut_run]
  exact h (i.castLE hj) (Nat.zero_le _)

theorem alive_anti (D : Dynamics ι) (P : Guard ι) (r : ℝ) :
    Antitone (alive D P r) := by
  intro j n hj v hv
  obtain ⟨w,hw,hk⟩ := hv
  refine ⟨cut w hj,fun i => ?_,cut_keep hj hk⟩
  rw [cut_run]
  exact hw _

theorem survive_alive (D : Dynamics ι) (P : Guard ι) (T : Set ℝ) (n : ℕ) :
    survive D P T n = alive D P 0 n ∩ Prod.fst ⁻¹' T :=
  Set.ext fun _ => ⟨fun h => ⟨h.2,h.1⟩,fun h => ⟨h.2,h.1⟩⟩

end MAIS.CoinLine.Parity.History

