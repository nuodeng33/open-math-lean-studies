module
public import RollingFourier.ProposalProcess
public import RollingFourier.OccupancyToMass

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open MeasureTheory Finset OriginalOuter
open scoped NNReal
noncomputable section
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Pair counts on all predetermined prefixes and possible integer sums
are controlled on one supplied independent list; no conditioning on a
successful later occupancy event. -/
theorem all_prefix_pair_checks (w : A → ℝ) (x : A → ℤ)
    (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1)
    (cap : ℝ) (hcap0 : 0 ≤ cap) (hcap : ∀ z, OriginalOuter.atom w x z ≤ cap)
    (B : ℝ≥0) (S : Finset ℕ) (V : Finset ℤ)
    (δ : ℕ → ℝ) (hδ : ∀ T ∈ S, 0 ≤ δ T) :
    (Measure.infinitePi (fun _ : ℕ => (lawPMF w hw hm).toMeasure)).real
      (⋃ T ∈ S, ⋃ z ∈ V, {ω | (∑ i ∈ range T, (i:ℝ)*cap)+δ T ≤
        ∑ i ∈ range T, (noExcess (fun i ω => ω i) x i B).indicator
        (fun ω => ∑ j ∈ range i, if x (ω j)+x (ω i)=z then (1:ℝ) else 0) ω}) ≤
      ∑ T ∈ S, (V.card:ℝ)*Real.exp (-(δ T)^2/(2*(T:ℝ)*(B:ℝ)^2)) := by
  apply (measureReal_biUnion_finset_le S _).trans
  apply sum_le_sum
  intro T hT
  apply (measureReal_biUnion_finset_le V _).trans
  calc
    _ ≤ ∑ _ ∈ V, Real.exp (-(δ T)^2/(2*(T:ℝ)*(B:ℝ)^2)) :=
      sum_le_sum fun z _ => actual_proposal_pair_tail w x hw hm cap hcap0 hcap z B T (δ T) (hδ T hT)
    _ = _ := by simp

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- A successful full-list multiplicity check guarantees the stopping
condition for every earlier prefix, so the actual stopped pair count
equals the ordinary unordered pair count. -/
theorem stopped_equals_ordinary (x : A → ℤ) (ω : ℕ → A) (N T : ℕ)
    (hT : T ≤ N) (B : ℝ) (z' : ℤ)
    (hmult : ∀ a : ℤ, (∑ i ∈ range N, if x (ω i)=a then (1:ℝ) else 0) ≤ B) :
    (∑ i ∈ range T, (noExcess (fun i ω => ω i) x i B).indicator
      (fun ω => ∑ j ∈ range i, if x (ω j)+x (ω i)=z' then (1:ℝ) else 0) ω) =
      ∑ i ∈ range T, ∑ j ∈ range i, if x (ω j)+x (ω i)=z' then (1:ℝ) else 0 := by
  classical
  apply sum_congr rfl
  intro i hi
  have hE : ω ∈ noExcess (fun i ω => ω i) x i B := by
    intro a
    calc
      _ ≤ ∑ j ∈ range N, if x (ω j)=x a then (1:ℝ) else 0 :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 ((mem_range.1 hi).le.trans hT))
          (fun _ _ _ => by split <;> norm_num)
      _ ≤ B := hmult _
  rw [Set.indicator_of_mem hE]

end
end MultiplicationBudget.RollingFourier
