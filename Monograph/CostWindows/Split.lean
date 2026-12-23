module

public import CostWindows.Expanded

@[expose] public section
namespace MultiplicationBudget.CostWindows
open ReverseBounds StableProfiles CostFlatness CostTransport Finset MeasureTheory Filter
noncomputable section

variable {P : Sample} {X Y : Finset ℕ} {A B : Set ℝ} {K : ℝ}

lemma charge_nonneg {i : ℕ} (hi : i ∈ P.s) : 0 ≤ P.c i :=
  (Nat.cast_nonneg _).trans (P.paid i hi)

lemma missing (P : Sample) (K : ℝ) {s : Finset ℕ} (hs : s ⊆ P.s) :
    ∑ i ∈ s, term P K i ≤ (∑ i ∈ P.s, term P K i) + 2*K*(P.s \ s).card := by
  have left : ∑ i ∈ P.s \ s, (-2*K) ≤ ∑ i ∈ P.s \ s, term P K i := by
    refine sum_le_sum fun i hi => ?_
    have nn := charge_nonneg (P := P) (mem_sdiff.mp hi).1
    unfold term
    linarith only [nn]
  rw [sum_const,nsmul_eq_mul] at left
  linarith only [left,sum_sdiff (f := term P K) hs]

/-- Discard the costly cross-boundary rows. The complement of the
chosen subfamily need not be connected on the logarithmic axis. -/
lemma split (h : Supports P P.s A) (sub : B ⊆ A) (mb : MeasurableSet B)
    (hx : X ⊆ P.s) (hy : Y ⊆ P.s) (dis : Disjoint X Y)
    (far : ∀ i ∈ X, ∀ t, (P.g i).ρ t ≠ 0 → t ∉ B) (K : ℝ) :
    amount P Y B K ≤ amount P P.s A K + 2*K*(P.s \ (X ∪ Y)).card := by
  have sup : Supports P X (A \ B) := ⟨h.measurable.diff mb,
    ne_top_of_le_ne_top h.finite (measure_mono Set.sdiff_subset),
    fun i hi t ne => ⟨h.contains i (hx hi) t ne,far i hi t ne⟩⟩
  have nn := sup.nonneg hx K
  have pay := missing P K (union_subset hx hy)
  rw [sum_union dis] at pay
  unfold amount at nn ⊢
  rw [measureReal_sdiff sub mb h.finite] at nn
  linarith only [nn,pay,Nat.cast_nonneg (α := ℝ) X.card]

lemma restore {c : ℕ → ℝ} (hc : ∀ i ∈ P.s, P.c i ≤ c i) (Y : Finset ℕ)
    (B : Set ℝ) (K : ℝ) :
    amount (resize P c hc) Y B K =
      amount P Y B K + ∑ i ∈ Y, (c i-P.c i) := by
  unfold amount
  rw [add_right_comm _ (K^2*volume.real B),←sum_add_distrib]
  apply congrArg (· + K^2*volume.real B)
  refine sum_congr rfl ?_
  intro i _
  simp only [term,resize]
  ring

end
end MultiplicationBudget.CostWindows
