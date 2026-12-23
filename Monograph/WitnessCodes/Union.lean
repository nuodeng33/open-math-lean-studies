module

public import WitnessCodes.Patterns

@[expose] public section
namespace MultiplicationBudget.WitnessCodes
open WitnessRows WitnessSampling Finset Module
noncomputable section

open MeasureTheory
open scoped Pointwise

variable {ι : Type} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {G : Set Ω} {Y : Ω → ι → ℤ} {p : ℝ} {L : ℝ} {h r n : ℕ}

lemma combine [IsFiniteMeasure μ] {α : Type} {s : Finset α}
    {m : ℕ} (size : s.card ≤ m) (v : α → Set Ω)
    {b : ℝ} (pos : 0 ≤ b) (bound : ∀ a ∈ s, μ.real (v a) ≤ b) :
    μ.real (⋃ a ∈ s, v a) ≤ m*b := by
  apply (measureReal_biUnion_finset_le s v).trans
  apply (sum_le_card_nsmul s _ b bound).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) pos

lemma per_shape [IsFiniteMeasure μ] [Fintype ι]
    (bound : PatternBound μ G Y h r p L) (lo : 0 ≤ p) (hi : p ≤ 1) (pos : 0 ≤ L)
    (card : Fintype.card ι ≤ n) (q : Fin r → Edge h) :
    μ.real (⋃ g ∈ (univ : Finset (Fin r × Bool → ι)), {ω | ω ∈ G ∧ fits (Y ω) g q})
      ≤ (n:ℝ)^(2*r)*(p^(r-h)*L) := by
  have size : (univ : Finset (Fin r × Bool → ι)).card ≤ n^(2*r) := by
    rw [card_univ,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
      mul_comm r]
    exact Nat.pow_le_pow_left card _
  rw [←Nat.cast_pow]
  exact combine size _ (by positivity) (fun g _ => one_pattern bound lo hi pos q g)

/-- Count the multiset of edge positions and the labels of the
distinct terminal entries. No bound on any integer value enters. -/
theorem union_bound [IsFiniteMeasure μ] [Fintype ι]
    (bound : PatternBound μ G Y h (h^2) p L) (lo : 0 ≤ p) (hi : p ≤ 1) (pos : 0 ≤ L)
    (card : Fintype.card ι ≤ n) (large : 3 ≤ h) :
    μ.real {ω | ω ∈ G ∧ failure h (Y ω)} ≤
      (4:ℝ)^(h^2)*n^(2*h^2)*p^(h^2-h)*L := by
  obtain ⟨S,small,find⟩ := locate_all large ι
  let v := fun q : Fin (h^2) → Edge h =>
    ⋃ g ∈ (univ : Finset (Fin (h^2) × Bool → ι)), {ω | ω ∈ G ∧ fits (Y ω) g q}
  have sub : {ω | ω ∈ G ∧ failure h (Y ω)} ⊆ ⋃ q ∈ S, v q := by
    intro ω h
    obtain ⟨q,mem,g,endpoints⟩ := find _ h.2
    exact Set.mem_biUnion mem (Set.mem_biUnion (mem_univ g) ⟨h.1,endpoints⟩)
  refine (measureReal_mono sub (measure_ne_top μ _)).trans ((combine small v
    (b := (n:ℝ)^(2*h^2)*(p^(h^2-h)*L)) (by positivity)
    (fun q _ => per_shape bound lo hi pos card q)).trans_eq ?_)
  push_cast
  ring

end
end MultiplicationBudget.WitnessCodes
