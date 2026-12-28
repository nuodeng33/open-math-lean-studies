module

public import StructureCompetition.ProjectionBands.BaryMap

/-! Subtract the least positive coordinate on the support. The remainder has
strictly fewer positive coordinates, without any normalization at this step. -/
@[expose] public section
namespace StructureCompetition.ProjectionBands
open Set RealProjection Intrinsic.Marked
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]

namespace Bary

def positive (x : V → ℝ) := Finset.univ.filter (fun i => 0 < x i)

lemma positive_iff (x : V → ℝ) (i : V) : i ∈ positive x ↔ 0 < x i := by
  simp [positive]

def layer (σ : Finset V) (a : ℝ) (τ : Finset V) : ℝ :=
  if σ = τ then (σ.card : ℝ)*a else 0

omit [Fintype V] in
lemma layer_nonneg (σ : Finset V) {a : ℝ} (ha : 0 ≤ a) (τ : Finset V) :
    0 ≤ layer σ a τ := by
  unfold layer
  split
  · exact mul_nonneg (Nat.cast_nonneg _) ha
  exact le_rfl

lemma layer_value (σ : Finset V) (a : ℝ) (i : V) :
    realize (layer σ a) i = if i ∈ σ then a else 0 := by
  change ∑ τ, part (layer σ a) τ i = _
  rw [Finset.sum_eq_single_of_mem σ (Finset.mem_univ _) (fun τ _ ht => ?_)]
  · by_cases hi : i ∈ σ
    · have hp : (σ.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
        (Finset.card_pos.mpr ⟨i,hi⟩).ne'
      simp [part,layer,hi,hp]
    simp [part,hi]
  simp [part,layer,Ne.symm ht]

lemma peel {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) (ne : (positive x).Nonempty) :
    ∃ a > (0:ℝ), ∃ y : V → ℝ, (∀ i, 0 ≤ y i) ∧ positive y ⊂ positive x ∧
      y + realize (layer (positive x) a) = x := by
  obtain ⟨j,hj,small⟩ := Finset.exists_min_image (positive x) x ne
  have hp := (positive_iff x j).mp hj
  let y := x - realize (layer (positive x) (x j))
  have val (i) : y i = x i - if i ∈ positive x then x j else 0 := by
    rw [← layer_value]
    rfl
  refine ⟨x j,hp,y,?_,⟨?_,?_⟩,sub_add_cancel ..⟩
  · intro i
    rw [val,sub_nonneg]
    split
    · exact small _ ‹_›
    exact hx i
  · intro i hi
    by_contra h
    have hpos := (positive_iff y i).mp hi
    rw [val,ite_eq_right h,sub_zero] at hpos
    exact h ((positive_iff _ _).mpr hpos)
  intro h
  have hpos := (positive_iff y j).mp (h hj)
  rw [val,ite_eq_left hj,sub_self] at hpos
  exact lt_irrefl _ hpos

end Bary

end
end StructureCompetition.ProjectionBands
