module

public import StructureCompetition.ProjectionBands.BaryLabels

/-! The barycenter map preserves mass on nonempty labels. -/
@[expose] public section
namespace StructureCompetition.ProjectionBands
open Set RealProjection Intrinsic.Marked
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]

namespace Bary

def part (l : Finset V → ℝ) (σ : Finset V) (i : V) :=
  if i ∈ σ then l σ / (σ.card : ℝ) else 0

def realize : (Finset V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun l i := ∑ σ, part l σ i
  map_add' l m := by
    funext i
    rw [Pi.add_apply,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ => by by_cases h : i ∈ σ <;> simp [part,h,add_div]
  map_smul' c l := by
    funext i
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by simp [part,mul_div_assoc,mul_ite]

variable {l : Finset V → ℝ} {σ : Finset V} {i : V}

omit [Fintype V] in
lemma part_nonneg (hn : ∀ σ, 0 ≤ l σ) (σ : Finset V) (i : V) :
    0 ≤ part l σ i := by
  unfold part
  split
  · exact div_nonneg (hn _) (Nat.cast_nonneg _)
  exact le_rfl

omit [Fintype V] in
lemma part_pos (hl : σ ∈ support l) (hi : i ∈ σ) : 0 < part l σ i := by
  rw [part,ite_eq_left hi]
  exact div_pos hl (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i,hi⟩))

lemma mass (hn : ∀ σ, 0 ≤ l σ) (he : ∀ σ ∈ support l, σ.Nonempty) :
    ∑ i, realize l i = ∑ σ, l σ := by
  change ∑ i, ∑ σ, part l σ i = _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [show (∑ i, part l σ i) = ∑ i ∈ σ, l σ / (σ.card : ℝ) by
    simp only [part,Finset.sum_ite_mem,Finset.univ_inter]]
  rw [Finset.sum_const,nsmul_eq_mul]
  rcases (hn σ).eq_or_lt with h|h
  · rw [← h,zero_div,mul_zero]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr
    (Finset.card_pos.mpr (he σ h)).ne')

variable {K : Set (V → ℝ)}

lemma image_normal (h : l ∈ carrier K) : normalized (realize l) :=
  ⟨fun i => Finset.sum_nonneg fun σ _ => part_nonneg h.1.1 σ i,
    (mass h.1.1 fun σ hs => (h.2.2 σ hs).1).trans h.1.2⟩

theorem image_support (h : l ∈ carrier K) (top : IsGreatest (support l) σ) :
    support (realize l) = (σ : Set V) := by
  ext i
  change 0 < ∑ τ, part l τ i ↔ i ∈ σ
  constructor
  · intro hp
    by_contra hi
    have he : ∑ τ, part l τ i = 0 := by
      refine Finset.sum_eq_zero fun τ _ => ?_
      rcases (h.1.1 τ).eq_or_lt with hz|hz
      · simp [part,← hz]
      exact ite_eq_right (fun hit => hi (top.2 hz hit))
    exact hp.ne he.symm
  intro hi
  exact Finset.sum_pos' (fun τ _ => part_nonneg h.1.1 τ i)
    ⟨σ,Finset.mem_univ σ,part_pos top.1 hi⟩

end Bary

end
end StructureCompetition.ProjectionBands
