module

public import LogRank.LayersTilt
public import LogRank.LayersBox

/-! Average dimension growth forces a pointwise price everywhere on a nonempty set of rows. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Layers

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
open LogRank.Halo
variable {X Y I J : Type} {n d r k : ℕ} {f : X → Y → Bool}
variable {U V : Submodule ℝ (X → ℝ)}
variable {E O G H : Matrix X X ℝ}
variable {a b s t : ℝ}

variable [Fintype X]

omit [Fintype X] in
theorem normal (h : Halo.Joint f E O) (ht : 0 ≤ t) :
    Halo.Joint f (t • E) (t • O) := by
  simpa only [zero_smul, add_zero] using combine h h ht (le_refl (0:ℝ))

theorem witness (h : covers f V U) (hm : 0 < finrank ℝ U)
    (ha : (finrank ℝ V : ℝ) ≤ a * (finrank ℝ U : ℝ))
    (p : X → ℝ) (hp : ∀ i, 0 < p i) :
    ∃ q ∈ feasible f V U, ∑ i, p i * (q.1 i i - a * q.2 i i) ≤ 0 := by
  obtain ⟨E,O,hj,hv,hu,hs,ht⟩ := weighted h hp
  let t := ∑ i, (E i i + O i i)
  have hm' : 0 < ∑ i, p i * O i i := ht.trans_gt (by positivity)
  obtain ⟨j,hj'⟩ : ∃ j, 0 < p j * O j j := by
    by_contra! hn
    exact hm'.not_ge (sum_nonpos (fun i _ => hn i))
  have hpos : 0 < t := by
    apply sum_pos' (fun i _ => add_nonneg hj.left.diag_nonneg hj.right.diag_nonneg)
    exact ⟨j,mem_univ _,add_pos_of_nonneg_of_pos hj.left.diag_nonneg
      (pos_of_mul_pos_right hj' (hp j).le)⟩
  refine ⟨(t⁻¹ • E,t⁻¹ • O), ⟨normal hj (inv_nonneg.mpr hpos.le),
    fun j => V.smul_mem _ (hv j), fun j => U.smul_mem _ (hu j), ?_⟩, ?_⟩
  · simp only [Matrix.smul_apply,smul_eq_mul,← mul_add,← Finset.mul_sum]
    exact inv_mul_cancel₀ hpos.ne'
  calc
    _ = ∑ i, t⁻¹ * (p i * E i i - a * (p i * O i i)) := by
      apply sum_congr rfl
      intro i _
      simp only [Matrix.smul_apply,smul_eq_mul]
      ring
    _ ≤ 0 := by
      rw [← Finset.mul_sum, sum_sub_distrib, ← Finset.mul_sum,hs,ht]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hpos.le) (sub_nonpos.mpr ha)

theorem support (h : covers f V U) (hm : 0 < finrank ℝ U)
    (ha : (finrank ℝ V : ℝ) ≤ a * (finrank ℝ U : ℝ)) :
    ∃ E O : Matrix X X ℝ, Halo.Joint f E O ∧
      (∀ j, E.col j ∈ V) ∧ (∀ j, O.col j ∈ U) ∧
      (∀ i, E i i ≤ a * O i i) ∧ ∃ i, 0 < O i i := by
  obtain ⟨⟨E,O⟩,⟨hj,hv,hu,hs⟩,he⟩ := select (witness h hm ha)
  refine ⟨E,O,hj,hv,hu,he,?_⟩
  by_contra! hn
  have hz : ∀ i, E i i + O i i ≤ 0 := by
    intro i
    have h₀ := (hn i).antisymm hj.right.diag_nonneg
    have h₁ : E i i ≤ a * O i i := he i
    rw [h₀, mul_zero] at h₁
    exact add_nonpos h₁ (hn i)
  exact one_pos.not_ge (hs ▸ sum_nonpos (fun i _ => hz i))

end LogRank.Layers
