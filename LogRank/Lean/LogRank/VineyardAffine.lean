module

public import LogRank.VineyardBudget

/-! All Boolean traces on the chosen rows, including affine traces specified only after the choice. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open Finset Real
open scoped Classical
open Matrix Compression LogRankConjecture
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {D n k : ℕ} {r δ θ : ℝ} {z : X → I → ℝ}



def augmented (z : X → I → ℝ) : Matrix X (I ⊕ Unit) ℝ :=
  Matrix.of fun i => Sum.elim (z i) (fun _ => 1)

omit [Fintype X] in
theorem augmented_rank (z : X → I → ℝ) :
    (augmented z).rank ≤ Fintype.card I + 1 :=
  (rank_le_card_width _).trans_eq (by rw [Fintype.card_sum,Fintype.card_unit])

omit [Fintype X] in
theorem aff_mem (z : X → I → ℝ) (b : I → ℝ) (c : ℝ) :
    (fun x => c + z x ⬝ᵥ b) ∈ Submodule.span ℝ (Set.range (augmented z).col) := by
  rw [← Matrix.range_mulVecLin]
  refine ⟨Sum.elim b (fun _ => c),?_⟩
  ext x
  simp [mulVec,dotProduct,augmented,Fintype.sum_sum_type,add_comm]

variable {S : Finset X} {G : X → X → ℝ} {f : X → ℝ}

structure Trace (z : X → I → ℝ) (S : Finset X) (f : X → ℝ) : Prop where
  affine : ∃ (b : I → ℝ) (t : ℝ), ∀ x ∈ S, f x = t + z x ⬝ᵥ b
  values : ∀ x ∈ S, f x = -1 ∨ f x = 1
  varies : ∃ x ∈ S, ∃ y ∈ S, f x ≠ f y

omit [Fintype X] in
theorem Trace.away (h : Trace z S f) (c : ℝ) :
    ∃ B : Finset X, B ⊆ S ∧ Exposes (augmented z) S B ∧ ∀ x ∈ B, 1 ≤ |f x - c| := by
  let t : ℝ := if c < 0 then -1 else 1
  let B := S.filter fun x => f x ≠ t
  refine ⟨B,filter_subset _ _,?_,?_⟩
  · obtain ⟨b,a,ha⟩ := h.affine
    have he (x : X) (hx : x ∈ S) : a-t + z x ⬝ᵥ b = f x - t := by rw [ha x hx]; ring
    refine ⟨_,aff_mem z b (a-t),?_,fun x hx hne =>
      mem_filter.mpr ⟨hx,sub_ne_zero.mp ((he x hx) ▸ hne : f x - t ≠ 0)⟩⟩
    obtain ⟨x,hx,y,hy,hxy⟩ := h.varies
    by_cases h' : f x = t
    · exact ⟨y,hy,by rw [he y hy,← h']; exact sub_ne_zero.mpr hxy.symm⟩
    exact ⟨x,hx,by rw [he x hx]; exact sub_ne_zero.mpr h'⟩
  · intro x hx
    obtain ⟨hx,ht⟩ := mem_filter.mp hx
    by_cases hc : c < 0
    · rw [show t = -1 by simp [t,hc]] at ht
      rw [(h.values x hx).resolve_left ht]
      exact le_trans (by linarith : 1 ≤ (1:ℝ) - c) (le_abs_self _)
    rw [show t = 1 by simp [t,hc]] at ht
    rw [(h.values x hx).resolve_right ht]
    exact le_trans (by linarith : 1 ≤ -(-1 - c)) (neg_le_abs _)

end LogRank.Vineyard
