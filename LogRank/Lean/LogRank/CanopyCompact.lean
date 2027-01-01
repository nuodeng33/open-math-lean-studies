module

public import LogRank.CanopyOffer

/-! A change of coordinates compacts the selected representation into the rank of its sign matrix. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Canopy

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {H J X Y Z : Type} [Fintype H] [Fintype J] [Fintype Z]
    {U V : Finset X} {T W : Finset Y} {K : ℕ} {c R δ L : ℝ}


open LogRankConjecture
variable {f : X → Y → Bool} {x : X → H → ℝ} {y : Y → H → ℝ}

theorem Fit.compressed [Fintype X] [Fintype Y] {r : ℕ} (h : Fit f U T c x y)
    (hr : (commMatrix f).rank ≤ r) :
    ∃ (d : ℕ) (u : X → Fin d → ℝ) (v : Y → Fin d → ℝ),
      d ≤ r+1 ∧ Fit f U T c u v := by
  let g := fun (i : U) (j : T) => f i j
  have hc := h.pos
  have hp : Blend.Price (Paths.signed g) c⁻¹ := by
    refine ⟨H,inferInstance,fun i => x i,fun j => c⁻¹ • y j,fun i => h.left i i.2,?_,?_⟩
    · intro j
      rw [Square.en_factor]
      exact mul_le_of_le_one_right (sq_nonneg _) (h.right _ j.2)
    intro i j
    rw [dotProduct_smul,smul_eq_mul,h.value i i.2 j j.2,inv_mul_cancel_left₀ hc.ne']
    rfl
  obtain ⟨d,u,v,hd,hu,hv,he⟩ := hp.short
  refine ⟨d,fun i => if hi : i ∈ U then u ⟨i,hi⟩ else 0,
    fun j => if hj : j ∈ T then c • v ⟨j,hj⟩ else 0,
    hd.trans_le ((Paths.signed_rank g).trans
      (Nat.add_le_add_right ((Matrix.rank_submatrix_le (commMatrix f)
        (fun i : U => i.val) (fun j : T => j.val)).trans hr) 1)),h.row,h.col,h.pos,?_,?_,?_⟩
  · intro i hi
    rw [dite_eq_left hi]
    exact hu _
  · intro j hj
    rw [dite_eq_left hj,Square.en_factor]
    exact (mul_le_mul_of_nonneg_left (hv _) (sq_nonneg _)).trans_eq
      (by rw [inv_pow,mul_inv_cancel₀ (by positivity)])
  intro i hi j hj
  rw [dite_eq_left hi,dite_eq_left hj,dotProduct_smul,smul_eq_mul,
    he (⟨i,hi⟩ : U) (⟨j,hj⟩ : T)]
  rfl

end LogRank.Canopy
