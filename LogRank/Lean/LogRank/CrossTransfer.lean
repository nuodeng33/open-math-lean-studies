module

public import LogRank.SketchRelabel

/-! A response on a crossed pair can be used on two complete samples.
The other two factors are transmitted without change in the linear map. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Compression

open Finset Matrix Angle Real
variable {I J X Y Z H L : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype H] [Fintype L] {A B C D P Q : Matrix I I ℝ} {M : Matrix I J ℝ}
    {a b t s d r : ℝ} {g n m : ℕ}


open scoped Kronecker
variable {T : Matrix Z (I × J) ℝ}

def transfer [DecidableEq I] [DecidableEq J] (T : Matrix Z (I × J) ℝ) :=
  (T ⊗ₖ (1 : Matrix (I × J) (I × J) ℝ)).submatrix id (exchange I J)

variable [DecidableEq I] [DecidableEq J]

omit [Fintype Z] in
theorem travel (T : Matrix Z (I × J) ℝ) (v v' : I → ℝ) (w w' : J → ℝ) :
    transfer T *ᵥ pair (pair v w) (pair v' w') =
     pair (T *ᵥ pair v w') (pair v' w) := by
  rw [transfer,submatrix_mulVec_equiv,crossed,apply_pair,one_mulVec,Function.comp_id]

theorem travel_back (T : Matrix Z (I × J) ℝ) (v : I → ℝ) (w : J → ℝ) (k : Z → ℝ) :
    (transfer T)ᵀ *ᵥ pair k (pair v w) =
      pair (Tᵀ *ᵥ k) (pair v w) ∘ exchange I J := by
  have he : (transfer T)ᵀ =
      (Tᵀ ⊗ₖ (1 : Matrix (I × J) (I × J) ℝ)).submatrix
        (exchange I J) (Equiv.refl (Z × (I × J))) := by
    ext i j
    change T j.1 _ * (1 : Matrix (I × J) (I × J) ℝ) j.2 _ =
      T j.1 _ * (1 : Matrix (I × J) (I × J) ℝ) _ j.2
    simp only [Matrix.one_apply,eq_comm]
  rw [he,submatrix_mulVec_equiv,Equiv.refl_symm,Equiv.coe_refl,Function.comp_id,
      apply_pair,one_mulVec]

theorem travel_error (T : Matrix Z (I × J) ℝ) {v : I → ℝ} {w : J → ℝ}
    (hv : en v = 1) (hw : en w = 1) (k : Z → ℝ) :
    en (pair (pair v w) (pair v w) - (transfer T)ᵀ *ᵥ pair k (pair v w)) =
    en (pair v w - Tᵀ *ᵥ k) := by
  have he : pair (pair v w) (pair v w) ∘ exchange I J = pair (pair v w) (pair v w) :=
    crossed v v w w
  rw [travel_back]
  have hΔ : pair (pair v w) (pair v w) - pair (Tᵀ *ᵥ k) (pair v w) ∘ exchange I J =
      pair (pair v w - Tᵀ *ᵥ k) (pair v w) ∘ exchange I J := by
    conv_lhs => lhs; rw [← he]
    ext i
    exact (sub_mul _ _ _).symm
  rw [hΔ,en_comp,en_pair,en_pair,hv,hw,mul_one,mul_one]

omit [DecidableEq I] [DecidableEq J] in
theorem cross_recovery {v : X → I → ℝ} {w : X → J → ℝ}
    (hv : ∀ x, en (v x) = 1) (hw : ∀ x, en (w x) = 1) (hs : 0 < s)
    (hd : ∀ i, ∃ k, en (pair (v i) (w i) - Tᵀ *ᵥ k) + s * en k ≤ a)
    (hi : (∑ i, ∑ j, en (T *ᵥ pair (v i) (w j))) ≤ (Fintype.card X:ℝ)^2 * s * r) :
    Recovery (fun i => pair (v i) (w i)) r a := by
  classical
  refine ⟨_,inferInstance,transfer T,s,hs,fun i => ?_,?_⟩
  · obtain ⟨k,hk⟩ := hd i
    refine ⟨pair k (pair (v i) (w i)),?_⟩
    rw [travel_error T (hv i) (hw i),en_pair,en_pair,hv,hw,mul_one,mul_one]
    exact hk
  simpa only [travel,en_pair,hv,hw,mul_one] using hi

end LogRank.Compression
