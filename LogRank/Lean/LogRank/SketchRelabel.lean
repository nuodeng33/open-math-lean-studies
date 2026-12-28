module

public import LogRank.ShrinkPair

/-! Changing the coordinate names of an approximation. The
alternating permutation crosses just the two right factors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Compression

open Finset Matrix Angle Real
variable {I J X Y Z H L : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype H] [Fintype L] {A B C D P Q : Matrix I I ℝ} {M : Matrix I J ℝ}
    {a b t s d r : ℝ} {g n m : ℕ}


open scoped Kronecker

theorem en_comp (σ : I ≃ J) (v : J → ℝ) :
    en (v ∘ σ) = en v := by
  rw [en_sum,en_sum]
  exact Fintype.sum_equiv σ _ _ (fun _ => rfl)

theorem mass_relabel (P : Matrix I I ℝ) (σ : J ≃ I) :
    mass (P.submatrix σ σ) = mass P := by
  rw [mass_rows,mass_rows]
  apply Fintype.sum_equiv σ
  intro j
  exact en_comp σ (P (σ j))

theorem Sketch.rename {v : X → I → ℝ} {w : X → J → ℝ} (h : Sketch v d a)
    (σ : I ≃ J) (he : ∀ x, w x ∘ σ = v x) : Sketch w d a := by
  obtain ⟨P,hp,h⟩ := h
  refine ⟨P.submatrix σ.symm σ.symm,(mass_relabel P σ.symm).le.trans hp,?_⟩
  apply le_trans _ h
  apply sum_le_sum
  intro i _
  rw [← en_comp σ,submatrix_mulVec_equiv,Equiv.symm_symm,he]
  exact le_of_eq (congrArg en (by ext j; simp [← he]))

def exchange (I J : Type) : ((I × J) × (I × J)) ≃ ((I × J) × (I × J)) where
  toFun i := ((i.1.1,i.2.2),(i.2.1,i.1.2))
  invFun i := ((i.1.1,i.2.2),(i.2.1,i.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype I] [Fintype J] in
theorem crossed (v v' : I → ℝ) (w w' : J → ℝ) :
    pair (pair v w) (pair v' w') ∘ (exchange I J).symm =
      pair (pair v w') (pair v' w) := by
  ext ⟨⟨a,b⟩,⟨c,d⟩⟩
  change v a * w d * (v' c * w' b) = v a * w' b * (v' c * w d)
  ring

end LogRank.Compression
