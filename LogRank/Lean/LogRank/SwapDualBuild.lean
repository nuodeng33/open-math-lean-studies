module

public import LogRank.SwapDualMap
public import LogRank.SwapDualCoefficient

/-! One extension represents all signed point tests at the chosen anchor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SwapDual

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real Angle BlockTilt BlockQuad BlockComm SwapBasis
variable {s t l ρ : ℝ}

variable [Fintype I] [Fintype J] [Fintype X]
  {a : X → I → ℝ} {g : X → J → ℝ} {x : X}

def blocks (A : Matrix I (I × J) ℝ) (j : J) : Matrix I I ℝ :=
  Matrix.of fun b c => A b (c,j)

omit [Fintype J] in
theorem blocks_at (A : Matrix I (I × J) ℝ) (u : I → ℝ) (j : J) (c : I) :
    ((blocks A j)ᵀ *ᵥ u) c = (Aᵀ *ᵥ u) (c,j) := rfl

theorem blocks_sum (A : Matrix I (I × J) ℝ) (u : I → ℝ) :
    ∑ j, ((blocks A j)ᵀ *ᵥ u) ⬝ᵥ ((blocks A j)ᵀ *ᵥ u) =
      (Aᵀ *ᵥ u) ⬝ᵥ (Aᵀ *ᵥ u) := by
  simp only [dotProduct,Fintype.sum_prod_type,blocks_at]
  rw [sum_comm]

theorem blocks_read (A : Matrix I (I × J) ℝ) (u v : I → ℝ) (w : J → ℝ) :
    (Aᵀ *ᵥ u) ⬝ᵥ tensor v w =
      w ⬝ᵥ (fun j => (blocks A j *ᵥ v) ⬝ᵥ u) := by
  have he (j : J) : (blocks A j *ᵥ v) ⬝ᵥ u =
      ∑ c, (Aᵀ *ᵥ u) (c,j)*v c := by
    rw [dotProduct_comm,dotProduct_mulVec,← mulVec_transpose]
    rfl
  simp_rw [he]
  simp only [dotProduct,Fintype.sum_prod_type,tensor,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem Bound.build (hs : 0 ≤ s) (hf : Bound a g x s) :
    ∃ D, Reads a g x D ∧ Budget D (s^2) := by
  obtain ⟨L,hL,hl⟩ := extend_nuclear (test a g x) (response a x) hs hf
  refine ⟨blocks (coeff L),?_,?_⟩
  · intro i v
    have hh := hL (Pi.single i v)
    rw [test_at,response_at,coeff_read,blocks_read] at hh
    exact hh.symm
  intro u
  rw [blocks_sum]
  exact coeff_bound L hl u

theorem Bound.ready (hf : Bound a g x (√k)) : Ready a g x k := by
  obtain ⟨D,he,hb⟩ := hf.build (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity)] at hb
  exact ⟨D,he,hb⟩

end LogRank.SwapDual
