module

public import LogRank.BlockCommProtocol
public import LogRank.PairLawAverage

/-! Only the rank of an observed matrix is needed to bound the cost of an exceptional subspace. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockMoment

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BlockTilt BlockQuad BlockComm PairLaw
variable {s t l α β ρ γ : ℝ}

variable [Fintype I] {H R : Matrix I I ℝ}

def Project (H : Matrix I I ℝ) := Hᵀ = H ∧ H*H = H

theorem form (A : Matrix I I ℝ) (u v : I → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = (Aᵀ *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec,mulVec_transpose]

theorem Project.erase (h : Project R) (v : I → ℝ) :
    ((1-R) *ᵥ v) ⬝ᵥ ((1-R) *ᵥ v) ≤ v ⬝ᵥ v := by
  rw [sub_mulVec,one_mulVec]
  exact Jet.proj_residual h.1 h.2 _

theorem Project.plus (h : Project R) (v : I → ℝ) :
    ((1+R) *ᵥ v) ⬝ᵥ ((1+R) *ᵥ v) ≤ 4 * (v ⬝ᵥ v) := by
  rw [add_mulVec,one_mulVec]
  apply (pair_cap _ _).trans
  linarith only [show (R *ᵥ v) ⬝ᵥ (R *ᵥ v) ≤ v ⬝ᵥ v from Jet.proj_contractive h.1 h.2 v]

theorem Project.sum (h : Project H) (A : Matrix I I ℝ) :
    ∑ j, (A *ᵥ (1+H) j) ⬝ᵥ (A *ᵥ (1+H) j) ≤ 4 * mass A := by
  simp only [dotProduct]
  rw [sum_comm,mass_sum,mul_sum]
  apply sum_le_sum
  intro i _
  simp only [sq]
  change (∑ j, ((A i) ⬝ᵥ (1+H) j) * ((A i) ⬝ᵥ (1+H) j)) ≤ _
  simp_rw [dotProduct_comm (A i)]
  exact h.plus (A i)

theorem projection [Fintype X] (M : Matrix X I ℝ) :
    ∃ R : Matrix I I ℝ, Project R ∧ fee R ≤ (M.rank:ℝ) ∧ M*(1-R) = 0 := by
  obtain ⟨L,hs,he⟩ := Angle.projection Mᵀ
  let R := Mᵀ * L
  have hp : R*R = R := by unfold R; rw [← Matrix.mul_assoc,he]
  refine ⟨R,⟨hs,hp⟩,?_,?_⟩
  · have hm : mass R = (R.rank:ℝ) := by
      rw [mass,show Rᵀ = R from hs,hp,OrthogonalBound.trace _ hp]
    have ht : fee R = mass R := by simp only [fee,dotProduct,mass_sum,sq]
    rw [ht,hm]
    exact Nat.cast_le.mpr ((rank_mul_le_left _ _).trans (rank_transpose _).le)
  have hb := congrArg Matrix.transpose (show R*Mᵀ = Mᵀ from he)
  rw [transpose_mul,transpose_transpose,show Rᵀ = R from hs] at hb
  rw [Matrix.mul_sub,Matrix.mul_one,hb,sub_self]

end LogRank.BlockMoment
