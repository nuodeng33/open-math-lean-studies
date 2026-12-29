module

public import LogRank.BlockLimitPull

/-! Distances in every normalized representation of the equality function are fixed by the table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLimit

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BlockTilt BlockQuad BlockComm BlockMoment
variable {s t l α β ρ γ : ℝ}

variable [Fintype I] {a : Fin n → I → ℝ}
  {R : Matrix I I ℝ} {D : I → Matrix I I ℝ}

variable {B : Fin n → I → ℝ}

def equal (n : ℕ) (i j : Fin n) := decide (i = j)

omit [Fintype I] in
theorem signed (i j : Fin n) :
    Paths.signed (equal n) i j = 1 - (if i = j then 2 else 0) := by
  by_cases h : i = j <;> norm_num [Paths.signed,equal,h]

theorem diff (H : Labels (equal n) a B h) (i j : Fin n) (v : I → ℝ) :
    (n:ℝ)*(v ⬝ᵥ (a i-a j)) = 2*((v ⬝ᵥ B j)-(v ⬝ᵥ B i)) := by
  have he (u : Fin n) : (n:ℝ)*(v ⬝ᵥ a u) =
      (∑ y, v ⬝ᵥ B y) - 2*(v ⬝ᵥ B u) := by
    have hp := pull H u v
    rw [Fintype.card_fin] at hp
    rw [← hp]
    simp_rw [signed,sub_mul,one_mul,ite_mul,zero_mul]
    simp [sum_sub_distrib]
  rw [dotProduct_sub,mul_sub,he,he]
  ring

theorem equidistant (H : Labels (equal n) a B h) (i j : Fin n) (he : i ≠ j) :
    (n:ℝ)*((a i-a j) ⬝ᵥ (a i-a j)) = 8 := by
  rw [diff H,sub_dotProduct,sub_dotProduct,dotProduct_comm (a i),dotProduct_comm (a j),
    dotProduct_comm (a i),dotProduct_comm (a j),H.sign,H.sign,H.sign,H.sign]
  norm_num [signed,he,Ne.symm he]

theorem dist (H : Labels (equal n) a B h) (hn : 0 < n) (i j : Fin n) :
    (a i-a j) ⬝ᵥ (a i-a j) ≤ 8/(n:ℝ) := by
  by_cases he : i = j
  · rw [he,sub_self,zero_dotProduct]
    positivity
  rw [le_div_iff₀ (by positivity),mul_comm,equidistant H i j he]

end LogRank.BlockLimit
