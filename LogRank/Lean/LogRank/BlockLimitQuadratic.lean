module

public import LogRank.BlockFourthObstruct
public import LogRank.RootPriceTest

/-! A small quadratic price forces near preservation of short differences by the same linear map. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLimit

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BlockTilt BlockQuad BlockComm BlockMoment
variable {s t l α β ρ γ : ℝ}

variable [Fintype I] {a : X → I → ℝ}
  {R : Matrix I I ℝ} {D : I → Matrix I I ℝ}

theorem quadratic (h : Price R D l) (w v : I → ℝ) :
    (w ⬝ᵥ (fun j => (D j *ᵥ v) ⬝ᵥ w))^2 ≤ l * (w ⬝ᵥ w)^2 * (v ⬝ᵥ v) := by
  let z (j : I) := (D j *ᵥ v) ⬝ᵥ w
  have ha (j : I) : z j * z j ≤ (((D j)ᵀ *ᵥ w) ⬝ᵥ ((D j)ᵀ *ᵥ w))*(v ⬝ᵥ v) := by
    unfold z
    rw [← sq,dotProduct_comm,form]
    exact Angle.cs _ _
  have he : z ⬝ᵥ z ≤ l * (w ⬝ᵥ w)*(v ⬝ᵥ v) := by
    apply le_trans (sum_le_sum fun j _ => ha j)
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (h.2 _) (Angle.nn v)
  exact (Angle.cs w z).trans
    ((mul_le_mul_of_nonneg_left he (Angle.nn w)).trans_eq (by ring))

theorem residual (h : Price R D l) {x : X} (he : Expands a x R D)
    (i : X) (v : I → ℝ) :
    (v ⬝ᵥ (a i-a x) - (R *ᵥ v) ⬝ᵥ (a i-a x))^2 ≤
      l * ((a i-a x) ⬝ᵥ (a i-a x))^2 * (v ⬝ᵥ v) := by
  rw [he i v,add_sub_cancel_left]
  exact quadratic h _ _

end LogRank.BlockLimit
