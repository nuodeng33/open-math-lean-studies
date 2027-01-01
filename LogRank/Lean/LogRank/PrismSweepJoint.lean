module

public import LogRank.PrismSweepBase

/-! Two unrelated lists can be prepared inside a single span of at most the sum of their ranks. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PrismSweep

open Finset Real Matrix Jet Moment
open scoped Classical
variable {K e q r d p t : ℕ}

open PaneFlow (joint joint_short)
variable {H L Y : Type} [Fintype H] [Fintype L]
    {v : Y → H → ℝ} {w : Y → L → ℝ} {U T : Finset Y}

theorem joint_rank (v : Y → H → ℝ) (w : Y → L → ℝ) :
    listRank (joint v w) ≤ listRank v + listRank w := by
  let P : (H → ℝ) →ₗ[ℝ] (H ⊕ L → ℝ) := {
    toFun x := Sum.elim x 0
    map_add' x y := by funext i; cases i <;> simp
    map_smul' a x := by funext i; cases i <;> simp }
  let R : (L → ℝ) →ₗ[ℝ] (H ⊕ L → ℝ) := {
    toFun x := Sum.elim 0 x
    map_add' x y := by funext i; cases i <;> simp
    map_smul' a x := by funext i; cases i <;> simp }
  have he : joint v w = fun i => (1/2:ℝ) • (P (v i) + R (w i)) := by
    funext i a
    cases a <;> simp [joint,P,R]
  rw [he]
  exact (listRank_smul (fun _ => (1/2:ℝ)) (fun i => P (v i) + R (w i))).trans
    ((listRank_add (fun i => P (v i)) (fun i => R (w i))).trans
      (Nat.add_le_add (listRank_map P v) (listRank_map R w)))

theorem decompose {c : ℝ} (h : Regular c (joint v w) U) :
    Regular c (fun i => (1/2:ℝ) • v i) U ∧ Regular c (fun i => (1/2:ℝ) • w i) U := by
  let P : Matrix H (H ⊕ L) ℝ := Matrix.fromCols 1 0
  let R : Matrix L (H ⊕ L) ℝ := Matrix.fromCols 0 1
  have hp (u : H ⊕ L → ℝ) : P *ᵥ u = fun j => u (.inl j) := by
    funext j
    simp [P,mulVec,dotProduct,Fintype.sum_sum_type,Matrix.one_apply,ite_mul]
  have hr (u : H ⊕ L → ℝ) : R *ᵥ u = fun j => u (.inr j) := by
    funext j
    simp [R,mulVec,dotProduct,Fintype.sum_sum_type,Matrix.one_apply,ite_mul]
  have hp' : Contractive P := by
    intro u
    rw [test,hp,dotProduct,dotProduct,Fintype.sum_sum_type]
    exact le_add_of_nonneg_right (Angle.nn (fun j => u (.inr j)))
  have hr' : Contractive R := by
    intro u
    rw [test,hr,dotProduct,dotProduct,Fintype.sum_sum_type]
    exact le_add_of_nonneg_left (Angle.nn (fun j => u (.inl j)))
  exact ⟨rank_regular_image h hp' (fun i => by rw [hp]; rfl),
    rank_regular_image h hr' (fun i => by rw [hr]; rfl)⟩

end LogRank.PrismSweep
