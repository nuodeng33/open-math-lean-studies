module

public import LogRank.PeriodPrepare
public import LogRank.PairPowers

/-! Ordinary tensor powers of orthogonal projections and their action on pure tensors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {A B I J G X Y : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [Fintype G] [Fintype X] [Fintype Y] {p q k t n : ℕ}

open Module
variable {U : Angle.Functions J} {h m c : ℕ}

def lift (P : Matrix J J ℝ) (m : ℕ) : Matrix (Fin m → J) (Fin m → J) ℝ :=
  Matrix.of fun i j => ∏ a, P (i a) (j a)

theorem lift_action (P : Matrix J J ℝ) (w : J → ℝ) (m : ℕ) :
    lift P m *ᵥ mono w m = mono (P *ᵥ w) m := by
  funext i
  simp only [mono,Matrix.mulVec,dotProduct,lift,Matrix.of_apply,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun a : Fin m => fun j => P (i a) j * w j)).symm

theorem lift_mul (P Q : Matrix J J ℝ) (m : ℕ) :
    lift P m * lift Q m = lift (P*Q) m := by
  ext i j
  simp only [Matrix.mul_apply,lift,Matrix.of_apply,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun a : Fin m => fun k => P (i a) k * Q k (j a))).symm

theorem lift_short (F : Angle.Frame U) (m : ℕ) : Contractive (lift F.op m) := by
  apply Jet.proj_contractive
  · ext i j
    simp only [lift,transpose_apply,Matrix.of_apply]
    apply prod_congr rfl
    intro a _
    exact congrArg (fun M => M (i a) (j a)) F.trans
  · rw [lift_mul,show F.op * F.op = F.op from F.idem]

theorem lift_evaluate (F : Angle.Frame U) (m : ℕ) (w : J → ℝ) :
    en (lift F.op m *ᵥ mono w m) = en (F.op *ᵥ w) ^ m := by
  rw [lift_action,en_mono]

end LogRank.Periods
