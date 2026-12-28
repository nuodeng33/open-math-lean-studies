module

public import LogRank.JetAdvance

/-! Ordered tensor powers of a rectangular map preserve the product formulas for squared masses. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

open Compression
variable {I K L H : Type}

def matrixPower (A : Matrix H I ℝ) (g : ℕ) : Matrix (Fin g → H) (Fin g → I) ℝ :=
  Matrix.of fun x y => ∏ j, A (x j) (y j)

theorem matrixPower_apply [Fintype I] (A : Matrix H I ℝ) (g : ℕ) (v : I → ℝ) :
    matrixPower A g *ᵥ mono v g = mono (A *ᵥ v) g := by
  funext x
  simp only [mulVec,dotProduct,matrixPower,of_apply,mono,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun j : Fin g => fun i => A (x j) i * v i)).symm

theorem matrixPower_row [Fintype I] (A : Matrix H I ℝ) (g : ℕ) (x : Fin g → H) :
    en (matrixPower A g x) = ∏ j, en (A (x j)) := by
  rw [en_sum]
  calc
    _ = ∑ y : Fin g → I, ∏ j, (A (x j) (y j))^2 := by
      simp only [matrixPower,of_apply,Finset.prod_pow]
    _ = ∏ j : Fin g, ∑ i, (A (x j) i)^2 :=
      (Fintype.prod_sum (fun j : Fin g => fun i => (A (x j) i)^2)).symm
    _ = _ := by simp only [en_sum]

variable [Fintype H] [Fintype I]

theorem matrixPower_mass (A : Matrix H I ℝ) (g : ℕ) :
    Angle.mass (matrixPower A g) = Angle.mass A ^ g := by
  rw [mass_rows,mass_rows]
  simp only [matrixPower_row]
  rw [← Fintype.prod_sum (fun _ : Fin g => fun x => en (A x)),
    Finset.prod_const,card_univ,Fintype.card_fin]

theorem mass_kron [Fintype K] [Fintype L] (A : Matrix H I ℝ) (D : Matrix K L ℝ) :
    Angle.mass (kronecker A D) = Angle.mass A * Angle.mass D := by
  rw [mass_rows,mass_rows A,mass_rows D,Fintype.sum_prod_type,Finset.sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => en_pair (A i) (D j)

end LogRank.Jet
