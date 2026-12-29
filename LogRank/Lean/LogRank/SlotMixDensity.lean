module

public import LogRank.SlotMixSignal
public import LogRank.SlotFidelity
public import LogRank.SlotPerturbBound

/-! The two normalized Grams share the same product reference after relabeling. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotMix

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real PairBlock StatePick SlotEntropy PairLaw
open scoped Kronecker
variable {D T : Type} {s t M : ℝ}

variable [Fintype X] [Fintype Y] [Fintype I] [Fintype J] [Fintype D]
  {a : X → D → ℝ} {b₀ : Y → D → ℝ} {P : Matrix X I ℝ} {Q : Matrix Y J ℝ}

theorem mean_prod (f : X × Y → ℝ) :
    mean f = mean (fun i => mean (fun j => f (i,j))) := by
  simp only [as_sum,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← Finset.sum_div,
    div_div,mul_comm (Fintype.card X:ℝ)]

omit [Fintype I] [Fintype J] in
theorem kronecker (P : Matrix X I ℝ) (Q : Matrix Y J ℝ) :
    density (P ⊗ₖ Q) = density P ⊗ₖ density Q := by
  ext i j
  simp only [density_entry,Matrix.kroneckerMap_apply]
  rw [mean_prod]
  simp only [mul_mul_mul_comm (P _ _) (Q _ _),PairLaw.times,PairLaw.times']

omit [Fintype I] [Fintype J] [Fintype D] in
theorem opposite (b₀ : Y → D → ℝ) (P : Matrix X I ℝ) (Q : Matrix Y J ℝ) :
    density (right b₀ P Q) =
      (density (signal b₀ Q) ⊗ₖ density P).submatrix (perm D I J) (perm D I J) := by
  rw [← kronecker]
  ext i j
  simp only [submatrix_apply,density_entry,as_sum]
  rw [Fintype.card_congr (Equiv.prodComm X Y)]
  exact congrArg (fun z : ℝ => z/(Fintype.card (Y × X):ℝ))
    (Equiv.sum_comp (Equiv.prodComm X Y)
      (fun u => left b₀ Q P u (perm D I J i) * left b₀ Q P u (perm D I J j)))

def white (D : Type) [Fintype D] := (Fintype.card D:ℝ)⁻¹ • (1 : Matrix D D ℝ)

omit [Fintype I] [Fintype J] in
theorem common (D : Type) [Fintype D] (P : Matrix X I ℝ) (Q : Matrix Y J ℝ) :
    (white D ⊗ₖ density P) ⊗ₖ density Q =
      ((white D ⊗ₖ density Q) ⊗ₖ density P).submatrix (perm D I J) (perm D I J) := by
  ext i j
  simp only [submatrix_apply,perm,Equiv.coe_fn_mk,Matrix.kroneckerMap_apply]
  rw [mul_right_comm]

theorem mass_one [Nonempty X] (hp : ∀ i, P i ⬝ᵥ P i = 1) :
    mass (batch P) = 1 := by
  rw [← mass_trans,mass,transpose_transpose,SlotMove.batch_cov]
  exact density_trace hp

end LogRank.SlotMix
