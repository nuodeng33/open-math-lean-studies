import CmBasis

namespace CyclicCM
open Finset
variable {I : Type} [Fintype I] [DecidableEq I] (D : I → I → ℤ) (S : I ≃ I)

theorem shifted_column (i j : I) :
    right D S (one j) i = D i j + D i (S.symm j) - 1 := by
  have h : ∀ k, S k = j ↔ k = S.symm j := fun k => S.eq_symm_apply.symm
  unfold right
  rw [one_mass]
  simp [act,neighbors,one,mul_add,sum_add_distrib,h]

theorem costs (hd : ∀ i j, D i j = 0 ∨ D i j = 1) (i j : I) :
    |left S (one j) i| ≤ 1 ∧ |right D S (one j) i| ≤ 1 := by
  rw [shifted_column,left,one_mass]
  have h := hd i j
  have h' := hd i (S.symm j)
  simp only [neighbors,one,abs_le]
  split_ifs <;> omega

def byColumns (x y z : I → ℤ) : Prop :=
  (∀ i, ∑ j, z j * left S (one j) i = x i) ∧
  (∀ i, ∑ j, z j * right D S (one j) i = y i)

theorem basis {m : ℕ} (hs : Cycle S m) (h : columns D m)
    (hr : columns (fun i j => D j i) m) (x y : I → ℤ) :
    balanced D x y ↔ ∃! z, byColumns D S x y z := by
  simp only [byColumns,left_linear,right_linear,← funext_iff]
  exact parametrization D S hs h hr x y

end CyclicCM
