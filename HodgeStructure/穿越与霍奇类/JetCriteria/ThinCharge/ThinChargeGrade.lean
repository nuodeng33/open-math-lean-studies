import ThinChargeAtom

/-! Explicit integer degrees on the recursed left-ordered products. -/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section
namespace ThinCharge.Packet

variable {X Y Z U : Type}

def Moves (u : X → ℤ) (v : Y → ℤ) (A : Matrix X Y ℂ) (l : ℤ) : Prop :=
  ∀ i j, A i j ≠ 0 → u i = v j + l

theorem Moves.sum {u : X → ℤ} {v : Y → ℤ} {A B : Matrix X Y ℂ} {l : ℤ}
    (ha : Moves u v A l) (hb : Moves u v B l) : Moves u v (A+B) l := by
  intro i j h
  by_cases hi : A i j = 0
  · exact hb i j (by rwa [Matrix.add_apply, hi, zero_add] at h)
  · exact ha i j hi

theorem Moves.kr {u : X → ℤ} {v : Y → ℤ} {z : Z → ℤ} {w : U → ℤ}
    {A : Matrix X Y ℂ} {B : Matrix Z U ℂ} {l r : ℤ}
    (ha : Moves u v A l) (hb : Moves z w B r) :
    Moves (fun p : X × Z => u p.1 + z p.2) (fun p : Y × U => v p.1 + w p.2)
      (A ⊗ₖ B) (l+r) := by
  rintro ⟨i,k⟩ ⟨j,t⟩ h
  rw [kronecker_apply] at h
  have eq := ha i j (left_ne_zero_of_mul h)
  have eq' := hb k t (right_ne_zero_of_mul h)
  dsimp only
  omega

theorem Moves.adj {u : X → ℤ} {v : Y → ℤ} {A : Matrix X Y ℂ} {l : ℤ}
    (ha : Moves u v A l) : Moves v u Aᴴ (-l) := by
  intro j i h
  have e := ha i j (by intro he; exact h (by simp [he]))
  omega

theorem moves_id [DecidableEq X] (u : X → ℤ) : Moves u u (1 : Matrix X X ℂ) 0 := by
  intro i j h
  by_cases e : i = j
  · simp [e]
  · exact False.elim (h (Matrix.one_apply_ne e))

theorem Moves.mul [Fintype Y] {u : X → ℤ} {v : Y → ℤ} {w : Z → ℤ}
    {A : Matrix X Y ℂ} {B : Matrix Y Z ℂ} {l r : ℤ}
    (ha : Moves u v A l) (hb : Moves v w B r) : Moves u w (A*B) (l+r) := by
  intro i j h
  by_contra hn
  apply h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_contra hk
  have eq := ha i k (left_ne_zero_of_mul hk)
  have eq' := hb k j (right_ne_zero_of_mul hk)
  omega

end ThinCharge.Packet
