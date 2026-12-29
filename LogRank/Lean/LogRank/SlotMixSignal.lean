module

public import LogRank.SlotMoveExample
public import LogRank.SlotVariance
public import LogRank.SlotFidelityTensor
public import LogRank.VolumePermute

/-! Place the two vector lists on a common three-factor space. -/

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

def signal (a : X → D → ℝ) (P : Matrix X I ℝ) : Matrix X (D × I) ℝ :=
  Matrix.of fun i p => a i p.1 * P i p.2

def perm (D I J : Type) : (D × I) × J ≃ (D × J) × I where
  toFun p := ((p.1.1,p.2),p.1.2)
  invFun p := ((p.1.1,p.2),p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def left (a : X → D → ℝ) (P : Matrix X I ℝ) (Q : Matrix Y J ℝ) :=
  signal a P ⊗ₖ Q

def right (b₀ : Y → D → ℝ) (P : Matrix X I ℝ) (Q : Matrix Y J ℝ) :=
  (left b₀ Q P).submatrix (Equiv.prodComm X Y) (perm D I J)

omit [Fintype X] [Fintype Y] in
theorem cross (a : X → D → ℝ) (b₀ : Y → D → ℝ)
    (P : Matrix X I ℝ) (Q : Matrix Y J ℝ) (i x : X) (j y : Y) :
    left a P Q (i,j) ⬝ᵥ right b₀ P Q (x,y) =
      a i ⬝ᵥ b₀ y * (Q j ⬝ᵥ Q y) * (P x ⬝ᵥ P i) := by
  simp only [left,right,signal,perm,Equiv.coe_fn_mk,submatrix_apply,Equiv.prodComm_apply,Prod.swap_prod_mk,
    dotProduct,Fintype.sum_prod_type,kroneckerMap_apply,of_apply,Finset.sum_mul]
  simp only [Finset.mul_sum]
  simp only [Finset.sum_mul]
  apply sum_congr rfl
  intro p _
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [Fintype X] [Fintype Y] in
theorem left_unit (ha : ∀ i, a i ⬝ᵥ a i = 1) (hp : ∀ i, P i ⬝ᵥ P i = 1)
    (hq : ∀ j, Q j ⬝ᵥ Q j = 1) (p : X × Y) :
    left a P Q p ⬝ᵥ left a P Q p = 1 := by
  suffices left a P Q p ⬝ᵥ left a P Q p =
      (a p.1 ⬝ᵥ a p.1) * (P p.1 ⬝ᵥ P p.1) * (Q p.2 ⬝ᵥ Q p.2) by rw [this,ha,hp,hq,one_mul,one_mul]
  simp only [left,signal,dotProduct,Fintype.sum_prod_type,kroneckerMap_apply,of_apply,
    Finset.sum_mul]
  simp only [Finset.mul_sum]
  simp only [Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [Fintype X] [Fintype Y] in
theorem right_unit (hb : ∀ y, b₀ y ⬝ᵥ b₀ y = 1) (hp : ∀ i, P i ⬝ᵥ P i = 1)
    (hq : ∀ j, Q j ⬝ᵥ Q j = 1) (p : X × Y) :
    right b₀ P Q p ⬝ᵥ right b₀ P Q p = 1 := by
  exact (Equiv.sum_comp (perm D I J) (fun j =>
    left b₀ Q P p.swap j * left b₀ Q P p.swap j)).trans (left_unit hb hq hp _)

end LogRank.SlotMix
