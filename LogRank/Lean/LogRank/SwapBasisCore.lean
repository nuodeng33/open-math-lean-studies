module

public import LogRank.BlockCommScale

/-! Separate alphabets for the signs and for the differences in each step. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SwapBasis

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real BlockTilt BlockQuad BlockComm ColumnCost
variable {s t l ρ : ℝ}

variable [Fintype I] [Fintype J] {a : X → I → ℝ} {g : X → J → ℝ}
  {x : X} {D : J → Matrix I I ℝ}

/-- Each difference in the signal is read from differences in a separate
alphabet, with the *uncentered* signal as the other factor. -/
def Reads (a : X → I → ℝ) (g : X → J → ℝ) (x : X) (D : J → Matrix I I ℝ) :=
  ∀ i v, v ⬝ᵥ (a i - a x) = (g i - g x) ⬝ᵥ (fun j => (D j *ᵥ v) ⬝ᵥ a i)

def Budget (D : J → Matrix I I ℝ) (l : ℝ) :=
  ∀ u, ∑ j, ((D j)ᵀ *ᵥ u) ⬝ᵥ ((D j)ᵀ *ᵥ u) ≤ l * (u ⬝ᵥ u)

def closeAt (a : X → I → ℝ) (x : X) (D : J → Matrix I I ℝ) (v : I → ℝ) :=
  fun j => a x ⬝ᵥ (D j *ᵥ v)

theorem Reads.center (he : Reads a g x D) (i : X) (v : I → ℝ) :
    v ⬝ᵥ (a i - a x) = closeAt a x D v ⬝ᵥ (g i - g x) +
       (g i-g x) ⬝ᵥ (fun j => (D j *ᵥ v) ⬝ᵥ (a i-a x)) := by
  rw [he i v,dotProduct_comm (closeAt a x D v),← dotProduct_add]
  congr 1
  ext j
  rw [Pi.add_apply,closeAt,dotProduct_comm (a x),dotProduct_sub]
  ring

def chain (D : J → Matrix I I ℝ) (B : Y → I → ℝ) (p : Y × J) :=
  D p.2 *ᵥ B p.1

theorem Budget.next [Fintype Y] {B : Y → I → ℝ} (hd : Budget D l) (ht : 0 ≤ t)
    (H : Upper B t) : Upper (chain D B) (t*l) := by
  intro v
  rw [Fintype.sum_prod_type,sum_comm,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hd v) ht)
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  simpa only [chain,dotProduct_mulVec,mulVec_transpose] using H ((D j)ᵀ *ᵥ v)

theorem Budget.finish [Fintype Y] {B : Y → I → ℝ} (hd : Budget D l) (ht : 0 ≤ t)
    (H : Upper B t) (ha : a x ⬝ᵥ a x = 1) :
    ∑ y, closeAt a x D (B y) ⬝ᵥ closeAt a x D (B y) ≤ t*l := by
  have h := hd.next ht H (a x)
  rw [ha,mul_one,Fintype.sum_prod_type] at h
  simpa only [dotProduct,chain,closeAt,sq] using h

end LogRank.SwapBasis
