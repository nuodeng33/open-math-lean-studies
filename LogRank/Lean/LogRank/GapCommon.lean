module

public import LogRank.ExchangeHankel

/-! Products with a common right factor have a better mixed estimate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Gap

open Finset Matrix Moment Compression Exchange
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

variable {B : Type} [DecidableEq A] [DecidableEq B] [Fintype B]
  {M : J → Matrix I O ℝ} {p : Inputs A B J O → ℝ}

/-- A common readout makes the two free indices of the Gram matrix interchangeable. -/
def Uncrossed (M : J → Matrix I O ℝ) :=
  ∀ j k, (M j)ᵀ * M k = (M k)ᵀ * M j

omit [Fintype J] [Fintype O] in
theorem rank_one (f : J → I → ℝ) (w : O → ℝ)
    (h : ∀ j i o, M j i o = f j i * w o) : Uncrossed M := by
  intro j k
  ext x y
  rw [Matrix.mul_apply,Matrix.mul_apply]
  exact sum_congr rfl fun _ _ => by simp only [transpose_apply,h]; ring

omit [Fintype J] in
theorem placed_comm (h : Uncrossed M) (a : A) (j k : J) :
    (slot a (M j))ᵀ * slot a (M k) = (slot a (M k))ᵀ * slot a (M j) := by
  rw [slot_gram,slot_gram,h j k]

theorem diagonal (h : Uncrossed M) (a : A) (q : J × (A → O) → ℝ) :
    crossed (fun _ => M) a q = en (∑ j, slot a (M j) *ᵥ atSlot q j) := by
  rw [crossed,en,sum_dotProduct]
  refine sum_congr rfl fun j _ => ?_
  rw [dotProduct_sum]
  refine sum_congr rfl fun k _ => ?_
  have hd (u v : J) :
      (slot a (M u) *ᵥ atSlot q j) ⬝ᵥ (slot a (M v) *ᵥ atSlot q k) =
        atSlot q j ⬝ᵥ ((slot a (M u))ᵀ * slot a (M v)) *ᵥ atSlot q k := by
    rw [← mulVec_mulVec,adjoint (slot a (M u))ᵀ,transpose_transpose]
  rw [hd,hd,placed_comm h]

end LogRank.Gap
