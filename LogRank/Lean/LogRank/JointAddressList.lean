module

public import LogRank.JointAddressTransport
public import LogRank.RelayRead

/-! Every retained base input sees a short list of exceptional addresses for its own mask. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointAddress

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairBlock Angle SlotMove SlotMenu SlotMix PairLaw
variable {D L M T : Type} {s g ℓ : ℕ} {t ε : ℝ}

variable [Fintype X] [Fintype I]
  {R : Finset (X × Letters (2^s) d)} {P : Matrix ↥R I ℝ}
  {x : X} {z : (Fin s → Bool) ≃ Fin (2^s)}

def misses (z : (Fin s → Bool) ≃ Fin (2^s)) (P : Matrix ↥R I ℝ) (b : ℕ)
    (x : X) : Finset (Fin s → Bool) :=
  if h : x ∈ large R b then
    let a := Classical.choice (exists_encoding h)
    (univ.filter fun q => ¬ RelayRead.Good (a.mask P) q).image z.symm
  else ∅

theorem misses_bound (hp : ∀ i, P i ⬝ᵥ P i = 1) (hr : P.rank ≤ 2^k)
    (z : (Fin s → Bool) ≃ Fin (2^s)) (hx : x ∈ large R b) :
    (misses z P b x).card ≤ 2^18*(k+b+height (2^s*d+1)+1) := by
  rw [misses,dite_eq_left hx]
  let a := Classical.choice (exists_encoding hx)
  exact card_image_le.trans (RelayRead.list_bound (a.unit hp) (a.rank hr))

theorem read_of_miss (hx : x ∈ large R b) {w : Fin s → Bool}
    (hw : w ∉ misses z P b x) :
    ∃ a : Encoding R x b, RelayRead.Good (a.mask P) (z w) := by
  rw [misses,dite_eq_left hx] at hw
  refine ⟨Classical.choice (exists_encoding hx),?_⟩
  by_contra h
  exact hw (mem_image.mpr ⟨z w,mem_filter.mpr ⟨mem_univ _,h⟩,z.symm_apply_apply w⟩)

end LogRank.JointAddress
