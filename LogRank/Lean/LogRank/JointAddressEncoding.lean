module

public import LogRank.JointAddressFibers

/-! Each retained fiber gives one full word mask. The rank increases by at most the covering number. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointAddress

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairBlock Angle SlotMove SlotMenu SlotMix PairLaw
variable {D L M T : Type} {s g ℓ : ℕ} {t ε : ℝ}

variable {R : Finset (X × Letters m d)} {x : X}

/-- Choose the translations once for this fiber, without seeing an address
or the other fiber. -/
structure Encoding (R : Finset (X × Letters m d)) (x : X) (b : ℕ) where
  move : Fin (2^b*(m*d+1)) → Letters m d
  pick : Letters m d → Fin (2^b*(m*d+1))
  inside : ∀ u, (x,RelayCover.xor u (move (pick u))) ∈ R

theorem in_section [Fintype Y] {Z : Finset (X × Y)} {y : Y} (h : y ∈ sectionAt Z x) :
    (x,y) ∈ Z := (mem_filter.mp h).2

theorem exists_encoding [Fintype X] (hx : x ∈ large R b) :
    Nonempty (Encoding R x b) := by
  obtain ⟨v,e,h⟩ := RelayCover.cover (mem_filter.mp hx).2
  exact ⟨v,e,fun u => in_section (h u)⟩

namespace Encoding

def point (c : Encoding R x b) (u : Letters m d) : ↥R :=
  ⟨(x,RelayCover.xor u (c.move (c.pick u))),c.inside u⟩

theorem letter (c : Encoding R x b) (u : Letters m d) (q : Fin m) :
    (c.point u).val.2 q = Walsh.plus (u q) (c.move (c.pick u) q) := rfl

variable [Fintype I] {P : Matrix ↥R I ℝ}

def mask (c : Encoding R x b) (P : Matrix ↥R I ℝ) :=
  marked c.pick (P.submatrix c.point id)

theorem unit (c : Encoding R x b) (hp : ∀ i, P i ⬝ᵥ P i = 1) (u : Letters m d) :
    c.mask P u ⬝ᵥ c.mask P u = 1 :=
  marked_unit c.pick (P := P.submatrix c.point id) (fun v => hp (c.point v)) u

theorem rank (c : Encoding R x b) (hr : P.rank ≤ 2^k) :
    (c.mask P).rank ≤ 2^(k+b+height (m*d+1)) := by
  apply (marked_rank c.pick _).trans
  rw [Fintype.card_fin,pow_add,pow_add,mul_assoc]
  exact Nat.mul_le_mul ((rank_submatrix_le _ _ _).trans hr)
    (Nat.mul_le_mul_left _ (lt_two_height _).le)

end Encoding

end LogRank.JointAddress
