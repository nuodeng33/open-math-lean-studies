module

public import LogRank.ExchangeHankel

/-! Polarization of the insertion identity and a second site application. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Exchange

open Finset Matrix Moment Compression
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

variable {B : Type} [DecidableEq A] [DecidableEq B] [Fintype B]
  {C : A → J → Matrix I O ℝ} {c : A → ℝ}

variable {p : Inputs A B J O → ℝ}


/-- The two emissions may act on different sites. Only the right array needs symmetry. -/
theorem orbit_pair {q r : (J × (B → J)) × I → ℝ} (hr : Symmetric r) :
    insertAll q ⬝ᵥ insertAll r = ((Fintype.card B:ℝ) + 1) *
        (q ⬝ᵥ r + ∑ b, q ⬝ᵥ pull (some b) r) := by
  have he : ∀ b, pull b q ⬝ᵥ insertAll r = q ⬝ᵥ insertAll r := by
    intro b
    exact (congrArg (fun v => pull b q ⬝ᵥ v) (invariant hr b).symm).trans
      (pull_pair b _ _)
  conv_lhs => lhs; rw [insertAll]
  rw [sum_dotProduct]
  simp only [he,sum_const,nsmul_eq_mul,card_univ,Fintype.card_option,Nat.cast_add,Nat.cast_one]
  rw [insertAll,dotProduct_sum,Fintype.sum_option]
  rfl

/-- Apply the transpose of the emitted operator for the fixed symbol k. -/
def twiceAt (C : A → J → Matrix I O ℝ) (p : Inputs A B J O → ℝ) (a : A) (k : J)
    (x : (J × (B → J)) × (A → O)) :=
  (placed C a x.1.1 k *ᵥ atSlot p x.1.2) x.2

omit [Fintype B] [Fintype J] [DecidableEq B] in
theorem twice_sym (hp : SymInput p) (a : A) (k : J) : Symmetric (twiceAt C p a k) := by
  intro i j z e
  have he : atSlot p (z ∘ e) = atSlot p z := funext fun w => hp z w e
  simp only [twiceAt,he]

omit [Fintype J] [DecidableEq B] [Fintype B] in
theorem twice_trans (C : A → J → Matrix I O ℝ) (p : Inputs A B J O → ℝ)
    (a : A) (k : J) (u : J × (B → J)) :
    atSlot (twiceAt C p a k) u = (slot a (C a k))ᵀ *ᵥ atSlot (emit C p a) u := by
  funext z
  simp only [twiceAt,lifted,swap,← mulVec_mulVec,atSlot]
  rfl

end LogRank.Exchange
