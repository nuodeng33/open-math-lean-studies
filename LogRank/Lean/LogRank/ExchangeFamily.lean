module

public import LogRank.ExchangeExtend
public import LogRank.ExchangeBound

/-! Sum over many copies of the output factor with just one shared input. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Exchange

open Finset Matrix Moment Compression
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

variable {c : A → ℝ}

omit [Fintype A] in
/-- Real block systems meeting on a common factor, with all other actions commuting. -/
theorem family {K : A → J → J → Matrix V V ℝ}
    (hd : ∀ a, 0 ≤ c a)
    (hs : ∀ a i j, (K a i j)ᵀ = K a j i)
    (hl : ∀ a, Contractive (join (K a)))
    (ht : ∀ a, Slice (K a) (c a))
    (hc : ∀ a b, a ≠ b → ∀ i j k l, K a i j * K b k l = K b k l * K a i j) :
    Separated (fun a => join (K a)) c :=
  ⟨hd,fun a => join_symm (hs a),hl,
    fun a b h => local_cross (hs a) (hs b) (hc a b h) (ht a) (ht b)⟩

variable [DecidableEq A] {C : A → J → Matrix I O ℝ}

def placed (C : A → J → Matrix I O ℝ) (a : A) (i j : J) :=
  site a (swap (C a) i j)

omit [Fintype J] in
theorem lifted (a : A) :
    placed C a = swap (fun i => slot a (C a i)) := by
  funext i j
  exact (slot_gram a _ _).symm

theorem separated (h : ∀ a, Bounds (C a) (c a)) :
    Separated (fun a => join (placed C a)) c := by
  refine family (fun a => (h a).nn) ?_ ?_ ?_ ?_
  · intro a
    rw [lifted]
    exact swap_symm _
  · intro a
    rw [lifted]
    exact ((h a).slot a).contract
  · intro a
    rw [lifted]
    exact ((h a).slot a).slice
  intro a b hab i j k l
  exact site_commute hab _ _

end LogRank.Exchange
