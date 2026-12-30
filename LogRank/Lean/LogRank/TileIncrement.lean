module

public import LogRank.TilePrice

/-! Uniform bounds for the complete price and the cost of one level. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tile

open Finset Real
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n j k m : ℕ} {X Y G : Type} {L P : Submodule ℤ E} {x : X → E}

variable [FiniteDimensional ℝ E]

theorem Weak.sub_price (h : Weak L) (hp : P ≤ L) (j : ℕ) : price P j ≤ price L j := by
  apply csSup_le (bids_exist P j)
  rintro s ⟨_,b,hb,hl,rfl⟩
  exact h.bid j (fun i => hp (hb i)) hl

theorem Weak.increment (h : Weak L) (j : ℕ) :
    0 ≤ price L (j+1) - price L j ∧
    price L (j+1) - price L j ≤ (dim L:ℝ) * log 2 := by
  constructor
  · rw [sub_nonneg]
    apply csSup_le (bids_exist L j)
    rintro s ⟨n,b,hb,hl,rfl⟩
    apply le_trans _ (h.bid (j+1) hb hl)
    gcongr
    omega
  · rw [sub_le_iff_le_add']
    apply csSup_le (bids_exist L (j+1))
    rintro s ⟨n,b,hb,hl,rfl⟩
    have hn := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (independent_le hb hl)) (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    push_cast
    linarith only [hn,h.bid j hb hl]

theorem Weak.first (h : Weak L) : price L 0 = 0 :=
  le_antisymm (by simpa using h.price_le 0) (h.price_nn _)

def bill (L : Submodule ℤ E) (m : ℕ) : ℝ :=
  ∑ j ∈ range m, (1/2:ℝ)^j * price L (j+1)

def totalPrice (L : Submodule ℤ E) := ⨆ m : ℕ, bill L m

theorem Weak.bill_step (h : Weak L) (m : ℕ) :
    bill L m + (1/2:ℝ)^m * ((2*m+4)*(dim L:ℝ)*log 2) ≤ 4*(dim L:ℝ)*log 2 := by
  induction m with
  | zero => simp [bill]
  | succ m ih =>
    rw [bill, sum_range_succ, pow_succ]
    unfold bill at ih
    have he := mul_le_mul_of_nonneg_left (h.price_le (m+1)) (by positivity : 0 ≤ (1/2:ℝ)^m)
    push_cast at he ⊢
    linarith only [ih,he]

theorem Weak.bill_le (h : Weak L) (m : ℕ) : bill L m ≤ 4*(dim L:ℝ)*log 2 :=
  le_trans (le_add_of_nonneg_right (by positivity)) (h.bill_step m)

theorem Weak.total_le (h : Weak L) : totalPrice L ≤ 4*(dim L:ℝ)*log 2 :=
  ciSup_le h.bill_le

theorem Weak.bill_total (h : Weak L) (m : ℕ) : bill L m ≤ totalPrice L :=
  le_ciSup (f := bill L) ⟨_, by rintro _ ⟨i,rfl⟩; exact h.bill_le i⟩ m

theorem Weak.total_nn (h : Weak L) : 0 ≤ totalPrice L := by
  simpa [bill] using h.bill_total 0

end LogRank.Tile
