module

public import LogRank.HelioGram

/-! A common band index for any decreasing sequence of squared singular cutoffs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Helio

open Finset Matrix Jet Compression Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
open scoped Classical
variable {Z I J X : Type} [Fintype Z] [Fintype I] [Fintype J]
    {d n N i j l : ℕ} {u v : Coef Z d} {a b c : ℝ}

open Arc
variable {V : Matrix I J ℝ} {M : Matrix I (I × I) ℝ} {r : ℕ → ℝ}

theorem has_slot (V : Matrix I J ℝ) (r : ℕ → ℝ) (N : ℕ) (k : I) :
    ∃ j : ℕ, j = N+1 ∨ r j ≤ (Sharp.axis V).d k :=
  ⟨N+1,Or.inl rfl⟩

def slot (V : Matrix I J ℝ) (r : ℕ → ℝ) (N : ℕ) (k : I) : ℕ :=
  Nat.find (has_slot V r N k)

theorem slot_bound (V : Matrix I J ℝ) (r : ℕ → ℝ) (N : ℕ) (k : I) :
    slot V r N k ≤ N+1 :=
  Nat.find_min' (has_slot V r N k) (Or.inl rfl)

theorem slot_le (V : Matrix I J ℝ) (hr : Antitone r) (hj : j ≤ N) (k : I) :
    slot V r N k ≤ j ↔ r j ≤ (Sharp.axis V).d k := by
  constructor
  · intro h
    have hs : slot V r N k = N+1 ∨ r (slot V r N k) ≤ (Sharp.axis V).d k :=
      Nat.find_spec (has_slot V r N k)
    exact (hr h).trans (hs.resolve_left (by omega))
  exact fun h => Nat.find_min' (has_slot V r N k) (Or.inr h)

def ceiling (V : Matrix I J ℝ) (r : ℕ → ℝ) : ℕ → ℝ
  | 0 => (V*Vᵀ).trace
  | i+1 => r i

theorem slot_input (V : Matrix I J ℝ) (hr : Antitone r) (hi : i ≤ N+1)
    (k : I) (hk : slot V r N k = i) :
    (Sharp.axis V).d k ≤ ceiling V r i := by
  cases i with
  | zero =>
    rw [ceiling,← (Sharp.axis V).sum_d]
    exact single_le_sum (fun t _ => (Sharp.axis V).nn t) (mem_univ k)
  | succ i =>
    have h := slot_le V hr (show i ≤ N by omega) k
    exact (lt_of_not_ge fun h' => by have := h.mpr h'; omega).le

theorem Rotation.slot_turn [DecidableEq I] (h : Rotation V M) (hr : Antitone r)
    (hp : ∀ j, 0 < r j) (hi : i ≤ N+1) (hl : l ≤ N) :
    let f := slot V r N
    let O := (Sharp.axis V).O
    Cost (Exchange.turn (exactBand f l * (Oᵀ * M * kronecker O O) *
      kronecker (exactBand f i) (1 : Matrix I I ℝ))) (8*ceiling V r i*(r l)⁻¹) := by
  intro f O
  have ha : 0 ≤ ceiling V r i := by
    cases i with
    | zero =>
      rw [ceiling,← (Sharp.axis V).sum_d]
      exact sum_nonneg fun k _ => (Sharp.axis V).nn k
    | succ i => exact (hp i).le
  rw [exact_mask,exact_mask]
  refine h.axes _ _ ha (hp l) (fun k hk => slot_input V hr hi k (mem_filter.mp hk).2) ?_
  intro k hk
  exact (slot_le V hr hl k).mp (mem_filter.mp hk).2.le

end LogRank.Helio
