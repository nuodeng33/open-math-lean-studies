module

public import LogRank.ProjectedLabels

/-! An intrinsic dimension budget works at every reduction, also on restricted lists. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

open Finset Matrix Real Filter
variable {I X Y Z L : Type} {b n k d t m c r j : ℕ}

open Jet Compression
open scoped Classical
variable {V V' : Type} [Fintype Z] [Fintype I] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {T U : X → Finset Y}


variable {g : X → Y → Bool} {a s : ℕ}

theorem test_rank {f : X → Y → Key Z d → ℝ} (hh : ∀ x, listRank (f x) ≤ r) :
    spanBound (smallTests f g b m) (r^2+r) :=
  fun x => listRank_single_square (hh x) (correction g b m x) (fun _ => (normPrice d)⁻¹)

theorem reduce_sign [Fintype X] (hb : 2^limit s ≤ b) (ha : a ≤ s) (hr : (Paths.signed g).rank ≤ b^a)
    (hk : 0 < k) (hd : 2*k ≤ s) (hm : 10 ≤ m) (h : encodes g z T b m k c) :
    ∃ (V : Type) (_inst : Fintype V) (u : X → V → ℝ) (U : X → Finset Y),
      Counts b (2*k) T U ∧ encodes g u U b (m-1) (4*k) (roundsSize (2*k) (2*k) c) := by
  have hc := controls hb hd
  obtain ⟨hz,hT,hz',hrep⟩ := h
  choose f hh hn using fun x => rank_normalize hc.1 (show k ≤ 2*k by omega) x (hrep x)
  apply close_round hc hk hm hz' hn
  refine passes_rank hb ha hr hd le_rfl hz (test_rank hh) hT ?_ ?_
  · intro x y
    exact testColumn_mass (hn x y).energy
      ((correction_small g hc.1 hm x y).trans (p_small hc.1))
  intro x y
  exact Square.quadratic_vanishes z x _ _ (hn x y).degree le_rfl (hn x y).values

end LogRank.Rounds
