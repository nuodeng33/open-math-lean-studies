module

public import LogRank.RecoverAllRows

/-! One common enlarged dictionary for every row and its surviving labels. -/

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


variable {g : X → Y → Bool}

def smallTests (f : X → Y → Key Z d → ℝ) (g : X → Y → Bool) (b m : ℕ) :=
  fun x y => testColumn (f x y) (correction g b m x y)

theorem run_tests {f : X → Y → Key Z (2*k) → ℝ}
    (hc : Budget b k c) (hm : 10 ≤ m)
    (hz : Fintype.card Z ≤ b^c) (hT : ∀ x, (T x).Nonempty)
    (hn : ∀ x y, Normalized g z T b m k x y (f x y)) :
    Passed z T (smallTests f g b m) b (2*k) c := by
  have hb := hc.1.1
  refine passes hc.2 le_rfl hz ?_ hT ?_ ?_
  · rw [Fintype.card_unit]
    exact Nat.one_le_pow _ _ (by omega)
  · intro x y
    exact testColumn_mass (hn x y).energy ((correction_small g hb hm x y).trans (p_small hb))
  · intro x y
    exact Square.quadratic_vanishes z x _ _ (hn x y).degree le_rfl (hn x y).values

theorem close_round {f : X → Y → Key Z (2*k) → ℝ}
    (hc : Controls b k) (hk : 0 < k) (hm : 10 ≤ m)
    (hr : ∀ x, Radius b k (en (z x)))
    (hn : ∀ x y, Normalized g z T b m k x y (f x y))
    (h : Passed z T (smallTests f g b m) b (2*k) c) :
    ∃ (V : Type) (_inst : Fintype V) (u : X → V → ℝ) (U : X → Finset Y),
      Counts b (2*k) T U ∧ encodes g u U b (m-1) (4*k) (roundsSize (2*k) (2*k) c) := by
  obtain ⟨V,inst,z',e,U,hU,hV,hbound,hp⟩ := h
  refine ⟨V,inst,fun i => boost b k • z' i,U,hU,hV,hU.pos,?_,?_⟩
  · intro x
    rw [Square.en_factor]
    have hs := hc.2.1
    exact (hr x).next hc.1 hk (by omega) hc.2.2.1 (en_nn _) (en_nn _) (hbound x)
  intro x y hy
  exact refit_lift hc hk hm (hn x y) e
    (lift_test (a := correction g b m) (f := f) hc.1 hc.2.2.2.2 hp x y hy le_rfl)
    ((hU x).1 hy)

theorem reduce_cost (hc : Budget b k c) (hk : 0 < k) (hm : 10 ≤ m)
    (h : encodes g z T b m k c) :
    ∃ (V : Type) (_inst : Fintype V) (u : X → V → ℝ) (U : X → Finset Y),
      Counts b (2*k) T U ∧ encodes g u U b (m-1) (4*k) (roundsSize (2*k) (2*k) c) := by
  obtain ⟨hz,hT,hr,hrep⟩ := h
  have hall (x y) := normalize hc.1.1 (show k ≤ 2*k by omega) x y (hrep x y)
  choose f hn using hall
  exact close_round hc.1 hk hm hr hn (run_tests hc hm hz hT hn)

end LogRank.Rounds
