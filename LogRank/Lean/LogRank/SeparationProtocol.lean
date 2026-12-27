module

public import LogRank.SeparationCost

/-! An exact protocol obtained from arbitrary unbounded margins.
Only the original table is tested. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Nonempty X] [Nonempty Y] [Nonempty I] [Nonempty J]
    {p u : X → ℝ} {q v : Y → ℝ} {a w : I → ℝ} {c z : J → ℝ}
    {l : I → X} {r : J → Y} {f : X → Y → Bool} {b : Bool} {H L R : ℕ}

def marginBits (R L : ℕ) := 4*L + 2*(height R+15)

omit [Nonempty X] [Nonempty Y] in
theorem Separates.test (h : Separates f L) :
    UniformTest f (marginBits (bitMatrix f).rank L) := by
  intro I J _ _ _ _ l r b e hc
  have hr := height_mono (rank_pullInputs f l r)
  let t := marginBits (bitMatrix f).rank L
  have ht : Correlation.exponent (128*(t+1)) 1 = 512*(t+1) := penalty_eq t
  have hd : 1024*(height (bitMatrix (fun i j => f (l i) (r j))).rank+15) ≤
      Correlation.exponent (128*(t+1)) 1 := by rw [ht]; unfold t marginBits; omega
  have hl : 256*(8*L+1) ≤ Correlation.exponent (128*(t+1)) 1 := by
    rw [ht]; unfold t marginBits
    omega
  obtain ⟨U,V,hu,hv,a,c,he⟩ := aligned_block hc hd hl
  let _ := hu.to_subtype
  let _ := hv.to_subtype
  have hs := h.transfer (l ∘ (Subtype.val : ↥U → I)) (r ∘ (Subtype.val : ↥V → J))
  exact hs.excludes he (by omega)

omit [Nonempty X] [Nonempty Y] in
theorem Separates.protocol (h : Separates f L) :
    Computes f (totalBits (bitMatrix f).rank (marginBits (bitMatrix f).rank L)) :=
  h.test.levels (height (bitMatrix f).rank)
    (le_min le_rfl ((lt_two_height _).le.trans (Nat.le_succ _)))

end LogRank.Signal
