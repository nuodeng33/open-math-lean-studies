module

public import LogRank.TurnsArithmetic

/-! The second speaker chooses a restricted table and starts its protocol in the same message. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Turns

open Finset Real
open scoped Classical
variable {X Y U V : Type} {a b k m n d r s t w : ℕ} {f : X → Y → Bool}

open LogRankConjecture

def tail (m w : ℕ) := List.replicate (m+1) (2^101*w)
def schedule (m w : ℕ) := 4*w :: tail m w

/-- The same width parameters will be used throughout the recursion. -/
def Stage (d b m w : ℕ) : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → Bool) {r : ℕ},
    (commMatrix f).rank ≤ r → detCommComplexity f ≤ d →
    height r ≤ w → r * height r ≤ b^m * w^2 → Play (schedule m w) f

theorem first : Stage d b 0 w := by
  intro X Y _ _ f r hr _ hh hc
  rw [pow_zero,one_mul,sq] at hc
  have he := Mail.tradeoff Tile.count_bound hr hh hc
  exact of_reply (he.mono (by omega : 2*w+height r ≤ 4*w) le_rfl)

theorem second (ih : Stage d b m w) (hb : 0 < b) (hd : 2*b*(d+1) ≤ w)
    {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] {f : X → Y → Bool}
    (hr : (commMatrix f).rank ≤ r) (hc : detCommComplexity f ≤ d)
    (hh : height r ≤ w) (hu : r * height r ≤ b^(m+1) * w^2)
    (hs : Mail.Sturdy (Submodule.span ℝ (Set.range (Mail.col f))) ((w:ℝ)/(r+1))) :
    Play (tail (m+1) w) (Function.swap f) := by
  have h₀ : 0 < w := lt_of_lt_of_le (height_pos r) hh
  have hd₀ : d+1 ≤ w := by
    have := Nat.mul_le_mul_right (d+1) (show 1 ≤ 2*b by omega)
    omega
  have hx : (commMatrix (Function.swap f)).rank ≤ r := by
    change (commMatrix f).transpose.rank ≤ r
    rwa [Matrix.rank_transpose]
  rw [tail,List.replicate_succ]
  apply Play.widen (a:=d+1+height r+4*w) _ (by omega)
  apply batch hx
  intro S hS
  obtain ⟨T,ht,hne,he,hq⟩ := slice hs (by positivity) hc S hS
  let g := fun i (j : ↥T) => f i j
  have hg : (commMatrix g).rank ≤ r :=
    (Matrix.rank_submatrix_le (commMatrix f) id (fun j : ↥T => j.val)).trans hr
  have ha : detCommComplexity (Function.swap g) ≤ d :=
    ((computes_min f).pullInputs id (fun j : ↥T => j.val)).swap.cost_le.trans hc
  have hi : (commMatrix (Function.swap g)).rank ≤ (commMatrix g).rank := by
    change (commMatrix g).transpose.rank ≤ _
    exact (Matrix.rank_transpose _).le
  exact ⟨T,ht,hne,he,ih _ hi ha ((height_mono hg).trans hh)
    (step_arithmetic hb hd hh hu hg hq)⟩

end LogRank.Turns
