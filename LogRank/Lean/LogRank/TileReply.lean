module

public import LogRank.TileColumns
public import LogRank.MailLower

/-! Two deterministic messages from ordinary real rank. One more bit gives the output to both parties. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tile

open Finset Real
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n j k m : ℕ} {X Y G : Type} {L P : Submodule ℤ E} {x : X → E}

open LogRankConjecture Mail
variable [Fintype X] [Fintype Y] {f : X → Y → Bool} {r a b : ℕ}

/-- An asymmetric tradeoff paying the logarithm of the chosen first
budget, valid even at ranks much larger than the first budget. -/
theorem split (hr : (commMatrix f).rank ≤ r)
    (hb : height a ≤ b) (hab : r * height a ≤ a*b) :
    Reply f (2*a + height r) (2^95*b) := by
  have hh : (0:ℝ) < height a := by exact_mod_cast height_pos a
  have hh' : (height a:ℝ) ≤ b := Nat.cast_le.mpr hb
  have hp := hh.trans_le hh'
  let τ := (height a:ℝ) / b
  have ht : 0 < τ := div_pos hh hp
  have hu : τ ≤ 1 := (div_le_one hp).mpr hh'
  have ha : τ*r ≤ a := by
    unfold τ
    rw [div_mul_eq_mul_div,mul_comm (height a:ℝ),div_le_iff₀ hp]
    exact_mod_cast hab
  rw [show (95:ℕ) = 94+1 by decide,pow_succ',mul_assoc]
  apply of_sturdy_log hr ht ha
  intro T hT g hg hs
  have : Nonempty ↥T := ⟨⟨hT.choose,hT.choose_spec⟩⟩
  have hd : τ*(commMatrix g).rank ≤ 2^height a * 2^91 := by
    have he := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hg) ht.le
    exact ((he.trans ha).trans (by exact_mod_cast (lt_two_height a).le :
      (a:ℝ) ≤ 2^height a)).trans (le_mul_of_one_le_right (by positivity) (by norm_num))
  apply (columns ht hu hs hd).trans
  have h1 : (1:ℝ) ≤ height a := by exact_mod_cast height_pos a
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  unfold τ
  field_simp
  linarith only [h1]

theorem two (hr : (commMatrix f).rank ≤ r) :
    Reply f (3 * budget r) (2^101*budget r) :=
  optimized count_bound hr

theorem both (hr : (commMatrix f).rank ≤ r) :
    Reply f (3 * budget r) (2^101*budget r) ∧
    Reply (Function.swap f) (3 * budget r) (2^101*budget r) ∧
    Computes f (2^102 * budget r) := by
  refine ⟨two hr, two ?_, optimized_computes count_bound hr⟩
  change (commMatrix f).transpose.rank ≤ _
  rwa [Matrix.rank_transpose]

end LogRank.Tile
