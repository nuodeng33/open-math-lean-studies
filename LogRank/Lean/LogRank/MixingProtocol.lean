module

public import LogRank.FixedPanel

/-! A variational formulation with no prescribed encoding or
protocol inside the test. Failure of the expansion inequality gives
a sparse set of exact readouts on the underlying Boolean table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


open Module
variable {U₀ V₀ : Functions X} {f : X → Y → Bool} {u m k r : ℕ}


def Mixes (u : ℕ) (f : X → Y → Bool) :=
  ∀ (q : Y → ℝ) (A : Matrix X X ℝ), A.PosSemidef → (∑ y, q y ^ 2 = 1) →
    ((bitMatrix f).rank + 1)*A.rank ≤ 2^u → Diffuse u q A →
    u * A.trace ≤ 2 * nuclear (twist f q A)

theorem mixes_of_failure (hu : 0 < u) (hf : ¬Rich u f) :
    Mixes u f := by
  intro q A hp hq hr hd
  rw [← diagSum_psd hp]
  exact nuclear_progress hu hf hq hr hd

theorem no_mix_of_short [Nonempty X] [Nonempty Y] (hu : 2 < u)
    (hr : height (bitMatrix f).rank ≤ u) (hm : m + 2 ≤ u) (hd : Computes f m) :
    ¬ Mixes u f := by
  intro he
  obtain ⟨U,_,V,_,hx,hy,ha,c,hc⟩ :=
    large_block_of_two_covers (by positivity : 0 < 2^m+2^m)
      (hd.covers false) (hd.covers true) univ univ
  rw [card_univ] at hx hy
  have hU : 0 < U.card := Nat.pos_of_mul_pos_left ((Fintype.card_pos (α := X)).trans_le hx)
  have hV : 0 < V.card := Nat.pos_of_mul_pos_left ((Fintype.card_pos (α := Y)).trans_le hy)
  have hb : 2*(Fintype.card X * Fintype.card Y) ≤ 2^u*(U.card*V.card) := by
    rw [card_univ,card_univ,← Nat.mul_two,← pow_succ] at ha
    apply le_trans (Nat.mul_le_mul_left 2 ha)
    rw [← Nat.mul_assoc,← pow_succ']
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hm)
  have hr' : ((bitMatrix f).rank + 1)*(panel U).rank ≤ 2^u := by
    apply le_trans (Nat.mul_le_mul_left _ (rank_vecMulVec_le _ _))
    rw [Nat.mul_one]
    exact le_trans (lt_two_height _) (Nat.pow_le_pow_right (by decide) hr)
  have hp : (panel U).PosSemidef := outer _
  have h := he _ _ hp (unitFlag_len hV) hr' (panel_diffuse hV hb)
  rw [panel_fixed hc,nuclear_gram (plainBlocks_gram _ (unitFlag_len hV)),nuclear_psd hp,
    panel_trace] at h
  exact (not_le_of_gt (mul_lt_mul_of_pos_right
    (show (2:ℝ) < u by exact_mod_cast hu) (by exact_mod_cast hU : (0:ℝ) < U.card))) h

theorem channel_protocol (hu : 32 ≤ u) (hr : height (bitMatrix f).rank ≤ u)
    (h : ∀ (l : Fin (2^screen u) → X) (r : Fin (2^screen u) → Y),
      let g := fun i j => f (l i) (r j)
      ¬(Mixes u g ∧ Mixes u (Function.swap g))) : Computes f (2^21*u^7) := by
  apply rich_lists_protocol hu hr
  intro l r
  have hu' : 0 < u := by omega
  apply or_iff_not_imp_left.mpr
  intro hn
  by_contra hn'
  exact h l r ⟨mixes_of_failure hu' hn,mixes_of_failure hu' hn'⟩

end LogRank.Angle
