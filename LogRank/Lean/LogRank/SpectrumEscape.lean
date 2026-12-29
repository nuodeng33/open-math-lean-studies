module

public import LogRank.SpectrumHereditary

/-! High communication forces a large minor moment at a bounded order on the proxy itself. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spectrum

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Volume Angle Real Erasure
variable {s j a z : ℕ} {B' L δ : ℝ} {f : X → Y → Bool}

variable [Fintype X] [Fintype Y] {M N : Matrix X Y ℝ}

/-- The average is over independent ordered tuples, with replacement.
A repeated index contributes zero. -/
def High (M : Matrix X Y ℝ) (r : ℕ) (L : ℝ) :=
  ∃ k : ℕ, 0 < k ∧ k ≤ r ∧ ((areaRoot X Y*L)^k)^2 < energy M k

theorem high (hr : N.rank ≤ r) (h : areaRoot X Y*L < nuclear N)
    (he : √(mass (N-M)) ≤ areaRoot X Y*δ)
    (hb : 0 ≤ B') (hl : 8*B'*height r + √r*δ ≤ L) : High M r B' := by
  by_contra hn
  have ht : Budget M r (areaRoot X Y*B') := by
    unfold High at hn
    push Not at hn
    exact hn
  have ha : 0 ≤ areaRoot X Y := sqrt_nonneg _
  have hh := ht.recover (mul_nonneg ha hb) hr
  apply h.not_ge
  apply hh.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hl ha)
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (sqrt_nonneg r))).trans_eq
  ring

variable {S A' : Finset X} {T D : Finset Y}

theorem escape (hc : Core f s c S T) (hs : A' ⊆ S) (ht : D ⊆ T)
    (hx : S.card ≤ 2^q*A'.card) (hy : T.card ≤ 2^q*D.card)
    (h₀ : 1 ≤ 2*L) (h : q+(⌊Volume.charge s L⌋₊+2) ≤ c)
    (N : Matrix ↥A' ↥D ℝ)
    (he : √(mass (Paths.signed (block f A' D)-N)) ≤ areaRoot ↥A' ↥D*δ)
    (hb : 0 ≤ B') (hl : 8*B'*height (s+1)+√(s+1:ℕ)*δ ≤ L) :
    High N (s+1) B' := by
  have hr : (commMatrix (block f A' D)).rank ≤ s :=
    (rank_pullInputs f (Subtype.val : A' → X) (Subtype.val : D → Y)).trans hc.rank
  exact high ((Paths.signed_rank _).trans (Nat.add_le_add_right hr 1))
    (lower_trace hc hs ht hx hy h₀ h) he hb hl

end LogRank.Spectrum
