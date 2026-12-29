module

public import LogRank.TraceCoverBalance

/-! One can request either bit separately at each coordinate. A low-rank part capturing seven eighths forces a quantitative failure rate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.TraceCover

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q n r k h d m u l g a : ℕ}
open Angle Real
variable [Fintype X] [Fintype Y] [Fintype Z]
variable {t b c : ℝ} {f : X → Y → Bool} {z : X → Z → ℝ}

variable {Q : Box (8*m) → Fin (8*m) → Prop} {e : Box (8*m)}
    {v : Box (8*m) → Z → ℝ}

theorem too_few (hn : 32 ≤ (1+4*c)^n)
    (hb : misses Q e ≤ ((8*m:ℕ):ℝ)/62) :
    within (readBit (h := 8*m)) (price c Q) n (m-1) := by
  refine Or.inr ⟨fun i => signedBit (!(e i)),fun i => bit_sq _,?_⟩
  have he := side Q e hn
  have hm : (m:ℝ) ≤ ↑(m-1:ℕ)+1 := by exact_mod_cast (by omega : m ≤ m-1+1)
  push_cast at he hb
  linarith only [he,hm,hb]

theorem fail_rate (ht : 0 ≤ t) (hn : 32 ≤ (1+4*c)^n)
    (hm : 2*d+3 < 2*m) (hs : Small (n*t) v (2^(2*d)))
    (hc : ∀ i x, Q x i → Separates (kernel t v) x (readBit i) c) (e : Box (8*m)) :
    ((8*m:ℕ):ℝ)/62 < misses Q e := by
  by_contra! he
  have hh (i : Fin (8*m)) (x : Box (8*m)) :
      Separates (kernel t v) x (readBit i) (price c Q i x) := by
    rw [price]
    split
    · exact hc i x ‹_›
    exact Separates.baseline (kernel_pos ht v) (g_diag _ _) _
  obtain ⟨x,hx⟩ := nearby ht hs (fun i x => bit_sq (x i)) hh (too_few hn he)
  have h₁ : (close readBit (m-1) x).card ≤ 2^(6*m) := by
    apply le_trans _ (Corners.ball_size x)
    apply card_le_card
    intro y hy
    have ha := (mem_filter.mp hy).2
    rw [cube_dist] at ha
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  have h₂ := hx.trans (Nat.mul_le_mul_left _ h₁)
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,show 8=2^3 by decide,
    ← pow_add,← pow_add] at h₂
  have hj := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h₂
  omega

theorem escape (hu : 0 < u) (hm : 2*d+3 < 2*m)
    (hc : ∀ i x, Q x i → localMask v 1 x (readBit i) ((4*(u:ℝ))⁻¹))
    (hb : misses Q e ≤ ((8*m:ℕ):ℝ)/62) :
    ¬ Small ((5*u:ℕ):ℝ) v (2^(2*d)) := by
  intro hs
  exact hb.not_gt (fail_rate (t := 1) (by norm_num) (rep_cost hu) hm
    (by rw [mul_one];exact hs) (fun i x h => (hc i x h).separates (by norm_num)) e)

end LogRank.TraceCover
