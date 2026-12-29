module

public import LogRank.TraceCoverCube

/-! A single low-trace remainder supports exact predictions. Select the more frequent certified colour and apply the word menu theorem. -/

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

variable {Q : X → Y → Prop}

/-- On each list of rows the retained subspace may change.
The number of the original coordinates never enters the price. -/
def Captured (t : ℝ) (z : X → Z → ℝ) (a d : ℕ) : Prop :=
  ∀ l : (Fin (dimension a d) → Bool) → X, Small t (z ∘ l) ((a+1)^d)

theorem marked (ht : 0 ≤ t) (hd : Captured (n*t) z a d)
    (hn : 32 ≤ (1+4*c)^n)
    (hc : ∀ i x, Q x i → localMask z t x (fun y => signedBit (f y i)) c)
    (hk : 0 < k) (hm : 0 < m)
    (he : Fintype.card Y * Fintype.card X ≤ k * total f Q)
    (h₀ : 2*k*m ≤ g) (hg : g ≤ Fintype.card Y)
    (hx : budget a d g * g < Fintype.card X) :
    Grid.HasSquare f m := by
  obtain ⟨w,hw⟩ := dense_columns hg he
  obtain ⟨S,hs,hm'⟩ := rich_rows (f := fun x j => f x (w j)) (Q := fun x j => Q x (w j))
    (density_price hk hm hx h₀ hw)
  have hh := word_loss (spec_ok (fun x j => f x (w j)) (fun x j => Q x (w j)))
    (S := S) (fun _ => vc ht hd hn (fun j x => hc (w j) x))
  obtain ⟨b,L,R,hr⟩ := word_square (price_pos _ _) hh hs hm'
  exact ⟨b,L,R.trans w,hr⟩

theorem square (ht : 0 ≤ t) (hd : Captured (n*t) z a d)
    (hn : 32 ≤ (1+4*c)^n)
    (hc : ∀ i x, Q x i → localMask z t x (fun y => signedBit (f y i)) c)
    (hk : 0 < k) (hm : 0 < m)
    (he : Fintype.card X * Fintype.card Y ≤ k * population Q)
    (h₀ : 4*k*m ≤ g) (hg : g ≤ Fintype.card Y)
    (hx : budget a d g * g < Fintype.card X) :
    Grid.HasSquare f m := by
  have hk' : 0 < 2*k := by positivity
  have h' : 2*(2*k)*m ≤ g := by linarith only [h₀]
  rw [← total_join f Q] at he
  rcases le_total (total (Angle.flip f) Q) (total f Q) with h|h
  · exact marked ht hd hn hc hk' hm (by
      linarith only [he,Nat.mul_le_mul_left k h]) h' hg hx
  obtain ⟨b,L,R,hb⟩ := marked ht hd hn
    (fun i x hx => flip_mask (hc i x hx)) hk' hm (by
       linarith only [he,Nat.mul_le_mul_left k h]) h' hg hx
  refine ⟨!b,L,R,fun i j => ?_⟩
  exact (Bool.not_not _).symm.trans (congrArg Bool.not (hb i j))

end LogRank.TraceCover
