module

public import LogRank.ChargedRanks

/-! The auxiliary list rank is invariant under passage to residuals in new coordinates. -/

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


theorem unrestricted_width (hb : 2 ≤ b) (hd : d+1 ≤ b) (hz : Fintype.card Z ≤ b^c) :
    Fintype.card (W Z d) ≤ b^jump d c := by
  simp only [Jet.W,Fintype.card_sum,Fintype.card_prod]
  have hu := (key_count Z d).trans (word_price (by omega) hd hz)
  exact (width_step hb hz hu).1

variable {s a : ℕ} {P : X → Y → Matrix (Key Z d) I ℝ}

theorem passes_rank (hb : 2^limit s ≤ b) (ha : a ≤ s) (hr : r ≤ b^a)
    (hd : d ≤ s) (ht : t ≤ d) (hz : Fintype.card Z ≤ b^c)
    (hp : spanBound P (r^2+r)) (hT : ∀ x, (T x).Nonempty)
    (hu : ∀ x y, Angle.mass (P x y) ≤ 1) (he : ∀ x y, E (d := d) z x * P x y = 0) :
    Passed z T P b t c := by
  induction t generalizing c Z I T with
  | zero =>
    exact ⟨Z,inferInstance,z,Extension.refl z _,T,Counts.self hT _,hz,by simp,tested_zero he⟩
  | succ t ih =>
    obtain ⟨R,hR,U,hU,hg⟩ := rank_lists hb ha hr hp hT hu he
    have hZ := unrestricted_width (by have := room_base hb; omega : 2 ≤ b)
      (room_nat hb (by have := length_price s; omega : d+1 ≤ limit s)) hz
    let z₁ := widen z R (liftSize b)
    let A := residual z R b P
    have hm (x y) : Angle.mass (A x y) ≤ 1 :=
      (Square.nextResidual_mass z R _ x _).trans (hu x y)
    have hn (x y) : E (d := d) z₁ x * A x y = 0 := Square.nextResidual_zero z R _ x _
    obtain ⟨V,inst,z',e,T',hT',hc,hz',hf⟩ :=
      ih (by omega) hZ (hp.next z R b) hU.pos hm hn
    have hG : GoodOn z R b P T' := fun x y hy => hg x y ((hT' x).1 hy)
    refine ⟨V,inst,z',_,T',?_,hc,?_,tested_succ ht he hG hf⟩
    · simpa only [Nat.add_comm 1] using hU.trans hT'
    intro x
    have h₁ : en (z₁ x) ≤ en (z x) + liftSize b ^ 2 :=
      widen_bound z R (liftSize b) x (hR x)
    rw [liftSize_sq] at h₁
    rw [Nat.cast_succ]
    linarith only [hz' x,h₁]

end LogRank.Rounds
