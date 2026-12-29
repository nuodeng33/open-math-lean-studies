module

public import LogRank.ProductRateSeparate

/-! Use the rare-color cut or the centered cut on the same prepared pair. This is the only case distinction by density. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ProductRate

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real JointPick PairLaw PairEstimate
variable {a b c e p θ δ t μ : ℝ}

set_option exponentiation.threshold 2000

open PairBand PairCut PairBlock
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
  {f : X → Y → Bool} {w : Bool}
  {z u E : Matrix Y Z ℝ} {v l D : Matrix X I ℝ}

variable [Nonempty X] [Nonempty Y]

theorem too_small (hk : 64 ≤ k)
    (hf : Surface f w p (err k) (level k))
    (hu : Band u a (portion k) ((err k)^2) (level k))
    (hv : Band v b (portion k) ((err k)^2) (level k))
    (hE : Recovers z u E a) (hD : Recovers l v D b)
    (hz : ∀ y, z y ⬝ᵥ z y = 1) (hl : ∀ i, l i ⬝ᵥ l i = 1)
    (h : Lift (fun i y => Paths.signed f i y) l z k)
    {P : Y → Matrix I I ℝ} {Q : X → Matrix Z Z ℝ}
    (hp : Cuts (Function.swap f) w p (err k) v P)
    (hq : Cuts f w p (err k) u Q)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hw : PairBlock.fourth (centered f w t) (restrictTo Q u) (restrictTo P v) ≤
      a*b*p^3*step k^20) : False := by
  have h₀ := PairCut.lower hf hu hv hq hp ht' (portion_pos k).le (portion_one k) (portion_gap hk)
  have h₁ := (h.colors hz hl w ht ht').estimate hD hE hu.pos hv.pos hp.proj hq.proj
  exact collision hk hu.pos hv.pos hf.pos h₀ hw h₁

theorem cases_density (hk : 64 ≤ k)
    (hf : Surface f w p (err k) (level k))
    (hpar : Parameters (step k) (err k) a b p (tiny (level k)))
    (hu : Band u a (portion k) ((err k)^2) (level k))
    (hv : Band v b (portion k) ((err k)^2) (level k))
    (hE : Recovers z u E a) (hD : Recovers l v D b)
    (hz : ∀ y, z y ⬝ᵥ z y = 1) (hl : ∀ i, l i ⬝ᵥ l i = 1)
    (h : Lift (fun i y => Paths.signed f i y) l z k) : False := by
  rcases le_total p (step k^30) with hs|hs
  · obtain ⟨Q,hq⟩ := PairCut.choose hf hu
    obtain ⟨P,hp⟩ := PairCut.choose hf.swap hv
    have hw := (PairEstimate.sparse hf hu hv hq hp).trans (hpar.sparse hs)
    apply too_small hk hf hu hv hE hD hz hl h hp.toCuts hq.toCuts
      (le_rfl : (0:ℝ) ≤ 0) (by norm_num)
    change PairBlock.fourth (fun i y => hit f w i y - 0) _ _ ≤ _
    simpa only [sub_zero] using hw
  have hw := (PairEstimate.dense hf hu hv).trans (hpar.dense hs)
  exact too_small hk hf hu hv hE hD hz hl h (plain _ _ _ _ _) (plain _ _ _ _ _)
    hf.pos.le hf.half hw

end LogRank.ProductRate
