module

public import LogRank.TallyCells

/-! Turn the absence of a maximizer through given inputs into a global bound for either color. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tally

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


variable [Fintype X] [Fintype Y] {f : X → Y → Bool}
  {I U : Finset X} {J V : Finset Y} {s : ℕ}

theorem allocation (hr : r ≤ 2^t) (hs : s < 2^t)
    (hb : (2*(t+1)+4)*2^t ≤ b*(2^t-s)) :
    reads t r < 2^(t+1) - r - s ∧
      bill (t+1) t r ≤ b*((2^(t+1)-r-s)-reads t r) := by
  have he : (2^(t+1)-r-s)-reads t r = 2^t-s := by unfold reads; rw [pow_succ]; omega
  refine ⟨by omega,?_⟩
  rw [he]
  exact (bill_le _ _ _).trans ((Nat.mul_le_mul_right _ (by omega)).trans hb)

/-- Prescribe an entire corner and up to s extra inputs on each side.
The available slack fixes the loss b in the paired-sample estimate. -/
theorem Miss.cover (h : Miss f U V (t+1)) (p : Frame f univ univ I J)
    (hi : I ⊆ U) (hj : J ⊆ V)
    (hu : U.card ≤ 2^(t+1)) (hv : V.card ≤ 2^(t+1))
    (hl : U.card ≤ I.card+s) (he : V.card ≤ J.card+s) (hs : s < 2^t)
    (hb : (2*(t+1)+4)*2^t ≤ b*(2^t-s)) (a : Bool) :
    Covers f a (2^(b+2*(t+1)+2)) := by
  by_cases hd : detCommComplexity f ≤ t+1+1
  · exact (((computes_min f).weaken hd).covers a).mono
      (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨hx,hy⟩ := Condense.dimensions (lt_of_not_ge hd)
  have hr : I.card ≤ 2^t := p.core.ge.trans
    (capacity (patch_in (h.patch hx hy Subset.rfl Subset.rfl hu hv) hi hj))
  let m := 2^(t+1) - I.card - s
  have hq : Request f U V t m b := by
    have hh := p.eq
    exact ⟨⟨I,J,p,hi,hj,allocation hr hs hb⟩,
      by unfold m; rw [pow_succ] at hu ⊢; omega,
      by unfold m; rw [pow_succ] at hv ⊢; omega,
      fun _ _ h₁ h₂ => h.patch hx hy h₁ h₂⟩
  apply (hq.covers a).mono
  have h₁ : (commMatrix f).rank ≤ I.card := by
    obtain ⟨_,_,p',he'⟩ := first f
    exact he'.ge.trans (p'.whole.ge.trans p.whole.le)
  have h₂ : 2*(commMatrix f).rank+1 ≤ 2^(t+1+1) := by
    have : 0 < 2^t := by positivity
    rw [pow_succ _ (t+1),pow_succ]
    omega
  apply (Nat.mul_le_mul_left _ h₂).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end LogRank.Tally
