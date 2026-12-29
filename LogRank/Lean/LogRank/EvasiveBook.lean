module

public import LogRank.EvasiveTests

/-! One observed color, or a choice on each table between one saved bit and a small observed menu gap. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Evasive

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

def Observed (r n : ℕ) (F : Fin (2^n) → Fin (2^n) → Bool) := SmallGap F r

theorem observed (hc : Claim) : OneSquare Observed := by
  obtain ⟨A,p,h⟩ := claim_iff_polyCost.mp hc
  refine ⟨A+2,p+1,fun r _ => ?_⟩
  let B := A*height r^p
  have hp := height_pos r
  have hh : height r ≤ height r^(p+1) := by
    simpa using Nat.pow_le_pow_right hp (Nat.le_add_left 1 p)
  have ht : B ≤ A*height r^(p+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (Nat.le_succ _))
  have hs : (2^B+1)*r ≤ 2^(B+1+height r) := by
    rw [pow_add,pow_succ]
    have := Nat.two_pow_pos B
    exact Nat.mul_le_mul (by omega) (lt_two_height r).le
  refine ⟨B+1+height r,by rw [add_mul];omega,(Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hs,?_⟩
  intro F hf
  have he := (h _ _ F).covers true
  rw [matrix_eq] at hf
  rw [hf] at he
  exact smallGap_of_cover he (Nat.two_pow_pos _) hs

theorem claim_iff_observed : Claim ↔ OneSquare Observed := by
  refine ⟨observed,fun h => claim_of_crowded (h.imp ?_)⟩
  intro r n hr _ F hf hp
  exact SmallGap.excludes hp hf hr

theorem claim_iff_crowded : Claim ↔ OneSquare Crowded := by
  refine ⟨fun h => (observed h).imp ?_,claim_of_crowded⟩
  intro r n hr _ F hf hp
  exact SmallGap.excludes hp hf hr

def EitherTest (r n : ℕ) (F : Fin (2^n) → Fin (2^n) → Bool) :=
  detCommComplexity F ≤ n ∨ SmallGap F r

theorem claim_iff_either : Claim ↔ OneSquare EitherTest := by
  refine ⟨fun h => (observed h).imp (fun _ _ _ _ _ _ ht => Or.inr ht),
    fun h => claim_of_crowded (h.imp ?_)⟩
  intro r n hr hm F hf ht hp
  rcases ht with he|he
  · have hu := maximal (f := F) (a := id) (e := id) hf ⟨hp.1,hf⟩
      ⟨hp.2,(swap_rank F).trans hf⟩ hr hm
    exact Nat.not_succ_le_self _ (hu.symm.trans_le he)
  exact he.excludes hf hr hp

end LogRank.Evasive
