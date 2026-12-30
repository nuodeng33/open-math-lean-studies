module

public import LogRank.AsymHeavy
public import LogRank.AsymClean

/-! Use an independent set of at most rank plus one error rows to remove all exceptions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Asym

open Finset Real
open scoped Classical
open LogRankConjecture
variable {X Y Z : Type} {a b c d j k m n p q r s t u v B C : ℕ} {f : X → Y → Bool}

open Matrix Jet Rounds Compression Grade Blend
set_option exponentiation.threshold 10000

/-- A uniform extraction over all tables, with the smaller loss on the first side. -/
theorem rectangles (h : Capacity n k v b) (hr : r+1 ≤ b^n) :
    Blocks (b^1029+3) ((v^n)^2210+1) r := by
  intro X Y _ _ _ _ f hf
  have hs : (commMatrix (Function.swap f)).rank ≤ r := by
    change (commMatrix f).transpose.rank ≤ r
    rwa [Matrix.rank_transpose]
  obtain ⟨T,w,hT,hx⟩ := heavy h hs hr
  obtain ⟨U,hu,hw⟩ := clean hf T w
  refine ⟨_,U,w,hx,?_,hw⟩
  rw [pow_succ,mul_assoc]
  exact hT.trans (Nat.mul_le_mul_left _ hu)

end LogRank.Asym
