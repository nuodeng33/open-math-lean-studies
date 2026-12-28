module

public import LogRank.ExchangeOrbit

/-! Emission on a selected site and conditioning on each of the retained symbols. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Exchange

open Finset Matrix Moment Compression
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

variable {B : Type} [DecidableEq A] [DecidableEq B] [Fintype B]
  {C : A → J → Matrix I O ℝ} {c : A → ℝ}

abbrev Inputs (A B J O : Type) := (B → J) × (A → O)
abbrev Rest (a : A) (O : Type) := {j // j ≠ a} → O

def emit (C : A → J → Matrix I O ℝ) (p : Inputs A B J O → ℝ) (a : A)
    (x : (J × (B → J)) × (I × Rest a O)) :=
  (slot a (C a x.1.1) *ᵥ atSlot p x.1.2) x.2

def SymInput (p : Inputs A B J O → ℝ) : Prop :=
    ∀ i j (e : B ≃ B), p (i ∘ e,j) = p (i,j)

variable {p : Inputs A B J O → ℝ}

omit [Fintype J] [Fintype B] [DecidableEq B] [Fintype I] in
theorem symmetric_emit (a : A) (hp : SymInput p) : Symmetric (emit C p a) := by
  intro i j z e
  have he : atSlot p (z ∘ e) = atSlot p z := funext fun w => hp z w e
  simp only [emit,he]

theorem emit_norm (h : ∀ a, Bounds (C a) (c a)) (p : Inputs A B J O → ℝ) (a : A) :
    en (emit C p a) ≤ en p := by
  simp only [en,dotProduct,Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_le_sum fun z _ => ?_
  have he := ((h a).slot a).direct (atSlot p z)
  simpa only [en,dotProduct,atSlot,Fintype.sum_prod_type,emit] using he

def keep (p : Inputs A B J O → ℝ) (b : B) (w : Rest b J) (x : J × (A → O)) :=
  p ((Equiv.funSplitAt b J).symm (x.1,w), x.2)

theorem keep_norm (p : Inputs A B J O → ℝ) (b : B) : ∑ w, en (keep p b w) = en p := by
  have he := norm_change (Equiv.prodCongr (Equiv.funSplitAt b J).symm (Equiv.refl (A → O))) p
  rw [← he]
  simp only [en,dotProduct,keep,Fintype.sum_prod_type,Function.comp_apply,
    Equiv.prodCongr_apply]
  rw [sum_comm]
  rfl

end LogRank.Exchange
