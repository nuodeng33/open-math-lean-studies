module

public import LogRank.GapUpper

/-! Concentrate all input symbols at one letter. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Gap

open Finset Matrix Moment Compression Exchange
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

variable {B : Type} [DecidableEq A] [DecidableEq B] [Fintype B]
  {M : J → Matrix I O ℝ} {p : Inputs A B J O → ℝ}

def base (A B : Type) (j : J) (o : O) : Inputs A B J O → ℝ :=
  Pi.single ((fun _ => j),(fun _ => o)) 1

theorem base_norm (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (j : J) (o : O) : en (base A B j o) = 1 := by
  rw [en_sum]
  simp [base,Pi.single_apply]

omit [Fintype J] [Fintype O] in
theorem base_sym (A B : Type) (j : J) (o : O) : SymInput (base A B j o) := by
  intro u a e
  have he : u ∘ e = (fun _ => j) ↔ u = (fun _ => j) := by
    constructor
    · intro hu
      funext b
      simpa using congrFun hu (e.symm b)
    rintro rfl
    rfl
  simp [base,Pi.single_apply,he]

def chooseEntry (a : A) (i : I) (j : J) (o : O) (B : Type) :
    (J × (B → J)) × I × Rest a O :=
  ((j,fun _ => j), i, fun _ => o)

omit [Fintype I] [Fintype J] [DecidableEq B] [Fintype B] in
theorem emit_entry (a : A) (i : I) (j : J) (o : O) (M : J → Matrix I O ℝ) :
    emit (fun _ => M) (base A B j o) a (chooseEntry a i j o B) = M j i o := by
  have hh : atSlot (base A B j o) (fun _ => j) = Pi.single (fun _ => o : A → O) 1 := by
    ext f
    simp [atSlot,base,Pi.single_apply]
  change (slot a (M j) *ᵥ atSlot (base A B j o) (fun _ => j)) (i, fun _ => o) = _
  rw [hh,mulVec_single_one]
  simp [col_apply,slot,stack,Equiv.funSplitAt]

end LogRank.Gap
