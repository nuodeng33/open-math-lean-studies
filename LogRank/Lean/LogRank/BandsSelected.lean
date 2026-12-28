module

public import LogRank.BandsEntry

/-! Take different outside basis elements and one repeated retained letter. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Bands

open Finset Matrix Moment Compression Exchange
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

open Jet Square


variable {B : Type} [DecidableEq A] [DecidableEq B] [Fintype B]

/-- Only the retained letters have to be constant. -/
def selected (B : Type) (j : J) (o : A → O) : Inputs A B J O → ℝ :=
  Pi.single ((fun _ => j),o) 1

theorem selected_norm (j : J) (o : A → O) : en (selected B j o) = 1 := by
  rw [en_sum]
  simp [selected,Pi.single_apply]

omit [Fintype J] [Fintype O] [DecidableEq A] [DecidableEq B] in
theorem selected_sym (j : J) (o : A → O) : SymInput (selected B j o) := by
  intro z a e
  have he : z ∘ e = (fun _ => j) ↔ z = (fun _ => j) := by
    constructor
    · intro hu
      funext b
      simpa using congrFun hu (e.symm b)
    rintro rfl
    rfl
  simp [selected,Pi.single_apply,he]

def chosen (B : Type) (a : A) (i : I) (j : J) (o : A → O) :
    (J × (B → J)) × I × Rest a O :=
  ((j,fun _ => j), i, fun k => o k.val)

omit [Fintype I] [Fintype J] [Fintype B] in
theorem emit_at (a : A) (i : I) (j : J) (o : A → O) (C : A → J → Matrix I O ℝ)
    (b : Option B) :
    pull b (emit C (selected B j o) a) (chosen B a i j o) = C a j i (o a) := by
  have hf : move b (j,fun _ => j) = (j,fun _ => j) := by
    cases b with
    | none => rfl
    | some b =>
      change (j,Function.update (fun _ => j) b j) = _
      rw [Function.update_eq_self]
  have hh : atSlot (selected B j o) (fun _ => j) = Pi.single o 1 := by
    ext f
    simp [atSlot,selected,Pi.single_apply]
  rw [pull_apply]
  change emit C (selected B j o) a (move b (j,fun _ => j),i,fun k => o k.val) = _
  rw [hf]
  change (slot a (C a j) *ᵥ atSlot (selected B j o) (fun _ => j)) (i, fun k => o k.val) = _
  rw [hh,mulVec_single_one]
  simp [col_apply,slot,stack,Equiv.funSplitAt]

theorem emit_sq (a : A) (i : I) (j : J) (o : A → O) (C : A → J → Matrix I O ℝ) :
    (((Fintype.card B:ℝ)+1) * C a j i (o a))^2 ≤
       en (insertAll (emit C (selected B j o) a)) := by
  rw [en_sum]
  refine le_trans ?_ (single_le_sum (f := fun x =>
    (insertAll (emit C (selected B j o) a) x)^2)
    (fun _ _ => sq_nonneg _) (mem_univ (chosen B a i j o)))
  simp only [insertAll,Finset.sum_apply,emit_at,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_option,Nat.cast_add,Nat.cast_one,le_refl]

end LogRank.Bands
