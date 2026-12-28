module

public import LogRank.GapPure

/-! All insertion positions contribute the same scalar on a repeated symbol. -/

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

omit [Fintype I] [Fintype J] [Fintype B] in
theorem same_entry (a : A) (i : I) (j : J) (o : O) (M : J → Matrix I O ℝ)
    (b : Option B) :
    pull b (emit (fun _ => M) (base A B j o) a) (chooseEntry a i j o B) =
       M j i o := by
  rw [pull_apply]
  have hf : move b (j,fun _ => j) = (j,fun _ => j) := by
    cases b with
    | none => rfl
    | some b =>
      change (j,Function.update (fun _ => j) b j) = _
      rw [Function.update_eq_self]
  exact (congrArg (fun z => emit (fun _ => M) (base A B j o) a (z, i, fun _ => o))
    hf).trans (emit_entry a i j o M)

theorem pure_term (a : A) (i : I) (j : J) (o : O) (M : J → Matrix I O ℝ) :
    (((Fintype.card B : ℝ)+1) * M j i o)^2 ≤
       en (insertAll (emit (fun _ => M) (base A B j o) a)) := by
  rw [en_sum]
  refine le_trans ?_ (single_le_sum (f := fun x =>
    (insertAll (emit (fun _ => M) (base A B j o) a) x)^2)
    (fun _ _ => sq_nonneg _) (mem_univ (chooseEntry a i j o B)))
  simp only [insertAll,Finset.sum_apply,same_entry,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_option,Nat.cast_add,Nat.cast_one,le_refl]

theorem pure_lower (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (i : I) (j : J) (o : O) (M : J → Matrix I O ℝ) :
    (Fintype.card A:ℝ) * ((Fintype.card B:ℝ)+1) * M j i o ^ 2 ≤
       energy (fun _ => M) (base A B j o) := by
  rw [energy,le_div_iff₀ (by positivity)]
  refine le_trans ?_ (sum_le_sum (s := univ) fun a _ => pure_term (B := B) a i j o M)
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

end LogRank.Gap
