module

public import LogRank.AxisResistance

/-! The enlarged selector alphabet costs just one additional short index on the column side. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Axis

open Finset Matrix Module Switchboard LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q a b c d h k m n r p : ℕ}


variable [Fintype X]
theorem depth_upper [Fintype Y] {f : X → Y → Bool} (s q : ℕ) (hq : 0 < q) :
    detCommComplexity (bundle s q f) ≤
      height s + (height q+detCommComplexity f) := by
  cases isEmpty_or_nonempty (Fin s) with
  | inl h =>
    apply Computes.cost_le
    exact ⟨.leaf false,funext fun x => isEmptyElim x.1,Nat.zero_le _⟩
  | inr h =>
    obtain ⟨P,hp,hd⟩ := computes_min f
    have h₁ : Fintype.card (Fin q) ≤ 2^height q := by
      rw [Fintype.card_fin]
      exact (lt_two_height q).le
    let : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
    have h₂ : Fintype.card (Fin s) ≤ 2^height s := by
      rw [Fintype.card_fin]
      exact (lt_two_height s).le
    choose Q' hd' he' using fun i : Fin q =>
      pull_protocol P (fun u : Input s q X => u.2 i) (Prod.snd : Query s q Y → Y)
    have ht (j : Fin s) := sendRight h₁ (fun v : Query s q Y => v.1 j)
      Q' (d := detCommComplexity f) (fun i => (hd' i).trans_le hd)
    choose Q hq he using ht
    obtain ⟨R,hr,hg⟩ := sendLeft h₂ Prod.fst Q hq
    apply Computes.cost_le
    refine ⟨R,?_,hr⟩
    funext u v
    rw [hg,he,he',hp]
    rfl


theorem depth_floor [Fintype Y] (f : X → Y → Bool) (hs : 0 < s) (hq : 0 < q) :
    detCommComplexity f ≤ detCommComplexity (bundle s q f) :=
  ((computes_min (bundle s q f)).pullInputs (fun x => (⟨0,hs⟩,fun _ => x))
    (fun y => (fun _ => ⟨0,hq⟩,y))).cost_le

end LogRank.Axis
