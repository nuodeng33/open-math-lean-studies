module

public import LogRank.SliceRelative

/-! Uniform containment for all finite nonempty input domains, with ranks and communication measured on the tested table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slice

open Finset Matrix Module Switchboard Axis Fibre LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q u a b c d h k m n r p : ℕ}

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
  {f : X → Y → Bool} {M : A → B → Bool} {T : I → B → B}

def Candidate (f : X → Y → Bool) (F : Z → J → Bool) [Fintype Z] [Fintype J]
    (r n : ℕ) : Prop :=
  r ≤ (commMatrix F).rank ∧ (commMatrix F).rank ≤ wide r^(n+3) ∧
  detCommComplexity f ≤ detCommComplexity F ∧
  detCommComplexity F ≤ detCommComplexity f + cost r n ∧
  Stays f F n (wide r)

theorem candidate (f : X → Y → Bool) (hr : (commMatrix f).rank = r) (n : ℕ) :
    Candidate f (bundle (wide r) (arity (wide r^n)) f) r n := by
  have hs := wide_pos r
  have ha := Nat.pow_pos (n := n) hs
  have hq : 0 < arity (wide r^n) := by rw [arity_eq]; positivity
  have hm := ceiling f n hr.le
  refine ⟨hr.ge.trans (rank_floor hs hq f),hm,depth_floor f hs hq,
    (Axis.depth_upper (f := f) _ _ hq).trans ?_,?_⟩
  · rw [← fees]
    omega
  intro A B I _ _ G l e T ht he hx
  have h := power_slack hx hm
  exact containment f (wide r) ha G l e T ht he (by omega)

theorem all_tables (f : X → Y → Bool) (n : ℕ) :
    ∃ (Z J : Type) (_ : Fintype Z) (_ : Fintype J) (F : Z → J → Bool),
      Candidate f F (commMatrix f).rank n :=
  ⟨_,_,inferInstance,inferInstance,_,candidate f rfl n⟩

end LogRank.Slice
