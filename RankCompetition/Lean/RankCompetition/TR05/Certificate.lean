module

public import RankCompetition.TR05.Masks

/-!
The rank conclusion of a checked certificate. The selected masks can
be listed in any order. The interpretation of the packed words works
for the real numbers, independently of how the weights were found.
-/

@[expose] public section
set_option autoImplicit false
open Finset
namespace RankCompetition.TR05.Radix

variable {h k : ℕ}

def Independent (x : Positions h k) (rows : List (List (Fin h))) : Prop :=
  ∀ (y : Fin h → ℝ) (t : Fin k → ℝ) (v : Fin k → Fin h → ℝ),
    (∀ s ∈ rows, form x s.toFinset y t v = 0) → y = 0 ∧ t = 0 ∧ v = 0

def passed (B : ℕ) (x : Positions h k) (rows : List (List (Fin h)))
    (cert : List ProofRow) : Bool :=
  decide (h+(h+1)*k ≤ cert.length) && verify B (rows.map (row B x)) cert

theorem independent_of_passed {B : ℕ} {x : Positions h k}
    {rows : List (List (Fin h))} {cert : List ProofRow}
    (hn : ∀ s ∈ rows, s.Nodup) (hp : passed B x rows cert = true) :
    Independent x rows := by
  intro y t v hz
  simp only [passed,Bool.and_eq_true,decide_eq_true_eq] at hp
  have hv := sound (z:=vector y t v) (by
    intro w hw
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hw
    rw [←hz s hs]
    exact row_spells _ _ _ _ (hn s hs)) hp.2
  have lt (i : Fin k) : start h i + (h+1) ≤ cert.length := by
    have hi := Nat.mul_le_mul_left (h+1) i.isLt
    rw [Nat.mul_succ] at hi
    unfold start
    omega
  refine ⟨funext (fun j => ?_),funext (fun i => ?_),funext (fun i => funext (fun j => ?_))⟩
  · simpa only [Pi.zero_apply,vec_first] using hv j.val (by omega)
  · simpa only [Pi.zero_apply,vec_base] using hv (start h i) (by have := lt i; omega)
  · simpa only [Pi.zero_apply,vec_move] using hv (start h i + (j.val+1)) (by have := lt i;omega)

end RankCompetition.TR05.Radix
