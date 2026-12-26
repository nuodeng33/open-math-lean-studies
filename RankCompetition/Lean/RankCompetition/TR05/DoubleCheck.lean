module

public import RankCompetition.TR05.DoubleWords

/-!
Every mixed block uses an independent triple of real weights.
A validated minor tests all of them, including the first block.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.TR05.Radix.Doubles

variable {h k b p M : ℕ}

def Clean (x u : Positions h k) (l : List (List (Fin h))) : Prop :=
  ∀ (a : Fin k → ℝ) (v w : Fin k → Fin h → ℝ),
    (∀ s ∈ l, expression a v w x u s.toFinset = 0) → a = 0 ∧ v = 0 ∧ w = 0

def run (b p M : ℕ) (x u : Positions h k) (l : List (List (Fin h))) (cert : List ℕ) :=
  Residue.checked b p M ((2*h+1)*k) (l.map (item (2^b) x u)) cert

theorem clean {x u : Positions h k} {l : List (List (Fin h))} {cert : List ℕ}
    (hn : ∀ s ∈ l, s.Nodup) (hp : run b p M x u l cert = true) : Clean x u l := by
  unfold run at hp
  intro a v w hz
  have hv := Residue.sound (z:=read a v w) (by
    intro z hw
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hw
    rw [←hz s hs]
    exact spells _ _ _ _ _ _ (hn s hs)) (by
      intro j hj
      have he : ¬ j/(2*h+1) < k := by
        rw [Nat.div_lt_iff_lt_mul (by omega),mul_comm]
        omega
      simp [read,he]) hp
  have lt (i : Fin k) : slot h i + (2*h+1) ≤ (2*h+1)*k := by
    have hi := Nat.mul_le_mul_left (2*h+1) i.isLt
    rw [Nat.mul_succ] at hi
    exact hi
  refine ⟨funext (fun i => ?_),funext (fun i => funext (fun j => ?_)),
    funext (fun i => funext (fun j => ?_))⟩
  · simpa only [Pi.zero_apply,center] using hv (slot h i) (by have := lt i;omega)
  · simpa only [Pi.zero_apply,ordinary] using hv (slot h i+(j.val+1)) (by have := lt i;omega)
  · simpa only [Pi.zero_apply,polar] using hv (slot h i+(h+j.val+1)) (by have := lt i;omega)

end RankCompetition.TR05.Radix.Doubles
