import KSFinalUsDemands

namespace KSFinal
namespace UniversalSource

open HodgeWidth

variable {ι : Type*} {S : Set (Vec ι)} [Finite ι]

def All (S : Set (Vec ι)) (R : ℕ → Vec ι → Prop) : Prop :=
  ∀ n x, Reach S x → Fits n x → R n x

theorem atoms_suffice (p : Paired S) (R : ℕ → Vec ι → Prop)
    (z : R 0 0)
    (join : ∀ a b x y, R a x → R b y → R (a+b) (x+y))
    (seen : ∀ d ∈ test S, R d.1 d.2) : All S R := by
  intro n x r f
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases e : n = 0
    · subst n
      rw [zero_only f]
      exact z
    have good : valid S (n,x) := ⟨Nat.pos_of_ne_zero e,r,f⟩
    obtain ⟨a,ha,le⟩ := find_test good
    have pos : 0 < a.1 := ha.1.1
    have la : a.1 ≤ n := le.1
    have rem : Reach S (x-a.2) := by
      simpa [sub_eq_add_neg] using r.plus (ha.1.2.1.neg p)
    have step := ih (n-a.1) (by omega) (x-a.2) rem (slack_fits ha.1 good le)
    have endStep := join _ _ _ _ step (seen _ ha)
    rwa [Nat.sub_add_cancel la,sub_add_cancel] at endStep

theorem test_exact (p : Paired S) (Y : Set (Vec ι)) :
    All S (Word Y) ↔ ∀ d ∈ test S, Word Y d.1 d.2 := by
  refine ⟨fun h d hd => h _ _ hd.1.2.1 hd.1.2.2,?_⟩
  exact atoms_suffice p _ Word.nil (fun _ _ _ _ a b => a.plus b)

theorem finite_test (p : Paired S) (U : Submodule ℚ (RatVec ι)) :
    (test S).Finite ∧
    (All S (Word (complete S U)) ↔
      ∀ d ∈ test S, Word (complete S U) d.1 d.2) :=
  ⟨test_finite,test_exact p _⟩

/-- The same family of minimal tests works for every larger choice of letters. -/
theorem test_missing (p : Paired S) {Y : Set (Vec ι)} (h : ¬ All S (Word Y)) :
    ∃ d ∈ test S, ¬ Word Y d.1 d.2 := by
  by_contra! all
  exact h ((test_exact p Y).mpr all)

end UniversalSource
end KSFinal
