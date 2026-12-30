import KSFinalIlBranch

namespace KSFinal
namespace IntegralLimit

open Finset

variable {ι M : Type*} [DecidableEq ι] [AddCommGroup M]
variable {P : ℕ → AddSubgroup M} {S : Finset ι} {a b u : ι} {k : ℕ}
    {f g : Finset ι → M}

/-- Every derivative on disjoint pairs has its required subgroup. -/
def Tests (P : ℕ → AddSubgroup M) (S : Finset ι) : ℕ → (Finset ι → M) → Prop
  | 0, f => f ∅ ∈ P 0
  | k+1, f => (∀ J ⊆ S, J.card = k+1 → f J ∈ P 0) ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
    Tests (shift P) ((S.erase a).erase b) k (swapD a b f)

theorem Tests.eval (ht : Tests P S k f) {J : Finset ι} (hj : J ⊆ S)
    (hc : J.card = k) : f J ∈ P 0 := by
  cases k with
  | zero =>
    rw [card_eq_zero.mp hc]
    exact ht
  | succ => exact ht.1 J hj hc

theorem Expr.tests (hf : Expr P f) (h : Antitone P) : Tests P S k f := by
  induction k generalizing P S f with
  | zero => exact hf.val h ∅
  | succ k ih =>
    refine ⟨fun J _ _ ↦ hf.val h J, ?_⟩
    exact fun _ _ _ _ hab ↦ ih (hf.diff h hab) (shift_anti h)

lemma swapD_sub (a b : ι) (f g : Finset ι → M) :
    swapD a b (fun J ↦ f J - g J) = fun J ↦ swapD a b f J - swapD a b g J := by
  funext J
  exact sub_sub_sub_comm _ _ _ _

lemma Tests.sub (hf : Tests P S k f) (hg : Tests P S k g) :
    Tests P S k (fun J ↦ f J - g J) := by
  induction k generalizing P S f g with
  | zero => exact AddSubgroup.sub_mem _ hf hg
  | succ k ih =>
    refine ⟨fun J hh hc ↦ AddSubgroup.sub_mem _ (hf.1 J hh hc) (hg.1 J hh hc), ?_⟩
    intro a ha b hb hab
    rw [swapD_sub]
    exact ih (hf.2 a ha b hb hab) (hg.2 a ha b hb hab)

lemma Tests.trim (hf : Tests P S k f) {T : Finset ι} (hs : T ⊆ S) :
    Tests P T k f := by
  induction k generalizing P S T f with
  | zero => exact hf
  | succ k ih =>
    refine ⟨fun J hh hc ↦ hf.1 J (Subset.trans hh hs) hc, ?_⟩
    intro a ha b hb hab
    exact ih (hf.2 a (hs ha) b (hs hb) hab) (erase_subset_erase b (erase_subset_erase a hs))

end IntegralLimit
end KSFinal
