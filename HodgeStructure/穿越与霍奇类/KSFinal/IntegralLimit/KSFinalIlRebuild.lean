import KSFinalIlPatch

namespace KSFinal
namespace IntegralLimit

open Finset

variable {ι M : Type*} [DecidableEq ι] [AddCommGroup M]
variable {P : ℕ → AddSubgroup M} {S : Finset ι} {a b u : ι} {k : ℕ}
    {f g : Finset ι → M}

theorem Tests.rebuild (h : Antitone P) (hf : Tests P S k f) :
    OnSlice P S k f := by
  induction S using Finset.strongInductionOn generalizing P k f with
  | _ S ih =>
    cases k with
    | zero =>
      exact ⟨_, .const (show f ∅ ∈ P 0 from hf), fun _ _ hc ↦
        congrArg f (card_eq_zero.mp hc).symm⟩
    | succ k =>
      by_cases hs : S.Nonempty
      · obtain ⟨u,hu⟩ := hs
        by_cases hlow : 2*(k+1) ≤ S.card
        · exact OnSlice.low h hu hf hlow (ih _ (erase_ssubset hu) h (hf.trim (erase_subset ..)))
            (fun _ ht ↦ ih _ (erase_ssubset hu) (shift_anti h) ht)
        · exact OnSlice.high h hu hf (by omega) (ih _ (erase_ssubset hu) h (hf.branch hu))
            (fun _ ht ↦ ih _ (erase_ssubset hu) (shift_anti h) ht)
      · refine ⟨_, .const ((P 0).zero_mem), ?_⟩
        intro J hj hc
        exact False.elim (hs ((card_pos.mp (by omega : 0 < J.card)).mono hj))

lemma Tests.congr (ht : Tests P S k g) (hgf : ∀ J ⊆ S, J.card = k → g J = f J) :
    Tests P S k f := by
  induction k generalizing P S f g with
  | zero =>
    rw [Tests]
    rw [← hgf ∅ (empty_subset _) card_empty]
    exact ht
  | succ k ih =>
    refine ⟨fun J hj hc ↦ (hgf J hj hc) ▸ ht.1 J hj hc, ?_⟩
    intro a ha b hb hab
    refine ih (ht.2 a ha b hb hab) ?_
    intro J hj hc
    have hn := insert_next ha (Subset.trans hj (erase_subset ..)) hc
    have hn' := insert_next hb (Subset.trans hj (erase_subset_erase _ (erase_subset ..))) hc
    rw [swapD, swapD, (branch_arg hj).1, (branch_arg hj).2,
      hgf _ hn.1 hn.2, hgf _ hn'.1 hn'.2]

theorem slice_iff (h : Antitone P) :
    Tests P S k f ↔ OnSlice P S k f := by
  refine ⟨Tests.rebuild h, ?_⟩
  rintro ⟨g,hg,hgf⟩
  exact (hg.tests h).congr hgf

end IntegralLimit
end KSFinal
