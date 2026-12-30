import KSFinalIlTests

namespace KSFinal
namespace IntegralLimit

open Finset

variable {ι M : Type*} [DecidableEq ι] [AddCommGroup M]
variable {P : ℕ → AddSubgroup M} {S : Finset ι} {a b u : ι} {k : ℕ}
    {f g : Finset ι → M}

def branch (u : ι) (f : Finset ι → M) (J : Finset ι) := f (insert u J)

lemma swapD_branch (hua : u ≠ a) (hub : u ≠ b) :
    swapD a b (branch u f) = branch u (swapD a b f) := by
  funext J
  simp only [swapD, branch, oneOut, erase_insert_of_ne hua, erase_insert_of_ne hub,
    insert_comm]

lemma rem_card (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    ((S.erase a).erase b).card + 2 = S.card := by
  have hm := card_erase_add_one (mem_erase.mpr ⟨hab.symm,hb⟩ : b ∈ S.erase a)
  have h0 := card_erase_add_one ha
  omega

lemma insert_next {J : Finset ι} (ha : a ∈ S) (hj : J ⊆ S.erase a) (hc : J.card = k) :
    insert a J ⊆ S ∧ (insert a J).card = k+1 := by
  exact ⟨insert_subset ha (Subset.trans hj (erase_subset ..)),
    (card_insert_of_notMem (fun h ↦ notMem_erase _ _ (hj h))).trans (congrArg Nat.succ hc)⟩

lemma branch_arg {J : Finset ι} (hj : J ⊆ (S.erase a).erase b) :
    oneOut a b J = insert a J ∧ oneOut b a J = insert b J := by
  have ha : a ∉ J := fun h ↦ (mem_erase.mp (mem_erase.mp (hj h)).2).1 rfl
  have hb : b ∉ J := fun h ↦ notMem_erase _ _ (hj h)
  simp [oneOut, erase_eq_of_notMem ha, erase_eq_of_notMem hb]

lemma next_set (S : Finset ι) (a b u : ι) :
    ((S.erase a).erase b).erase u = ((S.erase u).erase a).erase b := by
  ext x
  simp only [mem_erase]
  grind

lemma Tests.branch (hf : Tests P S (k+1) f) (hu : u ∈ S) :
    Tests P (S.erase u) k (branch u f) := by
  induction k generalizing P S f with
  | zero =>
    have hn := insert_next hu (empty_subset _) (card_empty)
    exact hf.1 _ hn.1 hn.2
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · intro J hj hc
      have hn := insert_next hu hj hc
      exact hf.1 _ hn.1 hn.2
    intro a ha b hb hab
    obtain ⟨hau,ha'⟩ := mem_erase.mp ha
    obtain ⟨hbu,hb'⟩ := mem_erase.mp hb
    rw [swapD_branch hau.symm hbu.symm, ← next_set]
    exact ih (hf.2 _ ha' _ hb' hab) (by simp [hau.symm, hbu.symm, hu])

end IntegralLimit
end KSFinal
