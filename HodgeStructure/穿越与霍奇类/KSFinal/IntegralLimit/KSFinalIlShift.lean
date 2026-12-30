import KSFinalIlResidual

namespace KSFinal
namespace IntegralLimit

open Finset

variable {ι M : Type*} [DecidableEq ι] [AddCommGroup M]
variable {P : ℕ → AddSubgroup M} {S : Finset ι} {a b u : ι} {k : ℕ}
    {f g : Finset ι → M}

theorem low_shift (hf : Tests P S (k+1) f) (hu : u ∈ S)
    (hz : NullSlice (S.erase u) (k+1) f) (hsize : 2*(k+1) ≤ S.card) :
    Tests (shift P) (S.erase u) k (branch u f) := by
  induction k generalizing P S f with
  | zero => exact low_value hf hu hz hsize (empty_subset _) card_empty
  | succ k ih =>
    refine ⟨fun _ hj hc ↦ low_value hf hu hz hsize hj hc, ?_⟩
    intro a ha b hb hab
    obtain ⟨hau,ha'⟩ := mem_erase.mp ha
    obtain ⟨hbu,hb'⟩ := mem_erase.mp hb
    rw [swapD_branch hau.symm hbu.symm, ← next_set]
    refine ih (hf.2 a ha' b hb' hab) (by simp [hau.symm, hbu.symm, hu]) ?_ ?_
    · rw [next_set]
      exact hz.diff ha hb
    · have := rem_card ha' hb' hab
      omega

theorem high_shift (hf : Tests P S k f) (hu : u ∈ S)
    (hz : NullSlice (S.erase u) (k-1) (branch u f)) (hsize : S.card ≤ 2*k) :
    Tests (shift P) (S.erase u) k f := by
  induction k generalizing P S f with
  | zero =>
    have := card_erase_add_one hu
    omega
  | succ k ih =>
    refine ⟨fun _ hj hc ↦ high_value hf hu hz hj hc, ?_⟩
    intro a ha b hb hab
    obtain ⟨hau,ha'⟩ := mem_erase.mp ha
    obtain ⟨hbu,hb'⟩ := mem_erase.mp hb
    have hrem := rem_card ha' hb' hab
    have hu' : u ∈ (S.erase a).erase b := by simp [hau.symm, hbu.symm, hu]
    rw [← next_set]
    refine ih (hf.2 a ha' b hb' hab) hu' ?_ (by omega)
    rw [next_set, ← swapD_branch hau.symm hbu.symm]
    cases k with
    | zero =>
      have := card_erase_add_one hu'
      omega
    | succ => exact hz.diff ha hb

end IntegralLimit
end KSFinal
