import KSFinalIlFrames

namespace KSFinal
namespace IntegralLimit

open Finset

variable {ι M : Type*} [DecidableEq ι] [AddCommGroup M]
variable {P : ℕ → AddSubgroup M} {S : Finset ι} {a b u : ι} {k : ℕ}
    {f g : Finset ι → M}

variable {A : Type*} {F : Frames ι M A} {Q : ℕ → AddSubgroup M} {e : A}

theorem Obeys.tests (h : Obeys F Q) (hq : Monotone Q) (he : F.valid e S k) :
    Tests (paired Q k) S k (F.read e) := by
  induction k generalizing S e with
  | zero => exact h he _ (empty_subset _) card_empty
  | succ k ih =>
    refine ⟨fun J hj hc ↦ h he J hj hc, ?_⟩
    intro a ha b hb hab
    obtain ⟨i,j,l,hi,hj,hl,heq⟩ := F.four he a ha b hb hab
    have hm : shift (paired Q (k+1)) = paired Q k := by
      funext n
      simp [shift, paired]
    rw [hm]
    have hlift := ((ih hi).add (ih hj) (paired_anti hq _)).sub (ih hl)
    refine hlift.congr ?_
    intro J hJ hc
    rw [swapD, (branch_arg hJ).1, (branch_arg hJ).2]
    exact heq J hJ hc

/-- All the primitive frames force simultaneous subgroup-valued indicator
coefficients with the precise shift by the number of unused pairs. -/
theorem Obeys.reconstruct (h : Obeys F Q) (hq : Monotone Q) (he : F.valid e S k) :
    ∃ g, Polynomial (paired Q k) g ∧ ∀ J ⊆ S, J.card = k → g J = F.read e J :=
  (paired_recovery hq).mp (h.tests hq he)

theorem Obeys.leading (h : Obeys F Q) (hq : Monotone Q) (he : F.valid e S k)
    (hz : ∀ r < k, Q r = ⊥) :
    ∃ c ∈ Q k, ∀ J ⊆ S, J.card = k → F.read e J = c := by
  cases k with
  | zero =>
    exact ⟨_,h he ∅ (empty_subset _) card_empty, fun J _ hc ↦
      congrArg (F.read e) (card_eq_zero.mp hc)⟩
  | succ k =>
    exact top_recovery (paired_anti hq _) (hz k (by omega)) (h.tests hq he)

theorem Obeys.mixed (h : Obeys F Q) (he : F.valid e S k) (hz : Q k = ⊥) :
    NullSlice S k (F.read e) := by
  intro J hj hc
  have h' := h he J hj hc
  rwa [hz, AddSubgroup.mem_bot] at h'

end IntegralLimit
end KSFinal
