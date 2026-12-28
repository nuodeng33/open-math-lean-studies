import TurnBook
import CyclePay

open Finset
open scoped Classical
noncomputable section
namespace SpectralMenu

namespace Renewal

open PowerSeries Block

variable {r m n d b N j : ℕ}


variable {B : Type}

/-- A unique answer at each index, with common return times.
The parameter set can be infinite. -/
theorem orders (a : ℕ → B) (R : ℕ → Prop)
    (rep : ∀ n h, a (n+h) = a n ↔ R h)
    (b N j : ℕ) (hj : 0 < j) :
    Covers (fun x i => x = a (b+(i : Fin N).val)) j ↔
    N ≤ j ∨ ∃ h, 0 < h ∧ h ≤ j ∧ R h := by
  constructor
  · rintro ⟨T,_,hc,hcov⟩
    by_cases hn : N ≤ j
    · exact Or.inl hn
    right
    by_contra! hr
    have inj : Set.InjOn (fun n => a (b+n)) (range (j+1) : Finset ℕ) := by
      intro i hi k hk he
      have h₁ := mem_range.mp hi
      have h₂ := mem_range.mp hk
      change a (b+i) = a (b+k) at he
      rcases lt_trichotomy i k with hu|hu|hu
      · exact (hr (k-i) (by omega) (by omega)
            ((rep (b+i) (k-i)).mp (by rw [show b+i+(k-i)=b+k by omega]; exact he.symm))).elim
      · exact hu
      exact (hr (i-k) (by omega) (by omega)
        ((rep (b+k) (i-k)).mp (by rw [show b+k+(i-k)=b+i by omega];exact he))).elim
    have hsub : (range (j+1)).image (fun i => a (b+i)) ⊆ T := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      have ht := mem_range.mp hi
      obtain ⟨y,hy,he⟩ := hcov ⟨i,by omega⟩
      exact he ▸ hy
    have hl := (card_le_card hsub).trans hc
    rw [card_image_iff.mpr inj,card_range] at hl
    omega
  intro cond
  refine ⟨(range j).image fun i => a (b+i),?_,card_image_le.trans (by simp),?_⟩
  · exact (nonempty_range_iff.mpr hj.ne').image _
  intro i
  refine ⟨a (b+i.val),?_,rfl⟩
  rcases cond with hn|⟨h,hp,hj',hr⟩
  · exact mem_image_of_mem _ (mem_range.mpr (i.isLt.trans_le hn))
  have hp' (n : ℕ) : a (b+n) ∈ (range j).image fun i => a (b+i) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases lt_or_ge n h with ht|ht
      · exact mem_image_of_mem _ (mem_range.mpr (ht.trans_le hj'))
      have he := (rep (b+(n-h)) h).mpr hr
      rw [show b+(n-h)+h=b+n by omega] at he
      rw [he]
      exact ih _ (by omega)
  exact hp' i.val

end Renewal
end SpectralMenu
end
