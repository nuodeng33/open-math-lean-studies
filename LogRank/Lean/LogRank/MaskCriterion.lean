module

public import LogRank.TagDiscount

/-!
Uniform discounts on a suitably chosen entrywise product suffice.
The converse needs just one row strip. No such uniform bound is
proved here.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Masking

open Unified Exceptional LogRank.Positive Coupling

def Test : Prop :=
  ∃ A p : ℕ, ∀ (I : Type) [Fintype I] [Nonempty I] (g : I → I → Bool),
    let s := (bitMatrix g).rank
    3 ≤ s → Function.swap g = g → Discount g (quota A p s)

theorem test_of_claim (hc : Claim) : Test := by
  obtain ⟨A,p,he⟩ := claim_iff_real_menu.mp hc
  refine ⟨A,p,fun I _ _ g hr hs => ?_⟩
  have hl := (realMenuMin_zero_iff g _ (Nat.two_pow_pos _)).mp (he I I g)
  rw [StripLibrary,hs,or_self] at hl
  obtain ⟨U,hu,hb⟩ := hl.big Finset.univ_nonempty
  rw [Finset.card_univ] at hb
  exact strip_discount hr hb (quota_size _ _ _).2 hu

/-- The masks in each fixed pair of ambient spaces are excluded
simultaneously by a single law. Changing those spaces can change
the law and the small exceptional strips. -/
def Obstructions (t : ℕ) : Prop :=
  ∀ A p : ℕ, ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I)
    (g : I → I → Bool) (μ : I → I → ℝ) (H k : ℕ),
    quota A p (bitMatrix g).rank ≤ H ∧ Combined g μ H k t ∧
    Flexible g H ∧ Screen g H ∧ Avoidance g H

theorem of_failure (t : ℕ) (hc : ¬ Claim) : Obstructions t := by
  intro A p
  obtain ⟨I,_,_,g,μ,H,k,ha,h⟩ := (failure_iff_family t).mp hc A p
  exact ⟨I,inferInstance,inferInstance,g,μ,H,k,ha,h,all_priors h.guard h.symmetric,
    select h.guard h.symmetric,avoid h.guard h.symmetric⟩

theorem excludes {t : ℕ} (h : Obstructions t) : ¬ Test := by
  rintro ⟨A,p,he⟩
  obtain ⟨I,_,_,g,_,_,_,hq,hg,_,hs,_⟩ := h A p
  exact obstruction hs hq (he I g hg.special.1 hg.symmetric)

theorem claim_iff_discount : Claim ↔ Test := by
  refine ⟨test_of_claim,fun ht => ?_⟩
  by_contra hn
  exact excludes (of_failure 0 hn) ht

theorem failure_iff_exclusion (t : ℕ) : ¬ Claim ↔ Obstructions t :=
  ⟨of_failure t,fun h hc => excludes h (test_of_claim hc)⟩

end LogRank.Masking
