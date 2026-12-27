module

public import LogRank.Features
public import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Option

/-! Repetitions of Boolean letters have no effect. Counting
square-free supports gives the sum of binomial coefficients. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank

variable {X Y : Type} {d r : ℕ}

def wordSupport [DecidableEq Y] (w : Fin d → Option Y) : Finset Y :=
  Finset.eraseNone (Finset.univ.image w)

theorem wordSupport_card [DecidableEq Y] (w : Fin d → Option Y) : (wordSupport w).card ≤ d :=
  (Finset.card_eraseNone_le _).trans (Finset.card_image_le.trans (by simp))

theorem wordSupport_eval [DecidableEq Y] (f : X → Y → Bool)
    (w : Fin d → Option Y) (x : X) :
    features f d x w = ∏ y ∈ wordSupport w, bitMatrix f x y := by
  rw [features_apply]
  by_cases h : ∀ y ∈ wordSupport w, f x y = true
  · rw [Finset.prod_eq_one (s := wordSupport w) (f := bitMatrix f x)
        (fun y hy => by simp [h y hy])]
    refine Finset.prod_eq_one fun i hi => ?_
    cases hw : w i with
    | none => rfl
    | some y =>
      have hy : y ∈ wordSupport w := Finset.mem_eraseNone.mpr
        (Finset.mem_image.mpr ⟨i,hi,hw⟩)
      simp [h y hy]
  push Not at h
  obtain ⟨y,hy,hx⟩ := h
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp (Finset.mem_eraseNone.mp hy)
  rw [Finset.prod_eq_zero (f := bitMatrix f x) hy (by simp [hx])]
  exact Finset.prod_eq_zero hi (by simp [he,hx])

theorem features_rank_by_letters (f : X → Fin r → Bool) (d : ℕ) :
    (features f d).rank ≤ ∑ j ∈ Finset.range (d+1), r.choose j := by
  let L := (Finset.range (d+1)).biUnion fun j => Finset.powersetCard j
    (Finset.univ : Finset (Fin r))
  let C (s : ↥L) (x : X) := ∏ y ∈ s.val, bitMatrix f x y
  have hmem (w : Fin d → Option (Fin r)) : wordSupport w ∈ L :=
    Finset.mem_biUnion.mpr ⟨(wordSupport w).card,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (wordSupport_card w)),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩⟩
  have hs : Set.range (features f d).col ⊆ Set.range C := by
    rintro _ ⟨w,rfl⟩
    exact ⟨⟨_,hmem w⟩,funext fun x => (wordSupport_eval f w x).symm⟩
  rw [← Matrix.finrank_span_range_col]
  let _ := Module.Finite.span_of_finite ℝ (Set.finite_range C)
  apply (Submodule.finrank_mono (Submodule.span_mono (R := ℝ) hs)).trans
  apply (finrank_range_le_card (R := ℝ) C).trans
  rw [Fintype.card_coe]
  apply Finset.card_biUnion_le.trans
  simp [Finset.card_powersetCard]

theorem features_rank_binomial [Fintype Y] (f : X → Y → Bool) (d : ℕ) :
    (features f d).rank ≤ ∑ j ∈ Finset.range (d+1), (bitMatrix f).rank.choose j := by
  obtain ⟨c,hc⟩ := features_basis f d
  rw [hc]
  exact features_rank_by_letters _ _

end LogRank
