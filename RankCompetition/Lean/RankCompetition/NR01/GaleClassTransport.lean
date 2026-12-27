module

public import RankCompetition.NR01.GaleClassCovering

/-!
# Transporting a report to the chosen roster
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale

namespace Classify

open Bits

variable {s : Label → Bool} {t : Label → ℝ} {z : Roster}
  {π : Equiv.Perm Label} {f : Fin 25 → Face} {X Y : Face}

def renamed (π : Equiv.Perm Label) (f : Fin 25 → Face) (i : Fin 25) :=
  (f i).image π.symm

theorem image_back (π : Equiv.Perm Label) (U : Face) :
    (U.image π.symm).image π = U := by
  rw [image_image]
  simp [Function.comp_def]

theorem recover (π : Equiv.Perm Label) (f : Fin 25 → Face) (i : Fin 25) :
    (renamed π f i).image π = f i := image_back π _

theorem recover_change (π : Equiv.Perm Label) (f : Fin 25 → Face) (i : Fin 24) :
    (change (renamed π f) i).image π = change f i := by
  rw [change,image_union,recover,recover]
  rfl

theorem recover_subset {i : Fin 24} (h : X ⊆ change (renamed π f) i) :
    X.image π ⊆ change f i := by
  rw [← recover_change π f i]
  exact image_mono _ h

theorem renamed_avoids (h : Avoids f (X.image π) (Y.image π)) :
    Avoids (renamed π f) X Y := by
  intro a b c d ha hb hc h₁ h₂ h₃ h₄
  exact h a b c d ha hb hc (recover_subset h₁) (recover_subset h₂)
    (recover_subset h₃) (recover_subset h₄)

theorem Covers.pattern (hc : Covers s t z π) (h : Report s t f) :
    Pattern z (renamed π f) := by
  constructor
  · intro i
    obtain ⟨j,hj,he⟩ := hc.spoke _ (h.eligible i)
    refine ⟨j,hj,?_⟩
    rw [renamed,he]
    exact image_back π.symm _
  · intro i j he
    apply h.inj
    rw [← recover π f i,← recover π f j,he]
  · intro i k hik hs
    exact h.future i k hik (by rw [← recover π f k];exact recover_subset hs)
  intro X Y hs
  obtain ⟨hl,hr⟩ := h.separation _ _ (hc.cuts X Y hs)
  exact ⟨renamed_avoids hl,renamed_avoids hr⟩

theorem Covers.occurs (hc : Covers s t z π)
    (h : ∀ key : Face → ℕ, ∃ f : Fin 25 → Face,
      Report s t f ∧ ∀ i, key (f 0) ≤ key (f i)) : Occurs z := by
  intro key
  obtain ⟨f,hf,he⟩ := h (fun U => key (U.image π.symm))
  exact ⟨renamed π f,hc.pattern hf,he⟩


end Classify

end RankCompetition.NR01.Gale
