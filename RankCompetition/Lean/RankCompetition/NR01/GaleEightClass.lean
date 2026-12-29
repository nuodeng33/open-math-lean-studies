module

public import RankCompetition.NR01.GaleEightCover
public import RankCompetition.NR01.GaleEightCount

/-! Coverage leaves a cycle on one of the checked rosters. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Small

open RankCompetition.NR01.Odd Odd.Gon Transfer


variable {n m : ℕ} [NeZero n] {s : Label m → Bool} {t : Label m → ℝ} {z : Roster}
  {π : Equiv.Perm (Label m)} {f : Fin n → Face m} {X Y : Face m}

def renamed (π : Equiv.Perm (Label m)) (f : Fin n → Face m) (i : Fin n) :=
  (f i).image π.symm

omit [NeZero n] in
theorem image_back (π : Equiv.Perm (Label m)) (U : Face m) :
    (U.image π.symm).image π = U := by
  rw [image_image]
  simp [Function.comp_def]

omit [NeZero n] in
theorem recover (π : Equiv.Perm (Label m)) (f : Fin n → Face m) (i : Fin n) :
    (renamed π f i).image π = f i := image_back π _

theorem recover_change (π : Equiv.Perm (Label m)) (f : Fin n → Face m) (i : Fin n) :
    (change (renamed π f) i).image π = change f i := by
  rw [change,image_union,recover,recover]
  rfl

theorem recover_subset {i : Fin n} (h : X ⊆ change (renamed π f) i) :
    X.image π ⊆ change f i := by
  rw [← recover_change π f i]
  exact image_mono _ h

theorem renamed_avoids (h : Avoids f (X.image π) (Y.image π)) :
    Avoids (renamed π f) X Y := by
  intro a b c d ha hb hc h₁ h₂ h₃ h₄
  exact h a b c d ha hb hc (recover_subset h₁) (recover_subset h₂)
    (recover_subset h₃) (recover_subset h₄)

theorem Covers.pattern (hc : Covers s t z π) (h : Cycle s t f) :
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
  · intro i k he he' hs
    exact h.outside i k he he' (by rw [← recover π f k];exact recover_subset hs)
  · intro X Y hs
    obtain ⟨hl,hr⟩ := h.separation _ _ (hc.cuts X Y hs)
    exact ⟨renamed_avoids hl,renamed_avoids hr⟩
  intro i j k l a hi hk
  have claim (u v : Fin n) (he : renamed π f u \ change (renamed π f) v = {a}) :
      f u \ change f v = {π a} := by
    have he' := congrArg (fun x : Face m => x.image π) he
    simp only [image_sdiff _ _ π.injective,recover,recover_change,image_singleton] at he'
    exact he'
  exact h.singleton i j k l (π a) (claim i j hi) (claim k l hk)

theorem Covers.occurs (hc : Covers s t z π)
    (h : ∀ key : Face m → ℕ, ∃ f : Fin n → Face m,
      Cycle s t f ∧ ∀ i, key (f 0) ≤ key (f i)) : Occurs n m z := by
  intro key
  obtain ⟨f,hf,he⟩ := h (fun U => key (U.image π.symm))
  exact ⟨renamed π f,hc.pattern hf,he⟩



theorem classify {cutoff count : ℕ} {book : ℕ → Roster} {hint : ℕ → ℕ → ℕ}
    (hm : m = 7 ∨ m = 8) (hc : cutoff ≤ n) (hall : Complete m cutoff count book hint)
    (h : Evidence n m) : ∃ i < count, Occurs n m (book i) := by
  obtain ⟨s,t,ht,hq⟩ := h
  obtain ⟨a,ha,he⟩ := writeBits_colors (by omega : 0 < m) s
  obtain ⟨b,hb,hb'⟩ := writeBits_ties t ht
  have hl : 2^(m-1) ≤ 256 := by rcases hm with rfl|rfl <;> decide
  obtain ⟨f,hf,_⟩ := hq (fun _ => 0)
  have hr := enough (by omega) (ha.trans_le hl) (hb.trans_le hl) he hb' hf
  obtain ⟨i,hi,π,hπ⟩ := covered hm (ha.trans_le hl) (hb.trans_le hl) he hb'
    (hall _ ha _ hb) (hc.trans hr)
  exact ⟨i,hi,hπ.occurs hq⟩

end RankCompetition.NR01.Gale.Small
