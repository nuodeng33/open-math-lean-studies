module

public import RankCompetition.NR01.GaleEightMenu

/-! A criterion for transporting cuts under permutations of labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Small

open RankCompetition.NR01.Odd Odd.Gon Transfer

variable {m : ℕ} {a b c : Label m} {s : Label m → Bool} {X Y : Face m}

def arrow (s : Label m → Bool) (a b : Label m) :=
  Bool.xor (decide (a < b)) (Bool.xor (s a) (s b))

def Between (s : Label m → Bool) (a b c : Label m) :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ arrow s a b = arrow s a c ∧ arrow s b c = arrow s a c

theorem swapped (s : Label m → Bool) (h : a ≠ b) :
    arrow s b a = !(arrow s a b) := by
  unfold arrow
  rcases lt_or_gt_of_ne h with h|h <;>
    cases s a <;> cases s b <;> simp [h,h.not_gt]

theorem Between.reverse (h : Between s a b c) : Between s c b a := by
  obtain ⟨hab,hac,hbc,h₁,h₂⟩ := h
  refine ⟨hbc.symm,hac.symm,hab.symm,?_⟩
  rw [swapped s hbc,swapped s hac,swapped s hab,h₁,h₂]
  exact ⟨rfl,rfl⟩

theorem sorted_between (s : Label m → Bool) (hab : a < b) (hbc : b < c) :
    (Between s a b c ↔ s a = s b ∧ s b = s c) ∧
    (Between s b a c ↔ s a = s b ∧ s b ≠ s c) ∧
    (Between s a c b ↔ s a ≠ s b ∧ s b = s c) := by
  have hac := hab.trans hbc
  simp only [Between,ne_eq,hab.ne,hbc.ne,hac.ne,hab.ne',hbc.ne',
    arrow,hab,hbc,hac,hab.not_gt,hbc.not_gt]
  cases s a <;> cases s b <;> cases s c <;> decide

theorem cut_between (h : Cut s X Y) :
    ∃ a b c, Between s a b c ∧ X = {a,c} ∧ Y = {b} := by
  obtain ⟨a,b,c,h₁,h₂,h⟩ := h
  obtain ⟨p,q,r⟩ := sorted_between s h₁ h₂
  rcases h with ⟨he,he',hX,hY⟩|⟨he,he',hX,hY⟩|⟨he,he',hX,hY⟩
  · exact ⟨a,b,c,p.mpr ⟨he,he'⟩,hX,hY⟩
  · exact ⟨b,a,c,q.mpr ⟨he,he'⟩,hX,hY⟩
  exact ⟨a,c,b,r.mpr ⟨he,he'⟩,hX,hY⟩

theorem between_ascending (h : Between s a b c) (hac : a < c) : Cut s {a,c} {b} := by
  rcases lt_or_gt_of_ne h.1 with hab|hab
  · rcases lt_or_gt_of_ne h.2.2.1 with hbc|hbc
    · obtain ⟨h₁,h₂⟩ := (sorted_between s hab hbc).1.mp h
      exact ⟨a,b,c,hab,hbc,Or.inl ⟨h₁,h₂,rfl,rfl⟩⟩
    obtain ⟨h₁,h₂⟩ := (sorted_between s hac hbc).2.2.mp h
    exact ⟨a,c,b,hac,hbc,Or.inr (Or.inr ⟨h₁,h₂,rfl,rfl⟩)⟩
  obtain ⟨h₁,h₂⟩ := (sorted_between s hab hac).2.1.mp h
  exact ⟨b,a,c,hab,hac,Or.inr (Or.inl ⟨h₁,h₂,rfl,rfl⟩)⟩

theorem Between.cut (h : Between s a b c) : Cut s {a,c} {b} := by
  rcases lt_or_gt_of_ne h.2.1 with hac|hac
  · exact between_ascending h hac
  rw [show ({a,c} : Face m) = {c,a} by ext; simp [or_comm]]
  exact between_ascending h.reverse hac

theorem carry_cut {u : Label m → Bool} (π : Equiv.Perm (Label m)) {rev : Bool}
    (h : ∀ i j, i ≠ j → arrow s (π i) (π j) = Bool.xor (arrow u i j) rev)
    (hc : Cut u X Y) : Cut s (X.image π) (Y.image π) := by
  obtain ⟨a,b,c,⟨hab,hac,hbc,h₁,h₂⟩,rfl,rfl⟩ := cut_between hc
  rw [image_insert,image_singleton,image_singleton]
  apply Between.cut
  refine ⟨π.injective.ne hab,π.injective.ne hac,π.injective.ne hbc,?_⟩
  rw [h _ _ hab,h _ _ hac,h _ _ hbc,h₁,h₂]
  exact ⟨rfl,rfl⟩



end RankCompetition.NR01.Gale.Small
