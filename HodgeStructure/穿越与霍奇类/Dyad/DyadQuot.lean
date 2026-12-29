import DyadLift

noncomputable section
namespace Dyad
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

variable {C L : Type} [AddCommGroup C] [AddCommGroup L]
variable {U : C →+ L} {v : ℕ → L} {A : C} {t : ℕ → C}

def cut (U : C →+ L) (v : ℕ → L) (n : ℕ) :=
  QuotientAddGroup.mk' U.range (v n)

theorem cut_zero {n : ℕ} : cut U v n = 0 ↔ ∃ c, U c = v n :=
  QuotientAddGroup.eq_zero_iff (v n)

theorem quotChain (h : Lift U v A t) : Chain (cut U v) := by
  have e (c : C) : QuotientAddGroup.mk' U.range (U c) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr ⟨c,rfl⟩
  constructor
  · unfold cut
    rw [←map_nsmul,←h.first,e]
  · intro i
    have s := e (t i)
    rw [h.step,map_sub,map_nsmul,sub_eq_zero] at s
    exact s.symm

theorem fail_iff_half (h : Lift U v A t) :
    (¬∃ c, U c = v 0) ↔ ∃ f : L →+ Phase, (∀ c, f (U c) = 0) ∧ f (v 0) = half := by
  rw [←cut_zero]
  constructor
  · intro hf
    obtain ⟨g,hg⟩ := (initial (quotChain h)).mp hf
    refine ⟨g.comp (QuotientAddGroup.mk' U.range),?_,hg⟩
    intro c
    have e : QuotientAddGroup.mk' U.range (U c) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨c,rfl⟩
    rw [AddMonoidHom.comp_apply,e,map_zero]
  · rintro ⟨f,hf,g⟩ h'
    obtain ⟨c,e⟩ := cut_zero.mp h'
    exact half_ne (g.symm.trans (by rw [←e,hf]))

theorem annihilate (h : Lift U v A t) (f : L →+ H) (hf : ∀ c, f (U c) = 0) :
    Chain (fun i => f (v i)) := by
  constructor
  · rw [←map_nsmul,←h.first,hf]
  · intro i
    have e := hf (t i)
    rw [h.step,map_sub,map_nsmul,sub_eq_zero] at e
    exact e.symm

end Dyad
