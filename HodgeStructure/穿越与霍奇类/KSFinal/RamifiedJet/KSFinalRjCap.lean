import KSFinalRjSlots

namespace KSFinal
noncomputable section
namespace RamifiedJet
open PowerSeries

variable {K V : Type*} [Field K] {E H e q D : ℕ}

def Works (K : Type*) [Field K] {ι : Type*} (E H : ℕ) (cap : ι → ℕ) : Prop :=
  ∃ f : ι → ℕ × ℕ, Positive (listMenu f) ∧ (∀ i, (f i).2 ≤ cap i) ∧
    ∀ Y : Test K ℕ E H, Seen (listMenu f) Y = Y.trueLabels

theorem exact_caps (K : Type*) [Field K] {ι : Type*} (cap : ι → ℕ)
    (E : ℕ) (hH : 0 < H) : Works K E H cap ↔ Fits E H cap := by
  constructor
  · rintro ⟨f,hp,hc,hw⟩
    have h := (witness_iff K hp E hH).1 (hw (witness K E H))
    exact fits_of_menu hp hc h.1 h.2
  · intro h
    obtain ⟨f,hp,hc,hh,hs⟩ := menu_of_fits h
    exact ⟨f,hp,hc,fun Y => seen_exact Y hp hh hs⟩

theorem simultaneous_caps (K : Type*) [Field K] {ι : Type*} {cap : ι → ℕ}
    (hH : 0 < H) (h : Works K E H cap) :
    ∃ f : ι → ℕ × ℕ, Positive (listMenu f) ∧ (∀ i, (f i).2 ≤ cap i) ∧
      ∀ Y : Test K V E H, Seen (listMenu f) Y = Y.trueLabels := by
  obtain ⟨f,hp,hc,hw⟩ := h
  exact ⟨f,hp,hc,transfer hp hH (hw (witness K E H))⟩

end RamifiedJet
end
end KSFinal
