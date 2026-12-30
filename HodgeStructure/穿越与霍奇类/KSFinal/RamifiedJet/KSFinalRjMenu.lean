import KSFinalRjSharp

namespace KSFinal
noncomputable section
namespace RamifiedJet
open PowerSeries

variable {K V : Type*} [Field K] {E H e q D : ℕ}

/-- The two entries are ramification and truncation order. -/
abbrev Menu := Set (ℕ × ℕ)

def Positive (M : Menu) : Prop := ∀ e q, (e,q) ∈ M → 0 < e

def Hits (M : Menu) (E : ℕ) : Prop :=
  ∀ a, 0 < a → a ≤ E → ∃ e q, (e,q) ∈ M ∧ a ∣ e

def Safe (M : Menu) (H : ℕ) : Prop := ∀ e q, (e,q) ∈ M → e * H ≤ q

/-- A root of the label may have several different branches.
Only one of degree at most E is required. The vertical condition
is a nilpotence statement at a putative section, before taking orders. -/
structure Test (K V : Type*) [Field K] (E H : ℕ) where
  trueLabels : Set V
  accepts : (q : ℕ) → Jet K q → V → Prop
  horizontal : ∀ v ∈ trueLabels, ∃ a, 0 < a ∧ a ≤ E ∧
    ∀ e q, 0 < e → a ∣ e → accepts q (t K q ^ e) v
  vertical : ∀ q (u : Jet K q) v, accepts q u v → v ∉ trueLabels → u ^ H = 0

def Seen (M : Menu) (Y : Test K V E H) : Set V :=
  {v | ∃ e q, (e,q) ∈ M ∧ Y.accepts q (t K q ^ e) v}

theorem seen_sound {M : Menu} (Y : Test K V E H) (hs : Safe M H) :
    Seen M Y ⊆ Y.trueLabels := by
  rintro v ⟨e,q,he,hv⟩
  by_contra hn
  have hz := Y.vertical _ _ _ hv hn
  rw [← pow_mul,monomial_zero] at hz
  exact not_lt_of_ge (hs e q he) hz

theorem seen_complete {M : Menu} (Y : Test K V E H) (hp : Positive M) (hh : Hits M E) :
    Y.trueLabels ⊆ Seen M Y := by
  intro v hv
  obtain ⟨a,ha,he,hl⟩ := Y.horizontal v hv
  obtain ⟨e,q,hM,hd⟩ := hh _ ha he
  exact ⟨_,_,hM,hl _ _ (hp _ _ hM) hd⟩

theorem seen_exact {M : Menu} (Y : Test K V E H) (hp : Positive M)
    (hh : Hits M E) (hs : Safe M H) : Seen M Y = Y.trueLabels :=
  Set.Subset.antisymm (seen_sound Y hs) (seen_complete Y hp hh)

end RamifiedJet
end
end KSFinal
