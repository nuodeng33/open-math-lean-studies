import KSFinalPgCost

namespace KSFinal
namespace PolarGap

variable {g : ℕ}

/-- A marked position (a nonzero group) is specified by its
    cohomological degree and its twist. -/
abbrev Marks := ℕ→ℤ→Prop

def clear (M : Marks) (t : ℤ) := ∀ i : ℕ,0 < i → i<42 → ¬M i (t-i)

def sparse (M : Marks) (g : ℕ) := ∀ t : ℤ,∃ u,t≤u ∧ u≤t+g ∧ clear M u

def tails (M : Marks) (b : ℕ) := ∀ i : ℕ,0 < i → i<42 → ∀ z : ℤ,M i z →
    -(42*(b:ℤ))≤z ∧ z≤b

theorem mark_inside {M : Marks} {b : ℕ} (h : tails M b) {t : ℤ} (ht : ¬clear M t) :
    -(42*(b:ℤ))<t ∧ t≤b+41 := by
  unfold clear at ht
  push Not at ht
  obtain ⟨i,h0,hi,hx⟩ := ht
  have := h _ h0 hi _ hx
  omega

theorem sparse_of_tails {M : Marks} {b : ℕ} (h : tails M b) : sparse M (43*b+41) := by
  intro t
  by_cases hc : clear M t
  · exact ⟨t,le_rfl,by omega,hc⟩
  have ht := mark_inside h hc
  refine ⟨(b:ℤ)+42,by omega,by omega,?_⟩
  by_contra he
  have := mark_inside h he
  omega

theorem restricted {P : Profile} {M : Marks} (h : sparse M g)
    (hc : ∀ t,clear M t→P.good t) : dense P g := by
  intro t
  obtain ⟨u,hl,hu,he⟩ := h t
  exact ⟨u,hl,hu,hc _ he⟩

/-- A single middle degree can by itself occupy a whole interval. -/
theorem hidden_middle {M : Marks} {t : ℤ}
    (h : ∀ z : ℤ,t-21≤z → z≤t+g-21 → M 21 z) : ¬sparse M g := by
  intro hs
  obtain ⟨u,hu,hg,hc⟩ := hs t
  exact hc 21 (by decide) (by decide) (h _ (by omega) (by omega))

end PolarGap
end KSFinal
