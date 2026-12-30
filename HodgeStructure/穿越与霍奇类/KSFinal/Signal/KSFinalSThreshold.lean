import KSFinalSWitness

namespace KSFinal
noncomputable section
namespace Signal
open Forms


open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget
variable {d : ℚ}
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)


def better (A : Subalgebra ℚ Actual.O) (P : Actual.O) :=
  ∃ M∈A, ∃ e : ℚ, 0 ≤ e ∧ e < (2:ℚ)⁻¹ ∧ euclidean.within M P e

def threshold (A : Subalgebra ℚ Actual.O) (P : Actual.O) :=
  (∀ e : ℚ, 0 ≤ e → ((∃ M∈A, euclidean.within M P e) ↔ (2:ℚ)⁻¹ ≤ e)) ∧
  (∀ M∈A, euclidean.within M P (2:ℚ)⁻¹ →
    M trial=(2:ℚ)⁻¹ • trial ∧ M (factor*trial)=(2:ℚ)⁻¹ • (factor*trial))

theorem better_of_exact {A : Subalgebra ℚ Actual.O} {P : Actual.O} (h : P∈A) :
    better A P := by
  refine ⟨P,h,0,le_rfl,by norm_num,?_⟩
  intro x
  simp [Energy.sq]

theorem threshold_excludes {A : Subalgebra ℚ Actual.O} {P : Actual.O} (h : threshold A P) :
    ¬ better A P := by
  rintro ⟨M,hM,e,he,hl,hm⟩
  exact hl.not_ge ((h.1 e he).mp ⟨M,hM,hm⟩)

theorem half (hd : d≠0) (W : Set Actual.O) (h : ∀ M∈W, M∈equivariant (system hd) 0)
    (hh : blind_charge d W) : threshold (general d W) (wanted d) := by
  obtain ⟨c,hc,ht⟩ := factor_similarity
  obtain ⟨h0,h1,_⟩ := uniform_pair ℝ hd
  let T := LinearMap.mulLeft ℚ factor
  have h' := any_cost hd W h hh
  constructor
  · intro e he
    constructor
    · rintro ⟨M,hm,hu⟩
      exact euclidean.lower M (wanted d) T trial trial_ne e c hc ht h0 h1 (h' _ hm) he hu
    intro hm
    obtain ⟨M,hM,hu⟩ := (ordinary_threshold ℝ hd e he).mpr hm
    exact ⟨M,background_le _ W hM,hu⟩
  exact fun M hm => euclidean.at_half M (wanted d) T trial c hc ht h0 h1 (h' _ hm)

theorem paid_one (hd : d≠0) (W : Set Actual.O) (h : ∀ M∈W, M∈equivariant (system hd) 0)
    (hh : ¬ blind_charge d W) : single (background ℝ d) W (wanted d) := by
  have he := dichotomy (system hd) χ skew
    (fun i => (adjoint_fixed χ skew _).mpr (compatible hd i))
    (by decide) (by decide) 0 W h
  rw [← background_eq ℝ hd,target hd,← mixed_eq hd] at he
  refine he.resolve_right ?_
  intro hf
  exact hh fun M hm => (hf M (Algebra.subset_adjoin (Or.inr hm))).2

/-- Strict improvement over 1/2, arbitrary-depth exactness, and a single
    call to a single charged map are equivalent.  The remaining case has
    optimum 1/2 attained, with forced responses at both tests. -/
theorem sharp_law (hd : d≠0) (W : Set Actual.O)
    (h : ∀ M∈W, M∈equivariant (system hd) 0) :
    (single (background ℝ d) W (wanted d) ↔ ¬ blind_charge d W) ∧
    (wanted d∈general d W ↔ ¬ blind_charge d W) ∧
    (better (general d W) (wanted d) ↔ ¬ blind_charge d W) ∧
    (threshold (general d W) (wanted d) ↔ blind_charge d W) := by
  have hs := paid_one hd W h
  have he : ¬ blind_charge d W → wanted d∈general d W := fun h' => single_mem _ _ (hs h')
  have ht := half hd W h
  have hb : better (general d W) (wanted d) → ¬ blind_charge d W :=
    fun hb' hg => threshold_excludes (ht hg) hb'
  exact ⟨⟨fun h' => hb (better_of_exact (single_mem _ _ h')),hs⟩,
    ⟨fun h' => hb (better_of_exact h'),he⟩,
    ⟨hb,fun h' => better_of_exact (he h')⟩,
    ⟨fun h' => Classical.byContradiction fun hh =>
      threshold_excludes h' (better_of_exact (he hh)),ht⟩⟩

end Signal
end
end KSFinal
