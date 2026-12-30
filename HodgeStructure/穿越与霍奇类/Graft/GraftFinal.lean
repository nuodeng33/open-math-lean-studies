import GraftRational

namespace EdgeAssembly
open Metric StructureCompetition SharedLift Finset
open scoped RealInnerProductSpace
noncomputable section
universe u v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T : Type*} [Fintype T]
variable {P Q : Type u} [TopologicalSpace P] [TopologicalSpace Q]
variable [FiniteDimensional ℝ E] [Nontrivial E]
variable {f : P → E} [Nonempty (ConnectedComponents (stableCore f))]

open JointSlope

def applies {S R : Type*} (D : Family S R E) (A B : Finset R)
    (k : ℕ) (δ r : ℝ) : Prop :=
  ∀ R₀ : Finset R, R₀.card ≤ k → ∀ g : R → E,
    (∀ p ∈ B, dist (D.obs p) (g p) ≤ δ) →
    ∀ (C I P₀ : Type v) [Fintype C] [Fintype I] [Nontrivial I]
      (q : C → E) (s : I → ℝ) (a b : C → I)
      (L : P₀ → E →ₗ[ℝ] ℝ) (y : I → E),
      remaining A B R₀ g ⊆ Set.range q →
      (∀ x y, (∀ p, L p x = L p y) → x = y) →
      realizes s a b L y q → bipolar (arc a b) s → connects (arc a b) →
      (∀ i, ∃ v : ℚ, s i = (v:ℝ)) → (∀ i p, ∃ v : ℚ, L p (q i) = (v:ℝ)) →
      ∀ x : E, ‖x‖ ≤ r → (∀ p, ∃ v : ℚ, L p x = (v:ℝ)) → installed s a b y x

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem certify {S R : Type*} {D : Family S R E} {A B : Finset R}
    {k : ℕ} {δ r : ℝ} (h : allPositive D A B k δ r) : applies D A B k δ r := by
  intro R₀ hk g hg C I P₀ _ _ _ q s a b L y hq sep ht hp hc hs hm x hx hv
  exact implement (h R₀ hk g hg C q hq x hx) L sep ht hp hc hs hm hv

theorem compile (hf : ∀ p, f p ∈ sphere (0:E) 1) {j : ℕ} (hj : 1 ≤ j)
    {r δ : ℝ} (hl : r + δ < threshold f j)
    {G : Finset (Occurrence (f ∘ universalProj f)) → Prop}
    {A : Finset (Occurrence (f ∘ universalProj f))} {k : ℕ}
    (ha : Batch (physical (f ∘ universalProj f) G) A k) :
    ∃ S : Finset (Part (f ∘ universalProj f)), S.Nonempty ∧ S.card ≤ j ∧ ∃ B,
      Extension (physical (f ∘ universalProj f) G) A B S ∧
      allPositive (physical (f ∘ universalProj f) G) A B k δ r ∧
      applies (physical (f ∘ universalProj f) G) A B k δ r := by
  obtain ⟨S,hn,hc,B,he,h⟩ := choosePanel hf hj hl ha
  exact ⟨S,hn,hc,B,he,h,certify h⟩

end
end EdgeAssembly
