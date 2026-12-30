import LiftJoint

namespace SharedLift
open Metric StructureCompetition
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {P : Type*} [TopologicalSpace P]
variable {S H V J : Type*} [AddCommMonoid V] [Module ℝ V]
variable [FiniteDimensional ℝ E] [Nontrivial E]

def Atom (C : Assembly S H V) (o : V) (F : E →ₗ[ℝ] V)
    (L : J → E →ₗ[ℝ] ℝ) (y : E) : Prop :=
  RationalAt L y ∧ ∃ q : ℚ, 0 < q ∧ FreeAt C ((q:ℝ) • (o + F y))

/-- A promise about one observation at a time, with no mixture in the hypothesis. -/
def LocalAccess (f : P → E) (C : Assembly S H V) (o : V) (F : E →ₗ[ℝ] V)
    (L : J → E →ₗ[ℝ] ℝ) : Prop :=
  ∀ p : P, ∀ ε : ℝ, 0 < ε → ∃ y, dist (f p) y ≤ ε ∧ Atom C o F L y

theorem applyLocal {f : P → E} [Nonempty (ConnectedComponents (stableCore f))]
    (hf : ∀ p, f p ∈ sphere (0:E) 1) {j : ℕ} (hj : 1 ≤ j)
    {r δ : ℝ} (hd : 0 < δ) (hl : r + δ < threshold f j)
    (k : ℕ) (C : Assembly S H V) (o : V) (F : E →ₗ[ℝ] V) (L : J → E →ₗ[ℝ] ℝ)
    (sep : ∀ x y, (∀ i, L i x = L i y) → x = y) (ha : LocalAccess f C o F L) :
    let D := physical (f ∘ universalProj f) (fun _ => True)
    ∃ T : Finset (Part (f ∘ universalProj f)), T.Nonempty ∧ T.card ≤ j ∧
      ∃ B, Extension D ∅ B T ∧
      ∃ g, (∀ p ∈ B, dist (D.obs p) (g p) ≤ δ ∧ Atom C o F L (g p)) ∧
        ∀ R : Finset (Occurrence (f ∘ universalProj f)), R.card ≤ k → ∀ x ∈ closedBall (0:E) r, RationalAt L x →
          Mix (remaining ∅ B R g) x ∧
          ∃ m : ℕ, 0 < m ∧ ∀ Z : Finset H, ∃ p, C.valid p ∧
            Disjoint (C.mark p) Z ∧ C.read p = m • (o + F x) := by
  let D := physical (f ∘ universalProj f) (fun _ => True)
  have hp : Batch D ∅ k := batchOfFresh (freeCopies _) trivial _
  obtain ⟨T,ht,hc,B,hb,hu,hv⟩ := jointCore hf hj hl hp C o F L sep
  have h (p : Occurrence (f ∘ universalProj f)) :
      ∃ y, dist (D.obs p) y ≤ δ ∧ Atom C o F L y := ha _ δ hd
  choose g hg using h
  refine ⟨T,ht,hc,B,hb,g,fun p _ => hg p,?_⟩
  intro R hR x hx hq
  have he : ∀ p ∈ B, dist (D.obs p) (g p) ≤ δ := fun p _ => (hg p).1
  have hm : ∀ y ∈ remaining ∅ B R g, Atom C o F L y := by
    rintro _ ⟨p,_,rfl⟩
    exact (hg p).2
  have hn : CanBuild C o F L (remaining ∅ B R g) :=
    ⟨fun y hy => (hm y hy).1,fun y hy => (hm y hy).2⟩
  exact ⟨exactWeights (remainFinite _ _ _ _) L sep hn.1 hq (hu R hR g he hx),
    hv R hR g he hn x hx hq⟩

end
end SharedLift
