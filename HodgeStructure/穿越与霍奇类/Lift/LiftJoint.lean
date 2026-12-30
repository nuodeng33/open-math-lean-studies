import LiftObject

namespace SharedLift
open Metric StructureCompetition
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι P : Type*}

variable {S H V J : Type*} [AddCommMonoid V] [Module ℝ V]

def CanBuild (C : Assembly S H V) (o : V) (F : E →ₗ[ℝ] V)
    (L : J → E →ₗ[ℝ] ℝ) (s : Set E) : Prop :=
  (∀ y ∈ s, RationalAt L y) ∧
  (∀ y ∈ s, ∃ q : ℚ, 0 < q ∧ FreeAt C ((q:ℝ) • (o + F y)))

def Handles (D : Family ι P E) (A B : Finset P) (k : ℕ) (δ r : ℝ)
    (C : Assembly S H V) (o : V) (F : E →ₗ[ℝ] V) (L : J → E →ₗ[ℝ] ℝ) : Prop :=
  ∀ (R : Finset P), R.card ≤ k → ∀ f : P → E, (∀ p ∈ B, dist (D.obs p) (f p) ≤ δ) →
    CanBuild C o F L (remaining A B R f) →
      ∀ x ∈ closedBall (0:E) r, RationalAt L x → Supply C (o + F x)

theorem compilePanel {D : Family ι P E} {A B : Finset P} {k : ℕ} {δ r : ℝ}
    (h : Robust D A B k δ r) (C : Assembly S H V)
    (o : V) (F : E →ₗ[ℝ] V) (L : J → E →ₗ[ℝ] ℝ)
    (sep : ∀ x y, (∀ j, L j x = L j y) → x = y) :
    Handles D A B k δ r C o F L := by
  rintro R hk f he ⟨hr,hp⟩ x hx hq
  exact oneObject o F L sep (remainFinite A B R f) hr hp hq (h R hk f he hx)

variable [FiniteDimensional ℝ E] [Nontrivial E]

theorem jointMenu [Finite ι] [Nonempty ι] {D : Family ι P E}
    (hd : Round D) {j : ℕ} (hj : 1 ≤ j) (C : Assembly S H V)
    (o : V) (F : E →ₗ[ℝ] V) (L : J → E →ₗ[ℝ] ℝ)
    (sep : ∀ x y, (∀ j, L j x = L j y) → x = y) :
    ∃ T : Finset ι, T.Nonempty ∧ T.card ≤ j ∧
      ∀ A k, Batch D A k → ∀ r δ : ℝ, r+δ < 1-(angle D j)^2/2 →
      ∃ B, Extension D A B T ∧ Robust D A B k δ r ∧ Handles D A B k δ r C o F L := by
  obtain ⟨T,ht,hc,h⟩ := universal hd hj
  refine ⟨T,ht,hc,?_⟩
  intro A k ha r δ hδ
  obtain ⟨B,hb,hh⟩ := h A k ha r δ hδ
  exact ⟨B,hb,hh,compilePanel hh C o F L sep⟩

theorem jointCore [TopologicalSpace P] {f : P → E}
    [Nonempty (ConnectedComponents (stableCore f))]
    (hf : ∀ p, f p ∈ sphere (0:E) 1) {j : ℕ} (hj : 1 ≤ j)
    {r δ : ℝ} (hl : r + δ < threshold f j)
    {G : Finset (Occurrence (f ∘ universalProj f)) → Prop}
    {A : Finset (Occurrence (f ∘ universalProj f))} {k : ℕ}
    (ha : Batch (physical (f ∘ universalProj f) G) A k)
    (C : Assembly S H V) (o : V) (F : E →ₗ[ℝ] V) (L : J → E →ₗ[ℝ] ℝ)
    (sep : ∀ x y, (∀ j, L j x = L j y) → x = y) :
    let D := physical (f ∘ universalProj f) G
    ∃ T : Finset (Part (f ∘ universalProj f)), T.Nonempty ∧ T.card ≤ j ∧
      ∃ B, Extension D A B T ∧ Robust D A B k δ r ∧ Handles D A B k δ r C o F L := by
  obtain ⟨T,ht,hc,B,hb,hh⟩ := intrinsicLower hf hj hl ha
  exact ⟨T,ht,hc,B,hb,hh,compilePanel hh C o F L sep⟩

end
end SharedLift
