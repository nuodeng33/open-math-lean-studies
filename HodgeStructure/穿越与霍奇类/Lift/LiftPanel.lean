import LiftPrefix

namespace SharedLift
open Metric StructureCompetition
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι P : Type*}

variable {D : Family ι P E}

/-- Many states can be ruled out simultaneously by one hidden decision.
Only the chosen finite families of observations are required to have lifts. -/
def Batch (D : Family ι P E) (A : Finset P) (k : ℕ) : Prop :=
  ∀ (T : Finset ι) (Y : Set E), Y.Finite → Y ⊆ Targets D T →
    ∀ ε : ℝ, 0 < ε →
     ∃ B, Extension D A B T ∧
      ∀ y ∈ Y, ∀ R : Finset P, R.card ≤ k →
          ∃ p ∈ B, p ∉ A ∧ p ∉ R ∧ dist y (D.obs p) < ε

omit [InnerProductSpace ℝ E] in
theorem batchOfFresh (h : Fresh D) {A : Finset P} (ha : D.good A) (k : ℕ) :
    Batch D A k :=
  fun _ _ hy ht _ he => survive h ha hy ht he k

/-- Outputs after both loss of states and bounded displacement of all other observations. -/
def remaining (A B R : Finset P) (f : P → E) : Set E :=
  f '' {p | p ∈ B ∧ p ∉ A ∧ p ∉ R}

def Robust (D : Family ι P E) (A B : Finset P) (k : ℕ) (δ r : ℝ) : Prop :=
  ∀ R : Finset P, R.card ≤ k → ∀ f : P → E,
    (∀ p ∈ B, dist (D.obs p) (f p) ≤ δ) →
     closedBall (0:E) r ⊆ convexHull ℝ (remaining A B R f)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem remainFinite (A B R : Finset P) (f : P → E) : (remaining A B R f).Finite :=
  by
    apply Set.Finite.image
    exact B.finite_toSet.subset fun _ h => h.1

variable [FiniteDimensional ℝ E] [Nontrivial E]

theorem realize {T : Finset ι} {A : Finset P} {k : ℕ} (h : Batch D A k)
    {r δ u : ℝ} (hru : r + δ < u)
    (hp : ∀ x ∈ sphere (0:E) 1, ∃ y ∈ Targets D T, u < ⟪x,y⟫) :
    ∃ B, Extension D A B T ∧ Robust D A B k δ r := by
  let U (y : E) := {x : E | u < ⟪x,y⟫}
  have ho : ∀ y ∈ Targets D T, IsOpen (U y) := fun _ _ =>
    isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have cov : sphere (0:E) 1 ⊆ ⋃ y ∈ Targets D T, U y :=
    by
      intro x hx
      obtain ⟨y,hy,ht⟩ := hp x hx
      exact Set.mem_iUnion₂.mpr ⟨y,hy,ht⟩
  obtain ⟨Y,hsub,hf,hY⟩ := (isCompact_sphere (0:E) 1).elim_finite_subcover_image ho cov
  obtain ⟨B,hb,hn⟩ := h T Y hf hsub (u - (r + δ)) (by linarith)
  refine ⟨B,hb,?_⟩
  intro R hR f hm
  refine hullFromTests (remainFinite A B R f) ?_
  intro x hx
  obtain ⟨y,hy,hr⟩ := Set.mem_iUnion₂.mp (hY hx)
  obtain ⟨p,hp,ha,hpr,hd⟩ := hn y hy R hR
  refine ⟨f p,⟨p,⟨hp,ha,hpr⟩,rfl⟩,?_⟩
  have h1 := (unitMove (y:=y) (z:=D.obs p) hx).trans_lt hd
  have h2 := (unitMove (y:=D.obs p) (z:=f p) hx).trans (hm p hp)
  change u < ⟪x,y⟫ at hr
  linarith

end
end SharedLift
