import MenuMinimum

/-! The finite catalogue sits inside a countable disjoint set of labels.
One theorem uses the additive ceiling test and both monograph widths. -/

open StructureCompetition Set Topology PeriodPath
noncomputable section
namespace PeriodMenu

variable {J ι : Type} [Fintype J] [Nonempty J] [TopologicalSpace J]
    [DiscreteTopology J] [Fintype ι]

omit [Nonempty J] [DiscreteTopology J] in
def Advantage (a : J → unitInterval → ι → UnitAddCircle)
    (z : unitInterval → ι → UnitAddCircle) (ε : ℝ) : Prop :=
  ∀ (D : Type) [TopologicalSpace D] (q : D → J × unitInterval),
    Continuous q → Function.Surjective q →
    (Nonempty (ConnectedComponents (robustLocus (out a ∘ q))) →
       W_inf_target (out a ∘ q) (test a z) + (1/2-ε) ≤ W_R (out a ∘ q) (test a z) 1) ∧
    (Nonempty (ConnectedComponents (stableCore (out a ∘ q))) →
       W_inf_target (out a ∘ q) (test a z) + (1/2-ε) ≤ W_M (out a ∘ q) (test a z) 1)

omit [DiscreteTopology J] in
theorem Prices.advantage {a : J → unitInterval → ι → UnitAddCircle}
    {z : unitInterval → ι → UnitAddCircle} {ε : ℝ} (p : Prices a z ε) :
    Advantage a z ε := by
  obtain ⟨-, -,-,bound,-,-,-,low⟩ := p
  intro D _ q hq hsur
  obtain ⟨e,lr,lm⟩ := low D q hq hsur
  rw [e]
  have t : W_inf_target (out a) (test a z) + (1/2-ε) ≤ 1/2 := by linarith
  exact ⟨fun h => t.trans (lr h),fun h => t.trans (lm h)⟩

variable {H A B : Type} [AddCommGroup H] [Countable A] [Countable B]

def catalogue (b : unitInterval → H →+ (ι → ℝ)) (α : A → H) (θ : B → ι → ℚ)
    (e : J → A × B) (j : J) := chart b α θ (e j)

def goal (b : unitInterval → H →+ (ι → ℝ)) (x : H) (c : ι → ℝ)
    (t : unitInterval) := project (b t x) + project c

omit [Nonempty J] [TopologicalSpace J] [DiscreteTopology J] [Fintype J]
    [Countable A] [Countable B] [Fintype ι] in
theorem catalogue_cont (b : unitInterval → H →+ (ι → ℝ)) (α : A → H) (θ : B → ι → ℚ)
    (e : J → A × B) (hb : ∀ x i, Continuous fun t => b t x i) (j : J) :
    Continuous (catalogue b α θ e j) := by
  apply continuous_pi
  intro i
  exact ((AddCircle.continuous_mk' (1:ℝ)).comp (hb (α (e j).1) i)).add continuous_const

omit [Fintype ι] in
theorem goal_cont (b : unitInterval → H →+ (ι → ℝ)) (x : H) (c : ι → ℝ)
    (hb : ∀ u i, Continuous fun t => b t u i) : Continuous (goal b x c) := by
  apply continuous_pi
  intro i
  exact ((AddCircle.continuous_mk' (1:ℝ)).comp (hb x i)).add continuous_const

/-- Arbitrary continuous choices from the countable dictionary have
the same maximal error, independently of any finite menu. -/
theorem any_choice (b : unitInterval → H →+ (ι → ℝ)) (α : A → H) (θ : B → ι → ℚ)
    (ha : Function.Injective α)
    (hθ : Function.Injective fun u => project fun i => (θ u i : ℝ))
    (hb : ∀ x i, Continuous fun t => b t x i)
    (sep : ∀ t x, (∀ i, ∃ r : ℚ, b t x i = r) → x = 0)
    (hinj : Function.Injective fun p => b 1 p - b 0 p)
    (x : H) (c : ι → ℝ) (outside : ∀ u, x ≠ α u)
    (loop : project (b 1 x) = project (b 0 x))
    (s : unitInterval → ι → UnitAddCircle) (hs : Continuous s)
    (close : s 1 = s 0) (fits : ∀ t, ∃ j, s t = chart b α θ j t) :
    ∃ t, dist (goal b x c t) (s t) = 1/2 :=
  additive_gap b α θ ha hθ hb sep hinj x c outside loop s hs close fits

/-- The labels in the finite catalogue are distinct and close individually.
The outputs can be re-presented through arbitrary continuous surjections. -/
theorem additive_bridge
    (b : unitInterval → H →+ (ι → ℝ)) (α : A → H) (θ : B → ι → ℚ)
    (ha : Function.Injective α)
    (hθ : Function.Injective fun u => project fun i => (θ u i : ℝ))
    (hb : ∀ x i, Continuous fun t => b t x i)
    (sep : ∀ t x, (∀ i, ∃ r : ℚ, b t x i = r) → x = 0)
    (hinj : Function.Injective fun p => b 1 p - b 0 p)
    (x : H) (c : ι → ℝ) (outside : ∀ u, x ≠ α u)
    (loop : project (b 1 x) = project (b 0 x))
    (e : J → A × B) (he : Function.Injective e)
    (closes : ∀ j, catalogue b α θ e j 1 = catalogue b α θ e j 0)
    {ε : ℝ} (cover : ∀ t, ∃ j, dist (goal b x c t) (catalogue b α θ e j t) ≤ ε) :
    Prices (catalogue b α θ e) (goal b x c) ε ∧
    Advantage (catalogue b α θ e) (goal b x c) ε := by
  have h := catalogue_cont b α θ e hb
  have inj (t : unitInterval) : Function.Injective fun j => catalogue b α θ e j t :=
    (chart_injective b α θ ha hθ t (sep t)).comp he
  have hit (j : J) : ∃ t, dist (goal b x c t) (catalogue b α θ e j t) = 1/2 :=
    any_choice b α θ ha hθ hb sep hinj x c outside loop (catalogue b α θ e j) (h j)
      (closes j) (fun _ => ⟨e j,rfl⟩)
  have hprice := prices_of_hits (catalogue b α θ e) (goal b x c) h (goal_cont b x c hb)
    inj hit cover
  exact ⟨hprice,hprice.advantage⟩

end PeriodMenu
