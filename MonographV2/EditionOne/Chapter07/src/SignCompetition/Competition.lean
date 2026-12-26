module

public import SignCompetition.Gaps
public import StructureCompetition.StableCore.CoreEquivalence

/-!
Gaps justifies the single-target reduction for every subset of
the original weight space, including each class fixed in advance.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Topology SignBudget StructureCompetition

namespace SignCompetition

section SingleTarget
variable {X I : Type*} [PseudoMetricSpace X] [Nonempty I]

/-- An optimal member of each finite menu at one target belongs to
that menu. The ambient family may still be infinite. -/
theorem one_point (S : I → Set X) (hS : ∀ i, (S i).Nonempty) (x : X)
    {j : ℕ} (hj : 1 ≤ j) : W S {x} j = W_inf S {x} := by
  have hK : IsCompact ({x} : Set X) := isCompact_singleton
  have hn : ({x} : Set X).Nonempty := singleton_nonempty _
  have hc : ∀ k ≥ 1, W S {x} 1 ≤ W S {x} k := by
    intro k hk
    apply le_csInf (W_set_nonempty S {x} hk)
    rintro _ ⟨T, hT, _, rfl⟩
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hT (fun i => strategyErr S i x)
    apply (W_le_menuErr S hK hn {i} (Finset.singleton_nonempty i)
      (by simp : ({i} : Finset I).card ≤ 1)).trans
    simp only [menuErr, image_singleton, csSup_singleton, menuPointErr, Finset.inf'_singleton]
    exact hi.ge
  have hlim := tendsto_W_atTop S hK hn hS
  have h1 : W S {x} 1 ≤ W_inf S {x} :=
    ge_of_tendsto hlim (eventually_atTop.2 ⟨1, hc⟩)
  exact le_antisymm ((W_antitone S hK hn le_rfl hj).trans h1) (W_inf_le_W S hK hn hS hj)

theorem one_point_value (S : I → Set X) (hS : ∀ i, (S i).Nonempty) (x : X)
    {j : ℕ} (hj : 1 ≤ j) :
    W S {x} j = Metric.infDist x (⋃ i, S i) := by
  rw [one_point S hS x hj, W_inf, image_singleton, csSup_singleton]
  exact Metric.infDist_closure

end SingleTarget

variable {m j : ℕ} {D : Set ℝ}

def outputs {I : Type*} (A : I → Set (Params m)) (δ : ℝ) (i : I) :=
  output m δ '' A i

theorem menu_value {I : Type*} [Nonempty I] (A : I → Set (Params m))
    (hA : ∀ i, (A i).Nonempty) (δ : ℝ) (hj : 1 ≤ j) :
    W (outputs A δ) {goal δ} j = value (⋃ i, A i) δ := by
  rw [one_point_value (outputs A δ) (fun i => (hA i).image (output m δ)) _ hj, value, image_iUnion]
  rfl

/-- Equal minimax values for every menu size, even when choices are
allowed to be discontinuous and the infimal gap lies outside D. -/
theorem gap_menu {I : Type*} [Nonempty I] (A : I → Set (Params m))
    (hA : ∀ i, (A i).Nonempty) (h : Gaps D) (hj : 1 ≤ j) :
    sSup ((fun δ => W (outputs A δ) {goal δ} j) '' D) =
      W (outputs A (sInf D)) {goal (sInf D)} 1 ∧
    W (outputs A (sInf D)) {goal (sInf D)} 1 =
      sInf (fixedBounds D (⋃ i, A i)) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have hn : (⋃ i, A i).Nonempty := nonempty_iUnion.mpr ⟨i, hA i⟩
  simp_rw [menu_value A hA _ hj, menu_value A hA _ le_rfl]
  exact ⟨worst_gap h hn, ((minimax h hn).trans (worst_gap h hn)).symm⟩

theorem complete_menu {I : Type*} [Nonempty I] (A : I → Set (Params m))
    (hA : ∀ i, (A i).Nonempty) (hc : (⋃ i, A i) = univ) (h : Gaps D) (hj : 1 ≤ j) :
    sSup ((fun δ => W (outputs A δ) {goal δ} j) '' D) =
      sSup (MF01.optimal m '' D) := by
  rw [(gap_menu A hA h hj).1, (gap_menu A hA h hj).2, hc]
  exact (original_minimax m h).1

section Components
variable {P X : Type*} [TopologicalSpace P] [PseudoMetricSpace X]

theorem robust_one (f : P → X) [Nonempty (ConnectedComponents (robustLocus f))]
    (x : X) (hj : 1 ≤ j) : W_R f {x} j = W_inf_R f {x} :=
  one_point _ (fun c => (componentSet_nonempty f c).image f) x hj

theorem stable_one (f : P → X) [Nonempty (ConnectedComponents (stableCore f))]
    (x : X) (hj : 1 ≤ j) : W_M f {x} j = W_inf_M f {x} :=
  one_point _ (fun c => (stableComponentSet_nonempty f c).image f) x hj

end Components

/-- P1's quantifier over presentations, retaining the underlying weights. -/
theorem no_surviving_gap (m : ℕ) (a : ℝ)
    [Nonempty (ConnectedComponents (stableCore (output m a)))] (hj : 1 ≤ j) :
    ¬ (∀ (Q : Type) [TopologicalSpace Q] (q : Q → Params m),
      Continuous q → Function.Surjective q →
      ∀ [Nonempty (ConnectedComponents (robustLocus (output m a ∘ q)))],
      W_inf_M (output m a) {goal a} < W_R (output m a ∘ q) {goal a} j) := by
  rw [theorem1_strict_advantage_iff (output m a) isCompact_singleton (singleton_nonempty _) hj]
  exact (stable_one (output m a) (goal a) hj).not_gt

/-- With dense stable outputs the simultaneous minimum equals the
original MF-01 minimax value. The four-gate chart below will give a
stronger, unconditional statement with a single component. -/
theorem simultaneous (m : ℕ) (h : Gaps D)
    [Nonempty (ConnectedComponents (stableCore (output m (sInf D))))]
    (hd : closure (output m (sInf D) '' stableCore (output m (sInf D))) =
      closure (range (output m (sInf D)))) :
    let f := output m (sInf D)
    Continuous (universalProj f) ∧ Function.Surjective (universalProj f) ∧
    (∀ p, IsConnected (universalProj f ⁻¹' {p})) ∧
    (Continuous (universalSection f) ∧ universalProj f ∘ universalSection f = id) ∧
    ∀ k ≥ 1, W_R (f ∘ universalProj f) {goal (sInf D)} k =
      sSup (MF01.optimal m '' D) := by
  let f := output m (sInf D)
  obtain ⟨_, _, hc, hs, hf, hr, ht⟩ := theorem1_simultaneous_minimum f
  refine ⟨hc, hs, hf, hr, fun k hk => ?_⟩
  rw [(ht isCompact_singleton (singleton_nonempty _)).1 k hk,
    stable_one f _ hk, (original_minimax m h).2]
  unfold W_inf_M W_inf globalClosure
  rw [← image_iUnion, iUnion_stableComponentSet, image_singleton, csSup_singleton, hd,
    Metric.infDist_closure]
  exact distance_to_programs m _

end SignCompetition
