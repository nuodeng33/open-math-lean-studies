module

public import StructureCompetition.CubicMenus.Optimization
public import StructureCompetition.MatrixPolynomial.GlobalMenu

@[expose] public section

namespace StructureCompetition.CubicMenus

open StructureCompetition.MatrixPolynomial OddPosLeadPoly
open scoped Matrix.Norms.L2Operator
variable {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} {a b t : ℝ}

variable {x : Fin n → ℝ} {w : ℝ} {p q : ℕ}

variable {T : Finset (Fin (n+1))} {j : ℕ}

open scoped ENNReal
section Extended

variable {ι X P : Type*} [MetricSpace X] [TopologicalSpace P]

/-- Menu errors are finite on a compact test K. However, the set of
admissible menus of a presentation need not be nonempty. -/
noncomputable def extendedW (S : ι → Set X) (K : Set X) (j : ℕ) : ℝ≥0∞ :=
  ⨅ T : GlobalMenu ι j, ENNReal.ofReal (menuErr S K T.val T.property.1)

theorem extendedW_empty [IsEmpty ι] (S : ι → Set X) (K : Set X) (j : ℕ) :
    extendedW S K j = ∞ := by
  apply top_unique
  refine le_iInf fun T => ?_
  obtain ⟨i,_⟩ := T.property.1
  exact isEmptyElim i

theorem extendedW_lower (S : ι → Set X) {K : Set X} (hK : IsCompact K)
    (hne : K.Nonempty) (j : ℕ) {r : ℝ}
    (h : Nonempty ι → r ≤ W S K j) :
    ENNReal.ofReal r ≤ extendedW S K j := by
  refine le_iInf fun T => ENNReal.ofReal_le_ofReal ?_
  obtain ⟨i,_⟩ := T.property.1
  exact (h ⟨i⟩).trans (W_le_menuErr _ hK hne T.val T.property.1 T.property.2)

theorem extendedW_finite [Finite ι] [Nonempty ι] (S : ι → Set X) {K : Set X}
    (hK : IsCompact K) (hne : K.Nonempty) (hj : 1 ≤ j) :
    extendedW S K j = ENNReal.ofReal (W S K j) := by
  refine le_antisymm ?_ (extendedW_lower S hK hne j fun _ => le_rfl)
  obtain ⟨T,ht,hc,he⟩ := exists_attaining_menu S K hj
  rw [← he]
  exact iInf_le (fun T : GlobalMenu ι j =>
    ENNReal.ofReal (menuErr S K T.val T.property.1)) ⟨T,ht,hc⟩

noncomputable def extendedR (f : P → X) (K : Set X) (j : ℕ) : ℝ≥0∞ :=
  extendedW (fun c => f '' componentSet f c) K j

noncomputable def extendedM (f : P → X) (K : Set X) (j : ℕ) : ℝ≥0∞ :=
  extendedW (fun c => f '' stableComponentSet f c) K j

end Extended

theorem extended_cubic_values (ht : 1 ≤ t) (ha : 0 < a)
    {K : Set (Schatten 𝕜 n ht)} (hK : IsCompact K) (hne : K.Nonempty) (hj : 1 ≤ j) :
    let e := ENNReal.ofReal (W (normCut ht (2*a^3)) K j)
    extendedR (cubic ht a) K j = e ∧ extendedM (cubic ht a) K j = e := by
  have hf : Finite (ConnectedComponents (robustLocus (cubic (𝕜 := 𝕜) (n := n) ht a))) := by
    rw [cubic,RankOneAtom.robustLocus_post_homeomorph]
    infer_instance
  have hf' : Finite (ConnectedComponents (stableCore (cubic (𝕜 := 𝕜) (n := n) ht a))) := by
    rw [cubic_loci]
    exact hf
  have := cubic_robust_nonempty (𝕜 := 𝕜) (n := n) ht a
  have := cubic_stable_nonempty (𝕜 := 𝕜) (n := n) ht a
  obtain ⟨hr,hm⟩ := (cubic_menus ht ha hK hne).2.2 j hj
  constructor
  · rw [extendedR,extendedW_finite _ hK hne hj,← hr]; rfl
  · rw [extendedM,extendedW_finite _ hK hne hj,← hm]; rfl

/-- Quantification over every continuous surjection, including those
whose robust or stable component type has no element. -/
theorem extended_cubic_minimality (ht : 1 ≤ t) (ha : 0 < a)
    {K : Set (Schatten 𝕜 n ht)} (hK : IsCompact K) (hne : K.Nonempty)
    {Q : Type*} [TopologicalSpace Q] {q : Q → HermitianMat 𝕜 n}
    (hc : Continuous q) (hs : Function.Surjective q) (hj : 1 ≤ j) :
    let e := ENNReal.ofReal (W (normCut ht (2*a^3)) K j)
    e ≤ extendedR (cubic ht a ∘ q) K j ∧ e ≤ extendedM (cubic ht a ∘ q) K j := by
  obtain ⟨_,hr,hm⟩ := cubic_presentation_minimality ht ha hK hne hc hs hj
  exact ⟨extendedW_lower _ hK hne j hr,extendedW_lower _ hK hne j hm⟩

universe u
def allPresentationValues {𝕜 : Type u} [RCLike 𝕜] {ht : 1 ≤ t} (a : ℝ)
    (K : Set (Schatten 𝕜 n ht)) (j : ℕ)
    (E : ∀ {Q : Type u} [TopologicalSpace Q], (Q → Schatten 𝕜 n ht) →
      Set (Schatten 𝕜 n ht) → ℕ → ℝ≥0∞) : Set ℝ≥0∞ :=
  {r | ∃ (Q : Type u) (_ : TopologicalSpace Q) (q : Q → HermitianMat 𝕜 n),
    Continuous q ∧ Function.Surjective q ∧ E (cubic ht a ∘ q) K j = r}

theorem all_presentations (ht : 1 ≤ t) (ha : 0 < a) (hn : 0 < n)
    {K : Set (Schatten 𝕜 n ht)} (hK : IsCompact K)
    (hSK : Metric.sphere 0 1 ⊆ K) (hKB : K ⊆ Metric.closedBall 0 1) (hj : 1 ≤ j) :
    let e := ENNReal.ofReal (sInf (menuCosts n j (2*a^3) t))
    IsLeast (allPresentationValues a K j extendedR) e ∧
    IsLeast (allPresentationValues a K j extendedM) e := by
  have hne := test_nonempty ht hn hSK
  obtain ⟨hr,hm⟩ := extended_cubic_values ht ha hK hne hj
  dsimp only
  rw [(menuCosts_least ht (by positivity) hn hK hSK hKB hj).csInf_eq]
  constructor
  · refine ⟨⟨_,inferInstance,id,continuous_id,Function.surjective_id,hr⟩,?_⟩
    rintro _ ⟨_,_,_,hc,hs,rfl⟩
    exact (extended_cubic_minimality ht ha hK hne hc hs hj).1
  · refine ⟨⟨_,inferInstance,id,continuous_id,Function.surjective_id,hm⟩,?_⟩
    rintro _ ⟨_,_,_,hc,hs,rfl⟩
    exact (extended_cubic_minimality ht ha hK hne hc hs hj).2

end StructureCompetition.CubicMenus
