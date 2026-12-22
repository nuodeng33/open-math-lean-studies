module

public import StructureCompetition.MomentComparison.PolynomialTests

/-! Semialgebraic nuclear norm tests using the attained dual witness. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric RealProjection
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

variable {U : Type*} [AddCommGroup U] [Module ℝ U]

variable {Z : U → Sym E} {c : U → ℝ}

lemma nuclear_le_iff {A : Sym E} {r : ℝ} :
    nuclear A ≤ r ↔ ∀ Q : Sym E, ‖(Q : Op E)‖ ≤ 1 → observe Q A ≤ r := by
  refine ⟨fun h Q hQ => (le_abs_self _).trans ((observe_unit hQ A).trans h),?_⟩
  intro h
  obtain ⟨Q,hQ,he⟩ := nuclear_attained A
  exact he ▸ h Q hQ

lemma nuclear_lt_iff {A : Sym E} {r : ℝ} :
    nuclear A < r ↔ ∀ Q : Sym E, ‖(Q : Op E)‖ ≤ 1 → observe Q A < r := by
  refine ⟨fun h Q hQ => ((le_abs_self _).trans (observe_unit hQ A)).trans_lt h,?_⟩
  intro h
  obtain ⟨Q,hQ,he⟩ := nuclear_attained A
  exact he ▸ h Q hQ

theorem semi_nuclear_le (hz : PMap Z) (hc : IsPoly c) :
    Semi (fun u => nuclear (Z u) ≤ c u) := by
  have h : Semi (fun z : U × Sym E =>
      ‖(z.2 : Op E)‖ ≤ 1 → observe z.2 (Z z.1) ≤ c z.1) :=
    (semi_contraction.preimage PMap.snd).imp
      ((poly_observe PMap.snd (hz.comp PMap.fst)).le (hc.comp PMap.fst))
  exact h.forall_vector.congr (fun u => (nuclear_le_iff (A := Z u) (r := c u)).symm)

theorem semi_nuclear_lt (hz : PMap Z) (hc : IsPoly c) :
    Semi (fun u => nuclear (Z u) < c u) := by
  have h : Semi (fun z : U × Sym E =>
      ‖(z.2 : Op E)‖ ≤ 1 → observe z.2 (Z z.1) < c z.1) :=
    (semi_contraction.preimage PMap.snd).imp
      ((poly_observe PMap.snd (hz.comp PMap.fst)).lt (hc.comp PMap.fst))
  exact h.forall_vector.congr (fun u => (nuclear_lt_iff (A := Z u) (r := c u)).symm)

theorem semi_sym_eq {W : U → Sym E} (hz : PMap Z) (hw : PMap W) :
    Semi (fun u => Z u = W u) := by
  refine (semi_nuclear_le (hz.sub hw) (IsPoly.const 0)).congr ?_
  intro u
  rw [← sub_eq_zero,← nuclear_eq_zero]
  exact ⟨fun h => le_antisymm h (nuclear_nonneg _),Eq.le⟩

end

end StructureCompetition.MomentComparison
