module

public import StructureCompetition.MomentComparison.NuclearTests

/-! Quantified tests for the induced norm and its graph, without a chosen maximizer. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric RealProjection
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

variable {U : Type*} [AddCommGroup U] [Module ℝ U]

variable {Φ : U → Sym E →ₗ[ℝ] Sym F} {c : U → ℝ}

lemma mass_le_iff {L : Sym E →ₗ[ℝ] Sym F} {b : ℝ} :
    mass L ≤ b ↔ ∀ Z, nuclear Z ≤ 1 → nuclear (L Z) ≤ b := by
  refine ⟨fun h _ hz => (mass_le_on L hz).trans h,fun h => ?_⟩
  apply csSup_le
  · exact ⟨_,_,⟨(0 : Sym E),(nuclear_eq_zero.mpr rfl).le.trans zero_le_one,rfl⟩,rfl⟩
  rintro _ ⟨_,⟨A,hA,rfl⟩,rfl⟩
  exact h A hA

theorem semi_mass_le (hΦ : PMap Φ) (hc : IsPoly c) :
    Semi (fun u => mass (Φ u) ≤ c u) := by
  have h : Semi (fun z : U × Sym E =>
      nuclear z.2 ≤ 1 → nuclear (Φ z.1 z.2) ≤ c z.1) :=
    (semi_nuclear_le PMap.snd (IsPoly.const _)).imp
      (semi_nuclear_le ((hΦ.comp PMap.fst).eval PMap.snd) (hc.comp PMap.fst))
  exact h.forall_vector.congr (fun u => (mass_le_iff (L := Φ u) (b := c u)).symm)

theorem semi_mass_eq (hΦ : PMap Φ) (hc : IsPoly c) :
    Semi (fun u => mass (Φ u) = c u) := by
  have h : Semi (fun z : U × ℝ =>
      mass (Φ z.1) ≤ z.2 ↔ c z.1 ≤ z.2) :=
    (semi_mass_le (hΦ.comp PMap.fst) PMap.snd.scalar).iff
      ((hc.comp PMap.fst).le PMap.snd.scalar)
  refine h.forall_real.congr ?_
  intro u
  change (∀ r, mass (Φ u) ≤ r ↔ c u ≤ r) ↔ mass (Φ u) = c u
  exact ⟨fun he => le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl),
    fun he _ => by rw [he]⟩

end

end StructureCompetition.MomentComparison
