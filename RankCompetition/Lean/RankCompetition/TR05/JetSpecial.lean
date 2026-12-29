module

public import RankCompetition.TR05.GroupMinors

/-!
Polynomial sections through a singular parameter give a dimension lower bound away from that parameter.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group
variable {V : Type} [AddCommGroup V] [Module ℝ V] (M : ℝ → Submodule ℝ V)

/-- Values at zero of polynomial sections that lie in the family
at every nonzero parameter. -/
def special : Submodule ℝ V where
  carrier := {v | ∃ f : ℝ → V, PMap f ∧ f 0 = v ∧ ∀ t, t ≠ 0 → f t ∈ M t}
  zero_mem' := ⟨fun _ => 0,PMap.const _,rfl,fun t _ => (M t).zero_mem⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl,he⟩ ⟨g,hg,rfl,hg'⟩
    exact ⟨_,hf.add hg,rfl,fun t ht => (M t).add_mem (he t ht) (hg' t ht)⟩
  smul_mem' := by
    rintro c _ ⟨f,hf,rfl,he⟩
    exact ⟨_,PMap.smul (.const c) hf,rfl,fun t ht => (M t).smul_mem c (he t ht)⟩

theorem constant_in {v : V} (h : ∀ t, t ≠ 0 → v ∈ M t) : v ∈ special M :=
  ⟨fun _ => v,PMap.const _,rfl,h⟩

theorem choose_parameter [FiniteDimensional ℝ V] :
    ∃ t, t ≠ 0 ∧ finrank ℝ (special M) ≤ finrank ℝ (M t) := by
  let B := finBasis ℝ (special M)
  choose g hg he hm using fun i =>
    (show ∃ f : ℝ → V, PMap f ∧ f 0 = (B i).val ∧ ∀ t, t ≠ 0 → f t ∈ M t from
      (B i).property)
  let L (t : ℝ) := Fintype.linearCombination ℝ (fun i => g i t)
  have hp (v) : PMap (fun t => L t v) :=
    PMap.sum univ (z:=fun i t => v i • g i t) fun i _ => PMap.smul (.const _) (hg i)
  have h₀ : Function.Injective (L 0) := by
    have hh : LinearIndependent ℝ (fun i => g i 0) := by
      simp only [he]
      exact B.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr (special M).subtype_injective)
    exact linearIndependent_iff_injective_fintypeLinearCombination.mp hh
  have hn : General (fun t : ℝ => t ≠ 0) := ⟨_,IsPoly.linear LinearMap.id,⟨1,one_ne_zero⟩,fun _ h => h⟩
  obtain ⟨t,ht,hi⟩ := (hn.and (general_injective L hp h₀)).some
  have hs : (L t).range ≤ M t := by
    unfold L
    rw [Fintype.range_linearCombination]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr (fun i => hm i t ht))
  have hl := Submodule.finrank_mono hs
  rw [LinearMap.finrank_range_of_inj hi,finrank_pi,Fintype.card_fin] at hl
  exact ⟨t,ht,hl⟩

end RankCompetition.TR05.Jet
