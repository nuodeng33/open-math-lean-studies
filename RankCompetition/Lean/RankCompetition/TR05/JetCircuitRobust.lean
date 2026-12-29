module

public import RankCompetition.TR05.JetSpecial

/-!
Simultaneous polynomial sections. The parameter space itself need not be finite dimensional.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group
namespace Circuit
variable {Z V I : Type} [AddCommGroup Z] [Module ℝ Z] [AddCommGroup V] [Module ℝ V]
    (M : Z → Submodule ℝ V)

def firm (z : Z) : Submodule ℝ V where
  carrier := {v | ∃ f : Z → V, PMap f ∧ f z = v ∧ ∀ a, f a ∈ M a}
  zero_mem' := ⟨fun _ => 0,PMap.const _,rfl,fun t => (M t).zero_mem⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl,he⟩ ⟨g,hg,rfl,hg'⟩
    exact ⟨_,hf.add hg,rfl,fun t => (M t).add_mem (he t) (hg' t)⟩
  smul_mem' := by
    rintro c _ ⟨f,hf,rfl,he⟩
    exact ⟨_,PMap.smul (.const c) hf,rfl,fun t => (M t).smul_mem c (he t)⟩

theorem firm_le (z : Z) : firm M z ≤ M z := by
  rintro _ ⟨f,_,rfl,h⟩
  exact h z

variable [FiniteDimensional ℝ V]

theorem firm_along {Y : Type} [AddCommGroup Y] [Module ℝ Y] (e : Y →ₗ[ℝ] Z) (a : Y) :
    General (fun t : Y => finrank ℝ (firm M (e a)) ≤ finrank ℝ (M (e t))) := by
  let B := finBasis ℝ (firm M (e a))
  choose g hg he hm using fun i =>
    (show ∃ f : Z → V, PMap f ∧ f (e a) = (B i).val ∧ ∀ z, f z ∈ M z from
      (B i).property)
  let L (t : Y) := Fintype.linearCombination ℝ (fun i => g i (e t))
  have hp (v) : PMap (fun t => L t v) :=
    PMap.sum univ (z:=fun i t => v i • g i (e t)) fun i _ =>
      PMap.smul (.const _) ((hg i).comp (PMap.linear e))
  have h₀ : Function.Injective (L a) := by
    have hh : LinearIndependent ℝ (fun i => g i (e a)) := by
      simp only [he]
      exact B.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr (firm M (e a)).subtype_injective)
    exact linearIndependent_iff_injective_fintypeLinearCombination.mp hh
  apply (general_injective L hp h₀).mono
  intro t ht
  have hl : (L t).range ≤ M (e t) := by
    unfold L
    rw [Fintype.range_linearCombination]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i => hm i (e t))
  have h := Submodule.finrank_mono hl
  simpa only [LinearMap.finrank_range_of_inj ht,finrank_pi,Fintype.card_fin] using h

theorem common [Fintype I] (W : I → Z → Submodule ℝ V) (d : I → ℕ)
    (h : ∀ i, ∃ z, d i ≤ finrank ℝ (firm (W i) z)) :
    ∃ z, ∀ i, d i ≤ finrank ℝ (W i z) := by
  choose x hx using h
  let e := Fintype.linearCombination ℝ x
  have hp (i) : e (Pi.single i 1) = x i := by
    simp [e,Fintype.linearCombination_apply,Pi.single_apply,ite_smul]
  obtain ⟨t,ht⟩ := (General.all (P:=fun i t =>
    finrank ℝ (firm (W i) (e (Pi.single i 1))) ≤ finrank ℝ (W i (e t))) univ
    (fun i _ => firm_along (W i) e _)).some
  exact ⟨e t, fun i => (hx i).trans (by rw [← hp i]; exact ht i (mem_univ _))⟩

end Circuit

end RankCompetition.TR05.Jet
