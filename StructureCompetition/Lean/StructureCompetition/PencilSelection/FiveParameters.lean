module

public import StructureCompetition.PencilSelection.FiveFilter

/-!
# A same-degree five-product output has dependent coefficients

PENCIL-SELECTION.md §4. Apply the recorded-field argument to the
entire readout, including the leading and next-to-leading entries.
No monic normalization is imposed on this image.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open MeasureTheory RealProjection

abbrev FiveVector := Fin 25 → ℝ

def fiveRows (p : ℝ[X]) : FiveVector := fun i => p.coeff i.val

def fiveImage : Set FiveVector :=
  {x | ∃ p : ℝ[X], p.natDegree = 24 ∧ (∃ V, Program initial 5 V ∧ p ∈ V) ∧ fiveRows p = x}

theorem known_size {s : Finset ℝ} {p : ℝ[X]} {n : ℕ}
    (hi : AlgebraicIndependent ℚ (fun j : Fin n => p.coeff j.val)) (h : Known s p) :
    n ≤ s.card := by
  let v (j : Fin n) := p.coeff j.val
  let M := AlgebraicIndependent.matroid ℚ ℝ
  have hv : M.Indep (Set.range v) :=
    AlgebraicIndependent.matroid_indep_iff.mpr
      ((algebraicIndependent_subtype_range hi.injective).mpr hi)
  have he : Set.range v ⊆ M.closure (s : Set ℝ) := by
    unfold M
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨i,rfl⟩
    exact (Subalgebra.mem_algebraicClosure _ _).mpr (scalar_algebraic (h i.val))
  have hd := M.eRk_mono he
  rw [M.eRk_closure_eq,hv.eRk_eq_encard,hi.injective.encard_range,
    ENat.card_eq_coe_fintype_card,Fintype.card_fin] at hd
  have hb := hd.trans (M.eRk_le_encard _)
  rw [Set.encard_coe_eq_coe_finsetCard] at hb
  exact_mod_cast hb

theorem five_dependent {x : FiveVector} (hx : x ∈ fiveImage) :
    ¬AlgebraicIndependent ℚ x := by
  obtain ⟨p,hd,⟨V,hV,hp⟩,rfl⟩ := hx
  obtain ⟨l,hl,hk⟩ := recorded_history hV
  have ht := hl.five_cost hk hp hd
  obtain ⟨e,s,hg,hr,hb⟩ := hl.funded
  have he : Known (recordRows s (gatePivots l) p) p :=
    (hr.mono (incl_record ..)).recover hg hp (fun _ hi => record_known _ _ hi)
  intro hi
  have hm := (known_size (n := 25) hi he).trans (record_size ..)
  omega

theorem five_independent : ∀ᵐ x ∂(volume : Measure FiveVector), AlgebraicIndependent ℚ x := by
  let P := MvPolynomial (Fin 25) ℚ
  have : Countable P := by
    apply Function.Surjective.countable
      (f := AddMonoidAlgebra.ofCoeff (R := ℚ) (M := Fin 25 →₀ ℕ))
    rintro ⟨p⟩
    exact ⟨p,rfl⟩
  have h : ∀ᵐ x ∂(volume : Measure FiveVector), ∀ p : P, MvPolynomial.aeval x p = 0 → p = 0 := by
    rw [ae_all_iff]
    intro p
    by_cases hp : p = 0
    · exact ae_of_all _ (fun _ _ => hp)
    have hn : ∃ x : FiveVector, MvPolynomial.aeval x p ≠ 0 := by
      by_contra! he
      apply hp
      apply MvPolynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
      apply MvPolynomial.funext
      intro v
      rw [MvPolynomial.eval_map,← MvPolynomial.aeval_def,he,map_zero,map_zero]
    have ht : IsPoly (fun x : FiveVector => MvPolynomial.aeval x p) := by
      clear hp hn
      induction p using MvPolynomial.induction_on with
      | C a => simp only [MvPolynomial.aeval_C];exact .const _
      | add p q hp hq => simp only [map_add];exact hp.add hq
      | mul_X p i hp =>
        simp only [map_mul,MvPolynomial.aeval_X]
        exact hp.mul (PMap.proj i).scalar
    obtain ⟨x,hx⟩ := hn
    exact (polynomial_ae_ne volume ht hx).mono (fun _ h₁ h₂ => (h₁ h₂).elim)
  exact h.mono fun _ hx => algebraicIndependent_iff.mpr hx

end
end StructureCompetition.PencilSelection
