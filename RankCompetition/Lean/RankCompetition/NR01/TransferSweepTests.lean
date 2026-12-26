module

public import RankCompetition.NR01.TransferSweepRank

/-! Two fixed linear tests that preserve all projective distinctions
among the partial product rows modulo the polygon column space. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module
open scoped Classical

namespace RankCompetition.NR01.Transfer.Fibers
open RankCompetition.NR01.Odd Odd.Gon

variable {n : ℕ}

lemma single_test (S : Finset (Fin n → ℝ)) :
    ∃ φ ∈ (hull n).dualAnnihilator, ∀ v ∈ S, φ v = 0 → v ∈ hull n := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,Submodule.zero_mem _,by simp⟩
  | @insert y S _ ih =>
    obtain ⟨φ,hφ,hu⟩ := ih
    by_cases h : y ∈ hull n
    · refine ⟨φ,hφ,?_⟩
      intro v hv hz
      rcases mem_insert.mp hv with rfl|hv
      · exact h
      exact hu _ hv hz
    obtain ⟨ψ,hψ⟩ := test_exists h
    have hmem : ψ ∈ (hull n).dualAnnihilator := ((hull n).mem_dualAnnihilator ψ).mpr hψ.zero
    let bad := (insert y S).image fun v => -(φ v) / ψ v
    obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset bad
    refine ⟨φ + t • ψ,Submodule.add_mem _ hφ (Submodule.smul_mem _ _ hmem),?_⟩
    intro v hv hz
    rw [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at hz
    have he : ψ v = 0 := by
      by_contra hne
      exact ht (mem_image.mpr ⟨v,hv,((eq_div_iff hne).mpr (by linarith)).symm⟩)
    rcases mem_insert.mp hv with rfl|hv
    · exact (zero_ne_one (he.symm.trans hψ.value)).elim
    exact hu v hv (by simpa [he] using hz)

def Lines (M : Fin n → Fin n → ℝ) (W : Finset (Fin n)) :=
  ∃ f, f ∉ hull n ∧ ∀ i ∈ W, ∃ t : ℝ, M i - t • f ∈ hull n

def loss (a b : Fin n → ℝ) (s t : ℝ) := univ.filter fun i => s * a i + t * b i = 0

lemma det_zero {a b c d s t : ℝ} (h : s ≠ 0 ∨ t ≠ 0)
    (h₁ : s*a + t*b = 0) (h₂ : s*c + t*d = 0) : a*d - c*b = 0 := by
  rcases h with h|h
  · apply (mul_eq_zero.mp (show s * (a*d-c*b) = 0 by linear_combination d*h₁-b*h₂)).resolve_left h
  apply (mul_eq_zero.mp (show t * (a*d-c*b) = 0 by linear_combination a*h₂-c*h₁)).resolve_left h

theorem two_tests (hn : 4 ≤ n) (M : Fin n → Fin n → ℝ) :
    ∃ φ ∈ (hull n).dualAnnihilator, ∃ ψ ∈ (hull n).dualAnnihilator,
    (∀ i, φ (M i) = 0 → ψ (M i) = 0) ∧
    ∀ s t : ℝ, s ≠ 0 ∨ t ≠ 0 → Lines M (loss (fun i => φ (M i)) (fun i => ψ (M i)) s t) := by
  obtain ⟨φ,hφ,hu⟩ := single_test (univ.image M)
  let T := fun x : Fin n × Fin n => φ (M x.1) • M x.2 - φ (M x.2) • M x.1
  obtain ⟨ψ,hψ,hv⟩ := single_test (univ.image T)
  refine ⟨φ,hφ,ψ,hψ,?_,?_⟩
  · intro i hi
    exact ((hull n).mem_dualAnnihilator ψ).mp hψ _ (hu _ (mem_image_of_mem _ (mem_univ i)) hi)
  intro s t h
  let W := loss (fun i => φ (M i)) (fun i => ψ (M i)) s t
  by_cases hc : ∀ i ∈ W, M i ∈ hull n
  · obtain ⟨f,hf⟩ := outside_wave hn
    exact ⟨f,hf,fun i hi => ⟨0,by simpa using hc i hi⟩⟩
  push Not at hc
  obtain ⟨j,hj,hne⟩ := hc
  have hz : φ (M j) ≠ 0 := fun h' => hne (hu _ (mem_image_of_mem _ (mem_univ _)) h')
  refine ⟨M j,hne,?_⟩
  intro i hi
  have he : T (j,i) ∈ hull n := by
    apply hv _ (mem_image_of_mem _ (mem_univ _))
    simp only [T,map_sub,map_smul,smul_eq_mul]
    exact det_zero h (mem_filter.mp hj).2 (mem_filter.mp hi).2
  have ht := (hull n).smul_mem (φ (M j))⁻¹ he
  refine ⟨(φ (M j))⁻¹ * φ (M i),?_⟩
  simpa only [T,smul_sub,inv_smul_smul₀ hz,smul_smul] using ht

end RankCompetition.NR01.Transfer.Fibers
