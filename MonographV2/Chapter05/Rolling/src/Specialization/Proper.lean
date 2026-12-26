module

public import Specialization.Chart

@[expose] public section
namespace MultiplicationBudget.Specialization
open Polynomial CutRanks Variations
noncomputable section

open Submodule

variable {K : Type} [Field K] {R : Subring K} {I : Ideal R}
  {M H : Submodule R K} {z : K}

lemma chart_base (hz : z ∈ M) : R ≤ chart M z hz := by
  intro u hu
  apply cleared.start
  rw [pow_zero,mul_one]
  exact Submodule.mem_one.mpr ⟨⟨u,hu⟩,rfl⟩

lemma chart_ratio (hz : z ∈ M) (nz : z ≠ 0) {w : K} (hw : w ∈ M) :
    w/z ∈ chart M z hz := by
  show cleared M 1 0 z (w/z)
  exact ⟨1,by rw [Nat.add_zero,pow_one,pow_one,div_mul_cancel₀ _ nz,one_mul];exact hw⟩

structure Extension (R : Subring K) (I : Ideal R) (O : ValuationSubring K) : Prop where
  base : R ≤ O.toSubring
  vanish : ∀ u ∈ I, (u:K) ∈ O.nonunits

lemma proper_lift (hz : z ∈ M) (nz : z ≠ 0) (base : H ≤ M)
    (no : ¬ ∃ n : ℕ, z^(n+1) ∈ (H ⊔ I • M)*M^n) :
    ∃ O : ValuationSubring K, Extension R I O ∧ (∀ w ∈ M, w/z ∈ O) ∧
      ∀ w ∈ H, w/z ∈ O.nonunits := by
  let Q := relations M (H ⊔ I • M) z hz
  have proper : Q ≠ ⊤ := by
    intro eq
    have hit : (1:chart M z hz) ∈ Q := by rw [eq];trivial
    obtain ⟨n,hn⟩ := (show cleared M (H ⊔ I • M) 1 z 1 from hit)
    rw [one_mul] at hn
    exact no ⟨n,hn⟩
  obtain ⟨O,inc,small⟩ := Q.image_subset_nonunits_valuationSubring proper
  refine ⟨O,⟨(chart_base hz).trans inc,?_⟩,fun _ hw => inc (chart_ratio hz nz hw),?_⟩
  · intro u hu
    refine small ⟨⟨u,chart_base hz u.property⟩,?_,rfl⟩
    apply cleared.start
    rw [pow_one]
    exact Submodule.mem_sup_right (smul_mem_smul hu hz)
  intro w hw
  refine small ⟨⟨w/z,chart_ratio hz nz (base hw)⟩,?_,rfl⟩
  apply cleared.start
  change w/z*z^1 ∈ _
  rw [pow_one,div_mul_cancel₀ _ nz]
  exact Submodule.mem_sup_left hw

/-- A projective linear section exists whenever the homogeneous module
has no reduction by the imposed linear forms. -/
theorem projective {ι : Type} [Finite ι] (x : ι → K)
    (eq : M = span R (Set.range x)) (base : H ≤ M) (small : I ≤ Ring.jacobson R)
    (no : ¬ ∃ n : ℕ, M^(n+1) ≤ H*M^n) :
    ∃ (O : ValuationSubring K) (j : ι), Extension R I O ∧ x j ≠ 0 ∧
      (∀ w ∈ M, w/x j ∈ O) ∧ ∀ w ∈ H, w/x j ∈ O.nonunits := by
  have failed := mt (reduce_all M eq small (H := H)) no
  push Not at failed
  obtain ⟨j,hj⟩ := failed
  have nz : x j ≠ 0 := fun e => hj 0 (by rw [e,pow_one];exact Submodule.zero_mem _)
  have hz : x j ∈ M := by rw [eq]; exact subset_span (Set.mem_range_self _)
  obtain ⟨O,ext,full,zero⟩ := proper_lift hz nz base (fun ex => by
    obtain ⟨n,hn⟩ := ex;exact hj n hn)
  exact ⟨O,j,ext,nz,full,zero⟩

end
end MultiplicationBudget.Specialization
