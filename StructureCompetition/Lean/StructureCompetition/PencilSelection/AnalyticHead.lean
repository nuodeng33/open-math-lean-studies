module

public import StructureCompetition.PencilSelection.AnalyticRows

/-!
# Recover a monic polynomial analytically from its high square coefficients

A monic degree-d polynomial is determined by its constant and
the coefficients of its square in rows d+1,...,2d. Descending
triangular recovery works for arbitrary parameter dependence in
the originally chosen square-root representatives.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open scoped ContDiff


variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {a : Z}
variable {f : Z → ℝ[X]} {d n : ℕ}

theorem analytic_descend (h : ∀ z, (f z).coeff d = 1)
    (hd : ∀ z, (f z).natDegree ≤ d) (hn : n < d)
    (hs : ContDiffAt ℝ ω (fun z => ((f z)^2).coeff (n+d)) a)
    (hr : ∀ k > n, ContDiffAt ℝ ω (fun z => (f z).coeff k) a) :
    ContDiffAt ℝ ω (fun z => (f z).coeff n) a := by
  let A := Finset.antidiagonal (n+d)
  let B := A.erase (n,d)
  let I := B.erase (d,n)
  let g := fun i : ℕ × ℕ => fun z : Z => (f z).coeff i.1 * (f z).coeff i.2
  have hv : ContDiffAt ℝ ω (fun z => ∑ i ∈ I, g i z) a := by
    apply ContDiffAt.sum
    rintro ⟨i,j⟩ hij
    have hh := Finset.mem_erase.mp hij
    have hu := Finset.mem_erase.mp hh.2
    have he : i+j=n+d := Finset.mem_antidiagonal.mp hu.2
    have hx : i ≠ d ∨ j ≠ n := by
      by_contra! hk
      exact hh.1 (Prod.ext hk.1 hk.2)
    have hy : i ≠ n ∨ j ≠ d := by
      by_contra! hk
      exact hu.1 (Prod.ext hk.1 hk.2)
    by_cases hi : d < i
    · have hz (z : Z) : (f z).coeff i = 0 := coeff_eq_zero_of_natDegree_lt ((hd z).trans_lt hi)
      simpa only [g,hz,zero_mul] using (contDiffAt_const (𝕜 := ℝ) (n := ω) (c := (0:ℝ)) (x := a))
    by_cases hj : d < j
    · have hz (z : Z) : (f z).coeff j = 0 := coeff_eq_zero_of_natDegree_lt ((hd z).trans_lt hj)
      simpa only [g,hz,mul_zero] using (contDiffAt_const (𝕜 := ℝ) (n := ω) (c := (0:ℝ)) (x := a))
    exact (hr i (by omega)).mul (hr j (by omega))
  have hi : (n,d) ∈ A := Finset.mem_antidiagonal.mpr rfl
  have hj : (d,n) ∈ B :=
    Finset.mem_erase.mpr ⟨fun e => hn.ne (congrArg Prod.snd e),
      Finset.mem_antidiagonal.mpr (Nat.add_comm _ _)⟩
  apply ((hs.sub hv).div_const 2).congr_of_eventuallyEq
  refine Eventually.of_forall fun z => ?_
  change (f z).coeff n = (((f z)^2).coeff (n+d) - ∑ i ∈ I, g i z)/2
  rw [pow_two,coeff_mul,← Finset.add_sum_erase A _ hi,← Finset.add_sum_erase B _ hj]
  simp only [I,g,h,mul_one,one_mul]
  ring

theorem analytic_monic (h : ∀ z, (f z).coeff d = 1)
    (hd : ∀ z, (f z).natDegree ≤ d)
    (hc : ContDiffAt ℝ ω (fun z => (f z).coeff 0) a)
    (hs : ∀ k > d, ContDiffAt ℝ ω (fun z => ((f z)^2).coeff k) a) :
    AnalyticRows f a := by
  have step (i : ℕ) (hi : i ≤ d) :
      ∀ j ≥ i, ContDiffAt ℝ ω (fun z => (f z).coeff j) a := by
    induction hi using Nat.decreasingInduction with
    | self =>
      intro j hj
      rcases hj.eq_or_lt with rfl|hlt
      · simp only [h]
        exact contDiffAt_const
      have hz (z : Z) : (f z).coeff j = 0 := coeff_eq_zero_of_natDegree_lt ((hd z).trans_lt hlt)
      simp only [hz]
      exact contDiffAt_const
    | of_succ i hi ih =>
      intro j hj
      rcases hj.eq_or_lt with rfl|hlt
      · by_cases hzero : i = 0
        · rwa [hzero]
        exact analytic_descend h hd hi (hs _ (by omega)) ih
      exact ih j hlt
  exact fun n => step 0 (Nat.zero_le d) n (Nat.zero_le _)

end
end StructureCompetition.PencilSelection
