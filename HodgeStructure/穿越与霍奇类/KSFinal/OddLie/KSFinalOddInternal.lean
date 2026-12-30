import KSFinalOddTrace

namespace KSFinal
noncomputable section
namespace OddLie


variable {J I : Type} [Fintype J] [DecidableEq J] [DecidableEq I]
    (F : Family ℚ I (Mat J))

variable [Fintype I] [Nonempty J]

omit [Nonempty J] in
theorem traceProj_dual (x y : Mat J) :
    Matrix.trace (traceProj F x*y) = Matrix.trace (x*traceProj F y) := by
  simp only [traceProj_val,smul_mul_assoc,mul_smul_comm,Matrix.trace_smul,
    Finset.sum_mul,Finset.mul_sum,Matrix.trace_sum,component_trace]

omit [Nonempty J] in
theorem traceProj_zero (x : Mat J)
    (hx : ∀ z∈two F, Matrix.trace (z*x)=0) : traceProj F x=0 := by
  have he (i k : I) : component F i k x=0 := by
    rw [component]
    split
    · rfl
    next hi =>
      rw [LinearMap.smul_apply,rankOne_val,hx _ ((rotations_in F _).mp le_rfl i k hi),
        zero_smul,smul_zero]
  simp [traceProj_val,he]

/-- This specification uses the input space U only, including for
    potentially indefinite trace pairings. -/
def traceSolution (U : Submodule ℚ (Mat J)) (P : Op J) := ∀ x,
  P x∈U ∧ ∀ z∈U, Matrix.trace (z*(x-P x))=0

theorem traceProj_solves : traceSolution (two F) (traceProj F) := by
  intro x
  refine ⟨traceProj_range F x,?_⟩
  intro z hz
  rw [mul_sub,Matrix.trace_sub,← traceProj_dual,traceProj_fix F _ hz,sub_self]

theorem traceProj_unique (P : Op J) (h : traceSolution (two F) P) :
    P=traceProj F := by
  apply LinearMap.ext
  intro x
  have he := traceProj_zero F _ (h x).2
  rw [map_sub,traceProj_fix F _ (h x).1,sub_eq_zero] at he
  exact he.symm

open Standard
variable {m : ℕ} (q : ArrayT J ℚ m)
    (hn : Fintype.card I%4=1)
    (hg : ∀ i k, i≠k → action (F.E i*F.E k) q=0)
    (hx : ∃ x∈skew F, action x q≠0)
include hn hg hx

theorem pure_trace :
    ∃! P : Op J, traceSolution (skew F ⊓ LinearMap.ker (linearAction q)) P := by
  rw [pure F q hn hg hx]
  exact ⟨traceProj F,traceProj_solves F,traceProj_unique F⟩

theorem pure_casimir (P : Op J)
    (h : traceSolution (skew F ⊓ LinearMap.ker (linearAction q)) P) :
    (Fintype.card J:ℚ) • shuffleMap P=casimir F := by
  rw [pure F q hn hg hx] at h
  rw [traceProj_unique F _ h,recover_casimir]

theorem pure_grades (P : Op J)
    (h : traceSolution (skew F ⊓ LinearMap.ker (linearAction q)) P)
    (R : Subalgebra ℚ (Op J)) (hp : P∈R) (hr : ∀ M∈R, shuffleMap M∈R)
    (k : ℕ) (hk : k%2=0) :
    ∃ T∈R, (even F).map T = grade F k ∧ ∀ x∈grade F k, T x=x := by
  have hn' : Fintype.card I%2=1 := by omega
  have hc : casimir F∈R := by
    rw [← pure_casimir F q hn hg hx P h]
    exact R.toSubmodule.smul_mem _ (hr P hp)
  exact ⟨_,cut_mem F R hc k,cut_grade F hn' k hk,cut_fixes F hn' k hk⟩

end OddLie
end
end KSFinal
