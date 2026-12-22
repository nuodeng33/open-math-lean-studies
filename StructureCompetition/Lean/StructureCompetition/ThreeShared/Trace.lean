module

public import StructureCompetition.ThreeShared.Projection

/-! Record and split every actual gate. Terminal equality in the dimension bound forces every prefix to have full dimension. -/
@[expose] public section
namespace StructureCompetition.ThreeShared
open Polynomial Submodule Module PencilSelection SharedReadout Filter Topology
open scoped Polynomial
noncomputable section

structure Trace (m : ℕ) (U : Reg) where
  stage : ℕ → Reg
  start : stage 0 = initial
  finish : stage m = U
  step : ∀ i < m, Program (stage i) 1 (stage (i+1))

variable {m d : ℕ} {S U : Reg}

theorem trace_exists (h : Program initial m U) : Nonempty (Trace m U) := by
  induction h with
  | start => exact ⟨⟨fun _ => initial,rfl,rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩⟩
  | @gate n W p q _ hp hq ih =>
    obtain ⟨t⟩ := ih
    refine ⟨⟨fun i => if i ≤ n then t.stage i else augment W (p*q),?_,?_,?_⟩⟩
    · simpa using t.start
    · simp
    · intro i hi
      rw [ite_eq_left (by omega : i ≤ n)]
      by_cases e : i = n
      · subst i
        rw [ite_eq_right (by omega : ¬n+1 ≤ n),t.finish]
        exact Program.start.gate hp hq
      · rw [ite_eq_left (by omega : i+1 ≤ n)]
        exact t.step i (by omega)

namespace Trace

variable (t : Trace m U) {i j : ℕ}

theorem segment (hi : i ≤ j) (hj : j ≤ m) :
    Program (t.stage i) (j-i) (t.stage j) := by
  induction hi with
  | refl => rw [Nat.sub_self]; exact Program.start
  | @step j h ih =>
    rw [Nat.succ_sub h]
    exact compose_program (ih (Nat.le_of_succ_le hj)) (t.step j hj)

theorem prefix_program (hi : i ≤ m) : Program initial i (t.stage i) := by
  simpa only [t.start,Nat.sub_zero] using t.segment (Nat.zero_le i) hi

theorem suffix_program (hi : i ≤ m) : Program (t.stage i) (m-i) U := by
  simpa only [t.finish] using t.segment hi le_rfl

theorem incl (hi : i ≤ m) : t.stage i ≤ U :=
  program_contains (t.suffix_program hi)

theorem stage_degree (hi : i ≤ m) : bounded (t.stage i) (2^i) :=
  program_degree (t.prefix_program hi)

theorem stage_rank (hU : finrank ℝ U = m+2) (hi : i ≤ m) :
    finrank ℝ (t.stage i) = i+2 := by
  have a := program_dimension (t.prefix_program hi)
  let := program_finite (t.prefix_program hi)
  have b := program_rank (t.suffix_program hi)
  omega

end Trace

theorem one_step_mem_square (h : Program U 1 S) (hu : (1:ℝ[X]) ∈ U) :
    S ≤ U*U := by
  cases h with
  | gate h hp hq =>
    cases h
    exact augment_le (within_square hu) (mul_mem_mul hp hq)

theorem one_full (h : Program initial 1 S) (hr : finrank ℝ S = 3) : S = first := by
  let := program_finite h
  have inc : S ≤ first := by
    intro p hp
    have hd : p.natDegree < 3 := Nat.lt_succ_of_le (program_degree h _ hp)
    rw [p.as_sum_range_C_mul_X_pow' hd]
    have hc : (1 : ℝ[X]) ∈ first := old_mem initial_one
    have hx : (X : ℝ[X]) ∈ first := old_mem initial_X
    have hy : (X^2 : ℝ[X]) ∈ first := new_mem _ _
    simpa [Finset.sum_range_succ,smul_eq_C_mul] using first.add_mem
      (first.add_mem (first.smul_mem (p.coeff 0) hc) (first.smul_mem (p.coeff 1) hx))
      (first.smul_mem (p.coeff 2) hy)
  exact eq_of_le_of_finrank_le inc ((program_dimension program_first).trans hr.ge)

end

end StructureCompetition.ThreeShared
