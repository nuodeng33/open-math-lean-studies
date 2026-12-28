module

public import StructureCompetition.BinaryForms.Quadrature

/-! Finite interpolation gives a uniform bound on the Bombieri norm of the interpolant. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {S : Finset ℝ} {P Q : ℝ[X]}

theorem cardinal_forms (hs : ∀ s∈S, s∈period) (hc : S.card=d+1) :
    ∃ B : ℝ → ℝ[X], (∀ s, Form d (B s)) ∧
      ∀ Q, Form d Q → Q = ∑ s ∈ S, traceForm d Q s • B s := by
  choose B hb hv using fun s : ℝ => interpolate hs hc.le (fun t => if t=s then 1 else 0)
  refine ⟨B,hb,fun Q hq => overdetermined hs (by omega) hq
    (natDegree_sum_le_of_forall_le _ _ (fun s _ => (hb s).scale _)) ?_⟩
  intro t ht
  rw [trace_sum,Finset.sum_eq_single_of_mem t ht,trace_scale,hv t t ht,ite_eq_left rfl,mul_one]
  intro s _ ne
  rw [trace_scale,hv s t ht,ite_eq_right ne.symm,mul_zero]

theorem finite_bound (hs : ∀ s∈S, s∈period) (hc : S.card=d+1)
    {a : ℝ} (ha : 0<a) :
    ∃ r : ℝ, 0<r ∧ ∀ Q, Form d Q → energy d Q<r →
      (∀ s∈S, 0≤traceForm d Q s) → energy d Q≤(∑ s ∈ S, traceForm d Q s)*a := by
  obtain ⟨B,hb,he⟩ := cardinal_forms hs hc
  let b := 1+∑ s ∈ S, energy d (B s)
  have bp : 0<b := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ => energy_nonneg _ _)
  refine ⟨a^2/b,div_pos (sq_pos_of_pos ha) bp,fun Q hq h hn => ?_⟩
  have est (s) (hmem : s∈S) : pair d (B s) Q≤a := by
    have hu : energy d (B s)≤b := (Finset.single_le_sum
      (f := fun s => energy d (B s)) (fun _ _ => energy_nonneg _ _) hmem).trans
      (le_add_of_nonneg_left zero_le_one)
    apply le_of_sq_le_sq _ ha.le
    have hbq := (lt_div_iff₀ bp).mp h
    rw [mul_comm] at hbq
    exact (pair_square_le (hb s) Q).trans ((mul_le_mul_of_nonneg_right hu
      (energy_nonneg d Q)).trans hbq.le)
  rw [energy]
  conv_lhs => lhs; rw [he Q hq]
  rw [pair_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro s hm
  rw [pair_scale]
  exact mul_le_mul_of_nonneg_left (est s hm) (hn s hm)

end
end StructureCompetition.BinaryForms
