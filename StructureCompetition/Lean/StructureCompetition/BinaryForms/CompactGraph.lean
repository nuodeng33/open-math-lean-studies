module

public import StructureCompetition.BinaryForms.DiskEquation

/-! The graph of all disk ratios is compact even over the origin and over boundary values. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

open Metric

variable {d : ℕ} {H : ℂ[X]} {q t : ℂ}

theorem ratio_bound (hd : 0<d) (hq : ‖q*t‖≤1)
    (he : ratioEquation d H q t=0) :
    ‖t‖≤max 2 (2*‖H.eval (q*t)‖) := by
  rcases le_or_gt ‖t‖ 2 with ht|ht
  · exact le_max_of_le_left ht
  apply le_max_of_le_right
  rw [norm_mul] at hq
  have hv : ‖q‖≤1/2 := by
    linarith only [hq,mul_le_mul_of_nonneg_left ht.le (norm_nonneg q)]
  have hh := pow_le_of_le_one (norm_nonneg q) (by linarith only [hv]) hd.ne'
  have hg := pow_le_of_le_one (pow_nonneg (norm_nonneg q) d)
    (by linarith only [hv,hh]) (by decide : 2≠0)
  have hs := norm_sub_norm_le (1:ℂ) (-((q^d)^2))
  rw [norm_one,norm_neg,norm_pow,norm_pow,sub_neg_eq_add] at hs
  rw [ratioEquation,sub_eq_zero] at he
  rw [he,norm_mul,norm_pow]
  have hu : 1/2≤‖1+(q^d)^2‖ := by linarith only [hs,hh,hg,hv]
  linarith only [le_self_pow₀ (show 1≤‖t‖ by linarith only [ht]) hd.ne',
    mul_le_mul_of_nonneg_right hu (pow_nonneg (norm_nonneg t) d)]

theorem ratio_compact (hd : 0<d) (H : ℂ[X]) : IsCompact (ratioGraph d H) := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
    (by fun_prop : ContinuousOn (fun z => H.eval z) (closedBall 0 1))
  apply ((isCompact_closedBall (0:ℂ) 1).prod
    (isCompact_closedBall (0:ℂ) (max 2 (2*M)))).of_isClosed_subset (ratio_closed _ _)
  rintro ⟨q,t⟩ ⟨hq,ht,he⟩
  refine ⟨mem_closedBall.mpr (by rw [dist_zero_right];exact hq),
    mem_closedBall.mpr ?_⟩
  rw [dist_zero_right]
  apply (ratio_bound hd ht he).trans
  exact max_le_max le_rfl (mul_le_mul_of_nonneg_left (hM _
    (mem_closedBall.mpr (by rw [dist_zero_right];exact ht))) (by norm_num))

end
end StructureCompetition.BinaryForms
