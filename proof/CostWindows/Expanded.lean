module

public import CostWindows.Support

@[expose] public section
namespace MultiplicationBudget.CostWindows
open ReverseBounds StableProfiles CostFlatness CostTransport Finset MeasureTheory Filter
noncomputable section

def term (P : Sample) (K : ℝ) (i : ℕ) := P.c i+2-2*K
def amount (P : Sample) (s : Finset ℕ) (A : Set ℝ) (K : ℝ) :=
  (∑ i ∈ s, term P K i)+K^2*volume.real A

variable {P : Sample} {s : Finset ℕ} {A : Set ℝ}

lemma on_support (h : Supports P P.s A) (K : ℝ) :
    ∫ t in A, (P.field t-K)^2 =
      (∫ t, P.field t^2)-2*K*P.N+K^2*volume.real A := by
  have f : A.indicator (fun t => (P.field t-K)^2) =
      fun t => P.field t^2-2*K*P.field t+A.indicator (fun _ => K^2) t := by
    funext t
    by_cases ht : t ∈ A
    · rw [Set.indicator_of_mem ht,Set.indicator_of_mem ht]
      ring
    simp [ht,h.off ht]
  have it : Integrable (A.indicator (fun _ => K^2)) :=
    (integrable_indicator_iff h.measurable).mpr (integrableOn_const h.finite)
  rw [←integral_indicator h.measurable,f,integral_add
    (f := fun t => P.field t^2-2*K*P.field t)
    (P.field_sq.sub (P.total_integral.const_mul _)) it,
    integral_sub P.field_sq (P.total_integral.const_mul _),integral_const_mul,P.mass,
    integral_indicator h.measurable,setIntegral_const,smul_eq_mul,mul_comm _ (K^2)]

theorem expanded (h : Supports P P.s A) (K : ℝ) :
    residual P A K = amount P P.s A K := by
  rw [CostFlatness.residual,on_support h]
  unfold amount term Sample.costSum Sample.N
  rw [sum_sub_distrib,sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  ring

lemma Supports.nonneg (h : Supports P s A) (hs : s ⊆ P.s) (K : ℝ) :
    (s.card:ℝ) ≤ amount P s A K := by
  have given := h.part hs
  let B := CostWindows.part P hs
  have id : budget B (restricted B A K) = amount P s A K := by
    rw [budget,restricted_square,integral_indicator h.measurable]
    exact expanded given K
  have bound := fund B (restricted B A K)
  rw [id] at bound
  change B.N ≤ _
  linarith only [bound,B.slackSum_nonneg,energy_pos (restricted B A K)]

lemma Supports.test (h : Supports P P.s A) (K : ℝ) (one : 1 ≤ K) (pos : P.s.Nonempty)
    (bound : amount P P.s A K ≤ P.N*K) : Test P A K := by
  have denom : 0 < P.N*K :=
    mul_pos (Nat.cast_pos.mpr (card_pos.mpr pos)) (zero_lt_one.trans_le one)
  refine ⟨pos,one,h.measurable,Eventually.of_forall (fun _ ne =>
    by_contra fun bad => ne (h.off bad)),h.variance K,?_⟩
  rwa [sigma,expanded h,div_le_one denom]

end
end MultiplicationBudget.CostWindows
