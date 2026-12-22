module

public import StructureCompetition.BinaryForms.Support

/-! Interpolation recovers all multipliers at a finite contact set, including zeros. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P Q : ℝ[X]} {S : Finset ℝ} {w : ℝ → ℝ}

theorem eq_of_pair (hp : Form d P) (hq : Form d Q)
    (he : ∀ H, Form d H → pair d P H=pair d Q H) : P=Q := by
  have he' := he _ (hp.sub hq)
  rw [←sub_eq_zero,←pair_sub] at he'
  exact sub_eq_zero.mp ((energy_zero_iff (hp.sub hq)).mp he')

theorem signed_cardinals (hs : ∀ s∈S, s∈contacts d P) (hc : S.card≤d+1) :
    ∃ B : ℝ → ℝ[X], (∀ s, Form d (B s)) ∧ ∀ t∈S, ∀ s,
      traceForm d (B s) t = if t=s then traceForm d P t else 0 := by
  choose B hb he using fun s : ℝ => interpolate (fun t ht => (hs t ht).1) hc
    (fun t => if t=s then traceForm d P t else 0)
  exact ⟨B,hb,fun t ht s => he s t ht⟩

theorem LocalMaximum.representation (hm : LocalMaximum d P)
    (hs : ∀ s, s∈S ↔ s∈contacts d P) (hc : S.card≤d+1) :
    ∃ w : ℝ → ℝ, (∀ s∈S, 0≤w s) ∧ P=mixture d S (fun s => w s * traceForm d P s) := by
  obtain ⟨B,hb,he⟩ := signed_cardinals (fun t ht => (hs t).mp ht) hc
  let w s := pair d P (B s)
  have nonneg (s : ℝ) : 0≤w s := by
    have hi := hm.weak ((hb s).scale (-1)) (by
      intro t ht
      rw [trace_scale,he t ((hs t).mpr ht)]
      split
      · linarith only [Active.square ht.2]
      simp)
    rw [pair_scale_right,neg_one_mul,neg_nonpos] at hi
    exact hi
  refine ⟨w,fun s _ => nonneg s,eq_of_pair hm.1 (mixture_form _ _ _) (fun Q hq => ?_)⟩
  let L := ∑ s ∈ S, (traceForm d P s * traceForm d Q s) • B s
  have hl : Form d L := natDegree_sum_le_of_forall_le _ _ (fun s _ => (hb s).scale _)
  have hh := hm.first (hq.sub hl) (by
    intro t ht
    have ht' := (hs t).mpr ht
    rw [trace_sub,sub_eq_zero]
    unfold L
    rw [trace_sum,Finset.sum_eq_single_of_mem t ht',trace_scale,he t ht',ite_eq_left rfl]
    · linarith only [congrArg (fun z => z*traceForm d Q t) (Active.square ht.2)]
    intro s _ ne
    rw [trace_scale,he t ht',ite_eq_right ne.symm,mul_zero])
  rw [pair_sub_right,sub_eq_zero,pair_comm d P L] at hh
  rw [hh,mixture_pair]
  unfold L
  rw [pair_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [pair_scale,pair_comm d (B s) P]
  unfold w
  ring

theorem support_of_nonneg (hu : spectral d P=1) (hs : ∀ s∈S, s∈contacts d P)
    (hp : ∀ s∈S, 0≤w s)
    (he : P=mixture d S (fun s => w s * traceForm d P s)) :
    Support d P (S.filter (fun s => 0<w s)) w := by
  refine ⟨hu,fun s ht => hs s (Finset.mem_filter.mp ht).1,
    fun _ ht => (Finset.mem_filter.mp ht).2,he.trans ?_⟩
  unfold mixture
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro s h n
  have hz : w s=0 := le_antisymm
    (not_lt.mp (fun e => n (Finset.mem_filter.mpr ⟨h,e⟩))) (hp s h)
  simp only [hz,zero_mul,zero_smul]

theorem LocalMaximum.balance_finite (hm : LocalMaximum d P) (hn : Nonconstant d P) :
    Balanced d P := by
  obtain ⟨hf,hc⟩ := contact_count hm.1 hm.2.1 hn
  rw [Set.ncard_eq_toFinset_card _ hf] at hc
  obtain ⟨w,hw,he⟩ := hm.representation (S := hf.toFinset) (fun _ => hf.mem_toFinset)
    (Nat.le_succ_of_le hc)
  exact ⟨_,w,support_of_nonneg hm.unit (fun _ ht => hf.mem_toFinset.mp ht) hw he⟩

end
end StructureCompetition.BinaryForms
