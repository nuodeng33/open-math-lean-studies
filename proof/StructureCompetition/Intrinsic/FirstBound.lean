module

public import StructureCompetition.Intrinsic.Rapid

/-! Removing the auxiliary first coordinate while retaining the exponent. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace PowerEstimate
open RealProjection SemiGeometry
variable {n N : ℕ}

def push (s : ℝ) (x : Chain n) : Chain (n+1) :=
  Fin.cons (α := fun _ : Fin (n+1) => ℝ) s x

@[simp] lemma drop_push (s : ℝ) (x : Chain n) : drop (push s x) = x := by
  funext i
  simp [drop,push]

lemma Rapid.push {x : Chain (n+1)} (h : Rapid N x)
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (he : x 0 ≤ s^N) :
    Rapid N (PowerEstimate.push s x) := by
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨hs,hs'⟩
    | succ j => simpa only [PowerEstimate.push,Fin.cons_succ] using h.1 j
  intro i
  cases i using Fin.cases with
  | zero => simpa only [PowerEstimate.push,Fin.cons_succ,Fin.castSucc_zero,Fin.cons_zero] using he
  | succ j =>
    simpa only [PowerEstimate.push,Fin.cons_succ,Fin.castSucc_succ] using h.2 j

lemma Rapid.upper {x : Chain (n+1)} (h : Rapid N x) (hN : 0 < N) (i : Fin (n+1)) :
    x i ≤ x 0 := by
  induction i using Fin.induction with
  | zero => exact le_rfl
  | succ i ih =>
    have le := pow_le_pow_of_le_one (h.1 i.castSucc).1.le (h.1 i.castSucc).2 hN
    rw [pow_one] at le
    exact (h.2 i).trans (le.trans ih)

lemma remove_first {Q : Chain (n+1) → Prop}
    (hN : 0 < N) (h : ∀ᶠ z in 𝓝 (0 : Chain (n+2)), Rapid N z → Q (drop z)) :
    ∃ δ > (0:ℝ), ∀ x : Chain (n+1), x 0 < δ → Rapid N x → Q x := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp h
  let s := min (ε/2) 1
  have hs : 0 < s := lt_min (half_pos hε) one_pos
  refine ⟨s^N,pow_pos hs N,fun x hx hr => ?_⟩
  have hp := hr.push hs (min_le_right _ _) hx.le
  have inB : push s x ∈ Metric.ball (0 : Chain (n+2)) ε := by
    rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff hε]
    intro i
    rw [Real.norm_eq_abs,abs_of_pos (hp.1 _).1]
    exact (hp.upper hN i).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))
  simpa only [drop_push] using he inB hp

end PowerEstimate

end
end StructureCompetition.Intrinsic
