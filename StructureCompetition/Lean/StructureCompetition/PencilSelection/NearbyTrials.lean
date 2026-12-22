module

public import StructureCompetition.PencilSelection.ResponseSmooth

/-!
# Stability of the trial rule at a guarded raw pair

PAIR-OBSTRUCTION.md §5. A trial outside the degree strip only
needs the two nonzero pivots. On the strip, all four guards
persist by the joint coefficient limits. The neighborhood still
contains trials with arbitrary perturbations above the target rows.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def GuardedTrial (x : TrialSpace) :=
  InRows (upper x) (lower x) ∧ Usable (upper x) (lower x)

variable {x : TrialSpace}

theorem RawPencil.guarded (Q : RawPencil) : GuardedTrial (packed Q.f Q.g) := by
  rw [GuardedTrial,upper_packed (Q.degree_first.trans_le (by decide)),
    lower_packed (Q.degree_second.trans_le (by decide))]
  exact ⟨⟨Q.degree_first.le,by rw [Q.erase]; exact Q.degree_second.le⟩,Q.usable⟩

theorem GuardedTrial.nearby (h : GuardedTrial x) :
    ∀ᶠ y in 𝓝 x, Usable (upper y) (lower y) := by
  by_contra hn
  obtain ⟨a,ha,hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  have hp := h.2.1
  have hq := ha.eventually hp.nearby
  have hs : ∀ᶠ n in atTop, StandardPair (trialFirst (upper (a n)))
      (trialSecond (upper (a n)) (lower (a n))) := by
    filter_upwards [hq] with n he
    apply (he.centered _).1
    by_contra hd
    exact hbad n ⟨he,fun hm => (hd hm).elim⟩
  have he := (h.2.2 h.1).eventually (hp.first_rule.limit ha) (hp.second_rule.limit ha)
    (hp.centered h.1).1 hs
  obtain ⟨n,h₁,h₂⟩ := (hq.and he).exists
  exact hbad n ⟨h₁,fun _ => h₂⟩

theorem GuardedTrial.bounds (h : GuardedTrial x) :
    ∃ (c M r : ℝ), 1 ≤ c ∧ 0 < r ∧ 0 ≤ M ∧
    ∀ y ∈ Metric.ball x r, Usable (upper y) (lower y) ∧ ‖response y‖ ≤ M ∧
    ∀ z ∈ Metric.ball x r, dist (response y) (response z) ≤ c*dist y z := by
  obtain ⟨k,S,hS,hk⟩ := h.2.1.smooth.exists_lipschitzOnWith
  have he := h.2.1.smooth.continuousAt.norm.tendsto.eventually
    (gt_mem_nhds (show ‖response x‖ < ‖response x‖+1 by linarith))
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hS (inter_mem h.nearby he))
  refine ⟨max 1 k,‖response x‖+1,r,le_max_left ..,hr,by positivity,?_⟩
  intro y hy
  obtain ⟨h₁,h₂,h₃⟩ := hs hy
  refine ⟨h₂,le_of_lt h₃,fun z hz => ?_⟩
  exact (hk.dist_le_mul y h₁ z (hs hz).1).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg)

end
end StructureCompetition.PencilSelection
