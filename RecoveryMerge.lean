module

public import SupportModel

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace
namespace Dictionary

variable {n m : ℕ} {v : ℝ≥0} {lam : ℝ} {μ : Measure (Ambient n)}


namespace Sparse

variable {V U : Dict (Ambient n) m} {π : Measure (Finset (Fin m))} {ν : Measure ℝ}
    [IsProbabilityMeasure π] [IsProbabilityMeasure ν]

variable {a h ε c γ : ℝ} {i l : Fin m} {w : Ambient n}

def excess (lam : ℝ) (μ : Measure (Ambient n)) (T : Dict (Ambient n) m) :=
  ∫ y, loss lam y T - radial lam ‖y‖ ∂μ

theorem excess_eq (hl : 0 < lam) (hm : Moment μ) (T : Dict (Ambient n) m) :
    excess lam μ T = objective lam μ T - benchmark lam μ :=
  integral_sub (integrable_loss hl hm T) (integrable_radial hl hm)

theorem solo {ω : Sample m} (hw : ω ∈ select {i} (Ici a)) (ha : 0 < a)
    (V : Dict (Ambient n) m) :
    a ≤ ‖signal V ω‖ ∧ direction (signal V ω) = (V i:Ambient n) := by
  have hs : ω.1 = {i} := hw.1
  have hi : a ≤ ω.2 i := selected hw i (Finset.mem_singleton_self _)
  have hp := ha.trans_le hi
  have hv : signal V ω = ω.2 i • (V i:Ambient n) := by simp [signal,hs]
  have hr : ‖signal V ω‖ = ω.2 i := by
    rw [hv,norm_smul,Real.norm_eq_abs,abs_of_pos hp,unit_norm,mul_one]
  rw [direction,hr,hv,inv_smul_smul₀ hp.ne']
  exact ⟨hi,rfl⟩

/-- §4 cap criterion. Any lower bound on the minimum solo probability and
    any upper bound on absolute coherence may be used. The noise parameter is variance. -/
theorem sufficient_recovery (hl : 0 < lam) (hν : Integrable (fun x => x^2) ν)
    (ha : lam ≤ a/4) (he : 0 < ε) (he' : ε < min (1/2) ((1-c)/4))
    (hs : ∀ i j, i ≠ j → |⟪(V i:Ambient n),(V j:Ambient n)⟫| ≤ c)
    (hg : ∀ i : Fin m, γ ≤ π.real {{i}} * ν.real (Ici a))
    (hb : excess lam (law V π ν) V + n*(v:ℝ)/2 < γ * lam * ε * a / 2)
    (hu : Optimal lam (noisy (law V π ν) v) U) : Recovers V U ε := by
  have hm := signal_moment V π hν
  rw [excess_eq hl hm] at hb
  refine recover_event hl (signal_meas V) hm ha he (lt_min_iff.mp he').1.le hs
    (lt_min_iff.mp he').2 (fun i => ?_) hu hb
  refine ⟨select {i} (Ici a),select_meas _ measurableSet_Ici,?_,fun _ hω => solo hω (by linarith) V⟩
  simpa [select_mass] using hg i

theorem sufficient_live_merge (hl : 0 < lam) (hν : Integrable (fun x => x^2) ν)
    (hil : i < l) (hbis : Bisector (V i) (V l) c w)
    (ha : 0 < a) (ha' : lam ≤ (2*a*c)/4) (he : 0 < ε)
    (he' : ε ≤ min (1/2) ((1-c)/2)) (hh : h ≤ c*ε/4)
    (T : Dict (Ambient n) m)
    (hb : excess lam (law V π ν) T + n*(v:ℝ)/2 <
      (π.real {{i,l}} * ν.real (Icc a (a*(1+h))) ^ 2) * (lam * (2*a*c) * ε^2/16))
    (hu : Optimal lam (noisy (law V π ν) v) U) :
    (∃ j, UsedOn lam (signal V) (joint π ν) (select {i,l} (Icc a (a*(1+h)))) U j ∧
      Live lam (noisy (law V π ν) v) U j ∧
      ‖(U j:Ambient n) - w‖ ≤ ε ∧ Merges (V i) (V l) (U j) ε ((1-c)/2)) ∧
      LiveMerge lam (noisy (law V π ν) v) V U ε ((1-c)/2) := by
  have hm := signal_moment V π hν
  rw [excess_eq hl hm] at hb
  refine merge_event hl (signal_meas V) hm hil hbis ha ha' he
    (le_min_iff.mp he').1 (le_min_iff.mp he').2 hh (select_meas _ measurableSet_Icc) ?_ hu T ?_
  · intro ω hw
    have hs : ω.1 = {i,l} := hw.1
    exact ⟨ω.2 i, selected hw i (by simp), ω.2 l, selected hw l (by simp),
      by simp [signal,hs,hil.ne]⟩
  simpa [law,select_mass,hil.ne] using hb

#print axioms sufficient_recovery
#print axioms sufficient_live_merge
end Sparse
end Dictionary
