module

public import StructureCompetition.PencilSelection.ChartPath

/-!
# Pulling the four tests back to a rational path

PAIR-OBSTRUCTION.md §6. Check that every continuous linear
form on the coefficient pair is rational on the interpolating
path. Induction on the arithmetic expression covers the two
quartic denominators, including possible zeros away from the
certified endpoint.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {p q : ℝ → ℝ[X]} {x : TrialSpace}

theorem PathRows.linear (hp : PathRows p) (l : Ambient →L[ℝ] ℝ) :
    RationalAtOne (fun t => l (coefficients (p t))) := by
  let e := EuclideanSpace.basisFun (Fin 65) ℝ
  have h (t : ℝ) : l (coefficients (p t)) = ∑ i, (p t).coeff i.val * l (e i) := by
    have hh := congrArg l (e.sum_repr (coefficients (p t)))
    rw [map_sum] at hh
    simp only [map_smul,smul_eq_mul] at hh
    exact hh.symm
  exact (rat_sum Finset.univ (z := fun (i : Fin 65) t => (p t).coeff i.val*l (e i))
    (fun i _ => (hp i.val).rat.mul (rat_const _))).congr (fun t => (h t).symm)

theorem PathRows.pair_linear (hp : PathRows p) (hq : PathRows q)
    (l : TrialSpace →L[ℝ] ℝ) : RationalAtOne (fun t => l (packed (p t) (q t))) := by
  have h₁ := hp.linear (l.comp (ContinuousLinearMap.inl ℝ Ambient Ambient))
  have h₂ := hq.linear (l.comp (ContinuousLinearMap.inr ℝ Ambient Ambient))
  refine (h₁.add h₂).congr ?_
  intro t
  change l (coefficients (p t),0)+l (0,coefficients (q t)) = _
  rw [← map_add]
  simp [packed]

theorem TrialScalar.path {f : TrialSpace → ℝ} (h : TrialScalar x f) (hp : PathRows p)
    (hq : PathRows q) (he : packed (p 1) (q 1) = x) :
    RationalAtOne (fun t => f (packed (p t) (q t))) := by
  induction h with
  | const => exact rat_const _
  | linear l => exact hp.pair_linear hq l
  | add _ _ ha hb => exact ha.add hb
  | mul _ _ ha hb => exact ha.mul hb
  | inv _ hn hi => exact hi.inv (by rw [he]; exact hn)

theorem TrialScalar.path_ne {f : TrialSpace → ℝ} (h : TrialScalar x f)
    (hp : PathRows p) (hq : PathRows q) (he : packed (p 1) (q 1) = x) (hn : f x ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), f (packed (p t) (q t)) ≠ 0 :=
  (h.path hp hq he).nonzero (by rw [he]; exact hn)

theorem GuardedTrial.path (h : GuardedTrial x) (hp : PathRows p)
    (hq : PathRows q) (he : packed (p 1) (q 1) = x) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), InRows (upper (packed (p t) (q t))) (lower (packed (p t) (q t))) →
      Usable (upper (packed (p t) (q t))) (lower (packed (p t) (q t))) := by
  have hv := h.2.1
  have hu := trial_upper x
  obtain ⟨ha,hb,hc,hd⟩ := (hv.guards_iff h.1).mp (h.2.2 h.1)
  filter_upwards [(hu 24).path_ne hp hq he hv.1, (hu.erase (trial_lower x) hv.1 20).path_ne hp hq he hv.2,
    (hv.ratio_rule 6).path_ne hp hq he ha,(hv.ratio_rule 7).path_ne hp hq he hb,
    (hv.first_rule.chi_rule hv.second_rule).path_ne hp hq he hc,h.det.path_ne hp hq he hd]
    with t h₁ h₂ h₃ h₄ h₅ h₆
  intro hi
  have hm : Pivotal (upper (packed (p t) (q t))) (lower (packed (p t) (q t))) := ⟨h₁,h₂⟩
  exact ⟨hm,fun _ => (hm.guards_iff hi).mpr ⟨h₃,h₄,h₅,h₆⟩⟩

end
end StructureCompetition.PencilSelection
