module

public import MaskedDerivative
public import NoTies

@[expose] public section

/-! Xu, *Finite decisions in the coin-line ReLU model*, Theorem 1. This
uses the network step, actual Gaussian product initialization, strict gate
convention, finite-time regularity, and the countable avoidance theorem.
The core result also works for an arbitrary absolutely continuous law.
Zero variance is handled separately, without invoking absolute continuity. -/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology NNReal
namespace MAIS.CoinLine
open Chamber
attribute [local instance] netHaar
variable {L m : ℕ} {η : ℝ} {T : ℕ → Net m} {v : ℝ≥0}

theorem Traj.exclusive (hT : Traj L η T) (hη : 0 < η)
    (hr : ∃ n, recruited L (T n)) (hd : ∃ n, dead L (T n)) : False := by
  obtain ⟨k,hk⟩ := hr
  obtain ⟨n,hn⟩ := hd
  obtain ⟨l,hl⟩ := (hT.tail k).unbounded hη hk (f (T n) (probe L))
  have hm := hT.probe_mono hη.le (Nat.le_add_left (k+l) n)
  change f (T (k+l)) (probe L) ≤ f (T (n+(k+l))) (probe L) at hm
  rw [hT.dead_freezes hn] at hm
  exact hl.not_ge hm

theorem ae_finite_alternative (L : ℕ) (hη : 0 < η)
    {ν : Measure (Net m)} (hν : ν ≪ volume) :
    ∀ᵐ S ∂ν, (∃ n, recruited L (run L η S n)) ∨ (∃ n, dead L (run L η S n)) := by
  let X (n : ℕ) (S : Net m) := coords m (run L η S n)
  let μ : Measure (Flat m) := (volume : Measure (Net m)).map (coords m)
  have hx (n : ℕ) : AEMeasurable (X n) ν :=
    ((coords m).continuous.measurable.comp (measurable_run L m η n)).aemeasurable
  have hac (n : ℕ) : ν.map (X n) ≪ μ := by
    have h := (coords m).toHomeomorph.measurableEmbedding.absolutelyContinuous_map
      (pure_ac L η hν n)
    rw [Measure.map_map (coords m).toHomeomorph.measurable (measurable_run L m η n)] at h
    exact h
  haveI : μ.IsAddHaarMeasure := (coords m).isAddHaarMeasure_map _
  have h0 := Cone.avoid_countable μ (flatMap (m := m) L η) hx hac
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with S hs
  by_contra! h
  obtain ⟨hn,hd⟩ := h
  have hT := run_traj L η S
  obtain ⟨b,hb,_,hnull⟩ := hT.null_limit hη hn
  have hlive := hT.persistent_nonempty hη.le hn hd
  apply hs
  refine ⟨persistent L (run L η S),?_,coords m b,unstable_limit hnull hη hlive,
    ((coords m).continuous.tendsto b).comp hb⟩
  filter_upwards [hT.follows_pure hη.le hn] with n he
  simp only [X,flatMap,ContinuousLinearEquiv.symm_apply_apply,he]

theorem Mixed.initial_zero (m : ℕ) : ∀ᵐ S ∂Mixed.initial m 0, S = 0 := by
  have h : ∀ᵐ q ∂Mixed.rowLaw 0, q = 0 := by
    simp [Mixed.rowLaw, Mixed.hiddenLaw, Mixed.γ, ProbabilityTheory.gaussianReal_zero_var,
      Measure.dirac_prod_dirac]
  have hh : ∀ᵐ S ∂Mixed.initial m 0, ∀ j, S j = 0 := by
    apply ae_all_iff.mpr
    intro j
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin m => Mixed.rowLaw 0) (i := j)).eventually h
  exact hh.mono fun _ hz => funext hz

/-- The two outcomes include the divergent and frozen behavior, respectively,
and rule out one another. The result needs neither the large step condition
nor the paper's lower bounds on training length and width. -/
theorem theorem_one (m L : ℕ) (v : ℝ≥0) (hη : 0 < η) :
    ∀ᵐ S ∂Mixed.initial m v,
      ((∃ n, recruited L (run L η S n)) ∧ (∀ n, ¬dead L (run L η S n)) ∧
        Tendsto (fun n => f (run L η S n) (probe L)) atTop atTop) ∨
      ((∃ k, dead L (run L η S k) ∧ ∀ n, run L η S (k+n) = run L η S k) ∧
        ∀ n, ¬recruited L (run L η S n)) := by
  have ha : ∀ᵐ S ∂Mixed.initial m v,
      (∃ n, recruited L (run L η S n)) ∨ (∃ n, dead L (run L η S n)) := by
    rcases eq_or_ne v 0 with rfl|hv
    · filter_upwards [Mixed.initial_zero m] with S hs
      subst S
      exact Or.inr ⟨0,by intro j i; change z (0 : Hidden) i ≤ 0; simp [z,gate]⟩
    · exact ae_finite_alternative L hη (Mixed.initial_ac m hv)
  filter_upwards [ha] with S hs
  have hT := run_traj L η S
  rcases hs with ⟨n,hn⟩ | ⟨n,hn⟩
  · exact Or.inl ⟨⟨n,hn⟩,fun k hk => hT.exclusive hη ⟨n,hn⟩ ⟨k,hk⟩,
      hT.recruitment_diverges hη hn⟩
  · exact Or.inr ⟨⟨n,hn,hT.dead_freezes hn⟩,fun k hk =>
      hT.exclusive hη ⟨k,hk⟩ ⟨n,hn⟩⟩

#print axioms ae_finite_alternative
#print axioms theorem_one
end MAIS.CoinLine
