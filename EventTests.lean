module

public import Mathlib.Tactic.IntervalCases
public import Comparison
public import Bisector

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace
namespace Dictionary

variable {n m : ℕ} {v : ℝ≥0} {lam : ℝ} {μ : Measure (Ambient n)}


variable {V U : Dict (Ambient n) m} {Ω : Type*} [MeasurableSpace Ω]
  {X : Ω → Ambient n} {ν : Measure Ω} [IsProbabilityMeasure ν]
  {a ε h c γ : ℝ} {i l : Fin m} {w : Ambient n}

theorem noisy_zero (μ : Measure (Ambient n)) [IsProbabilityMeasure μ] : noisy μ 0 = μ := by
  have h := gaussian_moment n 0
  have h0 : ∀ᵐ z ∂iid n 0, WithLp.toLp 2 z = (0:Ambient n) := by
    have h' := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) h.1).mp
      (by simpa using h.2)
    exact h'.mono fun z hz => norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
  have hs : ∀ᵐ z ∂(μ.prod (iid n 0)).map Prod.snd, WithLp.toLp 2 z = (0:Ambient n) := by
    simpa [Measure.map_snd_prod] using h0
  have he : (fun p => p.1 + WithLp.toLp 2 p.2) =ᵐ[μ.prod (iid n 0)] Prod.fst := by
    filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hs] with p hp
    simp only [hp, add_zero]
  unfold noisy
  change Measure.map (fun p => p.1 + WithLp.toLp 2 p.2) (μ.prod (iid n 0)) = μ
  rw [Measure.map_congr he,Measure.map_fst_prod,measure_univ,one_smul]

theorem control [IsProbabilityMeasure μ] (hl : 0 < lam) (hm : Moment μ)
    (hu : Optimal lam (noisy μ v) U) (T : Dict (Ambient n) m) :
    objective lam μ U - benchmark lam μ ≤
      (objective lam μ T - benchmark lam μ) + n * (v:ℝ)/2 := by
  linarith [(comparison hm hl U v).1,(comparison hm hl T v).2,hu T]

theorem recover_event (hl : 0 < lam) (hX : Measurable X) (hm : Moment (ν.map X))
    (ha : lam ≤ a/4) (he : 0 < ε) (he' : ε ≤ 1/2)
    (hs : ∀ i j, i ≠ j → |⟪(V i:Ambient n),(V j:Ambient n)⟫| ≤ c)
    (hc : ε < (1-c)/4)
    (hA : ∀ i, ∃ A, MeasurableSet A ∧ γ ≤ ν.real A ∧ ∀ ω ∈ A,
      a ≤ ‖X ω‖ ∧ direction (X ω) = (V i:Ambient n))
    (hu : Optimal lam (noisy (ν.map X) v) U)
    (hb : (objective lam (ν.map X) V - benchmark lam (ν.map X)) + n*(v:ℝ)/2 <
      γ * lam * ε * a / 2) : Recovers V U ε := by
  letI : IsProbabilityMeasure (ν.map X) := ⟨by rw [Measure.map_apply hX MeasurableSet.univ, preimage_univ, measure_univ]⟩
  exact recover_signal hl hX hm ha he he' (cap_isolation hs hc) hA
    ((control hl hm hu V).trans_lt hb)

theorem dim_bisector {u u' : Dir (Ambient n)} (hb : Bisector u u' c w) : 2 ≤ n := by
  have h1 : ⟪w,(u:Ambient n)⟫ = c := hb.angles.1
  have h2 : ⟪w,w⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hb.unit,one_pow]
  have h3 : ⟪(u:Ambient n),(u:Ambient n)⟫ = 1 := by rw [real_inner_self_eq_norm_sq,unit_norm,one_pow]
  have hc := hb.pos
  have hc' := hb.small
  by_contra! hn
  interval_cases n
  · have hw : w = 0 := by ext i; exact Fin.elim0 i
    rw [hw] at h2
    simp at h2
  · simp only [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial] at h1 h2 h3
    have he : c^2 = 1 := by
      rw [← h1,mul_pow]
      simp only [← pow_two] at h2 h3
      rw [h2,h3,mul_one]
    nlinarith

theorem merge_event (hl : 0 < lam) (hX : Measurable X) (hm : Moment (ν.map X))
    (hil : i < l) (hbis : Bisector (V i) (V l) c w)
    (ha : 0 < a) (ha' : lam ≤ (2*a*c)/4) (he : 0 < ε) (he' : ε ≤ 1/2)
    (hc : ε ≤ (1-c)/2) (hh : h ≤ c*ε/4)
    {A : Set Ω} (hA : MeasurableSet A) (hpair : ∀ ω ∈ A,
      ∃ b ∈ Icc a (a*(1+h)), ∃ d ∈ Icc a (a*(1+h)),
        X ω = b • (V i:Ambient n) + d • (V l:Ambient n))
    (hu : Optimal lam (noisy (ν.map X) v) U)
    (T : Dict (Ambient n) m)
    (hb : (objective lam (ν.map X) T - benchmark lam (ν.map X)) + n*(v:ℝ)/2 <
      ν.real A * (lam * (2*a*c) * ε^2/16)) :
    (∃ j, UsedOn lam X ν A U j ∧ Live lam (noisy (ν.map X) v) U j ∧
      ‖(U j:Ambient n) - w‖ ≤ ε ∧ Merges (V i) (V l) (U j) ε ((1-c)/2)) ∧
      LiveMerge lam (noisy (ν.map X) v) V U ε ((1-c)/2) := by
  letI : IsProbabilityMeasure (ν.map X) := ⟨by rw [Measure.map_apply hX MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hg (ω) (hω : ω ∈ A) : 2*a*c ≤ ‖X ω‖ ∧ ‖direction (X ω)-w‖ ≤ ε/2 := by
    obtain ⟨b,hb',d,hd,hy⟩ := hpair ω hω
    exact hbis.pair ha he hh hb' hd hy
  obtain ⟨j,hj,hj'⟩ := force_atom hl hX hm hA (fun j => ‖(U j:Ambient n) - w‖ ≤ ε)
    (fun ω hω _ hz => separated_from_pair ha' hl he he' (hg ω hω).1 (hg ω hω).2 hz)
    ((control hl hm hu T).trans_lt hb)
  have hlive : Live lam (noisy (ν.map X) v) U j := by
    by_cases hv : v = 0
    · rw [hv,noisy_zero]
      exact hj'.live hX
    exact ((gaussian_corollary hm (dim_bisector hbis) hl hv hu).2 j).live hl
  have hmrg := hbis.merge hc hj
  exact ⟨⟨j,hj',hlive,hj,hmrg⟩,j,hlive,i,l,hil,hmrg⟩

#print axioms recover_event
#print axioms merge_event
end Dictionary
