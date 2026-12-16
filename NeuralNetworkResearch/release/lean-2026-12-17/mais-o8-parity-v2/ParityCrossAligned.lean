import ParitySparseJoint
/-! The first letter of each pair is fixed; the second may vary. -/

noncomputable section
namespace MAIS.CoinLine.Parity.Sparse
open MAIS.CoinLine Mixed Chamber Finset Filter SingleTail ParityChart MeasureTheory
open scoped Topology
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
attribute [local instance] netHaar
attribute [local irreducible] live
variable {η : ℝ} {M : Finset Site} {S : State}

theorem no_sparse_aligned (η : ℝ) :
    ∀ᵐ S : State ∂volume, ∀ j : ℕ, ∀ M : Bool → Finset Site, ∀ W : State,
    Tendsto (fun n => Z η n S) atTop (𝓝 W) →
    a W = 0 → balanced (u W) → limitQ η (u W) < 2 →
    (∀ i, Frozen.Admits (M i) (u W)) →
    (∀ i, 0 ≤ SingleTail.exponent η (u W) (M i)) →
    ¬ ∃ s : ℕ → Bool, (∀ N, Rare (fun n => s (N+n))) ∧
      ∀ᶠ n in atTop, live L (u (Z η (j+2*n) S)) = M false ∧
        live L (u (Z η (j+2*n+1) S)) = M (s n) := by
  classical
  apply ae_all_iff.mpr
  intro j
  apply ae_all_iff.mpr
  intro M
  let X (n : ℕ) (S : State) := coords 1 (Z η (j+2*n) S)
  have hx (n : ℕ) : AEMeasurable (X n) volume :=
    ((coords 1).continuous.measurable.comp (evolve_m 1 L eps η (j+2*n))).aemeasurable
  have hac (n : ℕ) : volume.map (X n) ≪ parityVol := by
    have h := (coords 1).toHomeomorph.measurableEmbedding.absolutelyContinuous_map
      (mixed_ac L eps η (Measure.AbsolutelyContinuous.refl (volume : Measure State)) (j+2*n))
    rw [Measure.map_map (coords 1).toHomeomorph.measurable (evolve_m 1 L eps η (j+2*n))] at h
    exact h
  haveI : parityVol.IsAddHaarMeasure := (coords 1).isAddHaarMeasure_map _
  let F (i : Bool) := frozen4 η (M i) ∘ frozen4 η (M false)
  have hd (i : Bool) : ContDiff ℝ 1 (F i) :=
    (frozen4_contDiff η (M i)).comp (frozen4_contDiff η (M false))
  filter_upwards [avoid parityVol hx hac hd] with S hs
  rintro W ht ha hb hq hm he ⟨s,hr,hu⟩
  have htime : Tendsto (fun n : ℕ => j + 2*n) atTop atTop := by
    exact tendsto_atTop_mono (f := fun n : ℕ => n) (fun n => by change n ≤ j + 2*n;omega) tendsto_id
  have hExp (i : Bool) : 1 < |(fderiv ℝ (F i) (coords 1 W)).det| := by
    have h1 := frozen4_contDiff η (M i)
    have h0 := frozen4_contDiff η (M false)
    have hh : frozen4 η (M false) (coords 1 W) = coords 1 W := by
      simp only [frozen4,Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply,
        Frozen.admits_fixed ha (hm false) hb]
    have hmul (P H : MAIS.CoinLine.Flat 1 →L[ℝ] MAIS.CoinLine.Flat 1) : (P.comp H).det = P.det * H.det :=
      LinearMap.det_comp P.toLinearMap H.toLinearMap
    unfold F
    rw [fderiv_comp _ (h1.differentiable le_rfl _) (h0.differentiable le_rfl _),hh,
      hmul,one_det ha (hm i),one_det ha (hm false),abs_mul]
    have hn (k : Bool) : 1 < |-1 - (2-limitQ η (u W)) - SingleTail.exponent η (u W) (M k)| :=
      lt_abs.mpr (Or.inr (by linarith only [he k,hq]))
    exact (hn i).trans_le (le_mul_of_one_le_right (abs_nonneg _) (hn false).le)
  apply hs (coords 1 W) (((coords 1).continuous.tendsto W).comp (ht.comp htime)) hExp
  refine ⟨s,hr,?_⟩
  filter_upwards [hu] with n hn
  simp only [X,F,frozen4,Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply]
  rw [show j+2*(n+1) = j+2*n+1+1 by omega,zstep,
    frozen_step η (Z η (j+2*n+1) S) (M (s n)) hn.2,zstep,
    frozen_step η (Z η (j+2*n) S) (M false) hn.1]

#print axioms no_sparse_aligned
end MAIS.CoinLine.Parity.Sparse

