module

public import ConfluentRayLift

@[expose] public section

/-! The actual ray identity of IE28 (3): the last coefficient on the
unscaled graph, divided by ε^m, converges to the last coefficient on the
physical confluent graph for every fixed finite τ. -/
open Matrix Polynomial Filter Topology
open scoped BigOperators ContDiff

namespace IE28
noncomputable section

theorem coeffPolynomial_at_zero {n : ℕ} (p : Fin (n+1) → ℝ) :
    (coeffPolynomial p).eval 0 = p 0 := by
  simp only [coeffPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ 0)]
  · simp
  · intro i _ hi
    have H : i.val ≠ 0 := fun e => hi (Fin.ext e)
    rw [zero_pow H,mul_zero]

def rayOldWeights {n : ℕ} (c : Fin (n+1) → ℝ) (z : ℝ × (Fin n → ℝ)) (i : Fin (n+1)) : ℝ :=
  (coeffPolynomial (Fin.cons 1 z.2)).eval (z.1*c i)

theorem rayOldWeights_continuous {n : ℕ} (c : Fin (n+1) → ℝ) :
    Continuous (rayOldWeights c) := by
  apply continuous_pi
  intro i
  simp only [rayOldWeights, coeffPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  apply continuous_finsetSum
  intro k _
  have hW : Continuous (fun z : ℝ × (Fin n → ℝ) =>
      Fin.cons (α := fun _ : Fin (n+1) => ℝ) 1 z.2 k) := by
    refine Fin.cases ?_ (fun j => ?_) k
    · exact continuous_const
    · exact (continuous_apply j).comp continuous_snd
  exact hW.mul ((continuous_fst.mul continuous_const).pow k.val)

theorem rayOldWeights_zero {n : ℕ} (c : Fin (n+1) → ℝ) (a : Fin n → ℝ) :
    rayOldWeights c (0,a) = 1 := by
  funext i
  unfold rayOldWeights
  simp [coeffPolynomial_at_zero]

theorem rayOldWeights_first {n : ℕ} (c : Fin (n+1) → ℝ) (hc0 : c 0 = 0)
    (z : ℝ × (Fin n → ℝ)) : rayOldWeights c z 0 = 1 := by
  unfold rayOldWeights
  simp [hc0,coeffPolynomial_at_zero]

theorem rayBorder_matrix_exact {n : ℕ} (c : Fin (n+1) → ℝ) (d : Fin (n+1) → ℝ)
    (d₀ : d 0 = 1) (ε τ : ℝ) (he : ε ≠ 0) (hg : ∀ i, 1-ε*c i ≠ 0) :
    actualBorderMatrix c ((fun i => d i.succ),(ε,ε*τ)) =
      diagonal (distantWeights d τ) * ordinaryL (distantNodes c ε) := by
  have H : (Fin.cons 1 (fun i : Fin n => d i.succ) : Fin (n+1) → ℝ) = d := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact d₀.symm
    · rfl
  unfold actualBorderMatrix
  simp only [H]
  rw [ordinary_distantBlock c he hg]
  have H' := scaled_distantBlock (ordinaryL c) c d 0 ε (ε*τ) he
  rw [mul_comm ε τ, mul_div_cancel_right₀ _ he, mul_comm τ ε] at H'
  exact H'.symm

theorem actual_reduced_ray_limit {n : ℕ} (c : Fin (n+1) → ℝ)
    (hc : Function.Injective c) (hc0 : c 0 = 0)
    (g : ℝ × ℝ → Fin n → ℝ)
    (hgraph : ∀ᶠ z in 𝓝 ((1 : Fin n → ℝ),(0,0)),
      actualBorderEq c z = 0 ↔ z.1 = g z.2) (τ : ℝ) :
    ∃ a : Fin n → ℝ,
      (∀ j : Fin n, plusCoefficient (confluentOrdered (Fin.cons 1 a) τ) (j.val+1) = 0) ∧
      Tendsto (fun ε : ℝ => reducedBorder c g (ε,ε*τ) / ε^(n+1)) (𝓝[≠] 0)
        (𝓝 (plusCoefficient (confluentMatrix c (0, Fin.cons 1 a, τ)) (n+1))) := by
  obtain ⟨a,u,hu,hua,huz,haz⟩ := actual_ray_lift c τ
  let p (ε : ℝ) : Fin (n+1) → ℝ := Fin.cons 1 (u ε)
  let d (ε : ℝ) := rayOldWeights c (ε,u ε)
  let tail (ε : ℝ) (i : Fin n) := d ε i.succ
  have hU : Tendsto u (𝓝 0) (𝓝 a) := by simpa only [hu] using hua.continuousAt.tendsto
  have hPair : Tendsto (fun ε : ℝ => (ε,u ε)) (𝓝 0) (𝓝 (0,a)) := tendsto_id.prodMk_nhds hU
  have hD : Tendsto d (𝓝 0) (𝓝 1) := by
    have H := (rayOldWeights_continuous c).continuousAt.tendsto.comp hPair
    simpa only [d,Function.comp_def,rayOldWeights_zero] using H
  have hDt : Tendsto tail (𝓝 0) (𝓝 1) := by
    rw [tendsto_pi_nhds]
    intro i
    exact (continuous_apply i.succ).continuousAt.tendsto.comp hD
  have he : Tendsto (fun ε : ℝ => (ε, ε*τ)) (𝓝 0) (𝓝 (0,0)) := by
    have H := tendsto_id.prodMk_nhds
      (tendsto_id.mul (tendsto_const_nhds : Tendsto (fun _ : ℝ => τ) (𝓝 0) (𝓝 τ)))
    simpa only [id_eq,zero_mul] using H
  have hA : Tendsto (fun ε : ℝ => plusCoefficient (confluentMatrix c (ε,p ε,τ)) (n+1))
      (𝓝 0) (𝓝 (plusCoefficient (confluentMatrix c (0, Fin.cons 1 a, τ)) (n+1))) := by
    have H : Continuous (fun a : Fin n → ℝ => (Fin.cons 1 a : Fin (n+1) → ℝ)) := by
      apply continuous_pi
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact continuous_const
      · exact continuous_apply j
    exact (local_confluentCoefficient c (Fin.cons 1 a) τ (n+1)).continuousAt.tendsto.comp
      (tendsto_id.prodMk_nhds ((H.continuousAt.tendsto.comp hU).prodMk_nhds tendsto_const_nhds))
  have hT : Tendsto (fun ε => (tail ε,(ε,ε*τ))) (𝓝 0) (𝓝 ((1 : Fin n → ℝ),(0,0))) :=
    hDt.prodMk_nhds he
  have herr : ∀ᶠ ε : ℝ in 𝓝[≠] 0,
      reducedBorder c g (ε,ε*τ) / ε^(n+1) =
        plusCoefficient (confluentMatrix c (ε,p ε,τ)) (n+1) := by
    have hne : ∀ᶠ ε : ℝ in 𝓝[≠] 0, ε ≠ 0 := self_mem_nhdsWithin
    filter_upwards [hne, (eventually_distant_guards c).filter_mono nhdsWithin_le_nhds,
      huz.filter_mono nhdsWithin_le_nhds,
      (hT.eventually hgraph).filter_mono nhdsWithin_le_nhds] with ε hne hg hsolve hgr
    have H (j : ℕ) :
        plusCoefficient (actualBorderMatrix c (tail ε,(ε,ε*τ))) j =
          ε^j * plusCoefficient (confluentMatrix c (ε,p ε,τ)) j := by
      rw [rayBorder_matrix_exact c (d ε) (rayOldWeights_first c hc0 _) ε τ hne hg]
      exact splitChart_physical_coefficient c (p ε) hc ε τ hne hg j
    have h0 : actualBorderEq c (tail ε,(ε,ε*τ)) = 0 := by
      funext j
      have h := congrFun hsolve j
      change plusCoefficient (confluentMatrix c (ε,p ε,τ)) (j.val+1) = 0 at h
      rw [actualBorderEq,H,h,mul_zero,Pi.zero_apply]
    have htail : tail ε = g (ε,ε*τ) := hgr.mp h0
    rw [reducedBorder,← htail,H, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hne)]
  exact ⟨a,haz,(hA.mono_left nhdsWithin_le_nhds).congr' (herr.mono (fun _ h => h.symm))⟩

#print axioms IE28.actual_reduced_ray_limit

end
end IE28
