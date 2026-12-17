module

public import TaylorRemainder

@[expose] public section

/-! Signed positive-coefficient certificate interface: only m+1 genuine
finite-matrix anchors are needed for the actual residual's quadrant bound.
Positivity is absolute, so the alternating global sign is immaterial. -/
open Filter Topology Polynomial
open scoped BigOperators ContDiff

namespace IE28
noncomputable section

def homogeneousQuotient {r : ℕ} (a : Fin (r+1) → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ i, a i * (p.1^(r-i.val) * p.2^i.val)

def quotientPolynomial {r : ℕ} (a : Fin (r+1) → ℝ) : ℝ[X] :=
  ∑ i, monomial i.val (a i)

theorem quotientPolynomial_degree {r : ℕ} (a : Fin (r+1) → ℝ) :
    ((X-1)*quotientPolynomial a).natDegree ≤ r+1 := by
  have H : (quotientPolynomial a).natDegree ≤ r := by
    unfold quotientPolynomial
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ i.isLt)
  have hX : (X-1 : ℝ[X]).natDegree ≤ 1 := by
    exact (natDegree_sub_le _ _).trans (by simp)
  exact (natDegree_mul_le).trans (by omega)

theorem quotientPolynomial_ray {r : ℕ} (a : Fin (r+1) → ℝ) (τ : ℝ) :
    ((X-1)*quotientPolynomial a).eval τ = (τ-1)*homogeneousQuotient a (1,τ) := by
  simp [quotientPolynomial,homogeneousQuotient,Polynomial.eval_finsetSum]

theorem homogeneousQuotient_continuous {r : ℕ} (a : Fin (r+1) → ℝ) :
    Continuous (homogeneousQuotient a) := by
  unfold homogeneousQuotient
  fun_prop

theorem homogeneousQuotient_scale {r : ℕ} (a : Fin (r+1) → ℝ) (s : ℝ) (p : ℝ × ℝ) :
    homogeneousQuotient a (s • p) = s^r * homogeneousQuotient a p := by
  rcases p with ⟨x,y⟩
  unfold homogeneousQuotient
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Prod.smul_mk,smul_eq_mul,mul_pow]
  have h : r-i.val+i.val = r := Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)
  calc
    a i * (s^(r-i.val)*x^(r-i.val)*(s^i.val*y^i.val)) =
      s^(r-i.val+i.val) * (a i * (x^(r-i.val)*y^i.val)) := by rw [pow_add]; ring
    _ = _ := by rw [h]

theorem actual_leading_term_of_samples {n : ℕ} (c : Fin (n+1) → ℝ)
    (hc : Function.Injective c) (hc0 : c 0 = 0)
    (g : ℝ × ℝ → Fin n → ℝ)
    (hgraph : ∀ᶠ z in 𝓝 ((1 : Fin n → ℝ),(0,0)),
      actualBorderEq c z = 0 ↔ z.1 = g z.2)
    (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ)
    (hTaylor : HasFPowerSeriesAt (reducedBorder c g) p 0)
    (a : Fin (n+1) → ℝ) (s : ℝ)
    (hcE : ∀ j : Fin (n+2), ∃ w : Fin n → ℝ,
      (∀ l : Fin n, plusCoefficient (confluentOrdered (Fin.cons 1 w) j.val) (l.val+1) = 0) ∧
      plusCoefficient (confluentMatrix c (0, Fin.cons 1 w, j.val)) (n+1) =
        s * (((X-1)*quotientPolynomial a).eval (j.val : ℝ))) :
    (∀ k < n+1, ∀ v, p k (fun _ => v) = 0) ∧
    ∀ v, p (n+1) (fun _ => v) = (v.2-v.1) * (s * homogeneousQuotient a v) := by
  obtain ⟨hZ,hRay⟩ := actual_residual_taylor_rays c hc hc0 g hgraph p hTaylor
  have hEq : rayPolynomial (p (n+1)) = C s * ((X-1)*quotientPolynomial a) := by
    apply ray_polynomial_samples_unique _ _ (rayPolynomial_degree _) 
      ((natDegree_mul_le).trans (by simpa using quotientPolynomial_degree a))
    intro j
    obtain ⟨u,hU,hu⟩ := hRay j.val
    obtain ⟨w,hW,hw⟩ := hcE j
    have huniq (u : Fin n → ℝ)
        (h : ∀ l : Fin n, plusCoefficient (confluentOrdered (Fin.cons 1 u) j.val) (l.val+1) = 0) :
        Fin.cons 1 u = (Classical.choose (confluent_full_solution n j.val)) := by
      apply (Classical.choose_spec (confluent_full_solution n j.val)).2
      constructor
      · rfl
      · intro i hi
        revert hi
        refine Fin.cases (by simp) (fun k _ => ?_) i
        exact h k
    rw [hu, ← (huniq w hW).trans (huniq u hU).symm, hw]
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
  refine ⟨hZ,fun v => congrFun (?_ : (fun v => p (n+1) (fun _ => v)) =
      fun v => (v.2-v.1)*(s*homogeneousQuotient a v)) v⟩
  apply diagonal_lift_of_dense (n+1)
  · exact (p (n+1)).cont.comp (continuous_pi fun _ => continuous_id)
  · exact (continuous_snd.sub continuous_fst).mul (continuous_const.mul (homogeneousQuotient_continuous a))
  · intro t v
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
      (p (n+1)).map_smul_univ (fun _ : Fin (n+1) => t) (fun _ : Fin (n+1) => v)
  · intro t v
    rw [homogeneousQuotient_scale]
    rcases v with ⟨x,y⟩
    simp only [Prod.smul_mk,smul_eq_mul,pow_succ]
    ring
  · intro τ
    rw [← rayPolynomial_eval,hEq,Polynomial.eval_mul,Polynomial.eval_C,quotientPolynomial_ray]
    ring

theorem homogeneousQuotient_lower {r : ℕ} (hr : 0 < r) (a : Fin (r+1) → ℝ)
    (ha : ∀ i, 0 ≤ a i) {c : ℝ} (h0 : c ≤ a 0) (h1 : c ≤ a (Fin.last r))
    {v : ℝ × ℝ} (he : 0 ≤ v.1) (hb : 0 ≤ v.2) :
    c*(v.1^r+v.2^r) ≤ homogeneousQuotient a v := by
  classical
  let T : Finset (Fin (r+1)) := {0, Fin.last r}
  have hn : (0 : Fin (r+1)) ≠ Fin.last r := by
    intro h
    exact (Nat.ne_of_gt hr) (congrArg Fin.val h).symm
  let f := fun i : Fin (r+1) => a i * (v.1^(r-i.val)*v.2^i.val)
  have H : ∑ i ∈ T, f i ≤ ∑ i, f i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
    (fun i _ _ => mul_nonneg (ha i) (mul_nonneg (pow_nonneg he _) (pow_nonneg hb _)))
  rw [show ∑ i ∈ T, f i = a 0*v.1^r+a (Fin.last r)*v.2^r by
    simp [T,hn,f]] at H
  rw [mul_add]
  exact (add_le_add (mul_le_mul_of_nonneg_right h0 (pow_nonneg he _))
    (mul_le_mul_of_nonneg_right h1 (pow_nonneg hb _))).trans H

theorem actual_quadrant_from_anchors {n : ℕ} (hn : 0 < n) (c : Fin (n+1) → ℝ)
    (hc : Function.Injective c) (hc0 : c 0 = 0)
    (g : ℝ × ℝ → Fin n → ℝ) (h0 : g (0,0) = 1) (hg : ContDiffAt ℝ ω g (0,0))
    (hgraph : ∀ᶠ z in 𝓝 ((1 : Fin n → ℝ),(0,0)),
      actualBorderEq c z = 0 ↔ z.1 = g z.2)
    (a : Fin (n+1) → ℝ) (s : ℝ) (hs : s ≠ 0)
    (ha : ∀ i, 0 ≤ a i) (ha0 : 0 < a 0) (ha1 : 0 < a (Fin.last n))
    (hcE : ∀ j : Fin (n+2), ∃ w : Fin n → ℝ,
      (∀ l : Fin n, plusCoefficient (confluentOrdered (Fin.cons 1 w) j.val) (l.val+1) = 0) ∧
      plusCoefficient (confluentMatrix c (0, Fin.cons 1 w, j.val)) (n+1) =
        s * (((X-1)*quotientPolynomial a).eval (j.val : ℝ))) :
    ∀ᶠ v : ℝ × ℝ in 𝓝 (0,0), 0 < v.1 → 0 < v.2 →
      reducedBorder c g v = 0 → v.2 = v.1 := by
  obtain ⟨p,hp⟩ := actual_residual_analytic c g h0 hg
  obtain ⟨hZ,hL⟩ := actual_leading_term_of_samples c hc hc0 g hgraph p hp a s hcE
  obtain ⟨C,hC,hD⟩ := raw_second_coordinate_bound hp (n+1) hZ
  obtain ⟨d₁,hd₁,hD'⟩ := Metric.eventually_nhds_iff.mp hD
  obtain ⟨d₂,hd₂,hF'⟩ := Metric.mem_nhdsWithin_iff.mp (constant_branch_in_far_graph c hc g hgraph)
  let δ := min d₁ d₂
  let κ := min (a 0) (a (Fin.last n))
  have hκ : 0 < κ := lt_min ha0 ha1
  let E : ℝ × ℝ → ℝ := fun v => reducedBorder c g v - p (n+1) (fun _ => v)
  let P : ℝ × ℝ → ℝ := fun v => s * homogeneousQuotient a v
  refine eventual_quadrant_root_from_raw (r := n) _ P E hC (mul_pos (abs_pos.mpr hs) hκ)
    (lt_min hd₁ hd₂) ?_ ?_ ?_ ?_
  · intro v _ _ _
    dsimp only [E]
    rw [hL]
    simp only [P]
    ring
  · intro x hx hxδ
    exact (hF' (show x ∈ Metric.ball 0 d₂ ∩ Set.Ioi 0 from ⟨by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hx]
      exact hxδ.trans_le (min_le_right _ _),hx⟩)).2
  · intro v he hb _
    have H := homogeneousQuotient_lower hn a ha (min_le_left _ _) (min_le_right _ _) he.le hb
    have hN : 0 ≤ homogeneousQuotient a v := (mul_nonneg hκ.le
      (add_nonneg (pow_nonneg he.le _) (pow_nonneg hb _))).trans H
    dsimp only [P]
    rw [abs_mul,abs_of_nonneg hN,mul_assoc]
    exact mul_le_mul_of_nonneg_left H (abs_nonneg _)
  · intro x y hx hy hxy
    have H : ‖((x,y) : ℝ × ℝ)‖ = max x y := by
      simp [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg hx.le,abs_of_nonneg hy]
    have hd := hD' (y := (x,y)) (by
      rw [dist_eq_norm,show ((0,0) : ℝ × ℝ) = 0 from rfl,sub_zero,H]
      exact hxy.trans_le (min_le_left _ _))
    simpa only [E,H] using hd

#print axioms IE28.actual_quadrant_from_anchors
#print axioms IE28.actual_leading_term_of_samples
#print axioms IE28.homogeneousQuotient_lower

end
end IE28
