module

public import StructureCompetition.CubicTransition.FixedLaw

/-!
# Uniform value estimates on bounded scaled gaps

The compactness argument permits sampling the profile at any point of
the edge. Degenerate fixed-height edges are handled directly at the
walls, independently of the positive-length sequential criterion.
-/

@[expose] public section

namespace StructureCompetition.CubicTransition

open Set Filter Topology Spacing CubicMenus

variable {d k : ℕ → ℕ} {t ζ B ε x : ℝ} {s : Role} {N : ℕ}

/-- A continuous limiting cost and the sequential criterion give
uniform approximation in value, prior to any threshold comparison. -/
theorem edge_limit_uniform {P : Problem} {L : ℝ → ℝ → ℝ}
    (hf : Fine P) (hl : SequentialLaw P L)
    (hc : ContinuousOn (Function.uncurry L) (Ici (0:ℝ) ×ˢ Icc (0:ℝ) 1))
    (B : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ s x y, P.Edge N s x y → x < y → (P.k N:ℝ)*(y-x) ≤ B →
      ∀ z ∈ Icc x y, |P.cost N s x y - L ((P.k N:ℝ)*(y-x)) z| < ε := by
  apply eventually_all.mpr
  intro s
  by_contra hbad
  obtain ⟨φ,hφ,hfail⟩ := bad_subsequence hbad
  have hex (i : ℕ) : ∃ x y z : ℝ, P.Edge (φ i) s x y ∧ x < y ∧
      (P.k (φ i):ℝ)*(y-x) ≤ B ∧ z ∈ Icc x y ∧
      ε ≤ |P.cost (φ i) s x y - L ((P.k (φ i):ℝ)*(y-x)) z| := by
    by_contra hn
    apply hfail i
    intro x y he hxy hb z hz
    exact lt_of_not_ge fun h => hn ⟨x,y,z,he,hxy,hb,hz,h⟩
  choose x y z he hxy hb hz hbad' using hex
  let G := fun i => (P.k (φ i):ℝ)*(y i-x i)
  have hmem i : (G i, x i) ∈ Icc (0:ℝ) B ×ˢ Icc (0:ℝ) 1 := by
    obtain ⟨ha,hb',hc'⟩ := P.edge_bounds _ (he i)
    exact ⟨⟨mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hb'),hb i⟩,ha,hb'.trans hc'⟩
  obtain ⟨⟨v,u⟩,⟨hv,hu⟩,ψ,hψ,hlim⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq (x := fun i => (G i, x i)) hmem
  have hG : Tendsto (G ∘ ψ) atTop (𝓝 v) := hlim.fst_nhds
  have hx : Tendsto (x ∘ ψ) atTop (𝓝 u) := hlim.snd_nhds
  have hk := hf.real_grow.comp (hφ.comp hψ).tendsto_atTop
  have hz' := sample_tendsto (y := y ∘ ψ) (z := z ∘ ψ) hk hx hG (fun i => hz (ψ i))
  have hL : Tendsto (fun i => L (G (ψ i)) (z (ψ i))) atTop (𝓝 (L v u)) := by
    refine (hc (v,u) ⟨hv.1,hu⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hG.prodMk_nhds hz', Eventually.of_forall fun i => ?_⟩)
    obtain ⟨ha,_,hc'⟩ := P.edge_bounds _ (he (ψ i))
    exact ⟨(hmem (ψ i)).1.1,Icc_subset_Icc ha hc' (hz (ψ i))⟩
  have hcost := hl s (φ ∘ ψ) (hφ.comp hψ) (x ∘ ψ) (y ∘ ψ)
    (fun i => ⟨he (ψ i),hxy (ψ i)⟩) u v hx hG
  have hdiff := (hcost.sub hL).abs
  rw [sub_self,abs_zero] at hdiff
  obtain ⟨i,hi⟩ := (hdiff.eventually_lt_const hε).exists
  exact hi.not_ge (hbad' (ψ i))

lemma fixed_cost_degenerate (ht : 1 ≤ t) (hζ : 0 ≤ ζ) (hd : 0 < d N)
    (he : (fixedProblem d k t ζ).Edge N s x x) :
    (fixedProblem d k t ζ).cost N s x x = 0 := by
  have hb := fixedHeight_nonneg t hζ (d N)
  have hp : 0 < (d N:ℝ) := by positivity
  obtain ⟨M, hM, i, hi, rfl, hx, hy⟩ := he
  have hr : 1 ≤ M.r := hM.1
  have hidx : ((index (d N) x).val:ℝ)/d N = x := by
    apply ratio_index hd
    rw [← hx]
    exact hM.2.2 _ (by omega)
  have hzero : edgeValue (fixedHeight t ζ (d N)) t (role M.r i)
      (index (d N) x) (index (d N) x) = 0 := by
    rcases Nat.eq_zero_or_pos i with rfl|hi'
    · have hx0 : x = 0 := hx.symm.trans M.left
      have h0 : (index (d N) x).val = 0 := by
        exact_mod_cast (div_eq_zero_iff.mp (hidx.trans hx0)).resolve_right hp.ne'
      have hmir : mirror (index (d N) x) = Fin.last (d N) := by
        apply Fin.ext
        simp [mirror,h0]
      simp only [edgeValue,role,decide_true,ite_true,hmir]
      exact endValue_full ht hb hd
    have hir : i = M.r := by
      rcases hi.eq_or_lt with h|h
      · exact h
      exact ((M.strict i hi' h).ne (hx.trans hy.symm)).elim
    have hx1 : x = 1 := by rw [← hy, hir, M.right]
    have hind : index (d N) x = Fin.last (d N) := by
      apply Fin.ext
      exact_mod_cast (div_eq_one_iff_eq hp.ne').mp (hidx.trans hx1)
    simp [edgeValue, role, hir, (show M.r ≠ 0 by omega), hind, endValue_full ht hb hd]
  change (k N:ℝ) * edgeValue (fixedHeight t ζ (d N)) t (role M.r i)
    (index (d N) x) (index (d N) x) ^ t = 0
  rw [hzero,Real.zero_rpow (by linarith : t ≠ 0),mul_zero]

/-- Uniform bounded-gap law for the actual fixed-fold problem. This
includes zero-length outer gaps and both spectral endpoint limits. -/
theorem fixed_uniform_edge_law (ht : 1 ≤ t) (hζ : ζ ∈ Ico (0:ℝ) 1)
    (hd : ∀ᶠ N in atTop, 0 < d N) (hk : Tendsto k atTop atTop)
    (hkd : Tendsto (fun N => (k N:ℝ)/d N) atTop (𝓝 0)) (B : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ s x y, (fixedProblem d k t ζ).Edge N s x y → (k N:ℝ)*(y-x) ≤ B →
      ∀ z ∈ Icc x y, |(fixedProblem d k t ζ).cost N s x y - (k N:ℝ)*(y-x)*fixedH t ζ z| < ε := by
  have hc : ContinuousOn (Function.uncurry (fun G x => G * fixedH t ζ x))
      (Ici (0:ℝ) ×ˢ Icc (0:ℝ) 1) :=
    continuousOn_fst.mul ((fixedH_positive ht hζ).cont.comp continuousOn_snd (fun _ h => h.2))
  have h := edge_limit_uniform (fixed_edge_fine t ζ hd hk hkd)
    (fixed_sequential_law ht hζ hd hk hkd) hc B hε
  filter_upwards [hd,h] with N hn hN s x y he hB z hz
  rcases hz.1.trans hz.2 |>.eq_or_lt with rfl|hxy
  · rw [fixed_cost_degenerate ht hζ.1 hn he,sub_self,mul_zero,zero_mul,sub_zero,abs_zero]
    exact hε
  exact hN s x y he hxy hB z hz

end StructureCompetition.CubicTransition
