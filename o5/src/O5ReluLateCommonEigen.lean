module

public import O5ReluLateLipschitz

@[expose] public section

/-! The extracted physical direction is an eigenvector on every eventual
occupied gate face, in the exact almost-everywhere sense needed by the
physical induction. No single-face residence assumption. -/
open Filter MeasureTheory Set Finset InnerProductSpace
open scoped Topology NNReal
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFaceOperator MAIS.SelectionUniformFace
open MAIS.O5Exponential
namespace MAIS.O5ExponentialAngular
noncomputable section

private theorem eventually_limit_in_selected_closed_family {E F : Type*} [TopologicalSpace E]
    [Fintype F] (C : F → Set E) (hc : ∀ j, IsClosed (C j))
    (f : ℝ → F) (z : ℝ → E) {w : E} (hz : Tendsto z atTop (𝓝 w))
    (hmem : ∀ᶠ t in atTop, z t ∈ C (f t)) :
    ∀ᶠ t in atTop, w ∈ C (f t) := by
  classical
  have hj (j : F) : ∀ᶠ t in atTop, z t ∈ C j → w ∈ C j := by
    by_cases h : w ∈ C j
    · exact .of_forall (fun _ _ => h)
    · have hN : (C j)ᶜ ∈ 𝓝 w := (hc j).isOpen_compl.mem_nhds h
      filter_upwards [hz.eventually hN] with t ht htz
      exact (ht htz).elim
  filter_upwards [hmem,(Filter.eventually_all_finite Set.finite_univ).2 (fun j _ => hj j)]
    with t ht ht'
  exact ht' (f t) (Set.mem_univ _) ht

variable {I G : Type} [Group G] [Fintype G] [Fintype I]

set_option maxHeartbeats 1300000 in
theorem actual_late_face_common_eigen
    (rate nu T : ℝ) (s : GateStatus I G) (f : ℝ → FaceIndex I G)
    (z e : ℝ → ParameterSpace I G) (w : ParameterSpace I G)
    (hz : Tendsto z atTop (𝓝 w)) (he : Tendsto e atTop (𝓝 0))
    (hmem : ∀ t ≥ T, z t ∈ PhysicalClosedFace s (f t))
    (hLip : ∀ a b, T ≤ a → a ≤ b → ∃ L : ℝ≥0, LipschitzOnWith L z (Icc a b))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt z
      (physicalAmbientGenerator rate (f t) (z t)-nu • z t+e t) t) :
    ∃ S ≥ T, (∀ t ≥ S, w ∈ PhysicalClosedFace s (f t)) ∧
      (∀ᵐ t : ℝ, S < t → physicalAmbientGenerator rate (f t) w = nu • w) := by
  classical
  let A := physicalAmbientGenerator (I := I) (G := G) rate
  let B (i : FaceIndex I G) : ParameterSpace I G →L[ℝ] ParameterSpace I G :=
    A i-nu • ContinuousLinearMap.id ℝ _
  let C : ℝ := ∑ i : FaceIndex I G, ‖B i‖
  have hC : 0 ≤ C := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hB (i : FaceIndex I G) : ‖B i‖ ≤ C :=
    Finset.single_le_sum (f := fun i => ‖B i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have hVel : ∀ᵐ t : ℝ, T < t → HasDerivAt z (B (f t) (z t)+e t) t :=
    hvel.mono (fun _ ht htT => ht htT)
  have hwFaces : ∀ᶠ t in atTop, w ∈ PhysicalClosedFace s (f t) :=
    eventually_limit_in_selected_closed_family (PhysicalClosedFace s) (physicalClosedFace_isClosed s)
      f z hz ((eventually_ge_atTop T).mono hmem)
  have hZB : ∀ᶠ t in atTop, ‖z t‖ < ‖w‖+1 := hz.norm.eventually_lt_const (by linarith)
  have hEB : ∀ᶠ t in atTop, ‖e t‖ < 1 := by
    simpa only [norm_zero] using he.norm.eventually_lt_const (by simp : ‖(0:ParameterSpace I G)‖<1)
  obtain ⟨U,hU⟩ := eventually_atTop.mp (hwFaces.and (hZB.and hEB))
  let V := max T U
  have hTV : T ≤ V := le_max_left _ _
  have hUV : U ≤ V := le_max_right _ _
  have hlate (t : ℝ) (ht : V ≤ t) : w ∈ PhysicalClosedFace s (f t) :=
    (hU t (hUV.trans ht)).1
  let M := C*(‖w‖+1)+1
  have hM : 0 ≤ M := by positivity
  have hvelB : ∀ᵐ t : ℝ, V < t →
      HasDerivAt z (B (f t) (z t)+e t) t ∧ ‖B (f t) (z t)+e t‖ ≤ M := by
    filter_upwards [hVel] with t ht hVt
    obtain ⟨_,hN,hE⟩ := hU t (hUV.trans hVt.le)
    refine ⟨ht (hTV.trans_lt hVt),?_⟩
    exact (norm_add_le _ _).trans (add_le_add
      (((B (f t)).le_opNorm (z t)).trans (mul_le_mul (hB _) hN.le (norm_nonneg _) hC)) hE.le)
  have hZLip := lipschitz_tail_of_ae_speed hM (fun a b ha hab => hLip a b (hTV.trans ha) hab) hvelB
  let c (t : ℝ) := max V t
  let g (t : ℝ) := z (c t)-w
  let fc (t : ℝ) := f (c t)
  let b (i : FaceIndex I G) := B i w
  let q := fun t => anchoredPotential rate nu s w (g t)
  have hc : LipschitzWith 1 c := LipschitzWith.id.const_max V
  have hg : LipschitzWith ⟨M,hM⟩ g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have H := hc.dist_le_mul x y
    rw [NNReal.coe_one,one_mul] at H
    change dist (z (c x)-w) (z (c y)-w) ≤ _
    rw [dist_sub_right]
    exact (hZLip.dist_le_mul _ (le_max_left V x) _ (le_max_left V y)).trans
      (mul_le_mul_of_nonneg_left H hM)
  have hq : Continuous q := (anchoredPotential_continuous rate nu s w).comp hg.continuous
  have hval (t : ℝ) : q t = inner ℝ (b (fc t)) (g t) := by
    exact anchoredPotential_linear_on_common_face rate nu s (fc t) w (z (c t))
      (hlate _ (le_max_left _ _)) (hmem _ (hTV.trans (le_max_left _ _)))
  let L : ℝ≥0 := Finset.univ.sup (fun i : FaceIndex I G => ‖innerSL ℝ (b i)‖₊)
  have hLf (i : FaceIndex I G) : LipschitzWith (L*⟨M,hM⟩) (fun t => inner ℝ (b i) (g t)) := by
    have hd : ‖innerSL ℝ (b i)‖₊ ≤ L :=
      Finset.le_sup (f := fun i => ‖innerSL ℝ (b i)‖₊) (Finset.mem_univ i)
    exact (((innerSL ℝ (b i)).lipschitz).comp hg).weaken (mul_le_mul_of_nonneg_right hd (show (0 : ℝ≥0) ≤ ⟨M,hM⟩ from zero_le))
  have hqLip := MAIS.SelectionRelativeFlow.lipschitz_finite_selection fc
    (fun i t => inner ℝ (b i) (g t)) q hq hval hLf
  have zg : Tendsto g atTop (𝓝 0) := by
    have h₀ : Tendsto (fun t => z t-w) atTop (𝓝 0) := by
      simpa only [sub_self] using hz.sub_const w
    apply h₀.congr'
    filter_upwards [eventually_ge_atTop V] with t ht
    simp [g,c,max_eq_right ht]
  let e₁ (t : ℝ) := B (f t) (g t)+e t
  have he₁ : Tendsto e₁ atTop (𝓝 0) := by
    have hBz : Tendsto (fun t => B (f t) (g t)) atTop (𝓝 0) := by
      apply squeeze_zero_norm' (.of_forall (fun t => ((B (f t)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))))
      simpa only [norm_zero,mul_zero] using zg.norm.const_mul C
    simpa only [e₁,zero_add] using hBz.add he
  have hclamp (t : ℝ) (ht : V < t) : g =ᶠ[𝓝 t] fun x => z x-w := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    simp [g,c,max_eq_right (Set.mem_Ioi.mp hx).le]
  have hgd : ∀ᵐ t : ℝ, DifferentiableAt ℝ g t := by
    have hne : ∀ᵐ t : ℝ, t ≠ V := by simp [ae_iff]
    filter_upwards [hVel,hne] with t ht hn
    rcases lt_or_gt_of_ne hn with hl | hr
    · have heq : g =ᶠ[𝓝 t] fun _ => z V-w := by
        filter_upwards [Iio_mem_nhds hl] with u hu
        simp [g,c,max_eq_left (Set.mem_Iio.mp hu).le]
      exact ((hasDerivAt_const t (z V-w)).congr_of_eventuallyEq heq).differentiableAt
    · exact (((ht (hTV.trans_lt hr)).sub_const w).congr_of_eventuallyEq (hclamp t hr)).differentiableAt
  have hgv : ∀ᵐ t : ℝ, V+1 ≤ t → HasDerivAt g (b (fc t)+e₁ t) t := by
    filter_upwards [hVel] with t ht htV
    have hlt : V < t := by linarith only [htV]
    have hD := ((ht (hTV.trans_lt hlt)).sub_const w).congr_of_eventuallyEq (hclamp t hlt)
    refine hD.congr_deriv ?_
    have hz' : z t = w+g t := by
      simp only [g,c,max_eq_right hlt.le]
      abel
    have hf : fc t = f t := by simp [fc,c,max_eq_right hlt.le]
    rw [hf]
    change B (f t) (z t)+e t = B (f t) w+(B (f t) (g t)+e t)
    nth_rw 1 [hz']
    rw [map_add,add_assoc]
  obtain ⟨S,hSV,_,hflat⟩ := MAIS.SelectionRelativeFlow.ae_eventually_flat_of_piecewise_linear_flow
    fc b g e₁ q (V+1) hqLip hval zg he₁ hgd hgv
  have hVS : V ≤ S := by linarith only [hSV]
  refine ⟨S,hTV.trans hVS,fun t ht => hlate t (hVS.trans ht),?_⟩
  filter_upwards [hflat] with t ht htS
  have hvt := hVS.trans htS.le
  have hw := ht htS
  change B (f (max V t)) w = 0 at hw
  rw [max_eq_right hvt] at hw
  exact sub_eq_zero.mp hw

#print axioms actual_late_face_common_eigen
end
end MAIS.O5ExponentialAngular
