import ParityB5Margin

noncomputable section
namespace MAIS.CoinLine.ParityChart.B5
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace Classical
open MAIS.CoinLine MAIS.CoinLine.Mixed MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original
open MAIS.CoinLine.ParityChart MAIS.CoinLine.Parity.History
set_option maxRecDepth 12000
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1200000

variable {b : OrthonormalBasis (Fin 3) ℝ E3} {η ζ₀ δ : ℝ} {K : Set Plane} {n : ℕ}

theorem perturbStarts_at_zero (hδ : 0 < δ) (hK : IsCompact K) (x : Plane)
    (w : Fin n → OpenMasks b) (h : (0,x) ∈ perturbStarts η ζ₀ δ b K w) :
    w ∈ pointWords (boxMap η ζ₀ b K hK) (guards η ζ₀ b) n (0,0,x) := by
  obtain ⟨q,z,hq,hx,hu⟩ := h
  have hq' : (q:ℝ)=ζ₀ := sub_eq_zero.mp (abs_nonpos_iff.mp hq)
  have hx' : (z 0 : Plane)=x := dist_eq_zero.mp (le_antisymm hx dist_nonneg)
  let st (i : Fin (n+1)) : History.Row := (0,0,z i)
  refine mem_filter.mpr ⟨mem_univ _,⟨st,⟨fun i => ?_,fun i => ?_⟩,?_⟩⟩
  · exact ⟨⟨le_rfl,zero_le_one⟩,rfl,(z i).2⟩
  · obtain ⟨hR,hT,hs,hG⟩ := hu i
    change δ ≤ radius η (q:ℝ) b (openChoice (w i)) 1 (z i.castSucc) at hR
    change δ ≤ secondDen δ η b (w i) ((q:ℝ),z i.castSucc) at hT
    change dist (z i.succ : Plane) (safePair δ η b (w i) ((q:ℝ),z i.castSucc)) ≤ 0 at hs
    rw [hq'] at hR hT hs
    refine ⟨⟨rfl,?_,hδ.trans_le hR,?_⟩,?_⟩
    · intro j hj
      have hv := hG j hj
      simp only [badness] at hv
      exact ⟨fun hm => by simpa [hm] using hv,fun hm => by simpa [hm] using hv⟩
    · rw [secondDen,safeHalf_eq hR] at hT
      exact hδ.trans_le hT
    · rw [safePair_eq hR hT] at hs
      simp only [History.image,st,boxMap,add_zero]
      rw [dist_eq_zero.mp (le_antisymm hs dist_nonneg)]
  · simp only [st,hx']

theorem perturbation_at_center (hδ : 0<δ) (hK : IsCompact K) (x : Plane) :
    ∀ᶠ e : ℝ in 𝓝 (0:ℝ),
      perturbedWords η ζ₀ δ b K n (e,x) ⊆
        pointWords (boxMap η ζ₀ b K hK) (guards η ζ₀ b) n (0,0,x) := by
  let S := perturbStarts η ζ₀ δ b K (n:=n)
  have hcl : ∀ w, IsClosed (S w) := fun w => perturbStarts_closed hδ hK w
  obtain ⟨U,hU,V,hV,h⟩ := stable_word_subset S hcl (0:ℝ) x
  have hx := mem_of_mem_nhds hV
  filter_upwards [hU] with e he w hw
  exact perturbStarts_at_zero hδ hK x w (h w ⟨e,he,x,hx,(mem_filter.mp hw).2⟩)

theorem perturbation_for_common_box [Nonempty (OpenMasks b)] (hδ : 0<δ) (hK : IsCompact K) {M : ℝ}
    (hM : maxWords (boxMap η ζ₀ b K hK) (guards η ζ₀ b) n ≤ M) :
    ∃ e : ℝ, 0<e ∧ e<1 ∧ ∀ x ∈ K, ((perturbedWords η ζ₀ δ b K n (e,x)).card : ℝ) ≤ M := by
  let S := perturbStarts η ζ₀ δ b K (n:=n)
  have hcl : ∀ w, IsClosed (S w) := fun w => perturbStarts_closed hδ hK w
  have hp : ∀ᶠ e : ℝ in 𝓝 0, ∀ x ∈ K, ((perturbedWords η ζ₀ δ b K n (e,x)).card : ℝ) ≤ M := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    obtain ⟨U,hU,V,hV,h⟩ := stable_word_subset S hcl (0:ℝ) x
    have hv : U ×ˢ V ∈ 𝓝 ((0:ℝ),x) := by
      rw [nhds_prod_eq]
      exact prod_mem_prod hU hV
    filter_upwards [hv] with ex hex
    apply le_trans _ (hM)
    apply le_trans _ (le_csSup (words_bdd n) ⟨(0,0,x),rfl⟩)
    exact Nat.cast_le.mpr (Finset.card_le_card fun w hw =>
      perturbStarts_at_zero hδ hK x w (h w ⟨ex.1,hex.1,ex.2,hex.2,(mem_filter.mp hw).2⟩))
  obtain ⟨e,he,hE⟩ := ((show ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), e ∈ Set.Ioo 0 1 from
    Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)).and (hp.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨e,he.1,he.2,hE⟩

/-- Real perturbations whose paired maps are uniformly within e of
the exact B.1 pair on surviving states and whose guards only admit
an e-violation of a limiting signed gate obey the common-box bound.
On this set the clamped extension agrees with the true denominators. -/
theorem word_in_perturbed {e ζ : ℝ} {x : Plane} (he : e<1) (hζ : |ζ-ζ₀|≤e)
    (w : Fin n → OpenMasks b) (y : Fin (n+1) → Plane) (hy : ∀ i, y i∈K)
    (hstart : dist (y 0) x≤e)
    (hP : ∀ i : Fin n,
      δ ≤ radius η ζ b (openChoice (w i)) 1 (y i.castSucc) ∧
      δ ≤ radius η ζ b Length827Bridge.full (-1) (half η ζ b (openChoice (w i)) 1 (y i.castSucc)) ∧
      dist (y i.succ) (next η ζ b (w i) (y i.castSucc))≤e ∧
      ∀ j : Site, H j=0 → badness b (w i) j (y i.castSucc)≤e) :
    w ∈ perturbedWords η ζ₀ δ b K n (e,x) := by
  have hlo := (abs_le.mp hζ).1
  have hhi := (abs_le.mp hζ).2
  let q : Qbox ζ₀ := ⟨ζ,⟨by linarith,by linarith⟩⟩
  let z (i : Fin (n+1)) : K := ⟨y i,hy i⟩
  refine mem_filter.mpr ⟨mem_univ _,q,z,hζ,hstart,fun i => ?_⟩
  obtain ⟨ha,hb,hc,hd⟩ := hP i
  have hs : δ ≤ secondDen δ η b (w i) (ζ,y i.castSucc) := by
    rw [secondDen,safeHalf_eq ha]
    exact hb
  have hF : dist (z i.succ : Plane) (safePair δ η b (w i) (q,z i.castSucc)) ≤ e := by
    change dist (y i.succ) (safePair δ η b (w i) (ζ,y i.castSucc)) ≤ e
    rw [safePair_eq ha hs]
    exact hc
  exact ⟨ha,hs,hF,hd⟩

/-- Finish B.5's local-uniformity paragraph: one sufficiently large
fixed word length, a simultaneous small common-box radius,
curvature displacement and perturbation for all centers in K.
Any moving model in the stated denominator/graph topology is included. -/
theorem common_box_count (hη : 0<η) (ht : Transcendental ℚ η) (hb : b 0=unitAxis)
    (hδ : 0<δ) (hK : IsCompact K) {E : ℝ} (hE : 1<E) (N : ℕ) :
    ∃ n ≥ N, ∃ e : ℝ, 0<e ∧ e<1 ∧
      ∀ x ∈ K, ((perturbedWords η ζ₀ δ b K n (e,x)).card : ℝ) ≤ E^n := by
  letI : Nonempty (OpenMasks b) := ⟨(arbitrary_gate_open_mask hb 0).choose⟩
  letI : Nonempty Site := ⟨(⟨0,by decide⟩,⟨0,by decide⟩)⟩
  have htr := actualT_transcendental ht
  have hh := eventual_exponential (D:=boxMap η ζ₀ b K hK) hE
    (all_loop hη htr hb) (all_cut hη htr hb)
    (fun u a a' ha ha' hn => relaxed_cut u a a' ha.2.1 ha'.2.1 hn) (fun n => axes (n:=n))
  obtain ⟨j,hj,hn⟩ := ((eventually_ge_atTop N).and hh).exists
  refine ⟨j,hj,perturbation_for_common_box hδ hK ?_⟩
  exact csSup_le (Set.range_nonempty _) (fun _ ⟨u,hu⟩ => hu ▸ hn u)

#print axioms perturbStarts_closed
#print axioms perturbStarts_at_zero
#print axioms perturbation_at_center
#print axioms perturbation_for_common_box
#print axioms word_in_perturbed
#print axioms common_box_count

end MAIS.CoinLine.ParityChart.B5
