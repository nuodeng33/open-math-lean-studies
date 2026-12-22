module

public import StructureCompetition.MatrixPolynomial.CoefficientBands

@[expose] public section

open scoped Topology Matrix.Norms.L2Operator
open Filter

namespace StructureCompetition.MatrixPolynomial


open Polynomial

variable {D r : ℕ}

lemma preserve_strict_comparisons {s : ℕ} (v : Fin s → ℝ) :
    ∀ᶠ w in 𝓝 v, ∀ i j, v i < v j → w i < w j := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : v i < v j
  · exact (((continuous_apply i).tendsto v).eventually_lt
      ((continuous_apply j).tendsto v) h).mono fun _ he _ => he
  · exact Eventually.of_forall fun _ hi => (h hi).elim

/-- A once-and-for-all choice of scalar witnesses. The same witnesses are
separated for every polynomial throughout one coefficient neighborhood,
even on enlarging every branch range by the common positive tolerance. -/
theorem stable_witnesses (P : OddPosLeadPoly) (hd : P.p.natDegree = D)
    (hmax : P.tau = (D+1)/2) :
    ∃ U : Set (CoeffVector D), IsOpen U ∧ coeffVector D P.p ∈ U ∧
    ∃ R : ℝ, 0 < R ∧ ∃ δ : ℝ, ∃ hδ : 0 < δ,
    ∃ z : Fin P.tau → ℝ, StrictMono z ∧ (∀ i, z i ∈ Set.Icc (-R) R) ∧
    ∀ a ∈ U, ∃ Q : OddPosLeadPoly, Q.p = fromVector a ∧ Q.p.natDegree = D ∧
      Q.p.derivative.roots.Nodup ∧ Q.p.derivative.roots.card = D-1 ∧
      (∃ h : P.numExtr = Q.numExtr, ∀ i j, criticalValues P i < criticalValues P j →
        criticalValues Q (i.cast h) < criticalValues Q (j.cast h)) ∧
      ∀ b i j, z i ∈ (enlargedRanges Q δ hδ.le b).toSet →
        z j ∈ (enlargedRanges Q δ hδ.le b).toSet → i = j := by
  obtain ⟨z,hz,hsep⟩ := greedy_witnesses_univ P.closedRange P.closedRange_covers_univ
  obtain ⟨R,hR,hzR⟩ := exists_witness_radius z
  obtain ⟨V,hV,δ,hδ,hk⟩ := keep_exclusions (criticalValues P) z
  have he : P.numExtr = D-1 := by
    rw [← hd]
    exact max_tau_all_extrema P (by rwa [hd])
  have hv := inter_mem hV (preserve_strict_comparisons (criticalValues P))
  have hst := extrema_and_values_nearby P hd he (U := Set.univ) univ_mem hv
  obtain ⟨U,hsub,hopen,hu⟩ := mem_nhds_iff.mp hst
  refine ⟨U,hopen,hu,R,hR,δ,hδ,z,hz,hzR,fun a ha => ?_⟩
  obtain ⟨Q,hQ,hD,heq,-,⟨hb,hcmp⟩,hs⟩ := hsub ha
  have hc := (all_extrema_simple Q (by omega)).2.2
  rw [hD] at hc
  refine ⟨Q,hQ,hD,hs,hc,⟨heq,hcmp⟩,fun b i j hi hj => ?_⟩
  have hh := transfer_excluded_points P Q hδ.le z heq (hk _ hb)
  exact hsep _ i j (hh b i hi) (hh b j hj)

lemma tauBall_sharp_from_witnesses {P Q : OddPosLeadPoly} {R δ : ℝ} (hδ : 0 ≤ δ)
    (hdeg : Q.p.natDegree = D) (hmax : P.tau = (D+1)/2)
    (z : Fin P.tau → ℝ) (hz : ∀ i, z i ∈ Set.Icc (-R) R)
    (he : ∀ b i j, z i ∈ (enlargedRanges Q δ hδ b).toSet →
      z j ∈ (enlargedRanges Q δ hδ b).toSet → i = j) :
    Q.tau = P.tau ∧ ∀ L ≥ R, tauBall Q L δ hδ = P.tau := by
  have hu : Q.tau ≤ P.tau := by rw [hmax,← hdeg]; exact Q.tau_le_half_deg_succ
  have hL (L : ℝ) (h : R ≤ L) : P.tau ≤ tauBall Q L δ hδ := by
    have hcov : IsIntervalCover (enlargedRanges Q δ hδ) (Set.Icc (-L) L) Finset.univ :=
      (Set.subset_univ _).trans (enlargedRanges_cover_univ Q hδ)
    obtain ⟨T,ht,hT⟩ := exists_minCover _ _ hcov
    have hzb (i) := Set.Icc_subset_Icc (neg_le_neg h) h (hz i)
    exact (card_ge_of_separated_witnesses _ _ z hzb he hT).trans_eq ht
  exact ⟨le_antisymm hu ((hL R le_rfl).trans (tauBall_le_univ Q R hδ)),
    fun L h => le_antisymm ((tauBall_le_univ Q L hδ).trans hu) (hL L h)⟩

/-- Stability in the full D+1 dimensional coefficient space. The same
ball and gap work simultaneously for all matrix sizes and all menus
below the sharp count. No lower bound on the distance between the
coefficients and their original values is imposed. -/
theorem coefficient_stability (𝕜 : Type*) [RCLike 𝕜] (P : OddPosLeadPoly)
    (hd : P.p.natDegree = D) (hmax : P.tau = (D+1)/2) :
    ∃ U : Set (CoeffVector D), IsOpen U ∧ coeffVector D P.p ∈ U ∧
    ∃ R : ℝ, 0 < R ∧ ∃ δ : ℝ, ∃ hδ : 0 < δ,
    ∀ a ∈ U, ∃ Q : OddPosLeadPoly, Q.p = fromVector a ∧ Q.p.natDegree = D ∧
      Q.p.derivative.roots.Nodup ∧ Q.p.derivative.roots.card = D-1 ∧ Q.tau = P.tau ∧
      (∃ h : P.numExtr = Q.numExtr, ∀ i j, criticalValues P i < criticalValues P j →
        criticalValues Q (i.cast h) < criticalValues Q (j.cast h)) ∧
      ∀ L ≥ R, tauBall Q L δ hδ.le = P.tau ∧
        ∀ (n j : ℕ), 1 ≤ j → j < Nat.choose (n + P.tau - 1) n →
          δ < W_R (matPoly (𝕜 := 𝕜) (n := n) Q) (Metric.closedBall 0 L) j := by
  obtain ⟨U,ho,hu,R,hR,δ,hδ,z,-,hz,hq⟩ := stable_witnesses P hd hmax
  refine ⟨U,ho,hu,R,hR,δ,hδ,fun a ha => ?_⟩
  obtain ⟨Q,he,hD,hs,hc,hcmp,hsep⟩ := hq a ha
  obtain ⟨ht,htb⟩ := tauBall_sharp_from_witnesses hδ.le hD hmax z hz hsep
  refine ⟨Q,he,hD,hs,hc,ht,hcmp,fun L hL => ⟨htb L hL,fun n j hj hsmall => ?_⟩⟩
  change δ < W (compOutputs (𝕜 := 𝕜) (n := n) Q) (Metric.closedBall 0 L) j
  rw [← not_le,W_le_iff_ball Q (hR.trans_le hL) hδ.le hj,htb L hL]
  exact hsmall.not_ge

/-- The integral examples in §3 are interior points of the sharp set.
The coefficient neighborhood and the tolerance may depend on ε. The
lower error bound is uniform in the polynomial, matrix size, and menu. -/
theorem sharp_family_stable (𝕜 : Type*) [RCLike 𝕜] (r : ℕ) (hr : 1 ≤ r) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∃ U : Set (CoeffVector (2*r-1)), IsOpen U ∧
        coeffVector (2*r-1) (sharpPoly r hr ε).p ∈ U ∧
        ∃ R : ℝ, 0 < R ∧ ∃ δ : ℝ, 0 < δ ∧
          ∀ a ∈ U, ∃ Q : OddPosLeadPoly,
            Q.p = fromVector a ∧ Q.p.natDegree = 2*r-1 ∧ Q.tau = r ∧
            Q.p.derivative.roots.Nodup ∧ Q.p.derivative.roots.card = 2*(r-1) ∧
            ∀ L ≥ R, ∀ (n j : ℕ), 1 ≤ j → j < Nat.choose (n+r-1) n →
              δ < W_R (matPoly (𝕜 := 𝕜) (n := n) Q) (Metric.closedBall 0 L) j := by
  filter_upwards [sharpPoly_small r hr] with ε hε
  obtain ⟨U,ho,hp,R,hR,δ,hδ,hQ⟩ :=
    coefficient_stability 𝕜 (sharpPoly r hr ε) (sharpPoly_natDegree r hr ε) (by omega)
  refine ⟨U,ho,hp,R,hR,δ,hδ,fun a ha => ?_⟩
  obtain ⟨Q,hv,hd,hs,hc,ht,-,hL⟩ := hQ a ha
  refine ⟨Q,hv,hd,ht.trans hε,hs,by omega,fun L h n j hj hsmall => ?_⟩
  exact (hL L h).2 n j hj (by rwa [hε])

/-- A positive tolerance at the sharp count also pins the exact
covering count. This avoids combining a pointwise threshold radius
for each Q with a uniform estimate on a different ball. -/
lemma tauBall_zero_eq_of_saturated (P : OddPosLeadPoly) (R : ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hs : tauBall P R δ hδ = P.tau) :
    tauBall P R 0 le_rfl = P.tau := by
  apply le_antisymm (tauBall_le_univ _ _ _)
  have hcov : IsIntervalCover (enlargedRanges P 0 le_rfl) (Set.Icc (-R) R) Finset.univ :=
    (Set.subset_univ _).trans (enlargedRanges_cover_univ P le_rfl)
  obtain ⟨T,ht,hT⟩ := exists_minCover _ _ hcov
  have hcover : IsIntervalCover (enlargedRanges P δ hδ) (Set.Icc (-R) R) T := by
    intro x hx
    obtain ⟨i,hi,hi'⟩ := Set.mem_iUnion₂.mp (hT hx)
    have hmem : x ∈ (P.closedRange i).toSet := by
      rw [← branchBand_zero, branchBand_iff _ _ _ le_rfl]
      exact hi'
    exact Set.mem_iUnion₂.mpr ⟨i,hi,(P.closedRange i).subset_enlarge hδ hmem⟩
  exact hs.symm.trans_le ((minCoverCount_le_of_cover _ _ hcover).trans_eq ht)

/-- Uniform sharp transition for the actual robust strategy error.
Both assertions use the same coefficient neighborhood and ball. -/
theorem sharp_open_transition (𝕜 : Type*) [RCLike 𝕜] (P : OddPosLeadPoly)
    (hd : P.p.natDegree = D) (hmax : P.tau = (D+1)/2) :
    ∃ U : Set (CoeffVector D), IsOpen U ∧ coeffVector D P.p ∈ U ∧
    ∃ R : ℝ, 0 < R ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ a ∈ U, ∃ Q : OddPosLeadPoly, Q.p = fromVector a ∧ Q.p.natDegree = D ∧
      Q.tau = P.tau ∧ ∀ L ≥ R, ∀ (n j : ℕ), 1 ≤ j →
        let K := Metric.closedBall (0 : HermitianMat 𝕜 n) L
        let k := Nat.choose (n + P.tau - 1) n
        (j < k → δ < W_R (matPoly Q) K j) ∧ (k ≤ j → W_R (matPoly Q) K j = 0) := by
  obtain ⟨U,ho,hu,R,hR,δ,hδ,hq⟩ := coefficient_stability 𝕜 P hd hmax
  refine ⟨U,ho,hu,R,hR,δ,hδ,fun a ha => ?_⟩
  obtain ⟨Q,hp,hD,-,-,ht,-,hball⟩ := hq a ha
  refine ⟨Q,hp,hD,ht,fun L hL n j hj => ⟨(hball L hL).2 n j hj,fun h => ?_⟩⟩
  have hz := tauBall_zero_eq_of_saturated Q L hδ.le ((hball L hL).1.trans ht.symm)
  change W (compOutputs (𝕜 := 𝕜) (n := n) Q) (Metric.closedBall 0 L) j = 0
  apply le_antisymm
  · rwa [W_le_iff_ball Q (hR.trans_le hL) le_rfl hj,hz,ht]
  · apply Real.sInf_nonneg
    rintro _ ⟨T,hT,_,rfl⟩
    apply Real.sSup_nonneg
    rintro _ ⟨x,_,rfl⟩
    exact menuPointErr_nonneg _ _ _ _

end StructureCompetition.MatrixPolynomial
