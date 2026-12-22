module

public import StructureCompetition.CubicMenus.Folds

@[expose] public section

namespace StructureCompetition.CubicMenus

open StructureCompetition.MatrixPolynomial OddPosLeadPoly
open scoped Matrix.Norms.L2Operator
variable {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} {a b t : ℝ}

variable {R δ : ℝ} {j : ℕ}

/-- After adding a tolerance, either one branch suffices or the two
endpoints of the test interval require different branches. -/
theorem cubic_tauBall (ha : 0 < a) (hR : 0 < R) (hδ : 0 ≤ δ) :
    tauBall (cubicPoly a) R δ hδ = if R ≤ 2*a^3 + δ then 1 else 2 := by
  let P := cubicPoly a
  let F := enlargedRanges P δ hδ
  have he (k) (x : ℝ) : x ∈ (F k).toSet ↔
      (k.val ≠ 2 → x ≤ 2*a^3 + δ) ∧ (k.val ≠ 0 → -(2*a^3 + δ) ≤ x) :=
    (branchBand_iff P k x hδ).symm.trans (cubic_band ha k x δ)
  have hp : 1 ≤ tauBall P R δ hδ := tauBall_pos P hR hδ
  split
  next h =>
    have hcov : IsIntervalCover F (Set.Icc (-R) R) {0} := by
      intro x hx
      refine Set.mem_iUnion₂.mpr ⟨0,Finset.mem_singleton_self _,(he 0 x).mpr ?_⟩
      exact ⟨fun _ => hx.2.trans h,fun h0 => (h0 rfl).elim⟩
    exact le_antisymm (minCoverCount_le_of_cover _ _ hcov) hp
  next h =>
    have htwo := (tauBall_le_univ P R hδ).trans_eq (cubicPoly_pos_tau ha)
    refine le_antisymm htwo ?_
    by_contra! hlt
    have hcov : IsIntervalCover F (Set.Icc (-R) R) Finset.univ :=
      (Set.subset_univ _).trans (enlargedRanges_cover_univ P hδ)
    obtain ⟨T,hcard,hT⟩ := exists_minCover _ _ hcov
    change T.card = tauBall (cubicPoly a) R δ hδ at hcard
    change 1 ≤ tauBall (cubicPoly a) R δ hδ at hp
    obtain ⟨k,rfl⟩ := Finset.card_eq_one.mp (show T.card = 1 by omega)
    have hmem (x : ℝ) (hx : x ∈ Set.Icc (-R) R) : x ∈ (F k).toSet := by
      obtain ⟨k',hk',hm⟩ := Set.mem_iUnion₂.mp (hT hx)
      rwa [Finset.mem_singleton.mp hk'] at hm
    have hl := ((he k (-R)).mp (hmem _ ⟨le_rfl,by linarith⟩)).2
    have hr := ((he k R).mp (hmem _ ⟨by linarith,le_rfl⟩)).1
    by_cases hk : k.val = 0
    · exact h (hr (by omega))
    · linarith [hl hk]

/-- The same unique finite transition for both operator tests. -/
theorem cubic_operator_thresholds (𝕜 : Type*) [RCLike 𝕜] (hn : 1 ≤ n)
    (ha : 0 < a) (hR : 0 < R) (hδ : 0 ≤ δ) (hj : 1 ≤ j) :
    let f := matPoly (𝕜 := 𝕜) (n := n) (cubicPoly a)
    let k := if δ < max 0 (R - 2*a^3) then n+1 else 1
    (W_R f (Metric.closedBall 0 R) j ≤ δ ↔ k ≤ j) ∧
    (W_R f (Metric.sphere 0 R) j ≤ δ ↔ k ≤ j) := by
  intro f k
  let S := compOutputs (𝕜 := 𝕜) (n := n) (cubicPoly a)
  change (W S (Metric.closedBall 0 R) j ≤ δ ↔ k ≤ j) ∧
    (W S (Metric.sphere 0 R) j ≤ δ ↔ k ≤ j)
  have hτ := cubic_tauBall ha hR hδ
  have hb := W_le_iff_ball (𝕜 := 𝕜) (n := n) (cubicPoly a) hR hδ hj
  by_cases h : R ≤ 2*a^3+δ
  · rw [ite_eq_left h] at hτ
    have hk : k = 1 := ite_eq_right (not_lt.mpr (max_le hδ (by linarith)))
    rw [hk]
    rw [hτ,Nat.add_sub_cancel,Nat.choose_self] at hb
    exact ⟨hb,iff_of_true (W_le_sphere_of_tau_eq_one (cubicPoly a) hn hR hδ hτ hj) hj⟩
  · rw [ite_eq_right h] at hτ
    have hk : k = n+1 := ite_eq_left (lt_max_of_lt_right (by linarith))
    have hs := W_le_iff_sphere_of_two_le (𝕜 := 𝕜) (cubicPoly a) hn hR hδ hτ.ge hj
    rw [hτ,show n+2-1 = n+1 by omega,Nat.choose_succ_self_right] at hb hs
    rw [Nat.choose_eq_zero_of_lt (show n+2-3 < n by omega),Nat.sub_zero] at hs
    rw [hk]
    exact ⟨hb,hs⟩

theorem cubic_operator_error (𝕜 : Type*) [RCLike 𝕜] (hn : 1 ≤ n)
    (ha : 0 < a) (hR : 0 < R) (hj : 1 ≤ j) :
    let f := matPoly (𝕜 := 𝕜) (n := n) (cubicPoly a)
    let w := if j ≤ n then max 0 (R - 2*a^3) else 0
    W_R f (Metric.closedBall 0 R) j = w ∧ W_R f (Metric.sphere 0 R) j = w := by
  intro f w
  have hp : 0 ≤ w := by unfold w; split <;> simp
  have hW (K : Set (HermitianMat 𝕜 n)) : 0 ≤ W_R f K j := by
    apply Real.sInf_nonneg
    rintro _ ⟨T,hT,_,rfl⟩
    apply Real.sSup_nonneg
    rintro _ ⟨x,_,rfl⟩
    exact menuPointErr_nonneg _ _ _ _
  have e (δ : ℝ) (hδ : 0 ≤ δ) :
      (W_R f (Metric.closedBall 0 R) j ≤ δ ↔ w ≤ δ) ∧
      (W_R f (Metric.sphere 0 R) j ≤ δ ↔ w ≤ δ) := by
    obtain ⟨h₁,h₂⟩ := cubic_operator_thresholds 𝕜 hn ha hR hδ hj
    have h : (if δ < max 0 (R - 2*a^3) then n+1 else 1) ≤ j ↔ w ≤ δ := by
      unfold w
      split_ifs with hd hnj hnj
      · exact iff_of_false (by omega) hd.not_ge
      · exact iff_of_true (by omega) hδ
      · exact iff_of_true hj (le_of_not_gt hd)
      · exact iff_of_true hj hδ
    exact ⟨h₁.trans h,h₂.trans h⟩
  exact ⟨le_antisymm ((e w hp).1.mpr le_rfl) ((e _ (hW _)).1.mp le_rfl),
    le_antisymm ((e w hp).2.mpr le_rfl) ((e _ (hW _)).2.mp le_rfl)⟩

end StructureCompetition.CubicMenus
