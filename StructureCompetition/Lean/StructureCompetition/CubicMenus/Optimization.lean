module

public import StructureCompetition.CubicMenus.Sufficiency

@[expose] public section

namespace StructureCompetition.CubicMenus

open StructureCompetition.MatrixPolynomial OddPosLeadPoly
open scoped Matrix.Norms.L2Operator
variable {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} {a b t : ℝ}

variable {x : Fin n → ℝ} {w : ℝ} {p q : ℕ}

variable {T : Finset (Fin (n+1))} {j : ℕ}

/-- The exact feasibility criterion, on any intermediate test set.
The backward implication builds a diagonal matrix in the ball, then
lifts it radially to the sphere without changing the menu. -/
theorem menuTest_iff_target (ht : 1 ≤ t) (hb : 0 ≤ b) (hw : 0 < w)
    (hn : 0 < n) (hne : T.Nonempty) {K : Set (Schatten 𝕜 n ht)}
    (hSK : Metric.sphere 0 1 ⊆ K) (hKB : K ⊆ Metric.closedBall 0 1) :
    MenuTest b t w T ↔ ∃ x ∈ K, ∀ p ∈ T, w ≤ strategyErr (normCut ht b) p x := by
  constructor
  · intro h
    obtain ⟨Y,hY,_,herr⟩ := flatWitness_matrix 𝕜 ht hb hw
      (flatWitness_of_test (by linarith) hb hw h)
    obtain ⟨y,hy,h⟩ := normCut_radial_witness ht hb hn ((ball_mem_iff ht Y).mpr hY)
    exact ⟨y,hSK hy,fun p hp => (herr p hp).trans (h p)⟩
  · rintro ⟨y,hy,herr⟩
    obtain ⟨Y,rfl⟩ := (schattenEquiv 𝕜 n ht).surjective y
    exact test_necessary ht hb hw hne ((ball_mem_iff ht Y).mp (hKB hy)) herr

theorem menuTest_iff_error (ht : 1 ≤ t) (hb : 0 ≤ b) (hw : 0 < w)
    (hn : 0 < n) (hne : T.Nonempty) {K : Set (Schatten 𝕜 n ht)} (hK : IsCompact K)
    (hSK : Metric.sphere 0 1 ⊆ K) (hKB : K ⊆ Metric.closedBall 0 1) :
    MenuTest b t w T ↔ w ≤ menuErr (normCut ht b) K T hne := by
  rw [menuTest_iff_target ht hb hw hn hne hSK hKB]
  constructor
  · rintro ⟨x,hx,h⟩
    exact le_trans (Finset.le_inf' hne (fun p => strategyErr (normCut ht b) p x) h) (menuPointErr_le_menuErr _ hK T hne hx)
  · intro h
    obtain ⟨x,hx,he,_⟩ := exists_max_menuPointErr (normCut ht b) hK
      (test_nonempty ht hn hSK) T hne
    refine ⟨x,hx,fun p hp => ?_⟩
    exact (h.trans_eq he.symm).trans (Finset.inf'_le (fun p => strategyErr (normCut ht b) p x) hp)

/-- The scalar value uses only endpoints, adjacency and positive
integers. Including zero handles a menu with no positive witness. -/
def successfulErrors (b t : ℝ) (T : Finset (Fin (n+1))) : Set ℝ :=
  {w | w = 0 ∨ 0 < w ∧ MenuTest b t w T}

noncomputable def menuValue (b t : ℝ) (T : Finset (Fin (n+1))) : ℝ :=
  sSup (successfulErrors b t T)

theorem menuValue_isGreatest (ht : 1 ≤ t) (hb : 0 ≤ b) (hn : 0 < n)
    (hne : T.Nonempty) {K : Set (Schatten 𝕜 n ht)} (hK : IsCompact K)
    (hSK : Metric.sphere 0 1 ⊆ K) (hKB : K ⊆ Metric.closedBall 0 1) :
    IsGreatest (successfulErrors b t T) (menuErr (normCut ht b) K T hne) := by
  have h0 := menuErr_nonneg (normCut ht b) hK (test_nonempty ht hn hSK) T hne
  constructor
  · rcases h0.eq_or_lt with h|h
    · exact Or.inl h.symm
    · exact Or.inr ⟨h,(menuTest_iff_error ht hb h hn hne hK hSK hKB).mpr le_rfl⟩
  · rintro _ (rfl|⟨hw,h⟩)
    · exact h0
    · exact (menuTest_iff_error ht hb hw hn hne hK hSK hKB).mp h

theorem menuValue_eq (ht : 1 ≤ t) (hb : 0 ≤ b) (hn : 0 < n)
    (hne : T.Nonempty) {K : Set (Schatten 𝕜 n ht)} (hK : IsCompact K)
    (hSK : Metric.sphere 0 1 ⊆ K) (hKB : K ⊆ Metric.closedBall 0 1) :
    menuValue b t T = menuErr (normCut ht b) K T hne :=
  (menuValue_isGreatest ht hb hn hne hK hSK hKB).csSup_eq

/-- Finite bottleneck optimization over the at-most-j ordered menus. -/
def menuCosts (n j : ℕ) (b t : ℝ) : Set ℝ :=
  {r | ∃ T : Finset (Fin (n+1)), T.Nonempty ∧ T.card ≤ j ∧ menuValue b t T = r}

lemma menuCosts_finite (n j : ℕ) (b t : ℝ) : (menuCosts n j b t).Finite := by
  refine (Set.finite_range (menuValue (n := n) b t)).subset ?_
  rintro _ ⟨T,_,_,rfl⟩
  exact ⟨T,rfl⟩

theorem menuCosts_least (ht : 1 ≤ t) (hb : 0 ≤ b) (hn : 0 < n)
    {K : Set (Schatten 𝕜 n ht)} (hK : IsCompact K)
    (hSK : Metric.sphere 0 1 ⊆ K) (hKB : K ⊆ Metric.closedBall 0 1) (hj : 1 ≤ j) :
    IsLeast (menuCosts n j b t) (W (normCut ht b) K j) := by
  constructor
  · obtain ⟨T,hne,hc,he⟩ := exists_attaining_menu (normCut ht b) K hj
    exact ⟨T,hne,hc,(menuValue_eq ht hb hn hne hK hSK hKB).trans he⟩
  · rintro _ ⟨T,hne,hc,rfl⟩
    rw [menuValue_eq ht hb hn hne hK hSK hKB]
    exact W_le_menuErr _ hK (test_nonempty ht hn hSK) T hne hc

/-- The minimal cost really is the original polynomial game's
robust and stable value, also minimal across presentations. -/
theorem cubic_finite_optimization (ht : 1 ≤ t) (ha : 0 < a) (hn : 0 < n)
    {K : Set (Schatten 𝕜 n ht)} (hK : IsCompact K)
    (hSK : Metric.sphere 0 1 ⊆ K) (hKB : K ⊆ Metric.closedBall 0 1) (hj : 1 ≤ j) :
    let c := sInf (menuCosts n j (2*a^3) t)
    IsLeast (menuCosts n j (2*a^3) t) c ∧
    W_R (cubic ht a) K j = c ∧ W_M (cubic ht a) K j = c ∧
    IsLeast (admissibleErrors a K j robustLocus W_R) c ∧
    IsLeast (admissibleErrors a K j stableCore W_M) c := by
  have hm := menuCosts_least ht (show 0 ≤ 2*a^3 by positivity) hn hK hSK hKB hj
  have hne := test_nonempty ht hn hSK
  obtain ⟨hr,hs⟩ := (cubic_menus ht ha hK hne).2.2 j hj
  dsimp only
  rw [hm.csInf_eq]
  exact ⟨hm,hr,hs,cubic_presentation_isLeast ht ha hK hne hj⟩

end StructureCompetition.CubicMenus
