module

public import StructureCompetition.CubicMenus.GreedyProof

@[expose] public section

namespace StructureCompetition.CubicMenus

open StructureCompetition.MatrixPolynomial OddPosLeadPoly
open scoped Matrix.Norms.L2Operator
variable {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} {a b t : ℝ}

variable {x : Fin n → ℝ} {w : ℝ} {p q : ℕ}

variable {T : Finset (Fin (n+1))} {j : ℕ}

/-- Termination even without a cost estimate. Until n is reached
each jump increases the position by at least one. -/
theorem greedy_reaches (n : ℕ) (b t w : ℝ) (k : ℕ) (hk : k ≤ n) :
    k ≤ (greedyCut n b t w k).val := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have h₁ := ih (by omega)
    rw [greedyCut]
    rcases lt_or_ge (greedyCut n b t w k).val n with h|h
    · have h₂ := jump_progress b t w h
      omega
    · have h₂ := jump_ge b t w (greedyCut n b t w k)
      omega

lemma stop_exists (n : ℕ) (b t w : ℝ) :
    ∃ k, n-(startCut n b t w).val ≤ (greedyCut n b t w k).val :=
  ⟨n,(Nat.sub_le _ _).trans (greedy_reaches n b t w n le_rfl)⟩

noncomputable def stopIndex (n : ℕ) (b t w : ℝ) : ℕ :=
  Nat.find (stop_exists n b t w)

lemma stopIndex_le_iff (n : ℕ) (b t w : ℝ) (k : ℕ) :
    stopIndex n b t w ≤ k ↔ n-(startCut n b t w).val ≤ (greedyCut n b t w k).val := by
  constructor
  · intro h
    exact (Nat.find_spec (stop_exists n b t w)).trans
      (Fin.mk_le_mk.mp (greedy_mono n b t w h))
  · exact Nat.find_min' (stop_exists n b t w)

lemma stopIndex_le_n (n : ℕ) (b t w : ℝ) : stopIndex n b t w ≤ n :=
  (stopIndex_le_iff n b t w n).mpr ((Nat.sub_le _ _).trans (greedy_reaches n b t w n le_rfl))

noncomputable def shortest (n : ℕ) (b t w : ℝ) : Finset (Fin (n+1)) :=
  chosen n b t w (stopIndex n b t w + 1)

theorem shortest_isLeast (hb : 0 ≤ b) (hw : 0 < w) (n : ℕ) (t : ℝ) :
    (shortest n b t w).Nonempty ∧ ¬MenuViolation b t w (shortest n b t w) ∧
    (shortest n b t w).card = stopIndex n b t w+1 ∧
    ∀ T : Finset (Fin (n+1)), T.Nonempty → ¬MenuViolation b t w T →
      (shortest n b t w).card ≤ T.card := by
  have hm : (shortest n b t w).Nonempty := ⟨_,(first_chosen n b t w _).1⟩
  have hok : ¬MenuViolation b t w (shortest n b t w) :=
    (chosen_valid_iff hb hw n _).mpr ((stopIndex_le_iff n b t w _).mp le_rfl)
  have hlo (T : Finset (Fin (n+1))) (hne : T.Nonempty) (hT : ¬MenuViolation b t w T) :
      stopIndex n b t w + 1 ≤ T.card := by
    have hpos := Finset.card_pos.mpr hne
    have h := (stopIndex_le_iff n b t w (T.card-1)).mpr
      ((greedy_iff hb hw n _).mpr ⟨T,hne,by omega,hT⟩)
    omega
  have hu : (shortest n b t w).card ≤ stopIndex n b t w+1 := chosen_card_le _ _ _ _ _
  exact ⟨hm,hok,le_antisymm hu (hlo _ hm hok),fun T hT h => hu.trans (hlo T hT h)⟩

/-- A single interface for the zero and strictly positive tolerance
branches. No iterative optimization over positions is needed at zero. -/
noncomputable def optimalCuts (n : ℕ) (b t w : ℝ) : Finset (Fin (n+1)) :=
  if w = 0 then endpointCuts n (outlierCap n b t) (outlierCap_le n b t)
  else shortest n b t w

theorem optimalCuts_correct (ht : 1 ≤ t) (ha : 0 < a) (hw : 0 ≤ w) (hn : 0 < n)
    {K : Set (Schatten 𝕜 n ht)} (hK : IsCompact K)
    (hSK : Metric.sphere 0 1 ⊆ K) (hKB : K ⊆ Metric.closedBall 0 1) :
    let T := optimalCuts n (2*a^3) t w
    ∃ hT : T.Nonempty, menuErr (normCut ht (2*a^3)) K T hT ≤ w ∧
      ∀ j : ℕ, 1 ≤ j → (W_R (cubic ht a) K j ≤ w ↔ T.card ≤ j) := by
  have hb : 0 < 2*a^3 := by positivity
  have hk := test_nonempty ht hn hSK
  rcases hw.eq_or_lt with h|h
  · subst w
    let b := 2*a^3
    let H := outlierCap_le n b t
    let T := endpointCuts n (outlierCap n b t) H
    have hT := endpointCuts_hits H
    have hcard : T.card = cutCount n (outlierCap n b t) := endpointCuts_card H
    have hne : T.Nonempty := Finset.card_pos.mp ((cutCount_pos _ _).trans_eq hcard.symm)
    have hc : K ⊆ ⋃ p ∈ T, normCut ht b p := by
      rw [normCut_cover_iff]
      exact (covers_iff_hits hn hb (by linarith)
        (fun Y hY => hSK ((sphere_mem_iff ht Y).mpr hY))
        (fun Y hY => (ball_mem_iff ht Y).mp (hKB hY)) T).mpr hT
    simp only [optimalCuts,↓reduceIte]
    refine ⟨hne,?_,fun j hj => ?_⟩
    · rw [menuErr_le_iff _ hk _ _ _ hK]
      intro x hx
      obtain ⟨p,hp,hpx⟩ := Set.mem_iUnion₂.mp (hc hx)
      refine (Finset.inf'_le (fun q => strategyErr (normCut ht b) q x) hp).trans ?_
      rw [strategyErr_eq_infDist_S,Metric.infDist_zero_of_mem hpx]
    · have he := (cubic_threshold ht ha hn hK hSK hKB hj).2.2.2.1
      have hnn : 0 ≤ W_R (cubic ht a) K j := by
        rw [((cubic_menus ht ha hK hk).2.2 j hj).1]
        obtain ⟨U,hU,_,hu⟩ := exists_attaining_menu (normCut ht b) K hj
        exact (menuErr_nonneg _ hK hk U hU).trans_eq hu
      change W_R (cubic ht a) K j ≤ 0 ↔ T.card ≤ j
      rw [hnn.ge_iff_eq',hcard]
      exact he
  · obtain ⟨hT,hok,hc,_⟩ := shortest_isLeast hb.le h n t
    simp only [optimalCuts,ite_eq_right h.ne']
    refine ⟨hT,le_of_not_gt (fun hv => hok ((menuViolation_iff_error
      ht hb.le h hn hT hK hSK hKB).mpr hv)),?_⟩
    intro j hj
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    rw [cubic_greedy_iff ht ha h hn hK hSK hKB,← stopIndex_le_iff,hc,Nat.succ_le_succ_iff]

end StructureCompetition.CubicMenus
