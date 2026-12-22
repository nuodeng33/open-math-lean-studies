module

public import StructureCompetition.CubicArithmetic.Solve

@[expose] public section

namespace StructureCompetition.CubicArithmetic

open StructureCompetition.CubicMenus
open scoped Matrix.Norms.L2Operator

variable {n j : ℕ} {b w : ℚ} {a : ℝ} {𝕜 : Type*} [RCLike 𝕜]

/-- Full result, not only a decision bit. Positions are strictly
increasing, exactly the proven optimum, and within the input budget. -/
theorem solve_matches (n : ℕ) (e : Exponent) (hb : 0 < b) (hw : 0 ≤ w) (hj : 1 ≤ j) :
    let T := optimalCuts n b (degree e) w
    ((solve n e b w j).isSome = true ↔ T.card ≤ j) ∧
      (∀ L, solve n e b w j = some L →
        L.toFinset = T.image Fin.val ∧ L.length = T.card ∧ L.length ≤ j ∧ L.Pairwise (· < ·)) := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  rcases hw.eq_or_lt with h|h
  · subst w
    dsimp only
    simp only [optimalCuts,solve,Rat.cast_zero,↓reduceIte,rationalCap_correct _ _ hb,
      endpointCuts_card]
    split
    next hk =>
      refine ⟨iff_of_true rfl hk,fun L hL => ?_⟩
      obtain rfl := Option.some.inj hL
      exact ⟨exactCuts_finset _,by simp [exactCuts],by simpa [exactCuts] using hk,
        exactCuts_sorted _ _⟩
    next hk =>
      exact ⟨iff_of_false (by decide) hk,fun _ hL => nomatch hL⟩
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    have hw' : 0 < (w:ℝ) := by exact_mod_cast h
    have hc := (shortest_isLeast hb'.le hw' n (degree e)).2.2.1
    dsimp only
    rw [optimalCuts,ite_eq_right hw'.ne',solve,ite_eq_right h.ne',positiveMenu_eq,
      solveBy_spec (oracle_correct e b w) hb' (degree_pos e) hw',hc]
    split
    next hk =>
      refine ⟨iff_of_true rfl (Nat.succ_le_succ hk),fun L hL => ?_⟩
      obtain rfl := Option.some.inj hL
      exact ⟨cutList_finset _ _ _ _ _,by simp [cutList],
        by simpa only [cutList,List.length_map,List.length_range] using Nat.succ_le_succ hk,
        positiveCuts_sorted _ _ _ _⟩
    next hk =>
      exact ⟨iff_of_false (by decide) (by omega),fun _ hL => nomatch hL⟩

/-- Correctness for the original polynomial on either test, or any
compact set between the two. No executable approximation to a is used. -/
theorem solve_game (e : Exponent) (ha : 0 < a) (hb : (b:ℝ) = 2*a^3) (hw : 0 ≤ w)
    (hn : 0 < n) (hj : 1 ≤ j)
    {K : Set (Schatten 𝕜 n (degree_pos e))} (hK : IsCompact K)
    (hSK : Metric.sphere 0 1 ⊆ K) (hKB : K ⊆ Metric.closedBall 0 1) :
    let f := cubic (degree_pos e) a
    ((solve n e b w j).isSome = true ↔ W_R f K j ≤ w) ∧
      ∀ L, solve n e b w j = some L →
        ∃ (T : Finset (Fin (n+1))) (hT : T.Nonempty), L.toFinset = T.image Fin.val ∧
          L.Pairwise (· < ·) ∧ L.length = T.card ∧ L.length ≤ j ∧
          menuErr (normCut (degree_pos e) b) K T hT ≤ w ∧
          ∀ k, 1 ≤ k → (W_R f K k ≤ w ↔ L.length ≤ k) := by
  have hb' : 0 < b := by exact_mod_cast (show 0 < (b:ℝ) by rw [hb]; positivity)
  have hw' : 0 ≤ (w:ℝ) := by exact_mod_cast hw
  have opt := optimalCuts_correct (degree_pos e) ha hw' hn hK hSK hKB
  rw [← hb] at opt
  obtain ⟨hT,herr,hopt⟩ := opt
  obtain ⟨hs,hpos⟩ := solve_matches n e hb' hw hj
  refine ⟨hs.trans (hopt j hj).symm,fun L hL => ?_⟩
  obtain ⟨hL₁,hL₂,hL₃,hL₄⟩ := hpos L hL
  refine ⟨_,hT,hL₁,hL₄,hL₂,hL₃,herr,?_⟩
  rw [hL₂]
  exact hopt

theorem height_has_parameter (hb : 0 < b) : ∃ a : ℝ, 0 < a ∧ (b:ℝ) = 2*a^3 := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  let a := ((b:ℝ)/2)^((3:ℝ)⁻¹)
  have h : 0 < a := by unfold a; positivity
  refine ⟨a,h,?_⟩
  have h3 : a^3 = (b:ℝ)/2 := by
    simpa only [Real.rpow_natCast_mul, Real.rpow_ofNat] using
      Real.rpow_inv_rpow (show 0 ≤ (b:ℝ)/2 by positivity) (show (3:ℝ) ≠ 0 by norm_num)
  rw [h3]
  ring

end StructureCompetition.CubicArithmetic
