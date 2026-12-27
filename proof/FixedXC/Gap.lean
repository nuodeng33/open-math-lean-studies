module

public import FixedXC.Threshold

/-! Strict adjacent budget gaps at every positive width and every menu size. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

open PolygonXC PolygonXC.Dictionary StructureCompetition
variable {n d r w j m : ℕ}

lemma stable_adjacent [NeZero n] (hj : 1 ≤ j)
    (A : Fin m → Fin n → ℝ) (hp : 0 < menuValue A w j) (h₀ : menuValue A w (j+1) = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B : Fin m → Fin n → ℝ, (∀ i l, |A i l - B i l| ≤ δ) →
      menuValue B w (j+1) + δ ≤ menuValue B w j ∧
      δ ≤ Gamma (strategy (n := m) (r := w)) (Set.range (columns B)) := by
  let δ := menuValue A w j / 3
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,fun B hb => ?_⟩
  have hb' : dist (columns A) (columns B) ≤ δ :=
    (dist_pi_le_iff hd.le).mpr (fun l => (dist_pi_le_iff hd.le).mpr (fun i => by
      rw [Real.dist_eq]; exact hb i l))
  have hl := menu_close A B w hj
  have hu := menu_close B A w (Nat.succ_pos j)
  rw [h₀,zero_add,dist_comm] at hu
  have gap : menuValue B w (j+1) + δ ≤ menuValue B w j := by
    linarith only [hl,hu,hb',show menuValue A w j = 3*δ by unfold δ; ring]
  have inh : Nonempty (Dict m w) := ⟨fun _ _ => ⟨0,by constructor <;> norm_num⟩⟩
  have h₁ : menuValue B w j ≤ menuValue B w 1 :=
    W_antitone _ (Set.finite_range _).isCompact (Set.range_nonempty _) le_rfl hj
  have h₂ := adaptive_le B w (Nat.succ_pos j)
  refine ⟨gap,?_⟩
  change δ ≤ menuValue B w 1 - adaptive B w
  linarith only [gap,h₁,h₂]

/-- One extra choice makes exact representation possible, and the advantage
over the preceding budget persists in a full neighbourhood. -/
theorem adjacent_gap (hd : 2 ≤ d) (hw : 1 ≤ w) (hj : 1 ≤ j) :
    ∃ n m : ℕ, 0 < n ∧ 0 < m ∧
      (∀ l, 0 < l → l < n → Feasible (d+1) l w j) ∧ Feasible (d+1) n w (j+1) ∧
      ∃ A : Matrix (Fin m) (Fin n) ℝ,
        (∀ i l, 0 ≤ A i l ∧ A i l ≤ 1) ∧ A.rank ≤ d+1 ∧
        0 < menuValue A w j ∧ menuValue A w (j+1) = 0 ∧ adaptive A w = 0 ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ B : Fin m → Fin n → ℝ, (∀ i l, |A i l - B i l| ≤ δ) →
          menuValue B w (j+1) + δ ≤ menuValue B w j ∧
          δ ≤ Gamma (strategy (n := m) (r := w)) (Set.range (columns B)) := by
  obtain ⟨n,_,_,hbad,hgood,_,hl⟩ := menu_critical hd hw hj
  unfold Feasible at hbad
  push Not at hbad
  obtain ⟨m,hm,A,ha,hr,hne⟩ := hbad
  have h₀ := hgood _ hm A ha hr
  have hz := adaptive_zero A ha hw
  have hp : 0 < menuValue A w j :=
    lt_of_le_of_ne (hz.symm.trans_le (adaptive_le A w hj)) (Ne.symm hne)
  exact ⟨n+1,m,Nat.succ_pos n,hm,(fun l h he => hl l h (Nat.le_of_lt_succ he)),hgood,A,ha,hr,hp,h₀,hz,stable_adjacent hj A hp h₀⟩

/-- The first number of columns requiring more than j dictionaries
grows faster than any fixed multiple of j times their individual width. -/
theorem long_coverage (r s : ℕ) (hs : 1 ≤ s) :
    ∃ N : ℕ, ∀ w ≥ N, ∀ n j : ℕ, 0 < n → 1 ≤ j → n ≤ j*(s*w) →
      Feasible r n w j := by
  obtain ⟨N,hN⟩ := (economy r).matrix s
  refine ⟨N,fun w hw n j hn hj he => ?_⟩
  let _ : NeZero n := ⟨hn.ne'⟩
  apply menu_upper hj he
  obtain ⟨l,A,ha,hr,h⟩ := worstRank_attained r (s*w)
  obtain ⟨u,hu,hU⟩ := hN (s*w) (hw.trans (Nat.le_mul_of_pos_left _ hs)) (Fin l) A ha hr
  rw [← h]
  exact (nonnegativeRank_le hU).trans (Nat.le_of_mul_le_mul_left hu hs)

end FixedXC
