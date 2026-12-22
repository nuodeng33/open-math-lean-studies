module

public import StructureCompetition.CubicMenus.Greedy

@[expose] public section

namespace StructureCompetition.CubicMenus

open StructureCompetition.MatrixPolynomial OddPosLeadPoly
open scoped Matrix.Norms.L2Operator
variable {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} {a b t : ℝ}

variable {x : Fin n → ℝ} {w : ℝ} {p q : ℕ}

variable {T : Finset (Fin (n+1))} {j : ℕ}

lemma first_chosen (n : ℕ) (b t w : ℝ) (k : ℕ) :
    IsLeast (chosen n b t w (k+1) : Set (Fin (n+1))) (greedyCut n b t w 0) := by
  refine ⟨Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),rfl⟩,?_⟩
  intro p hp
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
  exact greedy_mono n b t w (Nat.zero_le i)

lemma last_chosen (n : ℕ) (b t w : ℝ) (k : ℕ) :
    IsGreatest (chosen n b t w (k+1) : Set (Fin (n+1))) (greedyCut n b t w k) := by
  refine ⟨Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (by omega),rfl⟩,?_⟩
  intro p hp
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
  exact greedy_mono n b t w (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

lemma chosen_edges (hb : 0 ≤ b) (hw : 0 < w) {k : ℕ} {p q : Fin (n+1)}
    (h : Adjacent (chosen n b t w k) p q) : ¬GapViolation n b t w p.val q.val := by
  obtain ⟨hp,hq,hlt,hadj⟩ := h
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hq
  have hil := (greedy_mono n b t w).reflect_lt hlt
  have hi' : i+1 < k := lt_of_le_of_lt hil (Finset.mem_range.mp hl)
  have hc := hadj (greedyCut n b t w (i+1))
    (Finset.mem_image.mpr ⟨i+1,Finset.mem_range.mpr hi',rfl⟩)
  rw [greedyCut] at hc
  have hn : (greedyCut n b t w i).val < n := by omega
  have he := hc.resolve_left (jump_progress b t w hn).not_ge
  exact fun hv => jump_ok b t w _ (gapViolation_mono hb hw le_rfl (Fin.mk_le_mk.mp he) hv)

lemma chosen_valid_iff (hb : 0 ≤ b) (hw : 0 < w) (n k : ℕ) :
    ¬MenuViolation b t w (chosen n b t w (k+1)) ↔
      n - (startCut n b t w).val ≤ (greedyCut n b t w k).val := by
  rw [← end_ok_iff_start hb hw]
  constructor
  · exact fun h hv => h (.inl ⟨_,last_chosen _ _ _ _ _,hv⟩)
  · rintro h (⟨p,hp,hv⟩|⟨q,hq,hv⟩|⟨p,q,hpq,hv⟩)
    · rw [hp.unique (last_chosen n b t w k)] at hv
      exact h hv
    · rw [hq.unique (first_chosen n b t w k),greedyCut] at hv
      exact startCut_ok n b t w hv
    · exact chosen_edges hb hw hpq hv

/-- At each step, if a feasible competitor has a point not yet
passed, we pass at least its nearest such point. -/
lemma jump_passes_next (hb : 0 ≤ b) (hw : 0 < w)
    (hT : ¬MenuViolation b t w T) {cur : Fin (n+1)}
    (hl : (T.filter (fun p => p ≤ cur)).Nonempty)
    (hr : (T.filter (fun q => cur < q)).Nonempty) :
    ∃ q ∈ T, cur < q ∧ q ≤ jump b t w cur := by
  let L := T.filter (fun p => p ≤ cur)
  let R := T.filter (fun q => cur < q)
  let p := L.max' hl
  let q := R.min' hr
  obtain ⟨hp,hp'⟩ := Finset.mem_filter.mp (L.max'_mem hl)
  obtain ⟨hq,hq'⟩ := Finset.mem_filter.mp (R.min'_mem hr)
  have hadj : Adjacent T p q := by
    refine ⟨hp,hq,hp'.trans_lt hq',?_⟩
    intro r hr'
    rcases le_or_gt r cur with h|h
    · exact Or.inl (L.le_max' r (Finset.mem_filter.mpr ⟨hr',h⟩))
    · exact Or.inr (R.min'_le r (Finset.mem_filter.mpr ⟨hr',h⟩))
  refine ⟨q,hq,hq',le_jump ?_⟩
  intro hbad
  exact hT (.inr (.inr ⟨p,q,hadj,gapViolation_mono hb hw (Fin.mk_le_mk.mp hp') le_rfl hbad⟩))

theorem remaining_card (hb : 0 ≤ b) (hw : 0 < w) (hne : T.Nonempty)
    (hT : ¬ MenuViolation b t w T) (k : ℕ) :
    (T.filter fun q => greedyCut n b t w k < q).card ≤ T.card-(k+1) := by
  let m := T.min' hne
  have hm : m ∈ T := T.min'_mem hne
  have hleast : IsLeast (T : Set _) m := ⟨hm,fun q hq => T.min'_le q hq⟩
  have hstart : m ≤ startCut n b t w :=
    le_startCut fun hv => hT (.inr (.inl ⟨m,hleast,hv⟩))
  have hpass (i : ℕ) : m ≤ greedyCut n b t w i := by
    refine le_trans ?_ (greedy_mono n b t w (Nat.zero_le i))
    rwa [greedyCut]
  induction k with
  | zero =>
    have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset
      (Finset.filter_subset (fun q => greedyCut n b t w 0 < q) T)).mpr
        ⟨m,hm,fun hh => (hpass 0).not_gt (Finset.mem_filter.mp hh).2⟩)
    omega
  | succ k ih =>
    let U := T.filter (fun q => greedyCut n b t w k < q)
    let V := T.filter (fun q => greedyCut n b t w (k+1) < q)
    have hsub : V ⊆ U := fun x hx => by
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨h₁,(greedy_mono n b t w (Nat.le_succ _)).trans_lt h₂⟩
    change U.card ≤ T.card-(k+1) at ih
    change V.card ≤ _
    by_cases h : U.Nonempty
    · obtain ⟨q,hq,hq',hjump⟩ := jump_passes_next hb hw hT
        ⟨m,Finset.mem_filter.mpr ⟨hm,hpass k⟩⟩ h
      have hh : q ∉ V := by
        intro hv
        have he := (Finset.mem_filter.mp hv).2
        rw [greedyCut] at he
        exact hjump.not_gt he
      have := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
        ⟨q,Finset.mem_filter.mpr ⟨hq,hq'⟩,hh⟩)
      omega
    · have := Finset.card_le_card hsub
      rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty] at this
      omega

/-- The endpoint test after k jumps is equivalent to existence of
any successful menu of at most k+1 positions. -/
theorem greedy_iff (hb : 0 ≤ b) (hw : 0 < w) (n k : ℕ) :
    n - (startCut n b t w).val ≤ (greedyCut n b t w k).val ↔
    ∃ T : Finset (Fin (n+1)), T.Nonempty ∧ T.card ≤ k+1 ∧ ¬MenuViolation b t w T := by
  constructor
  · exact fun h => ⟨chosen n b t w (k+1),⟨_,(first_chosen n b t w k).1⟩,
      chosen_card_le _ _ _ _ _,(chosen_valid_iff hb hw n k).mpr h⟩
  · rintro ⟨T,hne,hc,hT⟩
    let m := T.max' hne
    have hm : m ∈ T := T.max'_mem hne
    have hgt : IsGreatest (T : Set _) m := ⟨hm,fun q hq => T.le_max' q hq⟩
    have hgood := (end_ok_iff_start hb hw m).mp fun hv => hT (.inl ⟨m,hgt,hv⟩)
    have hpassed : m ≤ greedyCut n b t w k := by
      by_contra! h
      have hpos : (T.filter fun q => greedyCut n b t w k < q).Nonempty :=
        ⟨m,Finset.mem_filter.mpr ⟨hm,h⟩⟩
      have := (Finset.card_pos.mpr hpos).trans_le (remaining_card hb hw hne hT k)
      omega
    exact hgood.trans (Fin.mk_le_mk.mp hpassed)

theorem cubic_greedy_iff (ht : 1 ≤ t) (ha : 0 < a) (hw : 0 < w)
    (hn : 0 < n) {K : Set (Schatten 𝕜 n ht)} (hK : IsCompact K)
    (hSK : Metric.sphere 0 1 ⊆ K) (hKB : K ⊆ Metric.closedBall 0 1) (k : ℕ) :
    W_R (cubic ht a) K (k+1) ≤ w ↔ n-(startCut n (2*a^3) t w).val ≤
      (greedyCut n (2*a^3) t w k).val := by
  have hb : 0 ≤ 2*a^3 := by positivity
  rw [((cubic_menus ht ha hK (test_nonempty ht hn hSK)).2.2 _ (Nat.succ_pos k)).1,
    W_le_iff_noViolation ht hb hw hn hK hSK hKB (Nat.succ_pos k),greedy_iff hb hw]

end StructureCompetition.CubicMenus
