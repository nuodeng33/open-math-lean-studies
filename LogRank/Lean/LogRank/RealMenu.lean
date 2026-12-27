module

public import LogRank.RealMenuRows

/-! The finite-menu theorem of Structural Competition in Computation
applied to real spans of Boolean rows with arbitrary real readout.
Exactness is unchanged at every tolerance below the determinant gap. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank

open StructureCompetition RealMenu

variable {X Y : Type} [Fintype X] [Fintype Y] {q j : ℕ}

/-- The actual chapter-seven menu error in the real sup norm. -/
def realMenuError (f : X → Y → Bool) (q j : ℕ) : ℝ :=
  W (RealMenu.strategy f q) (targets f) j

theorem realMenu_nonneg (f : X → Y → Bool) (q : ℕ) (hj : 0 < j) :
    0 ≤ realMenuError f q j :=
  (W_inf_nonneg _ (targets_compact f) (targets_nonempty f)).trans
    (W_inf_le_W _ (targets_compact f) (targets_nonempty f) (strategy_nonempty f q) hj)

theorem realMenu_le_iff (f : X → Y → Bool) (hj : 0 < j) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t < radius q) :
    realMenuError f q j ≤ t ↔ Library (Thin f q) Finset.univ j := by
  classical
  rw [realMenuError,W_le_iff_closed_nbhd_cover _ (targets_compact f) (targets_nonempty f) hj t]
  constructor
  · rintro ⟨T,_,hc,hcov⟩
    refine ⟨T.image saturate,Finset.card_image_le.trans hc,?_,?_⟩
    · intro S hS
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hS
      exact saturate_thin i
    intro x _
    obtain ⟨i,hi,he⟩ := Set.mem_iUnion₂.mp (hcov (row_target f x))
    exact ⟨saturate i,Finset.mem_image_of_mem _ hi,(mem_saturate i x).mpr
      ((hit_iff i x ht ht').mp he)⟩
  rintro ⟨F,hF,hthin,hcov⟩
  by_cases hn : F.Nonempty
  · let i (s : ↥F) : Index f q := ⟨s.val,hthin s.val s.property⟩
    let _ : Nonempty ↥F := hn.to_subtype
    refine ⟨F.attach.image i,(Finset.attach_nonempty_iff.mpr hn).image i,
      Finset.card_image_le.trans (by simpa using hF),fun z hz => ?_⟩
    rcases targets_cases hz with rfl | ⟨x,rfl⟩
    · let s : ↥F := Classical.arbitrary _
      exact Set.mem_iUnion₂.mpr ⟨i s,Finset.mem_image_of_mem _ (Finset.mem_attach _ _),
        (hit (i s) (v := 0) (Submodule.zero_mem _)).trans_le ht⟩
    obtain ⟨S,hS,hx⟩ := hcov x (Finset.mem_univ _)
    let s : ↥F := ⟨S,hS⟩
    exact Set.mem_iUnion₂.mpr ⟨i s,Finset.mem_image_of_mem _ (Finset.mem_attach _ _),
      (hit (i s) (row_mem f hx)).trans_le ht⟩
  let i : Index f q := ⟨∅,thin_empty _ _⟩
  refine ⟨{i},Finset.singleton_nonempty i,by rw [Finset.card_singleton]; exact hj,fun z hz => ?_⟩
  rcases targets_cases hz with rfl | ⟨x,rfl⟩
  · exact Set.mem_iUnion₂.mpr ⟨i,Finset.mem_singleton_self i,
      (hit i (v := 0) (Submodule.zero_mem _)).trans_le ht⟩
  obtain ⟨S,hS,_⟩ := hcov x (Finset.mem_univ _)
  exact (hn ⟨S,hS⟩).elim

theorem realMenu_zero_iff (f : X → Y → Bool) (q : ℕ) (hj : 0 < j) :
    realMenuError f q j = 0 ↔ Library (Thin f q) Finset.univ j := by
  rw [← realMenu_le_iff f hj le_rfl (radius_pos q)]
  exact ⟨Eq.le,fun h => le_antisymm h (realMenu_nonneg _ _ hj)⟩

theorem realMenu_gap_iff (f : X → Y → Bool) (q : ℕ) (hj : 0 < j) :
    radius q ≤ realMenuError f q j ↔ ¬ Library (Thin f q) Finset.univ j := by
  constructor
  · intro h he
    exact (radius_pos q).not_ge (h.trans ((realMenu_zero_iff f q hj).mpr he).le)
  intro h
  exact le_of_not_gt fun hlt =>
    h ((realMenu_le_iff f hj (realMenu_nonneg _ _ hj) hlt).mp le_rfl)

/-- One chosen row generates a legal strategy at every positive rank
budget. The extra zero target is used only for an empty row domain. -/
theorem realMenu_adaptive (f : X → Y → Bool) (hq : 0 < q) :
    W_inf (RealMenu.strategy f q) (targets f) = 0 := by
  classical
  obtain ⟨z,hz,he,_⟩ := exists_max_infDist_globalClosure (RealMenu.strategy f q)
    (targets_compact f) (targets_nonempty f)
  rw [← he]
  apply Metric.infDist_zero_of_mem
  apply subset_closure
  rcases targets_cases hz with rfl | ⟨x,rfl⟩
  · exact Set.mem_iUnion.mpr ⟨⟨∅,thin_empty _ _⟩,Submodule.zero_mem _⟩
  have hs : Thin f q {x} := by
    unfold Thin
    apply (Matrix.rank_le_card_height _).trans
    rw [Fintype.card_coe,Finset.card_singleton]
    exact hq
  exact Set.mem_iUnion.mpr ⟨⟨{x},hs⟩,row_mem f (Finset.mem_singleton_self x)⟩

theorem realMenu_advantage (f : X → Y → Bool) (hq : 0 < q) (hj : 0 < j)
    (hn : ¬ Library (Thin f q) Finset.univ j) :
    radius q ≤ Gamma (RealMenu.strategy f q) (targets f) := by
  change radius q ≤ realMenuError f q 1 - W_inf (RealMenu.strategy f q) (targets f)
  rw [realMenu_adaptive f hq,sub_zero]
  exact ((realMenu_gap_iff f q hj).mpr hn).trans
    (W_antitone _ (targets_compact f) (targets_nonempty f) le_rfl hj)

theorem thin_univ_iff (f : X → Y → Bool) (q : ℕ) :
    Thin f q Finset.univ ↔ (bitMatrix f).rank ≤ q := by
  let l (x : X) : ↥(Finset.univ : Finset X) := ⟨x,Finset.mem_univ x⟩
  exact ⟨fun h => (rank_pullInputs (strip f Finset.univ) l id).trans h,
    fun h => (rank_pullInputs f (Subtype.val : ↥(Finset.univ : Finset X) → X) id).trans h⟩

theorem realMenu_one_iff (f : X → Y → Bool) (q : ℕ) :
    realMenuError f q 1 = 0 ↔ (bitMatrix f).rank ≤ q := by
  classical
  rw [realMenu_zero_iff f q Nat.zero_lt_one,← thin_univ_iff f q]
  constructor
  · intro h
    obtain ⟨U,hu,hc,hU⟩ := h.extracts Nat.zero_lt_one (thin_empty _ _)
      (fun _ _ hst ht => ht.subset hst) Finset.univ
    rw [one_mul] at hc
    rwa [← Finset.eq_of_subset_of_card_le hu hc]
  intro h
  exact ⟨{Finset.univ},by simp,fun S hS => (Finset.mem_singleton.mp hS).symm ▸ h,
    fun x hx => ⟨Finset.univ,Finset.mem_singleton_self _,hx⟩⟩

/-- For the specified family of real readout spaces, the precise
one-versus-adaptive threshold is the real rank of the whole matrix. -/
theorem realMenu_advantage_iff (f : X → Y → Bool) (hq : 0 < q) :
    radius q ≤ Gamma (RealMenu.strategy f q) (targets f) ↔ q < (bitMatrix f).rank := by
  change radius q ≤ realMenuError f q 1 - W_inf (RealMenu.strategy f q) (targets f) ↔ _
  rw [realMenu_adaptive f hq,sub_zero,realMenu_gap_iff f q Nat.zero_lt_one,
    ← realMenu_zero_iff f q Nat.zero_lt_one,realMenu_one_iff,not_le]
