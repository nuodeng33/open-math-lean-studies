import SegmentTransfer.Pieces

/-!
The occupied coordinates are pairwise disjoint. Each cell is a concatenation
of the ordered pieces followed by one interval for direct correction.
-/

namespace MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.RankLift
open Polynomial Circuit Segment TemplateCore TemplateVerify
noncomputable section

variable {m : ℕ} {i : Fin 8} {spec : TemplateSpec}

def topStart (m : ℕ) (i : Fin 8) := free m i + rows m * H m i

def cellStart (m : ℕ) (i : Fin 8) (y : Fin (rows m)) (l : Fin (M m i)) :=
  free m i + H m i * y.val + l.val * rowLength m i

def InGap (m : ℕ) (i : Fin 8) (d : ℕ) (y : Fin (rows m)) (l : Fin (M m i)) : Prop :=
  cellStart m i y l + rowTotalLoad m i y ≤ d ∧ d < cellStart m i y l + rowLength m i

lemma topStart_le (h : Setup m i) : topStart m i ≤ R m i := by
  have := h.baseSub_le
  unfold topStart
  omega

lemma free_eq (m : ℕ) (i : Fin 8) : free m i = M m i * (S m * U m i) := by
  unfold free A M
  ring

lemma freeEnd (l : Fin (M m i)) (c : Fin (S m)) :
    l.val * (S m * U m i) + c.val * U m i + U m i ≤ free m i := by
  rw [free_eq]
  have hc := Nat.mul_le_mul_right (U m i) c.isLt
  have hl := Nat.mul_le_mul_right (S m * U m i) l.isLt
  simp only [Nat.succ_mul] at hc hl
  omega

lemma owner_cap (h : Setup m i) (a : Owner m i) : startPos m i a ≤ R m i := by
  rcases a with ⟨l,⟨c,t⟩|c⟩
  · exact (zStart_le_free_add_rowsH h c t l).trans (topStart_le h)
  · have := freeEnd l c
    have h₀ := topStart_le h
    unfold topStart at h₀
    simp only [startPos]
    omega

lemma owner_disjoint (h : Setup m i) (a b : Owner m i) (hne : a ≠ b) :
    startPos m i a + ownerWidth m i a ≤ startPos m i b ∨
    startPos m i b + ownerWidth m i b ≤ startPos m i a := by
  rcases a with ⟨l,⟨c,s⟩|c⟩ <;> rcases b with ⟨l',⟨c',s'⟩|c'⟩
  · exact h.disj c c' s s' l l' (by
      intro he
      obtain ⟨e₁,e₂⟩ := Prod.mk.inj he
      obtain ⟨e₃,e₄⟩ := Prod.mk.inj e₂
      exact hne (by rw [e₁,e₃,e₄]))
  · right
    exact (freeEnd l' c').trans (by simp only [startPos,zStart]; omega)
  · left
    exact (freeEnd l c).trans (by simp only [startPos,zStart]; omega)
  · simp only [startPos, ownerWidth, width]
    have hc := Nat.mul_le_mul_right (U m i) c.isLt
    have hc' := Nat.mul_le_mul_right (U m i) c'.isLt
    simp only [Nat.succ_mul] at hc hc'
    rcases lt_trichotomy l.val l'.val with hl|hl|hl
    · have := Nat.mul_le_mul_right (S m * U m i) hl
      rw [Nat.succ_mul] at this
      omega
    · have hcl : c.val ≠ c'.val := by
        intro he
        exact hne (by rw [Fin.ext he, Fin.ext hl])
      rcases lt_or_gt_of_ne hcl with hc₀ | hc₀
      · have := Nat.mul_le_mul_right (U m i) hc₀
        rw [Nat.succ_mul] at this
        rw [hl]; omega
      · have := Nat.mul_le_mul_right (U m i) hc₀
        rw [Nat.succ_mul] at this
        rw [hl]; omega
    · have := Nat.mul_le_mul_right (S m * U m i) hl
      rw [Nat.succ_mul] at this
      omega

lemma gap_bounds {d : ℕ} {y : Fin (rows m)} {l : Fin (M m i)}
    (hg : InGap m i d y l) :
    free m i + H m i * y.val ≤ d ∧ d < free m i + H m i * (y.val + 1) := by
  have hl := Nat.mul_le_mul_right (rowLength m i) l.isLt
  rw [Nat.succ_mul] at hl
  unfold InGap cellStart at hg
  rw [Nat.mul_succ]
  change l.val * rowLength m i + rowLength m i ≤ H m i at hl
  omega

lemma unique_gap {d : ℕ} {y y' : Fin (rows m)} {l l' : Fin (M m i)}
    (hg : InGap m i d y l) (hg' : InGap m i d y' l') : y = y' ∧ l = l' := by
  have hy := gap_bounds hg
  have hy' := gap_bounds hg'
  have e : y = y' := by
    apply Fin.ext
    rcases lt_trichotomy y.val y'.val with he|he|he
    · have : H m i * (y.val+1) ≤ H m i * y'.val := Nat.mul_le_mul_left _ he
      omega
    · exact he
    · have : H m i * (y'.val+1) ≤ H m i * y.val := Nat.mul_le_mul_left _ he
      omega
  subst y'
  refine ⟨rfl,Fin.ext ?_⟩
  unfold InGap cellStart at hg hg'
  rcases lt_trichotomy l.val l'.val with he|he|he
  · have := Nat.mul_le_mul_right (rowLength m i) he
    rw [Nat.succ_mul] at this
    omega
  · exact he
  · have := Nat.mul_le_mul_right (rowLength m i) he
    rw [Nat.succ_mul] at this
    omega

lemma gap_lt_top {d : ℕ} {y : Fin (rows m)} {l : Fin (M m i)}
    (hg : InGap m i d y l) : d < topStart m i := by
  have hlt := (gap_bounds hg).2
  have : H m i * (y.val+1) ≤ H m i * rows m := Nat.mul_le_mul_left _ y.isLt
  unfold topStart
  rw [Nat.mul_comm (rows m)]
  omega

private theorem cell_choice {d p L : ℕ} (h : d < p * L) :
    ∃ j : Fin p, j.val * L ≤ d ∧ d < j.val * L + L := by
  have hp : 0 < L := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h)
  have hj : d / L < p := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  refine ⟨⟨d/L,hj⟩,Nat.div_mul_le_self _ _,?_⟩
  dsimp only
  have := Nat.mod_lt d hp
  have h₁ := Nat.div_add_mod d L
  rw [Nat.mul_comm L] at h₁
  omega

abbrev CellPiece (m : ℕ) := Fin (tail m + 1) × Fin (S m)

private lemma row_high (h : Setup m i) (y : Fin (rows m)) (d : ℕ) (F : Finset (CellPiece m))
    (hs : ∀ p ∈ F, rowOf m i p.2 p.1 = y)
    (hd : d < ∑ p ∈ F, chunkPieceW m i p.2.val p.1) :
    ∃ p ∈ F, d < localStart m i p.2 p.1 + chunkPieceW m i p.2.val p.1 := by
  have hne : F.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at hd
    omega
  obtain ⟨q,hq,hmax⟩ := F.exists_max_image (fun p => localStart m i p.2 p.1) hne
  refine ⟨q,hq,hd.trans_le ?_⟩
  rw [← Finset.sum_erase_add _ _ hq]
  apply Nat.add_le_add_right
  unfold localStart
  apply Finset.sum_le_sum_of_subset
  intro p hp
  obtain ⟨hne,hp⟩ := Finset.mem_erase.mp hp
  have hr := (hs p hp).trans (hs q hq).symm
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr,?_⟩
  rcases pieceLt_trichotomy p q with hpq|hpq|hpq
  · exact hpq
  · exact (hne hpq).elim
  · have hle := localStart_add_width_le_of_lt m i q.2 p.2 q.1 p.1 hr.symm hpq
    have hpos : 0 < chunkPieceW m i q.2.val q.1 := width_pos h (.inl (q.2,q.1))
    have := hmax p hp
    omega

lemma row_cover (h : Setup m i) (y : Fin (rows m)) (d : ℕ) (hd : d < rowTotalLoad m i y) :
    ∃ c s, rowOf m i c s = y ∧ localStart m i c s ≤ d ∧
      d < localStart m i c s + chunkPieceW m i c.val s := by
  let F := Finset.univ.filter (fun p : CellPiece m => rowOf m i p.2 p.1 = y)
  let endAt := fun p : CellPiece m => localStart m i p.2 p.1 + chunkPieceW m i p.2.val p.1
  have hs : ∀ p ∈ F, rowOf m i p.2 p.1 = y := fun p hp => (Finset.mem_filter.mp hp).2
  obtain ⟨p,hp,he⟩ := row_high h y d F hs hd
  obtain ⟨q,hq,hmin⟩ := (F.filter fun u => d < endAt u).exists_min_image endAt
    ⟨p,Finset.mem_filter.mpr ⟨hp,he⟩⟩
  obtain ⟨hq,hqd⟩ := Finset.mem_filter.mp hq
  have hy := hs q hq
  refine ⟨q.2,q.1,hy,?_,hqd⟩
  by_contra! hf
  unfold localStart at hf
  obtain ⟨u,hu,hud⟩ := row_high h y d _
    (fun _ hmem => (Finset.mem_filter.mp hmem).2.1.trans hy) hf
  obtain ⟨hrow,hlt⟩ := (Finset.mem_filter.mp hu).2
  have hle := localStart_add_width_le_of_lt m i u.2 q.2 u.1 q.1 hrow hlt
  have huf : u ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hrow.trans hy⟩
  have hg := hmin u (Finset.mem_filter.mpr ⟨huf,hud⟩)
  have hpos : 0 < chunkPieceW m i q.2.val q.1 := width_pos h (.inl (q.2,q.1))
  dsimp only [endAt] at hg
  omega

lemma row_or_gap (h : Setup m i) (d : ℕ) (hd : d < topStart m i) :
    (∃ s : Slot (ownerWidth m i), position (startPos m i) (ownerWidth m i) s = d) ∨
    (∃ y l, InGap m i d y l) := by
  by_cases hf : d < free m i
  · left
    rw [free_eq] at hf
    obtain ⟨l,hlo,hhi⟩ := cell_choice hf
    obtain ⟨c,hco,hci⟩ := cell_choice
      (show d - l.val * (S m * U m i) < S m * U m i from by omega)
    let b := l.val * (S m * U m i) + c.val * U m i
    have hb : b ≤ d := by dsimp [b]; omega
    refine ⟨⟨(l,.inr c),⟨d - b,?_⟩⟩,?_⟩
    · change d - b < U m i; dsimp [b]; omega
    · exact Nat.add_sub_of_le hb
  unfold topStart at hd
  obtain ⟨y,hy₁,hy₂⟩ := cell_choice (show d - free m i < rows m * H m i by omega)
  rw [Nat.mul_comm y.val] at hy₁ hy₂
  obtain ⟨l,hl₁,hl₂⟩ := cell_choice
    (show d - (free m i + H m i * y.val) < M m i * rowLength m i from
      (show d - (free m i + H m i * y.val) < H m i from by omega))
  let b := cellStart m i y l
  have hb : b ≤ d ∧ d < b + rowLength m i := by
    dsimp [b,cellStart]; omega
  by_cases hw : d - b < rowTotalLoad m i y
  · left
    obtain ⟨c,s,hr,hlo,hhi⟩ := row_cover h y _ hw
    let z := zStart m i c s l.val
    have hz : z = b + localStart m i c s := by simp [z,b,cellStart,zStart,hr]
    refine ⟨⟨(l,.inl (c,s)),⟨d - z,?_⟩⟩,?_⟩
    · change d - z < chunkPieceW m i c.val s; omega
    · exact Nat.add_sub_of_le (show z ≤ d by omega)
  · right
    exact ⟨y,l,show b + rowTotalLoad m i y ≤ d from by omega,hb.2⟩

end
end MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.RankLift
