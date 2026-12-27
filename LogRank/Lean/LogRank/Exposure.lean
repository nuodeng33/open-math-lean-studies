module

public import LogRank.Extraction
public import LogRank.RankDrop

/-! Selecting whole families by supports of linear functionals on feature vectors.
A selection can cover arbitrarily few points. Its removal strictly decreases
a finite-dimensional measure, allowing one index for the first successful test. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank
open Module
variable {X I : Type} {A : Matrix X I ℝ} {S U : Finset X} {P : Finset X → Prop} {m n : ℕ}

def scanRank (A : Matrix X I ℝ) (S : Finset X) : ℕ :=
  (A.submatrix (Subtype.val : ↥S → X) id).rank

def Exposes (A : Matrix X I ℝ) (S U : Finset X) : Prop :=
  ∃ p ∈ Submodule.span ℝ (Set.range A.col),
    (∃ x ∈ S, p x ≠ 0) ∧ ∀ x ∈ S, p x ≠ 0 → x ∈ U

private theorem restricted_span (A : Matrix X I ℝ) {Z : Type} (l : Z → X) :
    (Submodule.span ℝ (Set.range A.col)).map (LinearMap.funLeft ℝ ℝ l) =
      Submodule.span ℝ (Set.range (A.submatrix l id).col) := by
  rw [Submodule.map_span, ← Set.range_comp]
  rfl

/-- A cover of U may include points outside the nonzero locus. -/
theorem Exposes.decrease [DecidableEq X] (h : Exposes A S U) :
    scanRank A (S \ U) < scanRank A S := by
  obtain ⟨p,hp,⟨x,hx,hpx⟩,hz⟩ := h
  let M := A.submatrix (Subtype.val : ↥S → X) id
  let l (z : ↥(S \ U)) : ↥S := ⟨z.val, Finset.sdiff_subset z.property⟩
  let v : ↥S → ℝ := fun z => p z.val
  have hm : v ∈ Submodule.span ℝ (Set.range M.col) := by
    unfold M
    rw [← restricted_span]
    exact Submodule.mem_map.mpr ⟨p, hp, rfl⟩
  have hk : v ∈ (LinearMap.funLeft ℝ ℝ l).ker := by
    apply LinearMap.mem_ker.mpr
    funext z
    obtain ⟨hs,hu⟩ := Finset.mem_sdiff.mp z.property
    exact by_contra (fun hh => hu (hz z.val hs hh))
  have hn : 0 < finrank ℝ ↥(Submodule.span ℝ (Set.range M.col) ⊓
      (LinearMap.funLeft ℝ ℝ l).ker) := by
    refine finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hm, hk⟩, ?_⟩
    intro he
    exact hpx (congrFun (congrArg Subtype.val he) (⟨x, hx⟩ : ↥S))
  change (M.submatrix l id).rank < M.rank
  exact (Nat.lt_add_of_pos_right hn).trans_eq (rank_restrict_rows M l)

/-- A polynomial on a restricted table extends to the original coordinates.
Outside S its values play no part in this selection. -/
theorem Exposes.lift {J : Type} (c : J → I) {T : Finset ↥S}
    (h : Exposes (A.submatrix (Subtype.val : ↥S → X) c) Finset.univ T)
    (hu : ∀ x ∈ T, (x : X) ∈ U) : Exposes A S U := by
  obtain ⟨p, hp, ⟨x, _, hx⟩, hs⟩ := h
  have h' : p ∈ (Submodule.span ℝ (Set.range A.col)).map
      (LinearMap.funLeft ℝ ℝ (Subtype.val : ↥S → X)) := by
    rw [restricted_span]
    exact Submodule.span_mono
      (Set.range_comp_subset_range c (A.submatrix (Subtype.val : ↥S → X) id).col) hp
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp h'
  exact ⟨v, hv, ⟨x, x.property, hx⟩, fun z hz hpz =>
    hu ⟨z,hz⟩ (hs ⟨z,hz⟩ (Finset.mem_univ _) hpz)⟩

theorem Library.mono (h : Library P S m) (hl : m ≤ n) : Library P S n := by
  obtain ⟨F,hF,hp,hc⟩ := h
  exact ⟨F,hF.trans hl,hp,hc⟩

theorem Library.join [DecidableEq X] (h : Library P U m)
    (h' : Library P (S \ U) n) : Library P S (m+n) := by
  obtain ⟨F,hf,hp,hc⟩ := h
  obtain ⟨G,hg,hq,hd⟩ := h'
  refine ⟨F ∪ G, (Finset.card_union_le ..).trans (Nat.add_le_add hf hg),
    fun t ht => (Finset.mem_union.mp ht).elim (hp t) (hq t), fun x hx => ?_⟩
  by_cases hu : x ∈ U
  · obtain ⟨t,ht,hm⟩ := hc x hu
    exact ⟨t,Finset.mem_union_left _ ht,hm⟩
  · obtain ⟨t,ht,hm⟩ := hd x (Finset.mem_sdiff.mpr ⟨hx,hu⟩)
    exact ⟨t,Finset.mem_union_right _ ht,hm⟩

def Detectable (A : Matrix X I ℝ) (P : Finset X → Prop) (m : ℕ) : Prop :=
  ∀ S : Finset X, S.Nonempty → ∃ U, Exposes A S U ∧ Library P U m

theorem Detectable.library (h : Detectable A P m) (S : Finset X) :
    Library P S (m * scanRank A S) := by
  classical
  induction S using (measure (scanRank A)).wf.induction with
  | h S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨U, hu, hl⟩ := h S hs
      have hd := hu.decrease
      apply (hl.join (ih (S \ U) hd)).mono
      rw [Nat.add_comm, ← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ hd
    · exact ⟨∅, by simp, by simp, fun x hx => (hs ⟨x,hx⟩).elim⟩

theorem Detectable.full [Fintype X] [Fintype I] (h : Detectable A P m) :
    Library P Finset.univ (m * A.rank) :=
  (h.library _).mono (Nat.mul_le_mul_left _ (A.rank_submatrix_le _ _))

end LogRank
