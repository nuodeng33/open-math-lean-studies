module

public import StructureCompetition.MatrixPolynomial.MaximalRanges

/-!
# Feasibility, uniform sorting, and coordinate ranges (§§1–2)

The sorted permutation depends only on the original letters. The inclusion
therefore compares entire closed output sets, uniformly in the target matrix.
-/

@[expose] public section

namespace StructureCompetition.MatrixPolynomial

variable {P : OddPosLeadPoly} {m n : ℕ}

private lemma exists_strict_selection (F : Fin n → Set ℝ)
    (hne : ∀ i, (F i).Nonempty)
    (hstep : ∀ i j, i < j → ∀ x ∈ F i, ∃ y ∈ F j, x < y) :
    ∃ y : Fin n → ℝ, StrictMono y ∧ ∀ i, y i ∈ F i := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨y, hy, hym⟩ := ih (fun i => F i.castSucc) (fun i => hne _)
      (fun i j hij => hstep _ _ (Fin.castSucc_lt_castSucc_iff.mpr hij))
    have hex : ∃ z ∈ F (Fin.last n), ∀ i, y i < z := by
      by_cases h : (Finset.univ : Finset (Fin n)).Nonempty
      · obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image y h
        obtain ⟨z, hz, hlt⟩ := hstep _ _ (Fin.castSucc_lt_last i) _ (hym i)
        exact ⟨z, hz, fun j => (hi j (Finset.mem_univ _)).trans_lt hlt⟩
      · obtain ⟨z, hz⟩ := hne (Fin.last n)
        exact ⟨z, hz, fun i => (h ⟨i, Finset.mem_univ _⟩).elim⟩
    obtain ⟨z, hz, hyz⟩ := hex
    refine ⟨Fin.snoc y z, ?_, ?_⟩
    · intro i j hij
      cases i using Fin.lastCases with
      | last => exact (hij.not_ge (Fin.le_last _)).elim
      | cast i =>
        cases j using Fin.lastCases with
        | last => simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hyz i
        | cast j =>
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hy (Fin.castSucc_lt_castSucc_iff.mp hij)
    · intro i
      cases i using Fin.lastCases with
      | last => rwa [Fin.snoc_last]
      | cast i => rw [Fin.snoc_castSucc]; exact hym i

private lemma exists_between_mem_open {S : Set ℝ} (hS : IsOpen S) {x t : ℝ}
    (hx : x ∈ S) (ht : t < x) : ∃ z ∈ S, t < z ∧ z < x := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS x hx
  obtain ⟨z, hz, hzx⟩ := exists_between (max_lt ht (show x - ε < x by linarith))
  obtain ⟨htz, hεz⟩ := max_lt_iff.mp hz
  refine ⟨z, hball ?_, htz, hzx⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
  linarith

/-- The repeated-value convention used for component words is equivalent to
the manuscript's strict feasibility test, including repeated letters. -/
theorem isFeasibleWord_iff_exists_strictMono (P : OddPosLeadPoly)
    (w : Fin n → Fin (P.numExtr + 1)) :
    IsFeasibleWord P w ↔
      ∃ y : Fin n → ℝ, StrictMono y ∧ ∀ i, y i ∈ openRange P (w i) := by
  constructor
  · rintro ⟨y, hy, hym, _⟩
    let F := fun i => openRange P (w i) ∩ Set.Iio (y i)
    have hne (i) : (F i).Nonempty := by
      obtain ⟨z, hz, _, hzy⟩ := exists_between_mem_open (isOpen_openRange P _) (hym i)
        (show y i - 1 < y i by linarith)
      exact ⟨z, hz, hzy⟩
    have hstep (i j) (hij : i < j) (x) (hx : x ∈ F i) : ∃ z ∈ F j, x < z := by
      obtain ⟨z, hz, hxz, hzy⟩ := exists_between_mem_open (isOpen_openRange P _) (hym j)
        (lt_of_lt_of_le hx.2 (hy hij.le))
      exact ⟨z, ⟨hz, hzy⟩, hxz⟩
    obtain ⟨z, hz, hzm⟩ := exists_strict_selection F hne hstep
    exact ⟨z, hz, fun i => (hzm i).1⟩
  · rintro ⟨y, hy, hym⟩
    exact ⟨y, hy.monotone, hym, fun _ _ h => congrArg w (hy.injective h)⟩

/-- Even weakly increasing upper endpoints suffice for a strict witness. -/
theorem exists_strictMono_of_monotone_hi (P : OddPosLeadPoly)
    (w : Fin n → Fin (P.numExtr + 1))
    (hhi : Monotone fun i => (P.closedRange (w i)).hi) :
    ∃ y : Fin n → ℝ, StrictMono y ∧ ∀ i, y i ∈ openRange P (w i) := by
  apply exists_strict_selection (fun i => openRange P (w i))
    (fun i => (P.openInterval_nonempty (w i)).image _)
  intro i j hij x hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_openRange P (w i)) x hx
  have hz : x + ε / 2 ∈ openRange P (w i) := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
    linarith
  exact exists_mem_openRange_gt P (w j)
    ((EReal.coe_lt_coe_iff.mpr (show x < x + ε / 2 by linarith)).trans_le
      ((openRange_subset_closedRange P _ hz).2.trans (hhi hij.le)))

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The spectral box of equation (2), defined for arbitrary words. -/
def wordBox (P : OddPosLeadPoly) (w : Fin n → Fin (P.numExtr + 1)) :
    Set (HermitianMat 𝕜 n) :=
  {Y | ∀ i, HermitianMat.sortedEig Y i ∈ (P.closedRange (w i)).toSet}

lemma wordBox_mono (P : OddPosLeadPoly) {u v : Fin n → Fin (P.numExtr + 1)}
    (h : ∀ i, (P.closedRange (u i)).toSet ⊆ (P.closedRange (v i)).toSet) :
    wordBox (𝕜 := 𝕜) P u ⊆ wordBox P v :=
  fun _ hY i => h i (hY i)

/-- Every point of a coordinate range is attained by a diagonal matrix,
obtained by clipping the constant vector to the ordered intervals. -/
theorem sortedEig_image_wordBox (P : OddPosLeadPoly) (w : Fin n → Fin (P.numExtr + 1))
    (hlo : Monotone fun i => (P.closedRange (w i)).lo)
    (hhi : Monotone fun i => (P.closedRange (w i)).hi) (i : Fin n) :
    (fun Y : HermitianMat 𝕜 n => HermitianMat.sortedEig Y i) '' wordBox P w =
      (P.closedRange (w i)).toSet := by
  ext x
  constructor
  · rintro ⟨Y, hY, rfl⟩
    exact hY i
  · intro hx
    let d := fun j => (P.closedRange (w j)).clip x
    have hd : Monotone d :=
      fun _ _ hj => ClosedInterval.clip_mono (hlo hj) (hhi hj) le_rfl
    refine ⟨HermitianMat.diag d, ?_, ?_⟩
    · intro j
      rw [HermitianMat.sortedEig_diag hd]
      exact ClosedInterval.clip_mem _ _
    · dsimp only
      rw [HermitianMat.sortedEig_diag hd]
      exact ClosedInterval.clip_of_mem hx

theorem wordBox_subset_iff (P : OddPosLeadPoly) (u v : Fin n → Fin (P.numExtr + 1))
    (hlo : Monotone fun i => (P.closedRange (u i)).lo)
    (hhi : Monotone fun i => (P.closedRange (u i)).hi) :
    wordBox (𝕜 := 𝕜) P u ⊆ wordBox P v ↔
      ∀ i, (P.closedRange (u i)).toSet ⊆ (P.closedRange (v i)).toSet := by
  refine ⟨?_, wordBox_mono P⟩
  intro h i
  rw [← sortedEig_image_wordBox (𝕜 := 𝕜) P u hlo hhi i]
  rintro _ ⟨Y, hY, rfl⟩
  exact h hY i

/-- A permutation sends some member of any closed prefix past the preceding
open prefix. Applying this also to its inverse gives both endpoint bounds. -/
private lemma exists_crossing (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    ∃ a, a ≤ k ∧ k ≤ σ a := by
  have h : ¬ (Finset.Iic k).image σ ⊆ Finset.Iio k := by
    intro hsub
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ σ.injective, Fin.card_Iic, Fin.card_Iio] at hc
    omega
  obtain ⟨_, ha, hb⟩ := Finset.not_subset.mp h
  obtain ⟨a, hak, rfl⟩ := Finset.mem_image.mp ha
  exact ⟨a, Finset.mem_Iic.mp hak, not_lt.mp (fun hx => hb (Finset.mem_Iio.mpr hx))⟩

/-- A single permutation of the letters enlarges the whole closed output. -/
theorem wordBox_subset_sort (P : OddPosLeadPoly) (e : Fin m → Fin (P.numExtr + 1))
    (hlo : Monotone fun i => (P.closedRange (e i)).lo)
    (hhi : Monotone fun i => (P.closedRange (e i)).hi) (w : Fin n → Fin m) :
    wordBox (𝕜 := 𝕜) P (e ∘ w) ⊆ wordBox P (e ∘ (w ∘ Tuple.sort w)) := by
  let σ := Tuple.sort w
  have hw : Monotone (w ∘ σ) := Tuple.monotone_sort w
  intro Y hY k
  have hy := HermitianMat.sortedEig_monotone Y
  constructor
  · obtain ⟨a, hak, hka⟩ := exists_crossing σ.symm k
    have hwka : (w ∘ σ) k ≤ w a := by
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hw hka
    exact (hlo hwka).trans ((hY a).1.trans (EReal.coe_le_coe_iff.mpr (hy hak)))
  · obtain ⟨b, hbk, hkb⟩ := exists_crossing σ k
    exact ((EReal.coe_le_coe_iff.mpr (hy hkb)).trans (hY (σ b)).2).trans (hhi (hw hbk))

section MaximalAlphabet

variable (e : MaximalAlphabet P m)

/-- A sorted word on the maximal alphabet determines a spectral box. -/
def MaximalAlphabet.output (w : MonoWord n m) : Set (HermitianMat 𝕜 n) := wordBox P (e.letter ∘ w.val)

theorem MaximalAlphabet.feasible (w : MonoWord n m) : IsFeasibleWord P (e.letter ∘ w.val) :=
  (isFeasibleWord_iff_exists_strictMono P _).mpr
    (exists_strictMono_of_monotone_hi P _ (e.hi.monotone.comp w.property))

theorem MaximalAlphabet.coordinate_image (w : MonoWord n m) (i : Fin n) :
    (fun Y : HermitianMat 𝕜 n => HermitianMat.sortedEig Y i) '' e.output w =
      (P.closedRange (e.letter (w.val i))).toSet :=
  sortedEig_image_wordBox P _ (e.lo.monotone.comp w.property) (e.hi.monotone.comp w.property) i

theorem MaximalAlphabet.dominates_word (w : Fin n → Fin (P.numExtr + 1)) :
    ∃ v : MonoWord n m, wordBox (𝕜 := 𝕜) P w ⊆ e.output v := by
  choose u hu using fun i => e.dominates (w i)
  exact ⟨⟨u ∘ Tuple.sort u, Tuple.monotone_sort u⟩,
    (wordBox_mono P (v := e.letter ∘ u) hu).trans
      (wordBox_subset_sort P e.letter e.lo.monotone e.hi.monotone u)⟩

/-- Containment holds exactly when the second word repeats the same scalar
sets at every position. The second word need not use our representatives. -/
theorem MaximalAlphabet.output_subset_iff (u : MonoWord n m) (v : Fin n → Fin (P.numExtr + 1)) :
    e.output (𝕜 := 𝕜) u ⊆ wordBox P v ↔
      ∀ i, (P.closedRange (e.letter (u.val i))).toSet = (P.closedRange (v i)).toSet := by
  rw [output, wordBox_subset_iff P (e.letter ∘ u.val) v (e.lo.monotone.comp u.property)
    (e.hi.monotone.comp u.property)]
  exact ⟨fun h i => Set.Subset.antisymm (h i)
    ((P.mem_maximalScalarRanges_iff _).mp (e.maximal (u.val i)) (v i) (h i)),
    fun h i => (h i).subset⟩

theorem MaximalAlphabet.output_subset_output_iff (u v : MonoWord n m) :
    e.output (𝕜 := 𝕜) u ⊆ e.output v ↔ u = v := by
  constructor
  · intro h
    have heq := (e.output_subset_iff u (e.letter ∘ v.val)).mp h
    exact Subtype.ext (funext fun i => e.subset_iff.mp (heq i).subset)
  · rintro rfl
    exact Set.Subset.rfl

theorem MaximalAlphabet.output_injective :
    Function.Injective (e.output (𝕜 := 𝕜) (n := n)) :=
  fun u v h => (e.output_subset_output_iff (𝕜 := 𝕜) u v).mp h.subset

end MaximalAlphabet

end StructureCompetition.MatrixPolynomial
