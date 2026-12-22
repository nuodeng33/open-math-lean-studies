module

public import StructureCompetition.Symmetric.RawSquareObstruction

@[expose] public section
open scoped Matrix Matrix.Norms.Elementwise Topology
open Filter Matrix
namespace StructureCompetition.RankOneAtom
open HermMat
variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-! Paths of square frames.

Retain one distinguished column k. While synchronizing all other columns,
a mismatch of signs can be corrected by reversing that column and k
together. Three elementary shears give a quarter turn, so two such turns
realize the sign correction without crossing a singular matrix.
-/

private abbrev Sq (𝕜 : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) 𝕜

private def frames (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : Set (Sq 𝕜 n) := {A | A.det ≠ 0}

private lemma mem_frames_iff (A : Sq 𝕜 n) :
    A ∈ frames 𝕜 n ↔ LinearIndependent 𝕜 A.col := by
  rw [linearIndependent_col_iff_isUnit, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rfl

omit [RCLike 𝕜] in
private lemma col_update (A : Sq 𝕜 n) (i : Fin n) (u : Fin n → 𝕜) :
    (A.updateCol i u).col = Function.update A.col i u := by
  funext j
  by_cases h : j = i
  · subst j
    rw [Function.update_self]
    ext; rw [col_apply, updateCol_self]
  · rw [Function.update_of_ne h]
    ext; rw [col_apply, updateCol_ne h, col_apply]

omit [RCLike 𝕜] in
private lemma update_col_self (A : Sq 𝕜 n) (i : Fin n) :
    A.updateCol i (A.col i) = A := Matrix.updateCol_eq_self ..

private lemma continuous_col (i : Fin n) : Continuous (fun A : Sq 𝕜 n => A.col i) :=
  continuous_pi fun j => (continuous_apply i).comp (continuous_apply j)

private noncomputable def reverseCol (i : Fin n) (A : Sq 𝕜 n) : Sq 𝕜 n :=
  A.updateCol i (-A.col i)

private lemma continuous_reverseCol (i : Fin n) : Continuous (reverseCol (𝕜 := 𝕜) i) :=
  Continuous.matrix_updateCol i continuous_id (continuous_col i).neg

private lemma det_reverseCol (i : Fin n) (A : Sq 𝕜 n) : (reverseCol i A).det = -A.det := by
  rw [reverseCol, ← neg_one_smul 𝕜, det_updateCol_smul, update_col_self, neg_one_mul]

private lemma joined_reverseCol (i : Fin n) {A B : Sq 𝕜 n} (hp : JoinedIn (frames 𝕜 n) A B) :
    JoinedIn (frames 𝕜 n) (reverseCol i A) (reverseCol i B) := by
  apply (hp.map (continuous_reverseCol i).continuousOn).mono
  rintro _ ⟨C,hC,rfl⟩
  change (reverseCol i C).det ≠ 0
  rw [det_reverseCol, neg_ne_zero]
  exact hC

private lemma shear_path {A : Sq 𝕜 n} (hA : A ∈ frames 𝕜 n)
    {i j : Fin n} (hij : i ≠ j) (c : 𝕜) :
    JoinedIn (frames 𝕜 n) A (A.updateCol i (A.col i + c • A.col j)) := by
  let f := fun t : unitInterval => A.updateCol i
    (A.col i + (((t : ℝ) : 𝕜) * c) • A.col j)
  have ht : Continuous (fun t : unitInterval => ((t : ℝ) : 𝕜) * c) :=
    (RCLike.continuous_ofReal.comp continuous_subtypeVal).mul continuous_const
  have hc : Continuous f := Continuous.matrix_updateCol i continuous_const
    (continuous_const.add (ht.smul continuous_const))
  have h0 : f 0 = A := by simp [f, update_col_self]
  have h1 : f 1 = A.updateCol i (A.col i + c • A.col j) := by simp [f]
  refine ⟨⟨⟨f,hc⟩,h0,h1⟩, fun t => ?_⟩
  change (A.updateCol i fun k => A k i + (((t : ℝ) : 𝕜) * c) • A k j).det ≠ 0
  rw [det_updateCol_add_smul_self A hij]
  exact hA

private noncomputable def quarterTurn (A : Sq 𝕜 n) (i j : Fin n) : Sq 𝕜 n :=
  (A.updateCol i (A.col j)).updateCol j (-A.col i)

private lemma quarterTurn_path {A : Sq 𝕜 n} (hA : A ∈ frames 𝕜 n)
    {i j : Fin n} (hij : i ≠ j) : JoinedIn (frames 𝕜 n) A (quarterTurn A i j) := by
  have h₁ := shear_path hA hij 1
  simp only [one_smul] at h₁
  have h₂ := shear_path h₁.mem.2 hij.symm (-1)
  simp [col_update, hij.symm, Function.update_of_ne] at h₂
  have h₃ := shear_path h₂.mem.2 hij 1
  simp [col_update, hij, Function.update_of_ne] at h₃
  rw [Matrix.updateCol_comm _ hij.symm, Matrix.updateCol_idem] at h₃
  exact h₁.trans (h₂.trans h₃)

private lemma two_reverse_path {A : Sq 𝕜 n} (hA : A ∈ frames 𝕜 n)
    {i j : Fin n} (hij : i ≠ j) :
    JoinedIn (frames 𝕜 n) A ((A.updateCol i (-A.col i)).updateCol j (-A.col j)) := by
  have h := quarterTurn_path hA hij
  have hp := h.trans (quarterTurn_path h.mem.2 hij)
  have he : quarterTurn (quarterTurn A i j) i j =
      (A.updateCol i (-A.col i)).updateCol j (-A.col j) := by
    apply Matrix.ext_col
    intro k
    by_cases hki : k = i
    · subst k; simp [quarterTurn, col_update, Function.update_of_ne hij]
    by_cases hkj : k = j
    · subst k; simp [quarterTurn, col_update, Function.update_of_ne hij]
    simp [quarterTurn, col_update, Function.update_of_ne hki, Function.update_of_ne hkj]
  rwa [he] at hp

private lemma move_signed {A : Sq 𝕜 n} (hA : A ∈ frames 𝕜 n) (i : Fin n)
    {w : Fin n → 𝕜} (hw : w ∉ Submodule.span 𝕜 (A.col '' (Set.univ \ {i}))) :
    ∃ z, (z = w ∨ z = -w) ∧ JoinedIn (frames 𝕜 n) A (A.updateCol i z) := by
  have ha := (mem_frames_iff A).mp hA
  obtain ⟨z,hz,havoid⟩ := choose_segment (linearIndependent_iff_notMem_span.mp ha i) hw
  let v := fun t : unitInterval => (1 - (t : ℝ)) • A.col i + (t : ℝ) • z
  let f := fun t => A.updateCol i (v t)
  have hv : Continuous v := ((continuous_const.sub continuous_subtypeVal).smul
    continuous_const).add (continuous_subtypeVal.smul continuous_const)
  have hc : Continuous f := Continuous.matrix_updateCol i continuous_const hv
  have h0 : f 0 = A := by simp [f, v, update_col_self]
  have h1 : f 1 = A.updateCol i z := by simp [f, v]
  refine ⟨z,hz,⟨⟨f,hc⟩,h0,h1⟩,fun t => (mem_frames_iff (f t)).mpr ?_⟩
  rw [show f t = A.updateCol i (v t) from rfl, col_update]
  exact replace_independent ha i (havoid t)

private lemma move_except {A : Sq 𝕜 n} (hA : A ∈ frames 𝕜 n)
    {i k : Fin n} (hik : i ≠ k) {w : Fin n → 𝕜}
    (hw : w ∉ Submodule.span 𝕜 (A.col '' (Set.univ \ {i}))) :
    ∃ B, JoinedIn (frames 𝕜 n) A B ∧ B.col i = w ∧
      ∀ j, j ≠ i → j ≠ k → B.col j = A.col j := by
  obtain ⟨z,hz,hp⟩ := move_signed hA i hw
  rcases hz with rfl|rfl
  · exact ⟨_,hp,by rw [col_update, Function.update_self],
      fun j hj _ => by rw [col_update, Function.update_of_ne hj]⟩
  · refine ⟨_,hp.trans (two_reverse_path hp.mem.2 hik),?_,?_⟩
    · simp [col_update, Function.update_of_ne hik]
    · intro j hji hjk
      simp [col_update, Function.update_of_ne hji, Function.update_of_ne hjk]

/-- Two invertible frames can be connected after possibly reversing the
distinguished column in the second frame. -/
private lemma frames_join_or_reverse (k : Fin n) {A B : Sq 𝕜 n}
    (ha : A ∈ frames 𝕜 n) (hb : B ∈ frames 𝕜 n) :
    JoinedIn (frames 𝕜 n) A B ∨ JoinedIn (frames 𝕜 n) A (reverseCol k B) := by
  have aux (D : Finset (Fin n)) (hk : k ∉ D) :
      ∀ X ∈ frames 𝕜 n, ∀ Y ∈ frames 𝕜 n,
        (∀ j, j ≠ k → j ∉ D → X.col j = Y.col j) →
        JoinedIn (frames 𝕜 n) X Y ∨ JoinedIn (frames 𝕜 n) X (reverseCol k Y) := by
    induction D using Finset.induction_on with
    | empty =>
      intro X hX Y hY he
      have hs : Set.EqOn X.col Y.col (Set.univ \ {k}) :=
        fun j hj => he j hj.2 (by simp)
      have hy := linearIndependent_iff_notMem_span.mp ((mem_frames_iff Y).mp hY) k
      rw [← hs.image_eq] at hy
      obtain ⟨z,hz,hp⟩ := move_signed hX k hy
      have hu : X.updateCol k z = Y.updateCol k z := by
        apply Matrix.ext_col
        intro j
        by_cases hj : j = k
        · subst j; simp [col_update]
        rw [col_update, col_update, Function.update_of_ne hj, Function.update_of_ne hj]
        exact he j hj (by simp)
      rw [hu] at hp
      rcases hz with rfl|rfl
      · rw [update_col_self] at hp
        exact Or.inl hp
      · exact Or.inr hp
    | @insert i D _ ih =>
      intro X hX Y hY he
      have hik : i ≠ k := by rintro rfl; exact hk (Finset.mem_insert_self _ _)
      have hx := linearIndependent_iff_notMem_span.mp ((mem_frames_iff X).mp hX) i
      have hy := linearIndependent_iff_notMem_span.mp ((mem_frames_iff Y).mp hY) i
      obtain ⟨w,hwx,hwy⟩ := common_outside hx hy
      obtain ⟨X',px,hix,hex⟩ := move_except hX hik hwx
      obtain ⟨Y',py,hiy,hey⟩ := move_except hY hik hwy
      have he' (j : Fin n) (hjk : j ≠ k) (hj : j ∉ D) : X'.col j = Y'.col j := by
        by_cases hji : j = i
        · rw [hji,hix,hiy]
        rw [hex j hji hjk, hey j hji hjk, he j hjk (by simp [hj,hji])]
      rcases ih (fun h => hk (Finset.mem_insert_of_mem h)) X' px.mem.2 Y' py.mem.2 he' with h|h
      · exact Or.inl (px.trans (h.trans py.symm))
      · exact Or.inr (px.trans (h.trans (joined_reverseCol k py.symm)))
  exact aux (Finset.univ.erase k) (Finset.notMem_erase _ _) A ha B hb fun j hj h =>
    (h (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)).elim

private noncomputable def onesRaw (A : Sq 𝕜 n) : Raw 𝕜 n n := fun i => (1, A.col i)

private lemma onesRaw_robust {A : Sq 𝕜 n} (hA : A ∈ frames 𝕜 n) :
    onesRaw A ∈ robustLocus rawMap :=
  raw_full_rank_robust ((raw_full_rank_iff (onesRaw A)).mpr
    ⟨(mem_frames_iff A).mp hA, fun _ => one_ne_zero⟩)

private lemma onesRaw_joined {A B : Sq 𝕜 n} (h : JoinedIn (frames 𝕜 n) A B) :
    JoinedIn (robustLocus rawMap) (onesRaw A) (onesRaw B) := by
  have hc : Continuous (onesRaw (𝕜 := 𝕜) (n := n)) :=
    continuous_pi fun i => continuous_const.prodMk (continuous_col i)
  apply (h.map hc.continuousOn).mono
  rintro _ ⟨M,hM,rfl⟩
  exact onesRaw_robust hM

private lemma raw_square_frame_mem {P : Raw 𝕜 n n} (hP : P ∈ robustLocus rawMap) :
    frame P ∈ frames 𝕜 n := (raw_square_det_iff P).mp (raw_robust_independent le_rfl hP)

private lemma weight_to_one {P : Raw 𝕜 n n} (hP : P ∈ robustLocus rawMap)
    (ha : ∀ i, (P i).1 ≠ 0) (i : Fin n) :
    JoinedIn (robustLocus rawMap) P (Function.update P i (1, (P i).2)) := by
  let f := fun t : unitInterval =>
    Function.update P i ((1 - (t : ℝ)) * (P i).1 + (t : ℝ), (P i).2)
  have hc : Continuous f := (continuous_update i).comp (continuous_const.prodMk
    ((((continuous_const.sub continuous_subtypeVal).mul continuous_const).add
      continuous_subtypeVal).prodMk continuous_const))
  have h0 : f 0 = P := by simp [f]
  have h1 : f 1 = Function.update P i (1, (P i).2) := by simp [f]
  refine ⟨⟨⟨f,hc⟩,h0,h1⟩, fun t => ?_⟩
  have he : (fun j => (f t j).2) = fun j => (P j).2 := by
    funext j
    by_cases hj : j = i
    · subst j; simp [f]
    · simp [f, Function.update_of_ne hj]
  change f t ∈ robustLocus rawMap
  apply raw_square_robust
  · rw [he]; exact raw_robust_independent le_rfl hP
  · exact ⟨i,fun j hj => by simpa only [f, Function.update_of_ne hj] using ha j⟩

private lemma weights_to_one {P : Raw 𝕜 n n} (hP : P ∈ robustLocus rawMap) :
    JoinedIn (robustLocus rawMap) P (onesRaw (frame P)) := by
  have aux (D : Finset (Fin n)) :
      ∀ Q ∈ robustLocus (rawMap (𝕜 := 𝕜) (n := n) (m := n)), (∀ i, (Q i).1 ≠ 0) →
        (∀ i, i ∉ D → (Q i).1 = 1) →
        JoinedIn (robustLocus rawMap) Q (onesRaw (frame Q)) := by
    induction D using Finset.induction_on with
    | empty =>
      intro Q hQ _ h
      have he : onesRaw (frame Q) = Q := funext fun i =>
        Prod.ext (h i (by simp)).symm rfl
      rw [he]
      exact JoinedIn.refl hQ
    | @insert i D _ ih =>
      intro Q hQ ha h
      have hp := weight_to_one hQ ha i
      let Q' := Function.update Q i (1, (Q i).2)
      have he : frame Q' = frame Q := by
        ext k j
        by_cases hj : j = i
        · subst j; simp [frame, Q']
        simp [frame, Q', Function.update_of_ne hj]
      rw [← he]
      refine hp.trans (ih Q' hp.mem.2 ?_ ?_)
      · intro j
        by_cases hj : j = i
        · subst j; simp [Q']
        simpa only [Q',Function.update_of_ne hj] using ha j
      · intro j hj
        by_cases hji : j = i
        · subst j; simp [Q']
        simpa only [Q',Function.update_of_ne hji] using h j (by simp [hji,hj])
  have hp : JoinedIn (robustLocus rawMap) P (fillWeights P 1) := by
    let f := fun t : unitInterval => fillWeights P t
    have hc : Continuous f := (continuous_fillWeights P).comp continuous_subtypeVal
    refine ⟨⟨⟨f,hc⟩,fillWeights_zero _,rfl⟩,fun t => ?_⟩
    change fillWeights P t ∈ robustLocus rawMap
    by_cases ht : (t : ℝ) = 0
    · rw [ht, fillWeights_zero]; exact hP
    exact raw_full_rank_robust ((raw_full_rank_iff _).mpr
      ⟨raw_robust_independent le_rfl (P := P) hP, fillWeights_ne P ht⟩)
  exact hp.trans (aux Finset.univ _ hp.mem.2 (fillWeights_ne P one_ne_zero)
    fun i hi => (hi (Finset.mem_univ i)).elim)

/-- Reverse a raw column while leaving all weights unchanged. -/
noncomputable def rawReverse (i : Fin n) (P : Raw 𝕜 n n) : Raw 𝕜 n n :=
  fun j => ((P j).1, if j = i then -(P j).2 else (P j).2)

private lemma rawReverse_frame (i : Fin n) (P : Raw 𝕜 n n) :
    frame (rawReverse i P) = reverseCol i (frame P) := by
  ext a b
  by_cases h : b = i
  · subst b; simp [frame,rawReverse,reverseCol,updateCol_self]
  simp [frame,rawReverse,reverseCol,h]

lemma rawReverse_det (i : Fin n) (P : Raw 𝕜 n n) :
    (frame (rawReverse i P)).det = -(frame P).det := by
  rw [rawReverse_frame, det_reverseCol]

lemma rawReverse_robust (i : Fin n) {P : Raw 𝕜 n n} (hP : P ∈ robustLocus rawMap) :
    rawReverse i P ∈ robustLocus rawMap := by
  rw [raw_square_robust_iff, raw_square_det_iff, rawReverse_det, neg_ne_zero]
  rw [raw_square_robust_iff, raw_square_det_iff] at hP
  exact hP

lemma rawReverse_output (i : Fin n) (P : Raw 𝕜 n n) :
    rawMap (rawReverse i P) = rawMap P := by
  have he : collapse (rawReverse i P) = collapse P := by
    funext j
    apply Subtype.ext
    by_cases hj : j = i
    · subst j
      have hz : rankOne (-(P i).2) = rankOne (P i).2 := by ext a b; simp [rankOne_apply]
      simp only [collapse,rawReverse,↓reduceIte,mkAtom_coe,hz]
    · simp [collapse,rawReverse,hj]
  rw [rawMap, he]
  rfl

/-- Connectivity up to one arbitrary choice of column sign. -/
theorem raw_square_join_or_reverse (k : Fin n) {P Q : Raw 𝕜 n n}
    (hP : P ∈ robustLocus rawMap) (hQ : Q ∈ robustLocus rawMap) :
    JoinedIn (robustLocus rawMap) P Q ∨
      JoinedIn (robustLocus rawMap) P (rawReverse k Q) := by
  have hp := weights_to_one hP
  rcases frames_join_or_reverse k (raw_square_frame_mem hP) (raw_square_frame_mem hQ) with h|h
  · exact Or.inl (hp.trans ((onesRaw_joined h).trans (weights_to_one hQ).symm))
  · have hq := weights_to_one (rawReverse_robust k hQ)
    rw [rawReverse_frame] at hq
    exact Or.inr (hp.trans ((onesRaw_joined h).trans hq.symm))

/-- Complex phases remove the final sign ambiguity. -/
theorem raw_square_join_complex {P Q : Raw ℂ n n} (hn : 1 ≤ n)
    (hP : P ∈ robustLocus rawMap) (hQ : Q ∈ robustLocus rawMap) :
    JoinedIn (robustLocus rawMap) P Q := by
  let i : Fin n := ⟨0,hn⟩
  rcases raw_square_join_or_reverse i hP hQ with h|h
  · exact h
  let A := frame Q
  let phase := fun t : unitInterval => Complex.exp (((t : ℝ) : ℂ) * (Real.pi * Complex.I))
  let f := fun t => A.updateCol i (phase t • A.col i)
  have hc : Continuous phase :=
    ((Complex.continuous_ofReal.comp continuous_subtypeVal).mul continuous_const).cexp
  have hf : Continuous f := Continuous.matrix_updateCol i continuous_const
    (hc.smul continuous_const)
  have h0 : f 0 = A := by simp [f, phase, update_col_self]
  have h1 : f 1 = reverseCol i A := by simp [f, phase, Complex.exp_pi_mul_I, reverseCol]
  have hp : JoinedIn (frames ℂ n) A (reverseCol i A) := by
    refine ⟨⟨⟨f,hf⟩,h0,h1⟩,fun t => ?_⟩
    change (A.updateCol i (phase t • A.col i)).det ≠ 0
    rw [det_updateCol_smul, update_col_self]
    exact mul_ne_zero (Complex.exp_ne_zero _) (raw_square_frame_mem hQ)
  have hr := weights_to_one (rawReverse_robust i hQ)
  rw [rawReverse_frame] at hr
  exact h.trans (hr.trans ((onesRaw_joined hp.symm).trans (weights_to_one hQ).symm))

end StructureCompetition.RankOneAtom
