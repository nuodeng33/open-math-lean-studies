module

public import StructureCompetition.Symmetric.RawSquare
public import StructureCompetition.Symmetric.RawThin

@[expose] public section
open scoped Matrix Matrix.Norms.Elementwise Topology
open Filter Matrix
namespace StructureCompetition.RankOneAtom
open HermMat
variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-! The two inactive directions i and j cannot both be retained in lifts of
a small off-diagonal perturbation. The adjugate identity works even when
other weights vanish and the perturbed output is itself singular. -/

private noncomputable def exchangePair (𝕜 : Type*) [RCLike 𝕜] (i j : Fin n) : HermMat 𝕜 n :=
  ⟨single i j 1 + single j i 1, by
    change ((single i j 1 + single j i 1 : Matrix (Fin n) (Fin n) 𝕜)ᴴ) = _
    rw [conjTranspose_add, conjTranspose_single, conjTranspose_single, star_one, add_comm]⟩

private noncomputable def exchangeTest (i j : Fin n) (B : Matrix (Fin n) (Fin n) 𝕜) : 𝕜 :=
  B.adjugate i i * star (B i i) - B.adjugate i j * star (B j i)

private lemma continuous_exchangeTest (i j : Fin n) :
    Continuous (exchangeTest (𝕜 := 𝕜) i j) := by
  have hc (a b : Fin n) : Continuous (fun B : Matrix (Fin n) (Fin n) 𝕜 => B a b) :=
    (continuous_apply b).comp (continuous_apply a)
  have h (a b : Fin n) : Continuous (fun B : Matrix (Fin n) (Fin n) 𝕜 => B.adjugate a b) :=
    (hc a b).comp continuous_id.matrix_adjugate
  exact ((h i i).mul (hc i i).star).sub ((h i j).mul (hc j i).star)

private lemma exchangeTest_vanish (B : Matrix (Fin n) (Fin n) 𝕜)
    {i j : Fin n} (hij : i ≠ j) (a b : Fin n → 𝕜) (hi : a i = 0) (hj : a j = 0)
    {t : 𝕜} (ht : t ≠ 0)
    (he : B * diagonal b * Bᴴ = diagonal a + t • (exchangePair 𝕜 i j).1) :
    exchangeTest i j B = 0 := by
  have h := congrArg (B.adjugate * ·) he
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul, exchangePair] at h
  simp only [Matrix.mul_add] at h
  have hii := congrArg (fun M : Matrix (Fin n) (Fin n) 𝕜 => M i i) h
  have hij' := congrArg (fun M : Matrix (Fin n) (Fin n) 𝕜 => M i j) h
  simp only [Matrix.smul_apply, smul_eq_mul, diagonal_mul, conjTranspose_apply,
    Matrix.add_apply, mul_diagonal, hi, hj, mul_zero, zero_add,
    mul_single_apply_of_ne _ _ _ _ _ hij, mul_single_apply_of_ne _ _ _ _ _ hij.symm,
    mul_single_apply_same, mul_one, add_zero] at hii hij'
  apply sub_eq_zero.mpr
  apply mul_left_cancel₀ ht
  rw [← mul_assoc, ← mul_assoc t, ← hij', ← hii]
  ring

/-- SYMMETRIC, raw square parameters. For an independent frame even
pointwise openness fails at two zero coefficients. No assumptions are
made on any of the other weights. -/
theorem raw_square_not_open_of_two_zeros {P : Raw 𝕜 n n}
    (hind : LinearIndependent 𝕜 (fun i => (P i).2)) {i j : Fin n}
    (hij : i ≠ j) (hi : (P i).1 = 0) (hj : (P j).1 = 0) :
    P ∉ openLocus rawMap := by
  let F := frame P
  let B := fun Q : Raw 𝕜 n n => F⁻¹ * frame Q
  have hF : IsUnit F := linearIndependent_col_iff_isUnit.mp hind
  have hd : IsUnit F.det := (isUnit_iff_isUnit_det F).mp hF
  have hc : Continuous B := continuous_const.matrix_mul raw_square_frame_continuous
  have h0 : B P = 1 := nonsing_inv_mul _ hd
  let U := {Q | exchangeTest i j (B Q) ≠ 0}
  have hu : U ∈ 𝓝 P := by
    apply ((continuous_exchangeTest i j).comp hc).continuousAt.eventually_ne
    simp [h0, exchangeTest, Matrix.one_apply, hij]
  intro ho
  have hu' := ho U hu
  rw [closure_raw_range, rankLocus_univ le_rfl, nhdsWithin_univ] at hu'
  let C := exchangePair 𝕜 i j
  let Y := fun t : ℝ => rawMap P + t • conjHerm F C
  have ht : Tendsto Y (𝓝[>] (0 : ℝ)) (𝓝 (rawMap P)) := by
    have hc' : Continuous Y := continuous_const.add (continuous_id.smul continuous_const)
    simpa [Y] using (hc'.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have hv : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ Y t ∈ rawMap '' U :=
    Eventually.and self_mem_nhdsWithin (ht.eventually hu')
  obtain ⟨t,ht0,Q,hQ,hY⟩ := hv.exists
  apply hQ
  apply exchangeTest_vanish (B Q) hij (fun k => ((P k).1 : 𝕜)) (fun k => ((Q k).1 : 𝕜))
    (by simp [hi]) (by simp [hj]) (RCLike.ofReal_ne_zero.mpr ht0.ne' : (t : 𝕜) ≠ 0)
  have hB : F * B Q = frame Q := mul_nonsing_inv_cancel_left _ _ hd
  apply hF.mul_left_cancel
  apply ((isUnit_conjTranspose F).mpr hF).mul_right_cancel
  rw [← Matrix.mul_assoc F, ← Matrix.mul_assoc F, hB, Matrix.mul_assoc, ← conjTranspose_mul,
    hB, ← raw_factor, hY]
  simp only [Y, coe_add, raw_factor, coe_smul, conjHerm_coe, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, F, C]

/-- The zero set has cardinality at most one. This version includes the
empty frame without requiring an exceptional index. -/
theorem raw_square_open_iff {P : Raw 𝕜 n n}
    (hind : LinearIndependent 𝕜 (fun i => (P i).2)) :
    P ∈ openLocus rawMap ↔ {i | (P i).1 = 0}.Subsingleton := by
  constructor
  · intro ho i hi j hj
    by_contra hij
    exact raw_square_not_open_of_two_zeros hind hij hi hj ho
  · intro hs
    by_cases h : ∃ i, (P i).1 = 0
    · obtain ⟨i,hi⟩ := h
      exact raw_square_open hind ⟨i, fun j hj h0 => hj (hs h0 hi)⟩
    · exact raw_full_rank_open ((raw_full_rank_iff P).mpr ⟨hind, not_exists.mp h⟩)

/-- Classification of the robust locus in unrestricted square coordinates. -/
theorem raw_square_robust_iff (P : Raw 𝕜 n n) :
    P ∈ robustLocus rawMap ↔
      LinearIndependent 𝕜 (fun i => (P i).2) ∧ {i | (P i).1 = 0}.Subsingleton := by
  constructor
  · intro hr
    have hind := raw_robust_independent le_rfl hr
    exact ⟨hind, (raw_square_open_iff hind).mp (robustLocus_subset_openLocus rawMap hr)⟩
  · rintro ⟨hind,hs⟩
    by_cases h : ∃ i, (P i).1 = 0
    · obtain ⟨i,hi⟩ := h
      exact raw_square_robust hind ⟨i, fun j hj h0 => hj (hs h0 hi)⟩
    · exact raw_full_rank_robust ((raw_full_rank_iff P).mpr ⟨hind, not_exists.mp h⟩)

end StructureCompetition.RankOneAtom
