module

public import StructureCompetition.MatrixPolynomial.MaximalCover

/-!
# A strict and unbounded gap (§2)

The quintic `3 X^5 - 145 X^3 + 1500 X` has three maximal ranges, but the
two half-lines suffice. In dimension `n` the quotient of the antichain
size by the optimum is `(n + 2) / 2`. We use an integral identity to
express the ratio without rounding.
-/

@[expose] public section

namespace StructureCompetition.MatrixPolynomial

open Polynomial

section MaximalAlphabet

variable {P : OddPosLeadPoly} {m : ℕ}

/-- Strict endpoint order and domination of all branches already imply
maximality. This criterion is convenient for explicit examples. -/
def MaximalAlphabet.ofDominating (e : Fin m → Fin (P.numExtr + 1))
    (hlo : StrictMono fun i => (P.closedRange (e i)).lo)
    (hhi : StrictMono fun i => (P.closedRange (e i)).hi)
    (hdom : ∀ k, ∃ i, (P.closedRange k).toSet ⊆ (P.closedRange (e i)).toSet) :
    MaximalAlphabet P m where
  letter := e
  lo := hlo
  hi := hhi
  dominates := hdom
  maximal i := by
    rw [P.mem_maximalScalarRanges_iff]
    intro k h
    obtain ⟨j, hj⟩ := hdom k
    have hsub := ClosedInterval.toSet_subset_iff.mp (h.trans hj)
    have heq : i = j := le_antisymm (hhi.le_iff_le.mp hsub.2) (hlo.le_iff_le.mp hsub.1)
    exact heq.symm ▸ hj

lemma MaximalAlphabet.two_le_tau (e : MaximalAlphabet P m) (hm : 2 ≤ m) : 2 ≤ P.tau := by
  by_contra! h
  obtain ⟨f, hf⟩ := e.exists_minimum_subalphabet
  let a : Fin m := ⟨0, by omega⟩
  let b : Fin m := ⟨1, by omega⟩
  let j : Fin P.tau := ⟨0, P.tau_pos⟩
  have hall (i : Fin m) : i = f j := by
    apply e.subset_iff.mp
    intro x _
    obtain ⟨k, hk⟩ := hf x
    have hkj : k = j := Fin.ext (by omega)
    exact hkj ▸ hk
  have hab : a = b := (hall a).trans (hall b).symm
  exact absurd (congrArg Fin.val hab) (by decide : (0 : ℕ) ≠ 1)

end MaximalAlphabet

private lemma gap_natDegree_lt :
    (C (145 : ℝ) * X ^ 3 - C 1500 * X).natDegree < (C (3 : ℝ) * X ^ 5).natDegree := by
  apply lt_of_le_of_lt (natDegree_sub_le _ _)
  norm_num [natDegree_C_mul_X_pow, natDegree_C_mul]

/-- A specific odd polynomial for which keeping all maximal ranges is wasteful. -/
noncomputable def gapQuintic : OddPosLeadPoly where
  p := C 3 * X ^ 5 - (C 145 * X ^ 3 - C 1500 * X)
  odd_deg := by
    rw [natDegree_sub_eq_left_of_natDegree_lt gap_natDegree_lt,
      natDegree_C_mul_X_pow _ _ (by norm_num)]
    exact ⟨2, rfl⟩
  pos_lead := by
    rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree gap_natDegree_lt),
      leadingCoeff_C_mul_X_pow]
    norm_num

theorem gapQuintic_natDegree : gapQuintic.p.natDegree = 5 := by
  unfold gapQuintic
  dsimp only
  rw [natDegree_sub_eq_left_of_natDegree_lt gap_natDegree_lt,
    natDegree_C_mul_X_pow _ _ (by norm_num)]

private lemma gap_isLocalExtr (a : ℝ) (ha : a = -5 ∨ a = -2 ∨ a = 2 ∨ a = 5) :
    IsLocalExtr gapQuintic.p.eval a := by
  let q := fun x : ℝ =>
    3 * (x ^ 3 + 2 * a * x ^ 2 + 3 * a ^ 2 * x + 4 * a ^ 3) - 145 * (x + 2 * a)
  have hq : ContinuousAt q a := by unfold q; fun_prop
  have hne : q a ≠ 0 := by rcases ha with rfl | rfl | rfl | rfl <;> norm_num [q]
  have hfac (x : ℝ) : gapQuintic.p.eval x - gapQuintic.p.eval a = (x - a)^2 * q x := by
    simp only [gapQuintic, eval_sub, eval_mul, eval_C, eval_pow, eval_X, q]
    rcases ha with rfl | rfl | rfl | rfl <;> ring
  rcases lt_or_gt_of_ne hne with h | h
  · right
    filter_upwards [hq.tendsto.eventually_lt_const h] with x hx
    exact sub_nonpos.mp ((hfac x).trans_le (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hx.le))
  · left
    filter_upwards [hq.tendsto.eventually_const_lt h] with x hx
    exact sub_nonneg.mp ((mul_nonneg (sq_nonneg _) hx.le).trans_eq (hfac x).symm)

private noncomputable def gapPoints : Fin 4 → ℝ := ![-5, -2, 2, 5]

private lemma gapPoints_strict : StrictMono gapPoints := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i <;> norm_num [gapPoints]

private lemma gapPoints_mem (i : Fin 4) : gapPoints i ∈ gapQuintic.extrFinset := by
  rw [OddPosLeadPoly.mem_extrFinset]
  apply gap_isLocalExtr
  fin_cases i <;> norm_num [gapPoints]

theorem gapQuintic_numExtr : gapQuintic.numExtr = 4 := by
  have hsub : Finset.univ.image gapPoints ⊆ gapQuintic.extrFinset :=
    Finset.image_subset_iff.mpr fun i _ => gapPoints_mem i
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ gapPoints_strict.injective, Finset.card_univ,
    Fintype.card_fin] at hle
  have h := gapQuintic.card_extrFinset_le
  rw [gapQuintic_natDegree] at h
  exact le_antisymm h hle

private lemma gap_critical_value (j : Fin gapQuintic.numExtr) :
    gapQuintic.p.eval (gapQuintic.extrPt j) =
      if j.val = 0 then 1250 else if j.val = 1 then -1936 else if j.val = 2 then 1936 else -1250 := by
  let i : Fin 4 := ⟨j.val, by have := gapQuintic_numExtr; omega⟩
  have he := Finset.orderEmbOfFin_unique (s := gapQuintic.extrFinset) gapQuintic_numExtr
    gapPoints_mem gapPoints_strict
  have hji : gapQuintic.extrPt j = gapPoints i := by
    rw [he]
    exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
  rw [hji]
  have hj : j.val = i.val := rfl
  rw [hj]
  generalize i = k
  fin_cases k <;> norm_num [gapPoints, gapQuintic]

private def gapBranch (i : Fin 5) : Fin (gapQuintic.numExtr + 1) :=
  ⟨i.val, by have := gapQuintic_numExtr; omega⟩

private noncomputable def gapLo : Fin 5 → EReal := ![⊥, ↑(-1936 : ℝ), ↑(-1936 : ℝ), ↑(-1250 : ℝ), ↑(-1250 : ℝ)]
private noncomputable def gapHi : Fin 5 → EReal := ![↑(1250 : ℝ), ↑(1250 : ℝ), ↑(1936 : ℝ), ↑(1936 : ℝ), ⊤]

private lemma gap_endpoints (i : Fin 5) :
    (gapQuintic.closedRange (gapBranch i)).lo = gapLo i ∧
    (gapQuintic.closedRange (gapBranch i)).hi = gapHi i := by
  unfold OddPosLeadPoly.closedRange
  dsimp only [gapBranch]
  have h := gapQuintic_numExtr
  fin_cases i <;> dsimp only <;> split_ifs <;> try omega
  all_goals norm_num [gap_critical_value, gapLo, gapHi, h, min_def, max_def, ← EReal.coe_neg]

private def gapLetter (i : Fin 3) := gapBranch ((![0, 2, 4] : Fin 3 → Fin 5) i)

private lemma gap_alphabet : Nonempty (MaximalAlphabet gapQuintic 3) := by
  refine ⟨MaximalAlphabet.ofDominating gapLetter ?_ ?_ ?_⟩
  · rw [Fin.strictMono_iff_lt_succ]
    intro i
    dsimp only [gapLetter]
    rw [(gap_endpoints _).1, (gap_endpoints _).1]
    fin_cases i <;> norm_num [gapLo, ← EReal.coe_neg]
  · rw [Fin.strictMono_iff_lt_succ]
    intro i
    dsimp only [gapLetter]
    rw [(gap_endpoints _).2, (gap_endpoints _).2]
    fin_cases i <;> norm_num [gapHi]
  · intro k
    let j : Fin 5 := ⟨k.val, by have := gapQuintic_numExtr; omega⟩
    have hk : k = gapBranch j := rfl
    rw [hk]
    refine ⟨(![0, 0, 1, 2, 2] : Fin 5 → Fin 3) j, ?_⟩
    rw [ClosedInterval.toSet_subset_iff]
    unfold gapLetter
    rw [(gap_endpoints _).1, (gap_endpoints _).1,
      (gap_endpoints _).2, (gap_endpoints _).2]
    generalize j = i
    fin_cases i <;> norm_num [gapLo, gapHi, ← EReal.coe_neg]

theorem gapQuintic_tau : gapQuintic.tau = 2 := by
  refine le_antisymm ?_ (gap_alphabet.some.two_le_tau (by decide))
  let T := ({gapBranch 0, gapBranch 4} : Finset (Fin (gapQuintic.numExtr + 1)))
  have hT : IsIntervalCover gapQuintic.closedRange Set.univ T := by
    intro x _
    rcases le_total x 0 with hx | hx
    · refine Set.mem_iUnion₂.mpr ⟨gapBranch 0, by simp [T], ?_⟩
      rw [ClosedInterval.mem_toSet, (gap_endpoints _).1, (gap_endpoints _).2]
      norm_num [gapLo, gapHi, ← EReal.coe_neg]
      linarith
    · refine Set.mem_iUnion₂.mpr ⟨gapBranch 4, by simp [T], ?_⟩
      rw [ClosedInterval.mem_toSet, (gap_endpoints _).1, (gap_endpoints _).2]
      norm_num [gapLo, gapHi, ← EReal.coe_neg]
      linarith
  exact (minCoverCount_le_of_cover _ _ hT).trans (by
    rw [show T = {gapBranch 0, gapBranch 4} from rfl,
      Finset.card_pair (by intro h; exact absurd (congrArg Fin.val h) (by decide : 0 ≠ 4))])

theorem gapQuintic_maximalScalarRanges :
    gapQuintic.maximalScalarRanges.ncard = 3 := gap_alphabet.some.ncard

/-- For the same fixed polynomial in every dimension, only `n + 1` out of
`choose (n + 2) 2` distinct maximal closures are needed. -/
theorem gapQuintic_counts (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    IsLeast {j : ℕ | ∃ T : Finset (Set (HermitianMat 𝕜 n)),
      (T : Set (Set (HermitianMat 𝕜 n))) ⊆ gapQuintic.maximalClosedOutputs 𝕜 n ∧
      ⋃₀ (T : Set (Set (HermitianMat 𝕜 n))) = Set.univ ∧ T.card = j} (n + 1) ∧
    (gapQuintic.maximalClosedOutputs 𝕜 n).ncard = Nat.choose (n + 2) 2 := by
  constructor
  · have h := gapQuintic.minimum_cover_maximalClosedOutputs 𝕜 n
    rw [gapQuintic_tau, show n + 2 - 1 = n + 1 by omega, Nat.choose_symm_add,
      Nat.choose_one_right] at h
    exact h
  · rw [gapQuintic.ncard_maximalClosedOutputs, gapQuintic_maximalScalarRanges,
      show n + 3 - 1 = n + 2 by omega, Nat.choose_symm_add]

theorem gapQuintic_ratio (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    (gapQuintic.maximalClosedOutputs 𝕜 n).ncard * 2 = (n + 2) * (n + 1) := by
  rw [(gapQuintic_counts 𝕜 n).2]
  have h := Nat.add_one_mul_choose_eq (n + 1) 1
  rw [Nat.choose_one_right] at h
  exact h.symm

/-- No constant factor bounds the maximal family by a smallest covering
family, even when the scalar polynomial is fixed and only the size varies. -/
theorem gapQuintic_unbounded (𝕜 : Type*) [RCLike 𝕜] (M : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ M * Nat.choose (n + gapQuintic.tau - 1) n <
      (gapQuintic.maximalClosedOutputs 𝕜 n).ncard := by
  let n := 2 * M + 1
  refine ⟨n, by omega, ?_⟩
  rw [gapQuintic_tau, show n + 2 - 1 = n + 1 by omega, Nat.choose_symm_add,
    Nat.choose_one_right]
  apply (Nat.mul_lt_mul_right (by decide : 0 < 2)).mp
  rw [gapQuintic_ratio, mul_right_comm]
  exact (Nat.mul_lt_mul_right (Nat.succ_pos n)).mpr (by omega)

end StructureCompetition.MatrixPolynomial
