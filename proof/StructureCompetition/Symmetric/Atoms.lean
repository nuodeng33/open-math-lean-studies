module

public import StructureCompetition.Symmetric.Spectral
public import Mathlib.Topology.Connected.PathConnected

/-!
# Rank-One Hermitian Atoms and the Effective Sum Map

Formalizes the effective input space `RankOneAtom 𝕜 n`, the sum map `effMap 𝕜 n m`,
sign decomposition, local constancy of signs off zero, contractibility of the input space,
exact range `rankLocus 𝕜 n m`, minimum cost = rank, and the slot inertia bounds
`i_+(∑ A_i) ≤ p` and `i_-(∑ A_i) ≤ q`.
-/

@[expose] public section

open scoped BigOperators Matrix Matrix.Norms.Elementwise
open Matrix

namespace StructureCompetition

open HermMat

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Rank-at-most-1 Hermitian matrix (effective input slot). -/
abbrev RankOneAtom (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :=
  { A : HermMat 𝕜 n // Matrix.rank A.1 ≤ 1 }

namespace RankOneAtom

variable {n : ℕ}

noncomputable instance : Zero (RankOneAtom 𝕜 n) :=
  ⟨⟨0, by simp [Matrix.rank_zero]⟩⟩

@[simp] lemma coe_zero : ((0 : RankOneAtom 𝕜 n) : HermMat 𝕜 n) = 0 := rfl

lemma rank_rankOne_le_one (u : Fin n → 𝕜) : Matrix.rank (rankOne u).1 ≤ 1 := by
  have hsub : Submodule.span 𝕜 (Set.range (rankOne u).1.col) ≤ Submodule.span 𝕜 ({u} : Set (Fin n → 𝕜)) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hcol : (rankOne u).1.col j = (star (u j)) • u := by
      ext i; simp [Matrix.col_apply, rankOne_apply, mul_comm]
    rw [hcol]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
  have hle : Matrix.rank (rankOne u).1 ≤
      Module.finrank 𝕜 (Submodule.span 𝕜 ({u} : Set (Fin n → 𝕜))) :=
    Submodule.finrank_mono hsub
  have h1 : Module.finrank 𝕜 (Submodule.span 𝕜 ({u} : Set (Fin n → 𝕜))) ≤ 1 := by
    have : ({u} : Set (Fin n → 𝕜)) = Set.range (fun _ : Unit => u) := by ext x; simp
    rw [this]
    exact (finrank_span_le_card _).trans (by simp)
  exact hle.trans h1

lemma rank_smul_le (r : ℝ) (Y : HermMat 𝕜 n) :
    Matrix.rank (r • Y).1 ≤ Matrix.rank Y.1 := by
  rw [coe_smul]
  have hsub : Submodule.span 𝕜 (Set.range ((r : 𝕜) • Y.1).col) ≤
      Submodule.span 𝕜 (Set.range Y.1.col) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hcol : ((r : 𝕜) • Y.1).col j = (r : 𝕜) • Y.1.col j := by
      ext i; simp [Matrix.col_apply, RCLike.real_smul_eq_coe_mul]
    rw [hcol]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  exact Submodule.finrank_mono hsub

/-- Real scalar multiplication on `RankOneAtom 𝕜 n`. -/
noncomputable def smulAtom (r : ℝ) (A : RankOneAtom 𝕜 n) : RankOneAtom 𝕜 n :=
  ⟨r • A.1, (rank_smul_le r A.1).trans A.2⟩

/-- Construct a rank-≤1 atom `a • (u u^*)`. -/
noncomputable def mkAtom (a : ℝ) (u : Fin n → 𝕜) : RankOneAtom 𝕜 n :=
  ⟨a • rankOne u, (rank_smul_le a (rankOne u)).trans (rank_rankOne_le_one u)⟩

@[simp] lemma mkAtom_coe (a : ℝ) (u : Fin n → 𝕜) :
    (mkAtom a u).1 = a • rankOne u := rfl

lemma continuous_mkAtom : Continuous (fun p : ℝ × (Fin n → 𝕜) => mkAtom p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_fst.smul (continuous_rankOne.comp continuous_snd)

lemma continuous_smulAtom : Continuous (fun p : ℝ × RankOneAtom 𝕜 n => smulAtom p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)

/-- The effective sum map `(A_1, ..., A_m) ↦ ∑_i A_i`. -/
noncomputable def effMap (𝕜 : Type*) [RCLike 𝕜] (n m : ℕ) (A : Fin m → RankOneAtom 𝕜 n) : HermMat 𝕜 n :=
  ∑ i : Fin m, (A i).1

private lemma continuous_sum_aux {X M ι : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) (f : ι → X → M)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma continuous_effMap (m : ℕ) : Continuous (effMap 𝕜 n m) :=
  continuous_sum_aux Finset.univ (fun i (A : Fin m → RankOneAtom 𝕜 n) => (A i).1) fun i _ =>
    continuous_subtypeVal.comp (continuous_apply i)

/-- Real trace of an atom. -/
noncomputable def atomTrace (A : RankOneAtom 𝕜 n) : ℝ :=
  RCLike.re (Matrix.trace A.1.1)

lemma continuous_atomTrace : Continuous (atomTrace (𝕜 := 𝕜) (n := n)) := by
  unfold atomTrace
  have htr : Continuous (fun M : Matrix (Fin n) (Fin n) 𝕜 => Matrix.trace M) :=
    continuous_sum_aux Finset.univ (fun i (M : Matrix (Fin n) (Fin n) 𝕜) => M i i) fun i _ =>
      (continuous_apply i).comp (continuous_apply i)
  exact RCLike.continuous_re.comp (htr.comp (continuous_subtypeVal.comp continuous_subtypeVal))

lemma re_trace_eq_sum_eigDesc (Y : HermMat 𝕜 n) :
    RCLike.re (Matrix.trace Y.1) = ∑ k : Fin n, eigDesc Y k := by
  conv_lhs => rw [spectral_sum Y]
  rw [coe_sum]
  have htr_sum : Matrix.trace (∑ i : Fin n, (eigDesc Y i • rankOne (eigBasis Y i).ofLp).1) =
      ∑ i : Fin n, Matrix.trace (eigDesc Y i • rankOne (eigBasis Y i).ofLp).1 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply]
    exact Finset.sum_comm
  rw [htr_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coe_smul, Matrix.trace_smul, smul_eq_mul, ← RCLike.real_smul_eq_coe_mul, RCLike.smul_re,
    re_trace_rankOne]
  have hnorm : ∑ i : Fin n, ‖(eigBasis Y k).ofLp i‖ ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq (eigBasis Y k)
    rw [(eigBasis Y).orthonormal.1 k, one_pow] at this
    simpa [Real.norm_eq_abs, sq_abs] using this.symm
  rw [hnorm, mul_one]

/-- Every rank-≤1 atom has at most one nonzero eigenvalue, so `A = σ • u u^*` with `σ ∈ {1, -1}`
when `A ≠ 0`, and `atomTrace A ≠ 0` determines the sign `σ`. -/
theorem atom_decomp (A : RankOneAtom 𝕜 n) (hA : A ≠ 0) :
    (0 < atomTrace A ∧ ∃ u : Fin n → 𝕜, u ≠ 0 ∧ A.1 = rankOne u) ∨
    (atomTrace A < 0 ∧ ∃ u : Fin n → 𝕜, u ≠ 0 ∧ A.1 = -(rankOne u)) := by
  have hrank_le : posIndex A.1 + negIndex A.1 ≤ 1 := by
    rw [posIndex_add_negIndex_eq_rank]; exact A.2
  have hne : A.1 ≠ 0 := fun h => hA (Subtype.ext h)
  have hex : ∃ k : Fin n, eigDesc A.1 k ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    rw [spectral_sum A.1]
    simp [hall]
  obtain ⟨k₀, hk₀⟩ := hex
  have huniq : ∀ k : Fin n, k ≠ k₀ → eigDesc A.1 k = 0 := by
    intro k hk
    by_contra hk_ne
    have hcard : 2 ≤ (Finset.univ.filter (fun j : Fin n => eigDesc A.1 j ≠ 0)).card := by
      have hsub : ({k₀, k} : Finset (Fin n)) ⊆
          Finset.univ.filter (fun j : Fin n => eigDesc A.1 j ≠ 0) := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hj with rfl | rfl <;> assumption
      calc 2 = ({k₀, k} : Finset (Fin n)).card := (Finset.card_pair hk.symm).symm
        _ ≤ _ := Finset.card_le_card hsub
    have hrank_eq : (Finset.univ.filter (fun j : Fin n => eigDesc A.1 j ≠ 0)).card =
        posIndex A.1 + negIndex A.1 := by
      have hdisj : Disjoint
          (Finset.univ.filter (fun j : Fin n => 0 < eigDesc A.1 j))
          (Finset.univ.filter (fun j : Fin n => eigDesc A.1 j < 0)) := by
        rw [Finset.disjoint_filter]; intro j _ h1 h2; linarith
      rw [posIndex, negIndex, ← Finset.card_union_of_disjoint hdisj]
      congr 1; ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases lt_trichotomy (eigDesc A.1 j) 0 with h | h | h
      · simp [h, ne_of_lt h]
      · simp [h]
      · simp [h, ne_of_gt h]
    omega
  have hsum : A.1 = eigDesc A.1 k₀ • rankOne (eigBasis A.1 k₀).ofLp := by
    conv_lhs => rw [spectral_sum A.1]
    rw [Finset.sum_eq_single k₀]
    · intro k _ hk; simp [huniq k hk]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  have htr : atomTrace A = eigDesc A.1 k₀ := by
    unfold atomTrace
    rw [re_trace_eq_sum_eigDesc, Finset.sum_eq_single k₀]
    · intro k _ hk; exact huniq k hk
    · intro h; exact absurd (Finset.mem_univ k₀) h
  have hv_ne : (eigBasis A.1 k₀).ofLp ≠ 0 := by
    intro h0
    have := (eigBasis A.1).orthonormal.ne_zero k₀
    exact this (WithLp.ofLp_injective 2 h0)
  rcases lt_or_gt_of_ne hk₀ with hlt | hgt
  · right
    refine ⟨by linarith, (Real.sqrt (-eigDesc A.1 k₀) : 𝕜) • (eigBasis A.1 k₀).ofLp, ?_, ?_⟩
    · intro h0
      have hs : (Real.sqrt (-eigDesc A.1 k₀) : 𝕜) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (by linarith)).ne'
      exact hv_ne ((smul_eq_zero.mp h0).resolve_left hs)
    · rw [rankOne_smul, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by linarith)]
      conv_lhs => rw [hsum]
      apply HermMat.ext; simp
  · left
    refine ⟨by linarith, (Real.sqrt (eigDesc A.1 k₀) : 𝕜) • (eigBasis A.1 k₀).ofLp, ?_, ?_⟩
    · intro h0
      have hs : (Real.sqrt (eigDesc A.1 k₀) : 𝕜) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr hgt).ne'
      exact hv_ne ((smul_eq_zero.mp h0).resolve_left hs)
    · rw [rankOne_smul, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt hgt.le]
      exact hsum

lemma atomTrace_ne_zero_iff (A : RankOneAtom 𝕜 n) : atomTrace A ≠ 0 ↔ A ≠ 0 := by
  constructor
  · intro h h0; subst h0; simp [atomTrace] at h
  · intro h
    rcases atom_decomp A h with ⟨hpos, _⟩ | ⟨hneg, _⟩
    · exact hpos.ne'
    · exact hneg.ne

/-- Sign of a nonzero atom as a Boolean (`true` = positive, `false` = negative). -/
noncomputable def atomSignBool (A : RankOneAtom 𝕜 n) : Bool :=
  decide (0 < atomTrace A)

/-- Sign of an atom as a real number in `{1, -1}` (for `A ≠ 0`). -/
noncomputable def atomSignReal (A : RankOneAtom 𝕜 n) : ℝ :=
  if 0 < atomTrace A then 1 else -1

lemma isOpen_atomTrace_pos : IsOpen { A : RankOneAtom 𝕜 n | 0 < atomTrace A } :=
  isOpen_lt continuous_const continuous_atomTrace

lemma isOpen_atomTrace_neg : IsOpen { A : RankOneAtom 𝕜 n | atomTrace A < 0 } :=
  isOpen_lt continuous_atomTrace continuous_const

lemma atom_ne_zero_of_trace_pos {A : RankOneAtom 𝕜 n} (h : 0 < atomTrace A) : A ≠ 0 :=
  (atomTrace_ne_zero_iff A).mp h.ne'

lemma atom_ne_zero_of_trace_neg {A : RankOneAtom 𝕜 n} (h : atomTrace A < 0) : A ≠ 0 :=
  (atomTrace_ne_zero_iff A).mp h.ne

lemma exists_atomDir {A : RankOneAtom 𝕜 n} (hA : A ≠ 0) :
    ∃ u : Fin n → 𝕜, u ≠ 0 ∧ A.1 = atomSignReal A • rankOne u := by
  rcases atom_decomp A hA with ⟨hpos, u, hu, hEq⟩ | ⟨hneg, u, hu, hEq⟩
  · refine ⟨u, hu, ?_⟩
    simp [atomSignReal, hpos, hEq]
  · refine ⟨u, hu, ?_⟩
    simp only [atomSignReal, not_lt.mpr hneg.le, ↓reduceIte]
    apply HermMat.ext; simp [hEq]

/-- Chosen nonzero column direction for a nonzero atom (and `0` for the zero atom). -/
noncomputable def atomDir (A : RankOneAtom 𝕜 n) : Fin n → 𝕜 :=
  if h : A = 0 then 0 else Classical.choose (exists_atomDir h)

lemma atomDir_ne_zero {A : RankOneAtom 𝕜 n} (hA : A ≠ 0) : atomDir A ≠ 0 := by
  simp only [atomDir, hA, ↓reduceDIte]
  exact (Classical.choose_spec (exists_atomDir hA)).1

lemma atom_eq_signReal_smul_rankOne_dir {A : RankOneAtom 𝕜 n} (hA : A ≠ 0) :
    A.1 = atomSignReal A • rankOne (atomDir A) := by
  simp only [atomDir, hA, ↓reduceDIte]
  exact (Classical.choose_spec (exists_atomDir hA)).2

/-- Uniqueness of column direction up to a nonzero scalar: if `a • rankOne u = b • rankOne v`
with `a ≠ 0, b ≠ 0, u ≠ 0, v ≠ 0`, then `v` is a nonzero scalar multiple of `u`. -/
lemma rankOne_smul_eq_iff_collinear {a b : ℝ} {u v : Fin n → 𝕜}
    (ha : a ≠ 0) (hb : b ≠ 0) (_hu : u ≠ 0) (hv : v ≠ 0)
    (heq : a • rankOne u = b • rankOne v) :
    ∃ c : 𝕜, c ≠ 0 ∧ v = c • u := by
  have hv_norm : ∃ j, v j ≠ 0 := Function.ne_iff.mp hv
  obtain ⟨j, hj⟩ := hv_norm
  have hcol : ∀ i, (a : 𝕜) * (u i * star (u j)) = (b : 𝕜) * (v i * star (v j)) := by
    intro i
    have := congrArg (fun M : HermMat 𝕜 n => M.1 i j) heq
    simpa [coe_smul, rankOne_apply, RCLike.real_smul_eq_coe_mul] using this
  have hcoeff_ne : (b : 𝕜) * star (v j) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hb) (star_ne_zero.mpr hj)
  have hu_j_ne : u j ≠ 0 := by
    intro huj
    have h0 : ∀ i, (b : 𝕜) * (v i * star (v j)) = 0 := fun i => by
      have hi := hcol i
      rw [huj, star_zero, mul_zero, mul_zero] at hi
      exact hi.symm
    have hvj0 := h0 j
    have : v j = 0 := by
      have h1 : (b : 𝕜) * star (v j) * v j = 0 := by linear_combination hvj0
      exact (mul_eq_zero.mp h1).resolve_left hcoeff_ne
    exact hj this
  refine ⟨((a : 𝕜) * star (u j)) / ((b : 𝕜) * star (v j)), ?_, ?_⟩
  · exact div_ne_zero (mul_ne_zero (by exact_mod_cast ha) (star_ne_zero.mpr hu_j_ne)) hcoeff_ne
  · ext i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hcoeff_ne]
    have := hcol i
    linear_combination -this

/-- Path-connectedness (via contraction to `0`) of `RankOneAtom 𝕜 n`. -/
lemma isPathConnected_rankOneAtom : IsPathConnected (Set.univ : Set (RankOneAtom 𝕜 n)) := by
  refine ⟨0, trivial, fun A _ => ?_⟩
  refine ⟨⟨⟨fun t => smulAtom (t : ℝ) A, continuous_smulAtom.comp
    (continuous_subtypeVal.prodMk continuous_const)⟩, ?_, ?_⟩, fun _ => trivial⟩
  · ext i j; simp [smulAtom]
  · ext i j; simp [smulAtom]

/-- Path-connectedness of the effective input space `Fin m → RankOneAtom 𝕜 n`. -/
lemma isConnected_effInput (m : ℕ) :
    IsConnected (Set.univ : Set (Fin m → RankOneAtom 𝕜 n)) := by
  have : PathConnectedSpace (RankOneAtom 𝕜 n) :=
    ⟨⟨0⟩, fun A B => (isPathConnected_rankOneAtom.joinedIn A trivial B trivial).joined⟩
  exact isConnected_univ

/-! ### Exact range and minimum cost of `effMap` -/

lemma rank_add_le_herm (X Y : HermMat 𝕜 n) :
    Matrix.rank (X + Y).1 ≤ Matrix.rank X.1 + Matrix.rank Y.1 := by
  have hsub : Submodule.span 𝕜 (Set.range (X + Y).1.col) ≤
      Submodule.span 𝕜 (Set.range X.1.col) ⊔ Submodule.span 𝕜 (Set.range Y.1.col) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hcol : (X + Y).1.col j = X.1.col j + Y.1.col j := by
      ext i; simp [Matrix.col_apply]
    rw [hcol]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨j, rfl⟩) (Submodule.subset_span ⟨j, rfl⟩)
  calc Matrix.rank (X + Y).1
      ≤ Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range X.1.col) ⊔
          Submodule.span 𝕜 (Set.range Y.1.col) : Submodule 𝕜 _) :=
        Submodule.finrank_mono hsub
    _ ≤ Matrix.rank X.1 + Matrix.rank Y.1 := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq
          (Submodule.span 𝕜 (Set.range X.1.col)) (Submodule.span 𝕜 (Set.range Y.1.col))
        rw [← Matrix.finrank_span_range_col, ← Matrix.finrank_span_range_col]
        omega

lemma rank_sum_le_herm {ι : Type*} (s : Finset ι) (f : ι → HermMat 𝕜 n) :
    Matrix.rank (∑ i ∈ s, f i).1 ≤ ∑ i ∈ s, Matrix.rank (f i).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.rank_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (rank_add_le_herm (f a) (∑ i ∈ s, f i)).trans (Nat.add_le_add_left ih _)

/-- Exact range of `effMap 𝕜 n m` is `rankLocus 𝕜 n m = { Y | rank(Y) ≤ m }`. -/
theorem range_effMap_eq_rankLocus (m : ℕ) :
    Set.range (effMap 𝕜 n m) = rankLocus 𝕜 n m := by
  ext Y
  simp only [Set.mem_range, rankLocus, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨A, rfl⟩
    calc Matrix.rank (effMap 𝕜 n m A).1
        ≤ ∑ i : Fin m, Matrix.rank (A i).1.1 := rank_sum_le_herm Finset.univ (fun i => (A i).1)
      _ ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum fun i _ => (A i).2
      _ = m := by simp
  · intro hrank
    let S : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => eigDesc Y k ≠ 0)
    have hScard : S.card ≤ m := by
      have h1 : S.card = posIndex Y + negIndex Y := by
        have hdisj : Disjoint
            (Finset.univ.filter (fun k : Fin n => 0 < eigDesc Y k))
            (Finset.univ.filter (fun k : Fin n => eigDesc Y k < 0)) := by
          rw [Finset.disjoint_filter]; intro k _ h1 h2; linarith
        rw [posIndex, negIndex, ← Finset.card_union_of_disjoint hdisj]
        congr 1; ext k
        simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases lt_trichotomy (eigDesc Y k) 0 with h | h | h
        · simp [h, ne_of_lt h]
        · simp [h]
        · simp [h, ne_of_gt h]
      rw [h1, posIndex_add_negIndex_eq_rank]
      exact hrank
    let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp)).symm
    let A : Fin m → RankOneAtom 𝕜 n := fun i =>
      if hi : i.1 < S.card then
        mkAtom (eigDesc Y (e ⟨i.1, hi⟩).1) (eigBasis Y (e ⟨i.1, hi⟩).1).ofLp
      else 0
    refine ⟨A, ?_⟩
    unfold effMap
    have hsum1 : ∑ i : Fin m, (A i).1 =
        ∑ j : Fin S.card, eigDesc Y (e j).1 • rankOne (eigBasis Y (e j).1).ofLp := by
      have hfilt : ∑ i : Fin m, (A i).1 =
          ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < S.card), (A i).1 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i.1 < S.card <;> simp [A, hi]
      rw [hfilt]
      refine Finset.sum_bij (fun (i : Fin m) hi => (⟨i.1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi⟩ : Fin S.card))
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j _
        refine ⟨⟨j.1, lt_of_lt_of_le j.2 hScard⟩, ?_, by ext; rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact j.2
      · intro i hi
        have hi' : i.1 < S.card := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi
        simp [A, hi']
    rw [hsum1]
    have hsum2 : ∑ j : Fin S.card, eigDesc Y (e j).1 • rankOne (eigBasis Y (e j).1).ofLp =
        ∑ k ∈ S, eigDesc Y k • rankOne (eigBasis Y k).ofLp := by
      rw [← Finset.sum_coe_sort S]
      exact Equiv.sum_comp e (fun k : S => eigDesc Y k.1 • rankOne (eigBasis Y k.1).ofLp)
    rw [hsum2]
    conv_rhs => rw [spectral_sum Y]
    rw [Finset.sum_subset (Finset.subset_univ S)]
    intro k _ hk
    have hk0 : eigDesc Y k = 0 := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
      exact hk
    simp [hk0]

/-- The closed joint image at budget `m` is `rankLocus 𝕜 n m`. -/
theorem closure_range_effMap (m : ℕ) :
    closure (Set.range (effMap 𝕜 n m)) = rankLocus 𝕜 n m := by
  rw [range_effMap_eq_rankLocus, (isClosed_rankLocus m).closure_eq]

/-! ### Slot inertia bounds -/

/-- If a tuple `A : Fin m → RankOneAtom 𝕜 n` has `p` positive slots, then `posIndex (effMap A) ≤ p`. -/
theorem posIndex_effMap_le {m : ℕ} (A : Fin m → RankOneAtom 𝕜 n) :
    posIndex (effMap 𝕜 n m A) ≤
      (Finset.univ.filter (fun i : Fin m => 0 < atomTrace (A i))).card := by
  let P : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => 0 < atomTrace (A i))
  rw [posIndex_le_iff_exists_nonpos_subspace]
  let V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
    Submodule.span 𝕜 ((fun i : Fin m => WithLp.toLp 2 (atomDir (A i))) '' (P : Set (Fin m)))
  have hV_dim : Module.finrank 𝕜 V ≤ P.card := by
    have hV_eq : V = Submodule.span 𝕜 (Set.range (fun i : P => WithLp.toLp 2 (atomDir (A i.1)))) := by
      simp [V, Set.image_eq_range]
    rw [hV_eq]
    refine (finrank_span_le_card _).trans ?_
    rw [Set.toFinset_range]
    exact (Finset.card_image_le).trans_eq (by simp)
  let W : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)) := Vᗮ
  have hW_dim : n - P.card ≤ Module.finrank 𝕜 W := by
    have hsum := Submodule.finrank_add_finrank_orthogonal V
    rw [finrank_euclideanSpace_fin] at hsum
    have hW_eq : Module.finrank 𝕜 W = Module.finrank 𝕜 (Vᗮ : Submodule 𝕜 _) := rfl
    omega
  refine ⟨W, hW_dim, fun x hx => ?_⟩
  have hray_sum : rayleigh (effMap 𝕜 n m A) x = ∑ i : Fin m, rayleigh (A i).1 x := by
    unfold effMap
    have h : ∀ (s : Finset (Fin m)),
        rayleigh (∑ i ∈ s, (A i).1) x = ∑ i ∈ s, rayleigh (A i).1 x := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [rayleigh]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, rayleigh_add, ih]
    exact h Finset.univ
  rw [hray_sum]
  refine Finset.sum_nonpos fun i _ => ?_
  by_cases hAi : A i = 0
  · simp [hAi, rayleigh]
  · rw [atom_eq_signReal_smul_rankOne_dir hAi, rayleigh_smul, rayleigh_rankOne]
    by_cases hpos : 0 < atomTrace (A i)
    · have hiP : i ∈ P := by simp [P, hpos]
      have horth : inner 𝕜 (WithLp.toLp 2 (atomDir (A i))) x = 0 := by
        have hmem : WithLp.toLp 2 (atomDir (A i)) ∈ V :=
          Submodule.subset_span ⟨i, hiP, rfl⟩
        exact Submodule.inner_right_of_mem_orthogonal hmem hx
      have hdot : star (atomDir (A i)) ⬝ᵥ x.ofLp = 0 := by
        simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using horth
      simp [hdot]
    · simp only [atomSignReal, hpos, ↓reduceIte]
      nlinarith [sq_nonneg ‖star (atomDir (A i)) ⬝ᵥ x.ofLp‖]

/-- If a tuple `A : Fin m → RankOneAtom 𝕜 n` has `q` negative slots, then `negIndex (effMap A) ≤ q`. -/
theorem negIndex_effMap_le {m : ℕ} (A : Fin m → RankOneAtom 𝕜 n) :
    negIndex (effMap 𝕜 n m A) ≤
      (Finset.univ.filter (fun i : Fin m => atomTrace (A i) < 0)).card := by
  let negA : Fin m → RankOneAtom 𝕜 n := fun i => smulAtom (-1) (A i)
  have hneg_eff : effMap 𝕜 n m negA = -(effMap 𝕜 n m A) := by
    apply HermMat.ext
    simp only [effMap, negA, smulAtom, HermMat.coe_sum, HermMat.coe_neg, HermMat.coe_smul]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  rw [← posIndex_neg, ← hneg_eff]
  have h := posIndex_effMap_le negA
  refine h.trans_eq ?_
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hneg_tr : atomTrace (negA i) = -atomTrace (A i) := by
    simp [atomTrace, negA, smulAtom]
  rw [hneg_tr, neg_pos]

end RankOneAtom

end StructureCompetition
