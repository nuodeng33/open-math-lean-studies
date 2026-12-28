module

public import StructureCompetition.Symmetric.Elimination

@[expose] public section
open scoped Matrix Matrix.Norms.Elementwise Topology
open Filter
namespace StructureCompetition.RankOneAtom
open HermMat
variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}

open Matrix


/-- Unrestricted real weights and real or complex column vectors. -/
abbrev Raw (𝕜 : Type*) [RCLike 𝕜] (n m : ℕ) := Fin m → ℝ × (Fin n → 𝕜)

noncomputable def collapse (P : Raw 𝕜 n m) : Fin m → RankOneAtom 𝕜 n :=
  fun i => mkAtom (P i).1 (P i).2

noncomputable def rawMap (P : Raw 𝕜 n m) : HermMat 𝕜 n :=
  effMap 𝕜 n m (collapse P)

theorem continuous_collapse : Continuous (collapse (𝕜 := 𝕜) (n := n) (m := m)) :=
  continuous_pi fun i => continuous_mkAtom.comp (continuous_apply i)

theorem continuous_rawMap : Continuous (rawMap (𝕜 := 𝕜) (n := n) (m := m)) :=
  (continuous_effMap m).comp continuous_collapse

lemma mkAtom_dir (A : RankOneAtom 𝕜 n) : mkAtom (atomSignReal A) (atomDir A) = A := by
  by_cases h : A = 0
  · subst A; apply Subtype.ext; simp [atomDir, rankOne_zero]
  · exact Subtype.ext (atom_eq_signReal_smul_rankOne_dir h).symm

theorem collapse_surjective : Function.Surjective (collapse (𝕜 := 𝕜) (n := n) (m := m)) :=
  fun A => ⟨fun i => (atomSignReal (A i), atomDir (A i)), funext fun i => mkAtom_dir (A i)⟩

theorem raw_range :
    Set.range (rawMap (𝕜 := 𝕜) (n := n) (m := m)) = rankLocus 𝕜 n m := by
  rw [← range_effMap_eq_rankLocus]
  change Set.range (effMap 𝕜 n m ∘ collapse) = _
  rw [Set.range_comp, Set.range_eq_univ.mpr collapse_surjective, Set.image_univ]

noncomputable def frame (P : Raw 𝕜 n m) : Matrix (Fin n) (Fin m) 𝕜 :=
  Matrix.of fun i j => (P j).2 i

theorem raw_factor (P : Raw 𝕜 n m) :
    (rawMap P).val = frame P * diagonal (fun j => ((P j).1 : 𝕜)) * (frame P)ᴴ := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [rawMap, effMap, collapse, mkAtom_coe, coe_sum, Matrix.sum_apply, coe_smul, Matrix.smul_apply,
    rankOne_apply, Matrix.mul_diagonal, Matrix.conjTranspose_apply, frame, Matrix.of_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem frame_rank_iff (P : Raw 𝕜 n m) :
    (frame P).rank = m ↔ LinearIndependent 𝕜 (fun i => (P i).2) := by
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, ← finrank_span_range_col]
  exact eq_comm

open scoped ComplexOrder in
theorem raw_full_rank_iff (P : Raw 𝕜 n m) :
    (rawMap P).1.rank = m ↔
      LinearIndependent 𝕜 (fun i => (P i).2) ∧ ∀ i, (P i).1 ≠ 0 := by
  classical
  let w := fun i => ((P i).1 : 𝕜)
  let D := diagonal w
  let X := frame P
  rw [raw_factor, ← frame_rank_iff]
  change (X * D * Xᴴ).rank = m ↔ X.rank = m ∧ _
  have hX : X.rank ≤ m := by simpa using rank_le_card_width X
  have hle := rank_mul_le_left (X * D) Xᴴ
  have hl := rank_mul_le_left X D
  constructor
  · intro hr
    refine ⟨by omega, fun i hi => ?_⟩
    have hd : D.rank < m := by
      rw [show D = diagonal w from rfl, rank_diagonal]
      have ht := Fintype.card_subtype_lt (p := fun k => w k ≠ 0) (x := i) (by simp [w, hi])
      simpa using ht
    have := rank_mul_le_right X D
    omega
  · rintro ⟨hx,hw⟩
    have hd : D.det ≠ 0 := by
      rw [show D = diagonal w from rfl, det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => by simpa [w] using hw i
    have hg := rank_mul_ge (X * D) Xᴴ
    rw [rank_mul_eq_left_of_det_ne_zero D X hd, rank_conjTranspose, Fintype.card_fin] at hg
    omega

/-- SYMMETRIC Theorem 1, effective input, both fields. -/
theorem robust_iff_independent (h2 : 2 ≤ m) (hm : m ≤ n) (A : Fin m → RankOneAtom 𝕜 n) :
    A ∈ robustLocus (effMap 𝕜 n m) ↔ LinearIndependent 𝕜 (fun i => atomDir (A i)) := by
  let P : Raw 𝕜 n m := fun i => (atomSignReal (A i), atomDir (A i))
  have he : rawMap P = effMap 𝕜 n m A := congrArg (effMap 𝕜 n m) (funext fun i => mkAtom_dir (A i))
  rw [robust_iff_full_rank h2 hm, ← he, raw_full_rank_iff]
  exact ⟨And.left, fun h => ⟨h, fun i => by simp [P, atomSignReal]; split <;> norm_num⟩⟩

/-- An inactive raw slot storing a nonzero direction is not a point of
openness for the map to effective atoms. The neighborhood is explicit. -/
theorem inactive_not_open (hn : 2 ≤ n) (v : Fin n → 𝕜) (hv : v ≠ 0) :
    ∃ U ∈ 𝓝 ((0 : ℝ), v), (fun p : ℝ × (Fin n → 𝕜) => mkAtom p.1 p.2) '' U ∉
      𝓝 (mkAtom 0 v) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  obtain ⟨j,hji⟩ : ∃ j : Fin n, j ≠ i := by
    by_cases h : i.val = 0
    · exact ⟨⟨1,by omega⟩, by intro he; have := congrArg Fin.val he; simp [h] at this⟩
    · exact ⟨⟨0,by omega⟩, by intro he; apply h; exact congrArg Fin.val he.symm⟩
  let w : Fin n → 𝕜 := Pi.single j 1
  let U := {p : ℝ × (Fin n → 𝕜) | p.2 i ≠ 0}
  have hu : U ∈ 𝓝 ((0 : ℝ), v) :=
    ((continuous_apply i).comp continuous_snd).continuousAt.eventually_ne hi
  refine ⟨U, hu, fun hopen => ?_⟩
  have h0 : mkAtom 0 w = mkAtom 0 v := by apply Subtype.ext; simp
  have ht : Tendsto (fun t : ℝ => mkAtom t w) (𝓝[>] 0) (𝓝 (mkAtom 0 v)) := by
    rw [← h0]
    exact (continuous_mkAtom.comp (continuous_id.prodMk continuous_const)).continuousWithinAt
  obtain ⟨t,ht0,⟨⟨a,u⟩,hu',he⟩⟩ := (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧
      mkAtom t w ∈ (fun p : ℝ × (Fin n → 𝕜) => mkAtom p.1 p.2) '' U from
        Eventually.and self_mem_nhdsWithin (ht.eventually hopen)).exists
  change u i ≠ 0 at hu'
  change mkAtom a u = mkAtom t w at he
  have hii := congrArg (fun A : RankOneAtom 𝕜 n => A.1.1 i i) he
  have hjj := congrArg (fun A : RankOneAtom 𝕜 n => A.1.1 j j) he
  simp [rankOne_apply, w, hji.symm, hu'] at hii
  simp [rankOne_apply, w, hii] at hjj
  exact (smul_ne_zero ht0.ne' (one_ne_zero : (1 : 𝕜) ≠ 0)) hjj.symm

end StructureCompetition.RankOneAtom
