module

public import RankCompetition.NR01.Odd

/-!
# Transverse edges of a simplex in slack coordinates

The hypotheses describe the active coordinates at the simplex vertices and
their one-edge neighbors. No global assumption is made about the other
vertices of a lift. In particular the parallel-edge conclusion is derived
from odd root concurrence, without assuming that the projection is generic.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RankCompetition.NR01.Odd

variable {n : ℕ} {ι : Type*}

/-- Coordinate data of a maximal simplex face. Labels in L omit one
vertex each. Labels in T vanish on the whole face. At a given vertex,
prescribing the mass and its active coordinates determines the point.
The six endpoints required for a triple are assumed to be distinct only
after fixing the transverse label. -/
structure Frame (n : ℕ) (ι : Type*) where
  space : Submodule ℝ (ι → ℝ)
  mass : (ι → ℝ) →ₗ[ℝ] ℝ
  proj : (ι → ℝ) →ₗ[ℝ] ℂ
  L : Finset ι
  T : Finset ι
  v : ι → ι → ℝ
  w : ι → ι → ι → ℝ
  triple : ∃ i ∈ L, ∃ j ∈ L, ∃ l ∈ L, i ≠ j ∧ i ≠ l ∧ j ≠ l
  hasEdge : T.Nonempty
  v_mem : ∀ i ∈ L, v i ∈ space
  w_mem : ∀ i ∈ L, ∀ k ∈ T, w i k ∈ space
  mv : ∀ i ∈ L, mass (v i) = 1
  mw : ∀ i ∈ L, ∀ k ∈ T, mass (w i k) = 1
  v_pos : ∀ i ∈ L, 0 < v i i
  w_pos : ∀ i ∈ L, ∀ k ∈ T, 0 < w i k k
  v_L : ∀ i ∈ L, ∀ j ∈ L, j ≠ i → v i j = 0
  v_T : ∀ i ∈ L, ∀ k ∈ T, v i k = 0
  w_L : ∀ i ∈ L, ∀ k ∈ T, ∀ j ∈ L, j ≠ i → w i k j = 0
  w_T : ∀ i ∈ L, ∀ k ∈ T, ∀ l ∈ T, l ≠ k → w i k l = 0
  determine : ∀ i ∈ L, ∀ z ∈ space, mass z = 0 →
    (∀ j ∈ L, j ≠ i → z j = 0) → (∀ k ∈ T, z k = 0) → z = 0
  v_root : ∀ i ∈ L, proj (v i) ^ n = 1
  w_root : ∀ i ∈ L, ∀ k ∈ T, proj (w i k) ^ n = 1
  chord_ne : ∀ i ∈ L, ∀ k ∈ T, proj (v i) ≠ proj (w i k)
  separated : ∀ k ∈ T, ∀ i ∈ L, ∀ j ∈ L, i ≠ j → ∀ z : ℂ,
    (z = proj (v i) ∨ z = proj (w i k)) →
    ¬(z = proj (v j) ∨ z = proj (w j k))

namespace Frame

variable (F : Frame n ι)

def chord (i : ι) (hi : i ∈ F.L) (k : ι) (hk : k ∈ F.T) : Chord n where
  u := F.proj (F.v i)
  v := F.proj (F.w i k)
  hu := F.v_root i hi
  hv := F.w_root i hi k hk
  ne := F.chord_ne i hi k hk

/-- A normalized point with all simplex coordinates zero and only one
possibly nonzero transverse coordinate lies on each transverse line. -/
theorem mem_chord {k : ι} (hk : k ∈ F.T) {z : ι → ℝ}
    (hz : z ∈ F.space) (hm : F.mass z = 1)
    (hL : ∀ i ∈ F.L, z i = 0) (hT : ∀ j ∈ F.T, j ≠ k → z j = 0)
    {i : ι} (hi : i ∈ F.L) : F.proj z ∈ (F.chord i hi k hk).carrier := by
  let t := z k / F.w i k k
  let y := (1-t) • F.v i + t • F.w i k
  have hy : y ∈ F.space :=
    F.space.add_mem (F.space.smul_mem _ (F.v_mem i hi))
      (F.space.smul_mem _ (F.w_mem i hi k hk))
  have e : z - y = 0 := by
    refine F.determine i hi _ (F.space.sub_mem hz hy) ?_ ?_ ?_
    · simp [y, hm, F.mv i hi, F.mw i hi k hk]
    · intro j hj ne
      simp [y, hL j hj, F.v_L i hi j hj ne, F.w_L i hi k hk j hj ne]
    · intro j hj
      by_cases ne : j = k
      · subst j
        simp [y, t, F.v_T i hi k hk, (F.w_pos i hi k hk).ne']
      · simp [y, hT j hj ne, F.v_T i hi j hj, F.w_T i hi k hk j hj ne]
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  refine ⟨t, ?_⟩
  rw [sub_eq_zero.mp e, AffineMap.lineMap_apply_module]
  exact (map_add F.proj _ _ |>.trans
    (congrArg₂ (· + ·) (map_smul F.proj _ _) (map_smul F.proj _ _))).symm

/-- In the homogeneous lift the possible common point has mass zero,
i.e. it is a direction. This handles the finite and infinite cases
without adjoining a projective space. -/
theorem zero_mass (hn : Odd n) {k : ι} (hk : k ∈ F.T) {z : ι → ℝ}
    (hz : z ∈ F.space) (hL : ∀ i ∈ F.L, z i = 0)
    (hT : ∀ j ∈ F.T, j ≠ k → z j = 0) : F.mass z = 0 := by
  by_contra hm
  let y := (F.mass z)⁻¹ • z
  have hy : y ∈ F.space := F.space.smul_mem _ hz
  have ey : F.mass y = 1 := by simp [y, hm]
  have my : ∀ i ∈ F.L, y i = 0 := fun i hi => by simp [y, hL i hi]
  have ty : ∀ j ∈ F.T, j ≠ k → y j = 0 :=
    fun j hj ne => by simp [y, hT j hj ne]
  obtain ⟨i, hi, j, hj, l, hl, hij, hil, hjl⟩ := F.triple
  exact Chord.not_concurrent hn (C := F.chord i hi k hk)
    (D := F.chord j hj k hk) (E := F.chord l hl k hk)
    (F.separated k hk i hi j hj hij) (F.separated k hk i hi l hl hil)
    (F.separated k hk j hj l hl hjl)
    ⟨F.proj y, F.mem_chord hk hy ey my ty hi, F.mem_chord hk hy ey my ty hj,
      F.mem_chord hk hy ey my ty hl⟩

/-- Every simplex coordinate is constant along every transverse edge. -/
theorem same_coordinate (hn : Odd n) {i k j : ι}
    (hi : i ∈ F.L) (hk : k ∈ F.T) (hj : j ∈ F.L) :
    F.w i k j = F.v i j := by
  by_cases h : j = i
  · subst j
    let z := F.v i i • F.w i k - F.w i k i • F.v i
    have hz : z ∈ F.space :=
      F.space.sub_mem (F.space.smul_mem _ (F.w_mem i hi k hk))
        (F.space.smul_mem _ (F.v_mem i hi))
    have hL : ∀ j ∈ F.L, z j = 0 := by
      intro j hj'
      by_cases ne : j = i
      · subst j
        simp [z, mul_comm]
      · simp [z, F.v_L i hi j hj' ne, F.w_L i hi k hk j hj' ne]
    have hT : ∀ l ∈ F.T, l ≠ k → z l = 0 := by
      intro l hl ne
      simp [z, F.v_T i hi l hl, F.w_T i hi k hk l hl ne]
    have e := F.zero_mass hn hk hz hL hT
    exact (sub_eq_zero.mp (by
      simpa [z, F.mv i hi, F.mw i hi k hk] using e :
      F.v i i - F.w i k i = 0)).symm
  · rw [F.w_L i hi k hk j hj h, F.v_L i hi j hj h]

/-- The entire homogeneous transverse direction is independent of the
simplex vertex when normalized by the newly positive coordinate. -/
theorem parallel (hn : Odd n) {i j k : ι}
    (hi : i ∈ F.L) (hj : j ∈ F.L) (hk : k ∈ F.T) :
    F.w j k k • (F.w i k - F.v i) = F.w i k k • (F.w j k - F.v j) := by
  apply sub_eq_zero.mp
  refine F.determine i hi _
    (F.space.sub_mem
      (F.space.smul_mem _ (F.space.sub_mem (F.w_mem i hi k hk) (F.v_mem i hi)))
      (F.space.smul_mem _ (F.space.sub_mem (F.w_mem j hj k hk) (F.v_mem j hj)))) ?_ ?_ ?_
  · simp [F.mv i hi, F.mv j hj, F.mw i hi k hk, F.mw j hj k hk]
  · intro l hl _
    simp [F.same_coordinate hn hi hk hl, F.same_coordinate hn hj hk hl]
  · intro l hl
    by_cases ne : l = k
    · subst l
      simp [F.v_T i hi k hk, F.v_T j hj k hk, mul_comm]
    · simp [F.v_T i hi l hl, F.v_T j hj l hl,
        F.w_T i hi k hk l hl ne, F.w_T j hj k hk l hl ne]

theorem zero_mass_of_vanishing (hn : Odd n) {z : ι → ℝ}
    (hz : z ∈ F.space) (hL : ∀ j ∈ F.L, z j = 0) : F.mass z = 0 := by
  obtain ⟨i, hi, _⟩ := F.triple
  obtain ⟨k₀, hk₀⟩ := F.hasEdge
  let v (k : ι) := (z k / F.w i k k) • (F.w i k - F.v i)
  let y := ∑ k ∈ F.T, v k
  have hy : y ∈ F.space := F.space.sum_mem fun k hk =>
    F.space.smul_mem _ (F.space.sub_mem (F.w_mem i hi k hk) (F.v_mem i hi))
  have hm : F.mass y = 0 := by
    unfold y
    rw [map_sum]
    exact Finset.sum_eq_zero fun k hk => by simp [v, F.mv i hi, F.mw i hi k hk]
  have h₁ : ∀ j ∈ F.L, (z-y) j = 0 := by
    intro j hj
    rw [Pi.sub_apply, hL j hj]
    suffices y j = 0 by simp [this]
    simp only [y, Finset.sum_apply]
    exact Finset.sum_eq_zero fun k hk => by simp [v, F.same_coordinate hn hi hk hj]
  have h₂ : ∀ j ∈ F.T, j ≠ k₀ → (z-y) j = 0 := by
    intro j hj _
    rw [Pi.sub_apply]
    apply sub_eq_zero.mpr
    simp only [y, Finset.sum_apply]
    rw [Finset.sum_eq_single_of_mem j hj]
    · simp [v, F.v_T i hi j hj, (F.w_pos i hi j hj).ne']
    · intro l hl ne
      simp [v, F.v_T i hi j hj, F.w_T i hi l hl j hj ne.symm]
  have he := F.zero_mass hn hk₀ (F.space.sub_mem hz hy) h₁ h₂
  simpa [hm] using he

/-- A positive linear combination of the simplex coordinates gives the
affine normalization on the full lift. -/
theorem mass_eq (hn : Odd n) {z : ι → ℝ} (hz : z ∈ F.space) :
    F.mass z = ∑ i ∈ F.L, z i / F.v i i := by
  let y (i : ι) := (z i / F.v i i) • F.v i
  have hy : ∑ i ∈ F.L, y i ∈ F.space :=
    F.space.sum_mem fun i hi => F.space.smul_mem _ (F.v_mem i hi)
  have h : ∀ j ∈ F.L, (z - ∑ i ∈ F.L, y i) j = 0 := by
    intro j hj
    rw [Pi.sub_apply, Finset.sum_apply]
    rw [Finset.sum_eq_single_of_mem j hj]
    · simp [y, (F.v_pos j hj).ne']
    · intro i hi ne
      simp [y, F.v_L i hi j hj ne.symm]
  have he := F.zero_mass_of_vanishing hn (F.space.sub_mem hz hy) h
  rw [map_sub, map_sum, sub_eq_zero] at he
  refine he.trans (Finset.sum_congr rfl ?_)
  intro i hi
  simp [y, F.mv i hi]

end Frame
end RankCompetition.NR01.Odd
