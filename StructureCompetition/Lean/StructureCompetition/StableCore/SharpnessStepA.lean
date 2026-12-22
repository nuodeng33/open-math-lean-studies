module

public import StructureCompetition.StableCore.CoreEquivalence
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Step A of Theorem 2 (Sharpness for Coverage, §2 of `STABLE-CORE.md`)

Constructs by induction on `d = n + 1 ≥ 1` the closed subset
`stepASet n ⊆ EuclideanSpace ℝ (Fin (n + 1)) × AuxSpace (n + 1)` with bounded auxiliary
coordinates `AuxCube (n + 1)`, proper linear projection `stepAProj n` onto `ℝ^{n+1}`,
and marked lift `stepAMark n` over `0 ∈ ℝ^{n+1}` that survives through Glaeser refinement
step `n` and is removed for the first time at step `n + 1`.

Also establishes the `d = 1, r = 2` case of Theorem 2 directly
(`theorem2_sharpness_coverage_dim1`).
-/

@[expose] public section

namespace StructureCompetition

section StepAConstruction

/-- Auxiliary coordinate space `ℝ^d` built recursively so `AuxSpace (n + 2) = AuxSpace (n + 1) × ℝ`. -/
abbrev AuxSpace : ℕ → Type
  | 0 => PUnit
  | n + 1 => AuxSpace n × ℝ

instance instMetricSpaceAuxSpace : ∀ n, MetricSpace (AuxSpace n)
  | 0 => inferInstanceAs (MetricSpace PUnit)
  | n + 1 => @Prod.metricSpaceMax _ _ (instMetricSpaceAuxSpace n) inferInstance

/-- The compact auxiliary cube `[-1, 1]^d ⊆ AuxSpace d`. -/
def AuxCube : ∀ n, Set (AuxSpace n)
  | 0 => Set.univ
  | n + 1 => AuxCube n ×ˢ Set.Icc (-1 : ℝ) 1

lemma isCompact_auxCube : ∀ n, IsCompact (AuxCube n)
  | 0 => Set.Subsingleton.isCompact (fun _ _ _ _ => rfl)
  | n + 1 => (isCompact_auxCube n).prod isCompact_Icc

lemma isClosed_auxCube (n : ℕ) : IsClosed (AuxCube n) :=
  (isCompact_auxCube n).isClosed

/-- Zero point in `AuxSpace n`, used as the auxiliary coordinate of the marked lift `p_d`. -/
def auxZero : ∀ n, AuxSpace n
  | 0 => PUnit.unit
  | n + 1 => (auxZero n, 0)

lemma auxZero_mem_auxCube : ∀ n, auxZero n ∈ AuxCube n
  | 0 => Set.mem_univ _
  | n + 1 => ⟨auxZero_mem_auxCube n, by show (-1 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1; norm_num⟩

/-- Drop the last coordinate of `y : EuclideanSpace ℝ (Fin (n + 2))`. -/
noncomputable def initVec {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 2))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (fun i : Fin (n + 1) => y i.castSucc)

/-- Last coordinate `u` of `y : EuclideanSpace ℝ (Fin (n + 2))`. -/
def lastCoord {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 2))) : ℝ :=
  y (Fin.last (n + 1))

/-- Assemble `(x, u) ∈ ℝ^{n+1} × ℝ` into `EuclideanSpace ℝ (Fin (n + 2))`. -/
noncomputable def snocVec {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) (u : ℝ) :
    EuclideanSpace ℝ (Fin (n + 2)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => x i) u)

lemma initVec_snocVec {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) (u : ℝ) :
    initVec (snocVec x u) = x := by
  ext i
  simp [initVec, snocVec, Fin.snoc_castSucc]

lemma lastCoord_snocVec {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) (u : ℝ) :
    lastCoord (snocVec x u) = u := by
  simp [lastCoord, snocVec, Fin.snoc_last]

lemma snocVec_init_last {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 2))) :
    snocVec (initVec y) (lastCoord y) = y := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [snocVec, lastCoord, Fin.snoc_last]
  · intro j
    simp [snocVec, initVec, Fin.snoc_castSucc]

lemma continuous_initVec {n : ℕ} :
    Continuous (initVec (n := n)) := by
  have h1 : Continuous (fun y : EuclideanSpace ℝ (Fin (n + 2)) =>
      (fun i : Fin (n + 1) => y i.castSucc)) :=
    continuous_pi fun i => (EuclideanSpace.proj i.castSucc).continuous
  exact (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp h1

lemma continuous_lastCoord {n : ℕ} :
    Continuous (lastCoord (n := n)) :=
  (EuclideanSpace.proj (Fin.last (n + 1))).continuous

lemma continuous_snocVec {n : ℕ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => snocVec p.1 p.2) := by
  have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ =>
      Fin.snoc (α := fun _ => ℝ) (fun i => p.1 i) p.2) := by
    refine continuous_pi fun i => ?_
    refine Fin.lastCases ?_ ?_ i
    · simpa [Fin.snoc_last] using continuous_snd
    · intro j
      simp only [Fin.snoc_castSucc]; exact (EuclideanSpace.proj j).continuous.comp continuous_fst
  exact (PiLp.continuous_toLp 2 (fun _ : Fin (n + 2) => ℝ)).comp h1

lemma dist_fin1 (x y : EuclideanSpace ℝ (Fin 1)) : dist x y = |x 0 - y 0| := by
  rw [EuclideanSpace.dist_eq]
  simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

lemma mem_sphere_fin1 (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↔ |x 0| = 1 := by
  rw [Metric.mem_sphere, dist_fin1]
  simp

/-- The Step A ambient set `S_{n+1} ⊆ EuclideanSpace ℝ (Fin (n + 1)) × AuxSpace (n + 1)`. -/
noncomputable def stepASet :
    ∀ n : ℕ, Set (EuclideanSpace ℝ (Fin (n + 1)) × AuxSpace (n + 1))
  | 0 => { s | s.2.2 ∈ Set.Icc (-1 : ℝ) 1 ∧
      ((0 ≤ s.1 0 ∧ s.2.2 = 1) ∨ (s.1 0 ≤ 0 ∧ s.2.2 = -1) ∨ s.1 0 = 0) }
  | n + 1 =>
    { s | s.2.1 ∈ AuxCube (n + 1) ∧
      ((0 ≤ lastCoord s.1 ∧ s.2.2 = min 1 (Metric.infDist (initVec s.1, s.2.1) (stepASet n))) ∨
       (lastCoord s.1 ≤ 0 ∧ s.2.2 = -min 1 (Metric.infDist (initVec s.1, s.2.1) (stepASet n)))) }

/-- The marked lift `p_{n+1} = (0, auxZero (n + 1))`. -/
def stepAMark (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) × AuxSpace (n + 1) :=
  (0, auxZero (n + 1))

/-- Height function `h(x, w) = min(1, dist((x, w), S_{n+1}))` for the inductive step. -/
noncomputable def stepAHeight (n : ℕ)
    (p : EuclideanSpace ℝ (Fin (n + 1)) × AuxSpace (n + 1)) : ℝ :=
  min 1 (Metric.infDist p (stepASet n))

lemma continuous_stepAHeight (n : ℕ) : Continuous (stepAHeight n) :=
  continuous_const.min (Metric.continuous_infDist_pt (stepASet n))

lemma stepAHeight_nonneg (n : ℕ) (p : EuclideanSpace ℝ (Fin (n + 1)) × AuxSpace (n + 1)) :
    0 ≤ stepAHeight n p :=
  le_min zero_le_one Metric.infDist_nonneg

lemma stepAHeight_le_one (n : ℕ) (p : EuclideanSpace ℝ (Fin (n + 1)) × AuxSpace (n + 1)) :
    stepAHeight n p ≤ 1 :=
  min_le_left _ _

lemma stepASet_subset_auxCube : ∀ n : ℕ,
    stepASet n ⊆ Set.univ ×ˢ AuxCube (n + 1)
  | 0 => by
    rintro ⟨y, ⟨⟨⟩, z⟩⟩ ⟨hz, -⟩
    exact ⟨trivial, trivial, hz⟩
  | n + 1 => by
    rintro ⟨y, ⟨w, z⟩⟩ ⟨hw, hdisj⟩
    refine ⟨trivial, hw, ?_⟩
    have h0 : 0 ≤ stepAHeight n (initVec y, w) := stepAHeight_nonneg n _
    have h1 : stepAHeight n (initVec y, w) ≤ 1 := stepAHeight_le_one n _
    rcases hdisj with ⟨-, hz⟩ | ⟨-, hz⟩
    · have hz' : z = stepAHeight n (initVec y, w) := hz
      rw [hz']; exact ⟨by linarith, h1⟩
    · have hz' : z = -stepAHeight n (initVec y, w) := hz
      rw [hz']; exact ⟨by linarith, by linarith⟩

lemma isClosed_stepASet : ∀ n : ℕ, IsClosed (stepASet n)
  | 0 => by
    have hc1 : Continuous (fun s : EuclideanSpace ℝ (Fin 1) × AuxSpace 1 => s.2.2) :=
      continuous_snd.comp continuous_snd
    have hc0 : Continuous (fun s : EuclideanSpace ℝ (Fin 1) × AuxSpace 1 => s.1 0) :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_fst
    have hIcc : IsClosed { s : EuclideanSpace ℝ (Fin 1) × AuxSpace 1 | s.2.2 ∈ Set.Icc (-1 : ℝ) 1 } :=
      isClosed_Icc.preimage hc1
    have hA : IsClosed { s : EuclideanSpace ℝ (Fin 1) × AuxSpace 1 | 0 ≤ s.1 0 ∧ s.2.2 = 1 } :=
      (isClosed_le continuous_const hc0).inter (isClosed_eq hc1 continuous_const)
    have hB : IsClosed { s : EuclideanSpace ℝ (Fin 1) × AuxSpace 1 | s.1 0 ≤ 0 ∧ s.2.2 = -1 } :=
      (isClosed_le hc0 continuous_const).inter (isClosed_eq hc1 continuous_const)
    have hC : IsClosed { s : EuclideanSpace ℝ (Fin 1) × AuxSpace 1 | s.1 0 = 0 } :=
      isClosed_eq hc0 continuous_const
    exact hIcc.inter (hA.union (hB.union hC))
  | n + 1 => by
    let T := EuclideanSpace ℝ (Fin (n + 2)) × AuxSpace (n + 2)
    have hw : Continuous (fun s : T => s.2.1) := continuous_fst.comp continuous_snd
    have hz : Continuous (fun s : T => s.2.2) := continuous_snd.comp continuous_snd
    have hu : Continuous (fun s : T => lastCoord s.1) := continuous_lastCoord.comp continuous_fst
    have hh : Continuous (fun s : T => stepAHeight n (initVec s.1, s.2.1)) :=
      (continuous_stepAHeight n).comp ((continuous_initVec.comp continuous_fst).prodMk hw)
    have hcube : IsClosed { s : T | s.2.1 ∈ AuxCube (n + 1) } :=
      (isClosed_auxCube (n + 1)).preimage hw
    have hpos : IsClosed { s : T | 0 ≤ lastCoord s.1 ∧ s.2.2 = stepAHeight n (initVec s.1, s.2.1) } :=
      (isClosed_le continuous_const hu).inter (isClosed_eq hz hh)
    have hneg : IsClosed { s : T | lastCoord s.1 ≤ 0 ∧ s.2.2 = -stepAHeight n (initVec s.1, s.2.1) } :=
      (isClosed_le hu continuous_const).inter (isClosed_eq hz hh.neg)
    exact hcube.inter (hpos.union hneg)

lemma stepAMark_mem : ∀ n : ℕ, stepAMark n ∈ stepASet n
  | 0 => by
    refine ⟨⟨by show (-1 : ℝ) ≤ 0; norm_num, by show (0 : ℝ) ≤ 1; norm_num⟩, Or.inr (Or.inr ?_)⟩
    simp [stepAMark]
  | n + 1 => by
    have hprev : stepAMark n ∈ stepASet n := stepAMark_mem n
    have hinit : initVec (0 : EuclideanSpace ℝ (Fin (n + 2))) = 0 := by
      ext i; simp [initVec]
    have hlast : lastCoord (0 : EuclideanSpace ℝ (Fin (n + 2))) = 0 := by
      simp [lastCoord]
    have hh0 : stepAHeight n (initVec (0 : EuclideanSpace ℝ (Fin (n + 2))), auxZero (n + 1)) = 0 := by
      unfold stepAHeight
      rw [hinit]
      have hdist : Metric.infDist (0, auxZero (n + 1)) (stepASet n) = 0 :=
        Metric.infDist_zero_of_mem hprev
      rw [hdist, min_eq_right zero_le_one]
    refine ⟨auxZero_mem_auxCube (n + 1), Or.inl ⟨?_, ?_⟩⟩
    · show 0 ≤ lastCoord (0 : EuclideanSpace ℝ (Fin (n + 2)))
      rw [hlast]
    · show (0 : ℝ) = stepAHeight n (initVec (0 : EuclideanSpace ℝ (Fin (n + 2))), auxZero (n + 1))
      exact hh0.symm

lemma stepAHeight_eq_zero_iff (n : ℕ) (p : EuclideanSpace ℝ (Fin (n + 1)) × AuxSpace (n + 1)) :
    stepAHeight n p = 0 ↔ p ∈ stepASet n := by
  unfold stepAHeight
  have hne : (stepASet n).Nonempty := ⟨stepAMark n, stepAMark_mem n⟩
  rw [min_eq_iff]
  constructor
  · rintro (⟨h1, -⟩ | ⟨hd, -⟩)
    · norm_num at h1
    · exact ((isClosed_stepASet n).mem_iff_infDist_zero hne).mpr hd
  · intro hp
    right
    rw [Metric.infDist_zero_of_mem hp]; exact ⟨rfl, zero_le_one⟩

/-- The projection `π_d : S_d → ℝ^d` onto the first factor. -/
def stepAProj (n : ℕ) (s : stepASet n) : EuclideanSpace ℝ (Fin (n + 1)) :=
  s.1.1

lemma continuous_stepAProj (n : ℕ) : Continuous (stepAProj n) :=
  continuous_fst.comp continuous_subtypeVal

lemma surjective_stepAProj : ∀ n : ℕ, Function.Surjective (stepAProj n)
  | 0 => fun y => by
    by_cases hy : 0 ≤ y 0
    · exact ⟨⟨(y, ((), 1)), ⟨by norm_num, by norm_num⟩, Or.inl ⟨hy, rfl⟩⟩, rfl⟩
    · exact ⟨⟨(y, ((), -1)), ⟨by norm_num, by norm_num⟩, Or.inr (Or.inl ⟨le_of_not_ge hy, rfl⟩)⟩, rfl⟩
  | n + 1 => fun y => by
    by_cases hu : 0 ≤ lastCoord y
    · exact ⟨⟨(y, (auxZero (n + 1), stepAHeight n (initVec y, auxZero (n + 1)))),
        auxZero_mem_auxCube (n + 1), Or.inl ⟨hu, rfl⟩⟩, rfl⟩
    · exact ⟨⟨(y, (auxZero (n + 1), -stepAHeight n (initVec y, auxZero (n + 1)))),
        auxZero_mem_auxCube (n + 1), Or.inr ⟨le_of_not_ge hu, rfl⟩⟩, rfl⟩

lemma range_stepAProj (n : ℕ) : Set.range (stepAProj n) = Set.univ :=
  (surjective_stepAProj n).range_eq

/-- `stepAProj n` is a proper map (by compactness of `AuxCube (n + 1)`). -/
theorem isProperMap_stepAProj (n : ℕ) : IsProperMap (stepAProj n) := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨continuous_stepAProj n, fun K hK => ?_⟩
  have hprod_comp : IsCompact (K ×ˢ AuxCube (n + 1)) := hK.prod (isCompact_auxCube (n + 1))
  have him : Subtype.val '' (stepAProj n ⁻¹' K) = stepASet n ∩ (K ×ˢ AuxCube (n + 1)) := by
    ext s
    constructor
    · rintro ⟨⟨s', hs'⟩, hs'K, rfl⟩
      exact ⟨hs', hs'K, (stepASet_subset_auxCube n hs').2⟩
    · rintro ⟨hs, hsK, -⟩
      exact ⟨⟨s, hs⟩, hsK, rfl⟩
  have hcomp_img : IsCompact (Subtype.val '' (stepAProj n ⁻¹' K)) := by
    rw [him]
    exact hprod_comp.of_isClosed_subset ((isClosed_stepASet n).inter (hK.isClosed.prod (isClosed_auxCube (n + 1))))
      Set.inter_subset_right
  exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr hcomp_img

end StepAConstruction

section StepAGlaeser

/-- Base case `d = 1`: `openLocus (stepAProj 0) = robustLocus (stepAProj 0) = stableCore (stepAProj 0)
= { s | s.1.1 0 ≠ 0 }`. -/
theorem stepA0_glaeser_loci :
    openLocus (stepAProj 0) = { s : stepASet 0 | s.1.1 0 ≠ 0 } ∧
    robustLocus (stepAProj 0) = { s : stepASet 0 | s.1.1 0 ≠ 0 } ∧
    stableCore (stepAProj 0) = { s : stepASet 0 | s.1.1 0 ≠ 0 } := by
  have hrange : closure (Set.range (stepAProj 0)) = Set.univ := by
    rw [range_stepAProj 0, closure_univ]
  have hO : openLocus (stepAProj 0) = { s : stepASet 0 | s.1.1 0 ≠ 0 } := by
    ext ⟨⟨y, ⟨⟨⟩, z⟩⟩, hs⟩
    simp only [openLocus, Set.mem_ofPred_eq, IsOpenAtInTarget, hrange, nhdsWithin_univ]
    constructor
    · intro hopen hy0
      have hzc : Continuous (fun s : stepASet 0 => s.1.2.2) :=
        continuous_snd.comp (continuous_snd.comp continuous_subtypeVal)
      rcases lt_or_eq_of_le hs.1.2 with hz_lt1 | hz_eq1
      · rcases lt_or_eq_of_le hs.1.1 with hz_gt | hzm1
        · let U : Set (stepASet 0) := { s | -1 < s.1.2.2 ∧ s.1.2.2 < 1 }
          have hU_open : IsOpen U :=
            (isOpen_lt continuous_const hzc).inter (isOpen_lt hzc continuous_const)
          have hnbhd := hopen U (hU_open.mem_nhds ⟨hz_gt, hz_lt1⟩)
          obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnbhd
          let y' : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => ε / 2)
          have hy'_ball : y' ∈ Metric.ball y ε := by
            rw [Metric.mem_ball, dist_fin1, hy0, sub_zero]
            show |ε / 2| < ε
            rw [abs_of_pos (half_pos hε)]; exact half_lt_self hε
          obtain ⟨⟨⟨w, ⟨⟨⟩, zw⟩⟩, hsw⟩, ⟨hzw1, hzw2⟩, hw_eq⟩ := hball hy'_ball
          have hw0 : w 0 = ε / 2 := by
            have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) hw_eq
            simpa [stepAProj, y'] using this
          have hzw1' : -1 < zw := hzw1
          have hzw2' : zw < 1 := hzw2
          rcases hsw.2 with ⟨-, h1⟩ | ⟨-, h2⟩ | h0
          · linarith
          · linarith
          · linarith
        · let U : Set (stepASet 0) := { s | s.1.2.2 < 0 }
          have hU_open : IsOpen U := isOpen_lt hzc continuous_const
          have hnbhd := hopen U (hU_open.mem_nhds (by show z < 0; linarith))
          obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnbhd
          let y' : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => ε / 2)
          have hy'_ball : y' ∈ Metric.ball y ε := by
            rw [Metric.mem_ball, dist_fin1, hy0, sub_zero]
            show |ε / 2| < ε
            rw [abs_of_pos (half_pos hε)]; exact half_lt_self hε
          obtain ⟨⟨⟨w, ⟨⟨⟩, zw⟩⟩, hsw⟩, hzw, hw_eq⟩ := hball hy'_ball
          have hw0 : w 0 = ε / 2 := by
            have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) hw_eq
            simpa [stepAProj, y'] using this
          have hzw' : zw < 0 := hzw
          rcases hsw.2 with ⟨-, h1⟩ | ⟨hw_le, -⟩ | h0
          · linarith
          · linarith
          · linarith
      · let U : Set (stepASet 0) := { s | 0 < s.1.2.2 }
        have hU_open : IsOpen U := isOpen_lt continuous_const hzc
        have hnbhd := hopen U (hU_open.mem_nhds (by show 0 < z; linarith))
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnbhd
        let y' : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => -(ε / 2))
        have hy'_ball : y' ∈ Metric.ball y ε := by
          rw [Metric.mem_ball, dist_fin1, hy0, sub_zero]
          show |-(ε / 2)| < ε
          rw [abs_neg, abs_of_pos (half_pos hε)]; exact half_lt_self hε
        obtain ⟨⟨⟨w, ⟨⟨⟩, zw⟩⟩, hsw⟩, hzw, hw_eq⟩ := hball hy'_ball
        have hw0 : w 0 = -(ε / 2) := by
          have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) hw_eq
          simpa [stepAProj, y'] using this
        have hzw' : 0 < zw := hzw
        rcases hsw.2 with ⟨hw_ge, -⟩ | ⟨-, h2⟩ | h0
        · linarith
        · linarith
        · linarith
    · intro hne U hU
      rw [nhds_subtype_eq_comap, Filter.mem_comap] at hU
      obtain ⟨W, hW_nhds, hW_sub⟩ := hU
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hW_nhds
      obtain ⟨A, hA_nhds, B, hB_nhds, hAB⟩ := hW_nhds
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hA_nhds
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have hzm1 : z = -1 := by
          rcases hs.2 with ⟨hge, -⟩ | ⟨-, hz⟩ | h0
          · linarith
          · exact hz
          · linarith
        let δ := min ε (-y 0)
        have hδ : 0 < δ := lt_min hε (by linarith)
        rw [Metric.mem_nhds_iff]
        refine ⟨δ, hδ, fun w hw => ?_⟩
        have hw_dist : dist w y < δ := hw
        have hw0_neg : w 0 < 0 := by
          rw [dist_fin1] at hw_dist
          have hδ_le : δ ≤ -y 0 := min_le_right _ _
          have := abs_lt.mp hw_dist
          linarith
        have hsw : (w, ((), z)) ∈ stepASet 0 := by
          rw [hzm1]
          exact ⟨⟨by norm_num, by norm_num⟩, Or.inr (Or.inl ⟨hw0_neg.le, rfl⟩)⟩
        have hwA : w ∈ A := hball (lt_of_lt_of_le hw_dist (min_le_left _ _))
        exact ⟨⟨(w, ((), z)), hsw⟩, hW_sub (hAB ⟨hwA, mem_of_mem_nhds hB_nhds⟩), rfl⟩
      · have hz1 : z = 1 := by
          rcases hs.2 with ⟨-, hz⟩ | ⟨hle, -⟩ | h0
          · exact hz
          · linarith
          · linarith
        let δ := min ε (y 0)
        have hδ : 0 < δ := lt_min hε hpos
        rw [Metric.mem_nhds_iff]
        refine ⟨δ, hδ, fun w hw => ?_⟩
        have hw_dist : dist w y < δ := hw
        have hw0_pos : 0 < w 0 := by
          rw [dist_fin1] at hw_dist
          have hδ_le : δ ≤ y 0 := min_le_right _ _
          have := abs_lt.mp hw_dist
          linarith
        have hsw : (w, ((), z)) ∈ stepASet 0 := by
          rw [hz1]
          exact ⟨⟨by norm_num, by norm_num⟩, Or.inl ⟨hw0_pos.le, rfl⟩⟩
        have hwA : w ∈ A := hball (lt_of_lt_of_le hw_dist (min_le_left _ _))
        exact ⟨⟨(w, ((), z)), hsw⟩, hW_sub (hAB ⟨hwA, mem_of_mem_nhds hB_nhds⟩), rfl⟩
  have hopen : IsOpen ({ s : stepASet 0 | s.1.1 0 ≠ 0 }) :=
    isOpen_ne.preimage ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp (continuous_stepAProj 0))
  have hR : robustLocus (stepAProj 0) = { s : stepASet 0 | s.1.1 0 ≠ 0 } := by
    unfold robustLocus
    rw [hO, hopen.interior_eq]
  have hM : stableCore (stepAProj 0) = { s : stepASet 0 | s.1.1 0 ≠ 0 } :=
    Set.Subset.antisymm (hO ▸ stableCore_subset_openLocus _) (hR ▸ robustLocus_subset_stableCore _)
  exact ⟨hO, hR, hM⟩

/-- For `d = n + 2 ≥ 2`, every point of `stepASet (n + 1)` with `lastCoord ≠ 0` lies in
`robustLocus (stepAProj (n + 1))`. -/
theorem stepA_nonzero_last_subset_robustLocus (n : ℕ) :
    { s : stepASet (n + 1) | lastCoord s.1.1 ≠ 0 } ⊆ robustLocus (stepAProj (n + 1)) := by
  have hrange : closure (Set.range (stepAProj (n + 1))) = Set.univ := by
    rw [range_stepAProj (n + 1), closure_univ]
  have hopen : IsOpen ({ s : stepASet (n + 1) | lastCoord s.1.1 ≠ 0 }) :=
    isOpen_ne.preimage (continuous_lastCoord.comp (continuous_stepAProj (n + 1)))
  apply interior_maximal _ hopen
  rintro ⟨⟨y, ⟨w, z⟩⟩, hs⟩ hne U hU
  rw [nhds_subtype_eq_comap, Filter.mem_comap] at hU
  obtain ⟨W, hW_nhds, hW_sub⟩ := hU
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hW_nhds
  obtain ⟨A, hA_nhds, B, hB_nhds, hAB⟩ := hW_nhds
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hB_nhds
  obtain ⟨Bw, hBw_nhds, Bz, hBz_nhds, hBwz⟩ := hB_nhds
  rw [hrange, nhdsWithin_univ]
  have hw_mem : w ∈ Bw := mem_of_mem_nhds hBw_nhds
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hz_eq : z = -stepAHeight n (initVec y, w) := by
      rcases hs.2 with ⟨hge, -⟩ | ⟨-, hz⟩
      · exact absurd hge (not_le.mpr hneg)
      · exact hz
    have hcont_z : Continuous (fun y' : EuclideanSpace ℝ (Fin (n + 2)) =>
        -stepAHeight n (initVec y', w)) :=
      ((continuous_stepAHeight n).comp (continuous_initVec.prodMk continuous_const)).neg
    have hpre_z : (fun y' => -stepAHeight n (initVec y', w)) ⁻¹' Bz ∈ nhds y :=
      hcont_z.continuousAt (hz_eq ▸ hBz_nhds)
    have hpre_u : { y' : EuclideanSpace ℝ (Fin (n + 2)) | lastCoord y' < 0 } ∈ nhds y :=
      (isOpen_lt continuous_lastCoord continuous_const).mem_nhds hneg
    refine Filter.mem_of_superset (Filter.inter_mem (Filter.inter_mem hA_nhds hpre_z) hpre_u) ?_
    rintro y' ⟨⟨hy'A, hy'z⟩, hy'u⟩
    have hs' : (y', (w, -stepAHeight n (initVec y', w))) ∈ stepASet (n + 1) :=
      ⟨hs.1, Or.inr ⟨le_of_lt hy'u, rfl⟩⟩
    exact ⟨⟨(y', (w, -stepAHeight n (initVec y', w))), hs'⟩,
      hW_sub (hAB ⟨hy'A, hBwz ⟨hw_mem, hy'z⟩⟩), rfl⟩
  · have hz_eq : z = stepAHeight n (initVec y, w) := by
      rcases hs.2 with ⟨-, hz⟩ | ⟨hle, -⟩
      · exact hz
      · exact absurd hle (not_le.mpr hpos)
    have hcont_z : Continuous (fun y' : EuclideanSpace ℝ (Fin (n + 2)) =>
        stepAHeight n (initVec y', w)) :=
      (continuous_stepAHeight n).comp (continuous_initVec.prodMk continuous_const)
    have hpre_z : (fun y' => stepAHeight n (initVec y', w)) ⁻¹' Bz ∈ nhds y :=
      hcont_z.continuousAt (hz_eq ▸ hBz_nhds)
    have hpre_u : { y' : EuclideanSpace ℝ (Fin (n + 2)) | 0 < lastCoord y' } ∈ nhds y :=
      (isOpen_lt continuous_const continuous_lastCoord).mem_nhds hpos
    refine Filter.mem_of_superset (Filter.inter_mem (Filter.inter_mem hA_nhds hpre_z) hpre_u) ?_
    rintro y' ⟨⟨hy'A, hy'z⟩, hy'u⟩
    have hs' : (y', (w, stepAHeight n (initVec y', w))) ∈ stepASet (n + 1) :=
      ⟨hs.1, Or.inl ⟨le_of_lt hy'u, rfl⟩⟩
    exact ⟨⟨(y', (w, stepAHeight n (initVec y', w))), hs'⟩,
      hW_sub (hAB ⟨hy'A, hBwz ⟨hw_mem, hy'z⟩⟩), rfl⟩

/-- Exact slice characterization of every Glaeser iterate `P_j(S_{n+2})` for `j ≥ 1`. -/
theorem stepA_glaeserIter_succ_iff (n j : ℕ) (s : stepASet (n + 1)) :
    s ∈ glaeserIter (stepAProj (n + 1)) (j + 1) ↔
      lastCoord s.1.1 ≠ 0 ∨
      (s.1.2.2 = 0 ∧ ∃ hprev : (initVec s.1.1, s.1.2.1) ∈ stepASet n,
        (⟨(initVec s.1.1, s.1.2.1), hprev⟩ : stepASet n) ∈ glaeserIter (stepAProj n) j) := by
  have hrange : closure (Set.range (stepAProj (n + 1))) = Set.univ := by
    rw [range_stepAProj (n + 1), closure_univ]
  have hrange_prev : closure (Set.range (stepAProj n)) = Set.univ := by
    rw [range_stepAProj n, closure_univ]
  induction j generalizing s with
  | zero =>
    rw [glaeserIter_one, glaeserIter_zero]
    rcases s with ⟨⟨y, ⟨w, z⟩⟩, hs⟩
    by_cases hu : lastCoord y ≠ 0
    · exact ⟨fun _ => Or.inl hu, fun _ =>
        robustLocus_subset_openLocus _ (stepA_nonzero_last_subset_robustLocus n (show lastCoord (⟨(y, (w, z)), hs⟩ : stepASet (n + 1)).1.1 ≠ 0 from hu))⟩
    · push Not at hu
      simp only [hu, ne_eq, not_true_eq_false, false_or, Set.mem_univ, exists_prop, and_true]
      constructor
      · intro hopen
        have hzc : Continuous (fun t : stepASet (n + 1) => t.1.2.2) :=
          continuous_snd.comp (continuous_snd.comp continuous_subtypeVal)
        have hz0 : z = 0 := by
          by_contra hzne
          rcases lt_or_gt_of_ne hzne with hzneg | hzpos
          · let U : Set (stepASet (n + 1)) := { t | t.1.2.2 < 0 }
            have hU_open : IsOpen U := isOpen_lt hzc continuous_const
            have hnbhd := hopen U (hU_open.mem_nhds hzneg)
            rw [hrange, nhdsWithin_univ] at hnbhd
            obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnbhd
            let y' := snocVec (initVec y) (ε / 2)
            have hy'_ball : y' ∈ Metric.ball y ε := by
              rw [Metric.mem_ball, EuclideanSpace.dist_eq]
              have hsum : ∑ i : Fin (n + 2), dist (y' i) (y i) ^ 2 = (ε / 2) ^ 2 := by
                rw [Fin.sum_univ_castSucc]
                have h0 : ∑ i : Fin (n + 1), dist (y' i.castSucc) (y i.castSucc) ^ 2 = 0 := by
                  refine Finset.sum_eq_zero fun i _ => ?_
                  simp [y', snocVec, initVec, Fin.snoc_castSucc]
                rw [h0, zero_add]
                have hlast : y' (Fin.last (n + 1)) = ε / 2 := lastCoord_snocVec _ _
                have hylast : y (Fin.last (n + 1)) = 0 := hu
                rw [hlast, hylast, dist_zero_right, Real.norm_eq_abs, sq_abs]
              rw [hsum, Real.sqrt_sq (le_of_lt (half_pos hε))]
              exact half_lt_self hε
            obtain ⟨⟨⟨y₂, ⟨w₂, z₂⟩⟩, hs₂⟩, hz₂, hy₂_eq⟩ := hball hy'_ball
            have hy₂_u : lastCoord y₂ = ε / 2 := by
              have : y₂ = y' := hy₂_eq
              rw [this, lastCoord_snocVec]
            have hz₂' : z₂ < 0 := hz₂
            rcases hs₂.2 with ⟨-, hz_pos⟩ | ⟨hu_le, -⟩
            · have hz_pos' : z₂ = stepAHeight n (initVec y₂, w₂) := hz_pos
              have : 0 ≤ z₂ := hz_pos' ▸ stepAHeight_nonneg n _
              linarith
            · linarith
          · let U : Set (stepASet (n + 1)) := { t | 0 < t.1.2.2 }
            have hU_open : IsOpen U := isOpen_lt continuous_const hzc
            have hnbhd := hopen U (hU_open.mem_nhds hzpos)
            rw [hrange, nhdsWithin_univ] at hnbhd
            obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnbhd
            let y' := snocVec (initVec y) (-(ε / 2))
            have hy'_ball : y' ∈ Metric.ball y ε := by
              rw [Metric.mem_ball, EuclideanSpace.dist_eq]
              have hsum : ∑ i : Fin (n + 2), dist (y' i) (y i) ^ 2 = (ε / 2) ^ 2 := by
                rw [Fin.sum_univ_castSucc]
                have h0 : ∑ i : Fin (n + 1), dist (y' i.castSucc) (y i.castSucc) ^ 2 = 0 := by
                  refine Finset.sum_eq_zero fun i _ => ?_
                  simp [y', snocVec, initVec, Fin.snoc_castSucc]
                rw [h0, zero_add]
                have hlast : y' (Fin.last (n + 1)) = -(ε / 2) := lastCoord_snocVec _ _
                have hylast : y (Fin.last (n + 1)) = 0 := hu
                rw [hlast, hylast, dist_zero_right, Real.norm_eq_abs, abs_neg, sq_abs]
              rw [hsum, Real.sqrt_sq (le_of_lt (half_pos hε))]
              exact half_lt_self hε
            obtain ⟨⟨⟨y₂, ⟨w₂, z₂⟩⟩, hs₂⟩, hz₂, hy₂_eq⟩ := hball hy'_ball
            have hy₂_u : lastCoord y₂ = -(ε / 2) := by
              have : y₂ = y' := hy₂_eq
              rw [this, lastCoord_snocVec]
            have hz₂' : 0 < z₂ := hz₂
            rcases hs₂.2 with ⟨hu_ge, -⟩ | ⟨-, hz_neg⟩
            · linarith
            · have hz_neg' : z₂ = -stepAHeight n (initVec y₂, w₂) := hz_neg
              have : z₂ ≤ 0 := by
                rw [hz_neg']; linarith [stepAHeight_nonneg n (initVec y₂, w₂)]
              linarith
        refine ⟨hz0, ?_⟩
        have hh0 : stepAHeight n (initVec y, w) = 0 := by
          rcases hs.2 with ⟨-, hz_eq⟩ | ⟨-, hz_eq⟩
          · have hz_eq' : z = stepAHeight n (initVec y, w) := hz_eq; linarith
          · have hz_eq' : z = -stepAHeight n (initVec y, w) := hz_eq; linarith
        exact (stepAHeight_eq_zero_iff n _).mp hh0
      · rintro ⟨rfl, hprev⟩ U hU
        rw [hrange, nhdsWithin_univ]
        rw [nhds_subtype_eq_comap, Filter.mem_comap] at hU
        obtain ⟨W, hW_nhds, hW_sub⟩ := hU
        rw [nhds_prod_eq, Filter.mem_prod_iff] at hW_nhds
        obtain ⟨A, hA_nhds, B, hB_nhds, hAB⟩ := hW_nhds
        rw [nhds_prod_eq, Filter.mem_prod_iff] at hB_nhds
        obtain ⟨Bw, hBw_nhds, Bz, hBz_nhds, hBwz⟩ := hB_nhds
        have hw_mem : w ∈ Bw := mem_of_mem_nhds hBw_nhds
        have hh0 : stepAHeight n (initVec y, w) = 0 := (stepAHeight_eq_zero_iff n _).mpr hprev
        have hcont_pos : Continuous (fun y' : EuclideanSpace ℝ (Fin (n + 2)) =>
            stepAHeight n (initVec y', w)) :=
          (continuous_stepAHeight n).comp (continuous_initVec.prodMk continuous_const)
        have hpre_pos : (fun y' => stepAHeight n (initVec y', w)) ⁻¹' Bz ∈ nhds y :=
          hcont_pos.continuousAt (by simpa [hh0] using hBz_nhds)
        have hpre_neg : (fun y' => -stepAHeight n (initVec y', w)) ⁻¹' Bz ∈ nhds y :=
          hcont_pos.neg.continuousAt (by simpa [hh0] using hBz_nhds)
        refine Filter.mem_of_superset (Filter.inter_mem hA_nhds (Filter.inter_mem hpre_pos hpre_neg)) ?_
        rintro y' ⟨hy'A, hy'pos, hy'neg⟩
        by_cases hu' : 0 ≤ lastCoord y'
        · have hs' : (y', (w, stepAHeight n (initVec y', w))) ∈ stepASet (n + 1) :=
            ⟨hs.1, Or.inl ⟨hu', rfl⟩⟩
          exact ⟨⟨(y', (w, stepAHeight n (initVec y', w))), hs'⟩,
            hW_sub (hAB ⟨hy'A, hBwz ⟨hw_mem, hy'pos⟩⟩), rfl⟩
        · have hs' : (y', (w, -stepAHeight n (initVec y', w))) ∈ stepASet (n + 1) :=
            ⟨hs.1, Or.inr ⟨le_of_not_ge hu', rfl⟩⟩
          exact ⟨⟨(y', (w, -stepAHeight n (initVec y', w))), hs'⟩,
            hW_sub (hAB ⟨hy'A, hBwz ⟨hw_mem, hy'neg⟩⟩), rfl⟩
  | succ k ih =>
    rcases s with ⟨⟨y, ⟨w, z⟩⟩, hs⟩
    by_cases hu : lastCoord y ≠ 0
    · exact ⟨fun _ => Or.inl hu, fun _ =>
        stableCore_subset_glaeserIter _ _
          (robustLocus_subset_stableCore _ (stepA_nonzero_last_subset_robustLocus n (show lastCoord (⟨(y, (w, z)), hs⟩ : stepASet (n + 1)).1.1 ≠ 0 from hu)))⟩
    · push Not at hu
      simp only [hu, ne_eq, not_true_eq_false, false_or]
      constructor
      · intro hstep
        rw [glaeserIter_succ, mem_glaeserStep_iff] at hstep
        obtain ⟨hp_prev, hopen⟩ := hstep
        have hprev_iff := (ih ⟨(y, (w, z)), hs⟩).mp hp_prev
        rcases hprev_iff with hne | ⟨hz0, hprev, hmem_k⟩
        · exact absurd hu hne
        · subst hz0
          refine ⟨rfl, hprev, ?_⟩
          rw [glaeserIter_succ, mem_glaeserStep_iff]
          refine ⟨hmem_k, fun U₀ hU₀ => ?_⟩
          rw [hrange_prev, nhdsWithin_univ]
          rw [nhds_subtype_eq_comap, Filter.mem_comap] at hU₀
          obtain ⟨W₀, hW₀_nhds, hW₀_sub⟩ := hU₀
          let U : Set (stepASet (n + 1)) :=
            { t | (initVec t.1.1, t.1.2.1) ∈ W₀ }
          have hcont_proj : Continuous (fun t : stepASet (n + 1) => (initVec t.1.1, t.1.2.1)) :=
            (continuous_initVec.comp (continuous_stepAProj (n + 1))).prodMk
              (continuous_fst.comp (continuous_snd.comp continuous_subtypeVal))
          have hU_nhds : U ∈ nhds (⟨(y, (w, 0)), hs⟩ : stepASet (n + 1)) :=
            hcont_proj.continuousAt hW₀_nhds
          have hnbhd := hopen U hU_nhds
          rw [hrange, nhdsWithin_univ] at hnbhd
          have hcont_snoc : Continuous (fun x' : EuclideanSpace ℝ (Fin (n + 1)) => snocVec x' 0) :=
            continuous_snocVec.comp (continuous_id.prodMk continuous_const)
          have hpre := hcont_snoc.continuousAt
            (by rw [show snocVec (initVec y) 0 = y by rw [← hu, snocVec_init_last]]; exact hnbhd)
          refine Filter.mem_of_superset hpre ?_
          intro x' hx'
          obtain ⟨t, ⟨htU, ht_iter⟩, ht_eq⟩ := hx'
          have ht_last : lastCoord t.1.1 = 0 := by
            have : t.1.1 = snocVec x' 0 := ht_eq
            rw [this, lastCoord_snocVec]
          have ht_init : initVec t.1.1 = x' := by
            have : t.1.1 = snocVec x' 0 := ht_eq
            rw [this, initVec_snocVec]
          rcases (ih t).mp ht_iter with ht_ne | ⟨-, ht_prev, ht_k⟩
          · exact absurd ht_last ht_ne
          · refine ⟨⟨(initVec t.1.1, t.1.2.1), ht_prev⟩, ⟨hW₀_sub htU, ht_k⟩, ht_init⟩
      · rintro ⟨rfl, hprev, hmem_k1⟩
        rw [glaeserIter_succ, mem_glaeserStep_iff]
        have hp_prev : (⟨(y, (w, 0)), hs⟩ : stepASet (n + 1)) ∈ glaeserIter (stepAProj (n + 1)) (k + 1) :=
          (ih ⟨(y, (w, 0)), hs⟩).mpr (Or.inr ⟨rfl, hprev, glaeserIter_succ_subset _ k hmem_k1⟩)
        refine ⟨hp_prev, fun U hU => ?_⟩
        rw [hrange, nhdsWithin_univ]
        rw [nhds_subtype_eq_comap, Filter.mem_comap] at hU
        obtain ⟨W, hW_nhds, hW_sub⟩ := hU
        rw [nhds_prod_eq, Filter.mem_prod_iff] at hW_nhds
        obtain ⟨A, hA_nhds, B, hB_nhds, hAB⟩ := hW_nhds
        rw [nhds_prod_eq, Filter.mem_prod_iff] at hB_nhds
        obtain ⟨Bw, hBw_nhds, Bz, hBz_nhds, hBwz⟩ := hB_nhds
        have hw_mem : w ∈ Bw := mem_of_mem_nhds hBw_nhds
        have h0_Bz : (0 : ℝ) ∈ Bz := mem_of_mem_nhds hBz_nhds
        have hh0 : stepAHeight n (initVec y, w) = 0 := (stepAHeight_eq_zero_iff n _).mpr hprev
        have hcont_pos : Continuous (fun y' : EuclideanSpace ℝ (Fin (n + 2)) =>
            stepAHeight n (initVec y', w)) :=
          (continuous_stepAHeight n).comp (continuous_initVec.prodMk continuous_const)
        have hpre_pos : (fun y' => stepAHeight n (initVec y', w)) ⁻¹' Bz ∈ nhds y :=
          hcont_pos.continuousAt (by simpa [hh0] using hBz_nhds)
        have hpre_neg : (fun y' => -stepAHeight n (initVec y', w)) ⁻¹' Bz ∈ nhds y :=
          hcont_pos.neg.continuousAt (by simpa [hh0] using hBz_nhds)
        let U₀ : Set (stepASet n) := { t | snocVec t.1.1 0 ∈ A ∧ t.1.2 ∈ Bw }
        have hU₀_nhds : U₀ ∈ nhds (⟨(initVec y, w), hprev⟩ : stepASet n) := by
          have h1 : (fun t : stepASet n => snocVec t.1.1 0) ⁻¹' A ∈
              nhds (⟨(initVec y, w), hprev⟩ : stepASet n) :=
            (continuous_snocVec.comp ((continuous_stepAProj n).prodMk continuous_const)).continuousAt
              (by dsimp only [Function.comp_apply]; rw [show snocVec (stepAProj n ⟨(initVec y, w), hprev⟩) 0 = y by change snocVec (initVec y) 0 = y; rw [← hu, snocVec_init_last]]; exact hA_nhds)
          have h2 : (fun t : stepASet n => t.1.2) ⁻¹' Bw ∈
              nhds (⟨(initVec y, w), hprev⟩ : stepASet n) :=
            (continuous_snd.comp continuous_subtypeVal).continuousAt hBw_nhds
          exact Filter.inter_mem h1 h2
        rw [glaeserIter_succ, mem_glaeserStep_iff] at hmem_k1
        have hnbhd₀ := hmem_k1.2 U₀ hU₀_nhds
        rw [hrange_prev, nhdsWithin_univ] at hnbhd₀
        have hpre_init : initVec ⁻¹' (stepAProj n '' (U₀ ∩ glaeserIter (stepAProj n) k)) ∈ nhds y :=
          continuous_initVec.continuousAt hnbhd₀
        refine Filter.mem_of_superset
          (Filter.inter_mem (Filter.inter_mem hA_nhds (Filter.inter_mem hpre_pos hpre_neg)) hpre_init) ?_
        rintro y' ⟨⟨hy'A, hy'pos, hy'neg⟩, hy'init⟩
        by_cases hu' : lastCoord y' = 0
        · obtain ⟨⟨⟨x', w'⟩, hx'w'⟩, ⟨⟨hx'A, hw'Bw⟩, ht_k⟩, hx'_eq⟩ := hy'init
          have hx'eq : x' = initVec y' := hx'_eq
          have hy'_eq : snocVec x' 0 = y' := by
            rw [hx'eq, ← hu', snocVec_init_last]
          have hs' : (y', (w', 0)) ∈ stepASet (n + 1) := by
            have hh'0 : stepAHeight n (initVec y', w') = 0 :=
              (stepAHeight_eq_zero_iff n _).mpr (hx'eq ▸ hx'w')
            refine ⟨(stepASet_subset_auxCube n hx'w').2, Or.inl ⟨by rw [hu'], ?_⟩⟩
            exact hh'0.symm
          have ht'_U : (⟨(y', (w', 0)), hs'⟩ : stepASet (n + 1)) ∈ U :=
            hW_sub (hAB ⟨hy'_eq ▸ hx'A, hBwz ⟨hw'Bw, h0_Bz⟩⟩)
          have ht'_iter : (⟨(y', (w', 0)), hs'⟩ : stepASet (n + 1)) ∈
              glaeserIter (stepAProj (n + 1)) (k + 1) :=
            (ih ⟨(y', (w', 0)), hs'⟩).mpr
              (Or.inr ⟨rfl, hx'eq ▸ hx'w', by
                have hsub : (⟨(initVec y', w'), hx'eq ▸ hx'w'⟩ : stepASet n) = ⟨(x', w'), hx'w'⟩ :=
                  Subtype.ext (Prod.ext hx'eq.symm rfl)
                rwa [hsub]⟩)
          exact ⟨⟨(y', (w', 0)), hs'⟩, ⟨ht'_U, ht'_iter⟩, rfl⟩
        · by_cases hu'_pos : 0 ≤ lastCoord y'
          · have hs' : (y', (w, stepAHeight n (initVec y', w))) ∈ stepASet (n + 1) :=
              ⟨hs.1, Or.inl ⟨hu'_pos, rfl⟩⟩
            have ht'_U : (⟨(y', (w, stepAHeight n (initVec y', w))), hs'⟩ : stepASet (n + 1)) ∈ U :=
              hW_sub (hAB ⟨hy'A, hBwz ⟨hw_mem, hy'pos⟩⟩)
            have ht'_iter : (⟨(y', (w, stepAHeight n (initVec y', w))), hs'⟩ : stepASet (n + 1)) ∈
                glaeserIter (stepAProj (n + 1)) (k + 1) :=
              stableCore_subset_glaeserIter _ _
                (robustLocus_subset_stableCore _ (stepA_nonzero_last_subset_robustLocus n hu'))
            exact ⟨⟨(y', (w, stepAHeight n (initVec y', w))), hs'⟩, ⟨ht'_U, ht'_iter⟩, rfl⟩
          · have hs' : (y', (w, -stepAHeight n (initVec y', w))) ∈ stepASet (n + 1) :=
              ⟨hs.1, Or.inr ⟨le_of_not_ge hu'_pos, rfl⟩⟩
            have ht'_U : (⟨(y', (w, -stepAHeight n (initVec y', w))), hs'⟩ : stepASet (n + 1)) ∈ U :=
              hW_sub (hAB ⟨hy'A, hBwz ⟨hw_mem, hy'neg⟩⟩)
            have ht'_iter : (⟨(y', (w, -stepAHeight n (initVec y', w))), hs'⟩ : stepASet (n + 1)) ∈
                glaeserIter (stepAProj (n + 1)) (k + 1) :=
              stableCore_subset_glaeserIter _ _
                (robustLocus_subset_stableCore _ (stepA_nonzero_last_subset_robustLocus n hu'))
            exact ⟨⟨(y', (w, -stepAHeight n (initVec y', w))), hs'⟩, ⟨ht'_U, ht'_iter⟩, rfl⟩

/-- The marked lift `p_d` survives through step `d - 1` and disappears at step `d`! -/
theorem stepAMark_exact_removal : ∀ n : ℕ,
    (⟨stepAMark n, stepAMark_mem n⟩ : stepASet n) ∈ glaeserIter (stepAProj n) n ∧
    (⟨stepAMark n, stepAMark_mem n⟩ : stepASet n) ∉ glaeserIter (stepAProj n) (n + 1)
  | 0 => by
    rw [glaeserIter_zero, glaeserIter_one, stepA0_glaeser_loci.1]
    refine ⟨trivial, ?_⟩
    simp [stepAMark]
  | n + 1 => by
    obtain ⟨hsurv, hrem⟩ := stepAMark_exact_removal n
    have hinit : initVec (0 : EuclideanSpace ℝ (Fin (n + 2))) = 0 := by ext i; simp [initVec]
    have hlast : lastCoord (0 : EuclideanSpace ℝ (Fin (n + 2))) = 0 := by simp [lastCoord]
    constructor
    · rw [stepA_glaeserIter_succ_iff]
      right
      refine ⟨rfl, ?_, ?_⟩
      · simpa [stepAMark, auxZero, hinit] using stepAMark_mem n
      · have hEq : (⟨(initVec (stepAMark (n + 1)).1, (stepAMark (n + 1)).2.1),
            by simpa [stepAMark, auxZero, hinit] using stepAMark_mem n⟩ : stepASet n) =
            ⟨stepAMark n, stepAMark_mem n⟩ :=
          Subtype.ext (Prod.ext hinit rfl)
        rwa [hEq]
    · rw [stepA_glaeserIter_succ_iff]
      rintro (hne | ⟨-, hprev, hmem⟩)
      · exact hne hlast
      · have hEq : (⟨(initVec (stepAMark (n + 1)).1, (stepAMark (n + 1)).2.1), hprev⟩ : stepASet n) =
            ⟨stepAMark n, stepAMark_mem n⟩ :=
          Subtype.ext (Prod.ext hinit rfl)
        rw [hEq] at hmem
        exact hrem hmem

/-- Step A stabilizes at step `d = n + 1`: `P_{d+1}(S_d) = P_d(S_d) = stableCore (stepAProj n)`. -/
theorem stepA_stabilizes : ∀ n : ℕ,
    glaeserIter (stepAProj n) (n + 2) = glaeserIter (stepAProj n) (n + 1)
  | 0 => by
    apply Set.Subset.antisymm (glaeserIter_succ_subset _ 1)
    rw [glaeserIter_one, stepA0_glaeser_loci.1, ← stepA0_glaeser_loci.2.2]
    exact stableCore_subset_glaeserIter _ 2
  | n + 1 => by
    have ih := stepA_stabilizes n
    ext s
    rw [stepA_glaeserIter_succ_iff, stepA_glaeserIter_succ_iff, ih]

end StepAGlaeser

section Theorem2Dim1

/-- **Theorem 2 (`d = 1, r = 2` case, `STABLE-CORE.md` §2)**:
`stepASet 0 ⊆ ℝ × [-1, 1]` is closed and connected, `stepAProj 0 : stepASet 0 → ℝ` is a proper
surjective linear projection, and on the unit sphere `S^0 = Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1`:
- At step `0`: `stepASet 0` is a single connected component whose image is all of `ℝ` (hence covers `S^0`).
- At step `1` (which equals both `stableCore` and `robustLocus`): `W_1 > 0` and `W_2 = 0`. -/
theorem theorem2_sharpness_coverage_dim1 :
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1
    IsClosed (stepASet 0) ∧
    IsConnected (stepASet 0) ∧
    IsProperMap (stepAProj 0) ∧
    Function.Surjective (stepAProj 0) ∧
    (0 < W_M (stepAProj 0) S 1 ∧ W_M (stepAProj 0) S 2 = 0) ∧
    (0 < W_R (stepAProj 0) S 1 ∧ W_R (stepAProj 0) S 2 = 0) := by
  intro S
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  let vPos : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => (1 : ℝ))
  let vNeg : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => (-1 : ℝ))
  have hv_pos_mem : vPos ∈ S := by
    rw [mem_sphere_fin1]; show |(1 : ℝ)| = 1; norm_num
  have hv_neg_mem : vNeg ∈ S := by
    rw [mem_sphere_fin1]; show |(-1 : ℝ)| = 1; norm_num
  have hS_ne : S.Nonempty := ⟨vPos, hv_pos_mem⟩
  have hconn : IsConnected (stepASet 0) := by
    have hpc : IsPathConnected (stepASet 0) := by
      refine ⟨stepAMark 0, stepAMark_mem 0, fun s hs => ?_⟩
      rcases s with ⟨y, ⟨⟨⟩, z⟩⟩
      rcases hs.2 with ⟨hy, hz1⟩ | ⟨hy, hzm1⟩ | hy0
      · have hz1' : z = 1 := hz1; subst hz1'
        have h1 : JoinedIn (stepASet 0) (stepAMark 0) (0, ((), 1)) := by
          refine ⟨{
            toFun := fun t => (0, ((), (t : ℝ)))
            continuous_toFun := continuous_const.prodMk (continuous_const.prodMk continuous_subtypeVal)
            source' := rfl
            target' := rfl
          }, fun t => ⟨⟨by show (-1 : ℝ) ≤ (t : ℝ); linarith [t.2.1],
            by show (t : ℝ) ≤ 1; exact t.2.2⟩, Or.inr (Or.inr (show (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 by simp))⟩⟩
        have h2 : JoinedIn (stepASet 0) (0, ((), 1)) (y, ((), 1)) := by
          refine ⟨{
            toFun := fun t => ((t : ℝ) • y, ((), 1))
            continuous_toFun := (continuous_subtypeVal.smul continuous_const).prodMk continuous_const
            source' := by simp
            target' := by simp
          }, fun t => ⟨⟨by show (-1 : ℝ) ≤ 1; norm_num, by show (1 : ℝ) ≤ 1; norm_num⟩,
            Or.inl ⟨by show 0 ≤ ((t : ℝ) • y) 0; exact mul_nonneg t.2.1 hy, rfl⟩⟩⟩
        exact h1.trans h2
      · have hzm1' : z = -1 := hzm1; subst hzm1'
        have h1 : JoinedIn (stepASet 0) (stepAMark 0) (0, ((), -1)) := by
          refine ⟨{
            toFun := fun t => (0, ((), -(t : ℝ)))
            continuous_toFun := continuous_const.prodMk (continuous_const.prodMk continuous_subtypeVal.neg)
            source' := by simp [stepAMark, auxZero]
            target' := by simp
          }, fun t => ⟨⟨by show (-1 : ℝ) ≤ -(t : ℝ); linarith [t.2.2],
            by show -(t : ℝ) ≤ 1; linarith [t.2.1]⟩, Or.inr (Or.inr (show (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 by simp))⟩⟩
        have h2 : JoinedIn (stepASet 0) (0, ((), -1)) (y, ((), -1)) := by
          refine ⟨{
            toFun := fun t => ((t : ℝ) • y, ((), -1))
            continuous_toFun := (continuous_subtypeVal.smul continuous_const).prodMk continuous_const
            source' := by simp
            target' := by simp
          }, fun t => ⟨⟨by show (-1 : ℝ) ≤ -1; norm_num, by show (-1 : ℝ) ≤ 1; norm_num⟩,
            Or.inr (Or.inl ⟨by show ((t : ℝ) • y) 0 ≤ 0
                               exact mul_nonpos_of_nonneg_of_nonpos t.2.1 hy, rfl⟩)⟩⟩
        exact h1.trans h2
      · have hy_zero : y = 0 := by ext i; fin_cases i; exact hy0
        subst hy_zero
        have hz_lo : -1 ≤ z := hs.1.1
        have hz_hi : z ≤ 1 := hs.1.2
        refine ⟨{
          toFun := fun t => (0, ((), (t : ℝ) * z))
          continuous_toFun := continuous_const.prodMk
            (continuous_const.prodMk (continuous_subtypeVal.mul continuous_const))
          source' := by simp [stepAMark, auxZero]
          target' := by simp
        }, fun t => ⟨⟨by show (-1 : ℝ) ≤ (t : ℝ) * z; nlinarith [t.2.1, t.2.2],
          by show (t : ℝ) * z ≤ 1; nlinarith [t.2.1, t.2.2]⟩, Or.inr (Or.inr (show (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 by simp))⟩⟩
    exact hpc.isConnected
  have hR := stepA0_glaeser_loci.2.1
  have hM := stepA0_glaeser_loci.2.2
  have hpos_mem : (vPos, ((), (1 : ℝ))) ∈ stepASet 0 :=
    ⟨⟨by norm_num, by norm_num⟩, Or.inl ⟨by simp [vPos], rfl⟩⟩
  have hneg_mem : (vNeg, ((), (-1 : ℝ))) ∈ stepASet 0 :=
    ⟨⟨by norm_num, by norm_num⟩, Or.inr (Or.inl ⟨by simp [vNeg], rfl⟩)⟩
  let cPos : ConnectedComponents (robustLocus (stepAProj 0)) :=
    ConnectedComponents.mk ⟨⟨(vPos, ((), 1)), hpos_mem⟩, by rw [hR]; simp [vPos]⟩
  let cNeg : ConnectedComponents (robustLocus (stepAProj 0)) :=
    ConnectedComponents.mk ⟨⟨(vNeg, ((), -1)), hneg_mem⟩, by rw [hR]; simp [vNeg]⟩
  have hR1_pos : 0 < W_R (stepAProj 0) S 1 := by
    have hge1 : 1 ≤ W_R (stepAProj 0) S 1 := by
      unfold W_R W
      apply le_csInf
      · exact ⟨_, {cPos}, Finset.singleton_nonempty cPos, by simp, rfl⟩
      · rintro _ ⟨T, hTne, hTcard, rfl⟩
        have hcard1 : T.card = 1 := le_antisymm hTcard (Finset.one_le_card.mpr hTne)
        obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hcard1
        have hbdd : BddAbove ((menuPointErr (fun c => stepAProj 0 '' componentSet (stepAProj 0) c)
            {c} (Finset.singleton_nonempty c)) '' S) :=
          (hS_comp.image (continuous_menuPointErr _ _ _)).bddAbove
        have hsub : componentSet (stepAProj 0) c ⊆
            { s : stepASet 0 | s.1.1 0 < 0 } ∪ { s : stepASet 0 | 0 < s.1.1 0 } := by
          intro s hs
          have hne : s.1.1 0 ≠ 0 := by
            have := componentSet_subset_robustLocus (stepAProj 0) c hs
            rw [hR] at this
            exact this
          exact lt_or_gt_of_ne hne
        have hdisj : componentSet (stepAProj 0) c ∩
            ({ s : stepASet 0 | s.1.1 0 < 0 } ∩ { s : stepASet 0 | 0 < s.1.1 0 }) = ∅ := by
          ext s; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false, not_and]; intro _ h1 h2; linarith
        have hU : IsOpen ({ s : stepASet 0 | s.1.1 0 < 0 }) :=
          isOpen_lt ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp (continuous_stepAProj 0)) continuous_const
        have hV : IsOpen ({ s : stepASet 0 | 0 < s.1.1 0 }) :=
          isOpen_lt continuous_const ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp (continuous_stepAProj 0))
        rcases isPreconnected_subset_left_or_right
            (isConnected_componentSet (stepAProj 0) c).isPreconnected hU hV hsub hdisj with hL | hR'
        · have hcl : closure (stepAProj 0 '' componentSet (stepAProj 0) c) ⊆
              { y : EuclideanSpace ℝ (Fin 1) | y 0 ≤ 0 } := by
            refine closure_minimal ?_ (isClosed_le (EuclideanSpace.proj (0 : Fin 1)).continuous continuous_const)
            rintro y ⟨s, hs, rfl⟩
            exact le_of_lt (show s.1.1 0 < 0 from hL hs)
          calc (1 : ℝ)
              ≤ Metric.infDist vPos { y : EuclideanSpace ℝ (Fin 1) | y 0 ≤ 0 } := by
                rw [Metric.le_infDist ⟨0, by show (0 : EuclideanSpace ℝ (Fin 1)) 0 ≤ 0; simp⟩]
                intro y hy
                rw [dist_fin1]
                have hy0 : y 0 ≤ 0 := hy
                have hv0 : vPos 0 = 1 := by simp [vPos]
                rw [hv0, abs_of_nonneg (by linarith)]
                linarith
            _ ≤ Metric.infDist vPos (closure (stepAProj 0 '' componentSet (stepAProj 0) c)) :=
                Metric.infDist_le_infDist_of_subset hcl
                  ((componentSet_nonempty (stepAProj 0) c).image _).closure
            _ = menuPointErr (fun c => stepAProj 0 '' componentSet (stepAProj 0) c)
                  {c} (Finset.singleton_nonempty c) vPos := by
                simp [menuPointErr, strategyErr, closedAttainable]
            _ ≤ menuErr (fun c => stepAProj 0 '' componentSet (stepAProj 0) c)
                  S {c} (Finset.singleton_nonempty c) :=
                le_csSup hbdd ⟨vPos, hv_pos_mem, rfl⟩
        · have hcl : closure (stepAProj 0 '' componentSet (stepAProj 0) c) ⊆
              { y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0 } := by
            refine closure_minimal ?_ (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous)
            rintro y ⟨s, hs, rfl⟩
            exact le_of_lt (show 0 < s.1.1 0 from hR' hs)
          calc (1 : ℝ)
              ≤ Metric.infDist vNeg { y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0 } := by
                rw [Metric.le_infDist ⟨0, by show 0 ≤ (0 : EuclideanSpace ℝ (Fin 1)) 0; simp⟩]
                intro y hy
                rw [dist_fin1]
                have hy0 : 0 ≤ y 0 := hy
                have hv0 : vNeg 0 = -1 := by simp [vNeg]
                rw [hv0, abs_of_nonpos (by linarith)]
                linarith
            _ ≤ Metric.infDist vNeg (closure (stepAProj 0 '' componentSet (stepAProj 0) c)) :=
                Metric.infDist_le_infDist_of_subset hcl
                  ((componentSet_nonempty (stepAProj 0) c).image _).closure
            _ = menuPointErr (fun c => stepAProj 0 '' componentSet (stepAProj 0) c)
                  {c} (Finset.singleton_nonempty c) vNeg := by
                simp [menuPointErr, strategyErr, closedAttainable]
            _ ≤ menuErr (fun c => stepAProj 0 '' componentSet (stepAProj 0) c)
                  S {c} (Finset.singleton_nonempty c) :=
                le_csSup hbdd ⟨vNeg, hv_neg_mem, rfl⟩
    linarith
  have hR2_zero : W_R (stepAProj 0) S 2 = 0 := by
    classical
    have hle0 : W_R (stepAProj 0) S 2 ≤ 0 := by
      have hmenu : menuErr (fun c => stepAProj 0 '' componentSet (stepAProj 0) c)
          S {cPos, cNeg} (Finset.insert_nonempty _ _) ≤ 0 := by
        unfold menuErr
        apply csSup_le (hS_ne.image _)
        rintro _ ⟨y, hyS, rfl⟩
        have hy_abs : |y 0| = 1 := (mem_sphere_fin1 y).mp hyS
        rcases eq_or_eq_neg_of_abs_eq hy_abs with hy1 | hym1
        · have hy_eq : y = vPos := by ext i; fin_cases i; simpa [vPos] using hy1
          subst hy_eq
          have hmem : vPos ∈ closedAttainable (fun c => stepAProj 0 '' componentSet (stepAProj 0) c) cPos :=
            subset_closure ⟨⟨(vPos, ((), 1)), hpos_mem⟩, ⟨by rw [hR]; simp [vPos], rfl⟩, rfl⟩
          calc menuPointErr (fun c => stepAProj 0 '' componentSet (stepAProj 0) c)
                  {cPos, cNeg} (Finset.insert_nonempty _ _) vPos
              ≤ strategyErr (fun c => stepAProj 0 '' componentSet (stepAProj 0) c) cPos vPos :=
                Finset.inf'_le _ (by simp)
            _ = 0 := Metric.infDist_zero_of_mem hmem
        · have hy_eq : y = vNeg := by ext i; fin_cases i; simpa [vNeg] using hym1
          subst hy_eq
          have hmem : vNeg ∈ closedAttainable (fun c => stepAProj 0 '' componentSet (stepAProj 0) c) cNeg :=
            subset_closure ⟨⟨(vNeg, ((), -1)), hneg_mem⟩, ⟨by rw [hR]; simp [vNeg], rfl⟩, rfl⟩
          calc menuPointErr (fun c => stepAProj 0 '' componentSet (stepAProj 0) c)
                  {cPos, cNeg} (Finset.insert_nonempty _ _) vNeg
              ≤ strategyErr (fun c => stepAProj 0 '' componentSet (stepAProj 0) c) cNeg vNeg :=
                Finset.inf'_le _ (by simp)
            _ = 0 := Metric.infDist_zero_of_mem hmem
      calc W_R (stepAProj 0) S 2
          ≤ menuErr (fun c => stepAProj 0 '' componentSet (stepAProj 0) c)
              S {cPos, cNeg} (Finset.insert_nonempty _ _) := by
            unfold W_R W
            apply csInf_le
            · refine ⟨0, ?_⟩
              rintro _ ⟨T, hTne, -, rfl⟩
              unfold menuErr
              exact le_trans (menuPointErr_nonneg _ T hTne vPos)
                (le_csSup (hS_comp.image (continuous_menuPointErr _ T hTne)).bddAbove ⟨vPos, hv_pos_mem, rfl⟩)
            · exact ⟨{cPos, cNeg}, Finset.insert_nonempty _ _, Finset.card_le_two, rfl⟩
        _ ≤ 0 := hmenu
    have hge0 : 0 ≤ W_R (stepAProj 0) S 2 := by
      unfold W_R W
      apply le_csInf
      · exact ⟨_, {cPos}, Finset.singleton_nonempty cPos, by norm_num, rfl⟩
      · rintro _ ⟨T, hTne, -, rfl⟩
        unfold menuErr
        exact le_trans (menuPointErr_nonneg _ T hTne vPos)
          (le_csSup (hS_comp.image (continuous_menuPointErr _ T hTne)).bddAbove ⟨vPos, hv_pos_mem, rfl⟩)
    exact le_antisymm hle0 hge0
  have : Nonempty (ConnectedComponents (robustLocus (stepAProj 0))) := ⟨cPos⟩
  have : Nonempty (ConnectedComponents (stableCore (stepAProj 0))) :=
    ⟨ConnectedComponents.mk ⟨⟨(vPos, ((), 1)), hpos_mem⟩, by rw [hM]; simp [vPos]⟩⟩
  have hMR1 : W_R (stepAProj 0) S 1 = W_M (stepAProj 0) S 1 :=
    W_M_eq_W_R_of_stableCore_eq_robustLocus (stepAProj 0) (hM.trans hR.symm) hS_comp hS_ne le_rfl
  have hMR2 : W_R (stepAProj 0) S 2 = W_M (stepAProj 0) S 2 :=
    W_M_eq_W_R_of_stableCore_eq_robustLocus (stepAProj 0) (hM.trans hR.symm) hS_comp hS_ne (by norm_num)
  exact ⟨isClosed_stepASet 0, hconn, isProperMap_stepAProj 0, surjective_stepAProj 0,
    ⟨hMR1 ▸ hR1_pos, hMR2 ▸ hR2_zero⟩, ⟨hR1_pos, hR2_zero⟩⟩

end Theorem2Dim1

end StructureCompetition
