module

public import StructureCompetition.Symmetric.RawSquarePaths

@[expose] public section
open scoped Matrix Matrix.Norms.Elementwise Topology
open Filter Matrix
namespace StructureCompetition.RankOneAtom
open HermMat
variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- Approximate every raw square tuple by independent frames with no zero
weights. Both perturbations use the same real parameter, avoiding the
finite spectrum of the original frame. -/
theorem raw_square_full_rank_dense :
    Dense {P : Raw 𝕜 n n | (rawMap P).1.rank = n} := by
  intro P
  let X := frame P
  let Z := fun t : ℝ => algebraMap 𝕜 (Matrix (Fin n) (Fin n) 𝕜) (t : 𝕜) - (-X)
  let Q : ℝ → Raw 𝕜 n n := fun t j => ((fillWeights P t j).1, (Z t).col j)
  have h0 : Q 0 = P := by
    funext j
    have he : (Z 0).col j = (P j).2 := by simp [Z]; rfl
    simp only [Q, fillWeights_zero, he]
  have hz : Continuous Z := by
    have he : Z = fun t : ℝ => (t : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜) - (-X) := by
      funext t; unfold Z; rw [Algebra.algebraMap_eq_smul_one]
    rw [he]
    exact ((RCLike.continuous_ofReal (K := 𝕜)).smul
      (continuous_const (y := (1 : Matrix (Fin n) (Fin n) 𝕜)))).sub continuous_const
  have hc : Continuous Q := continuous_pi fun j =>
    (continuous_fst.comp ((continuous_apply j).comp (continuous_fillWeights P))).prodMk
      (continuous_pi fun i => (continuous_apply j).comp ((continuous_apply i).comp hz))
  have ht : Tendsto Q (𝓝[≠] (0 : ℝ)) (𝓝 P) := by
    simpa only [h0] using (hc.continuousWithinAt (s := {0}ᶜ) (x := 0)).tendsto
  have hf : {t : ℝ | (t : 𝕜) ∈ spectrum 𝕜 (-X)}.Finite :=
    (Matrix.finite_spectrum (-X)).preimage RCLike.ofReal_injective.injOn
  apply mem_closure_of_tendsto ht
  filter_upwards [hf.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite 0),
    self_mem_nhdsWithin] with t hbad ht0
  have hu : IsUnit (Z t) := by
    change (t : 𝕜) ∉ spectrum 𝕜 (-X) at hbad
    exact not_not.mp (spectrum.mem_iff.not.mp hbad)
  exact (raw_full_rank_iff (Q t)).mpr
    ⟨linearIndependent_col_iff_isUnit.mpr hu, fillWeights_ne P ht0⟩

theorem raw_square_dense :
    Dense (robustLocus (rawMap (𝕜 := 𝕜) (n := n) (m := n))) :=
  raw_square_full_rank_dense.mono fun _ hp => raw_full_rank_robust hp

private lemma joined_component {P Q : Raw 𝕜 n n} {c}
    (hp : P ∈ componentSet rawMap c) (hj : JoinedIn (robustLocus rawMap) P Q) :
    Q ∈ componentSet rawMap c := by
  obtain ⟨d,hd⟩ := connected_subset_robustLocus_subset_component rawMap
    (isPathConnected_pathComponentIn hj.mem.1).isConnected pathComponentIn_subset
  have hpd := hd (show P ∈ pathComponentIn (robustLocus rawMap) P from JoinedIn.refl hj.mem.1)
  have he : d = c := hpd.choose_spec.symm.trans hp.choose_spec
  rw [← he]
  exact hd hj

/-- Every component already realizes every robust output exactly. The
possible final sign correction does not change the output. -/
theorem raw_square_component_image (hn : 1 ≤ n)
    (c : ConnectedComponents (robustLocus (rawMap (𝕜 := 𝕜) (n := n) (m := n)))) :
    rawMap '' componentSet rawMap c = rawMap '' robustLocus (rawMap (m := n)) := by
  refine Set.Subset.antisymm (Set.image_mono (componentSet_subset_robustLocus _ _)) ?_
  obtain ⟨P,hP⟩ := componentSet_nonempty _ c
  have hr := componentSet_subset_robustLocus _ c hP
  rintro _ ⟨Q,hQ,rfl⟩
  rcases raw_square_join_or_reverse ⟨0,hn⟩ hr hQ with h|h
  · exact ⟨Q,joined_component hP h,rfl⟩
  · exact ⟨_,joined_component hP h,rawReverse_output _ _⟩

/-- Each determinant component contains lifts of all nonsingular outputs. -/
theorem raw_square_nonsingular_mem (hn : 1 ≤ n)
    (c : ConnectedComponents (robustLocus (rawMap (𝕜 := 𝕜) (n := n) (m := n))))
    {Y : HermMat 𝕜 n} (hy : Y.1.rank = n) : Y ∈ rawMap '' componentSet rawMap c := by
  have h : Y ∈ Set.range (rawMap (m := n)) := by rw [raw_range]; exact hy.le
  obtain ⟨P,rfl⟩ := h
  rw [raw_square_component_image hn]
  exact ⟨P,raw_full_rank_robust hy,rfl⟩

theorem raw_square_full_output (hn : 1 ≤ n)
    (c : ConnectedComponents (robustLocus (rawMap (𝕜 := 𝕜) (n := n) (m := n)))) :
    rawOutputs 𝕜 n n c = Set.univ := by
  rw [rawOutputs, raw_square_component_image hn]
  apply Set.eq_univ_of_forall
  intro Y
  have h : Y ∈ Set.range (rawMap (m := n)) := by
    rw [raw_range, rankLocus_univ le_rfl]; trivial
  obtain ⟨P,rfl⟩ := h
  exact image_closure_subset_closure_image continuous_rawMap ⟨P,raw_square_dense P,rfl⟩

theorem raw_square_exists_full_output (hn : 1 ≤ n) :
    ∃ c, rawOutputs 𝕜 n n c = Set.univ := by
  obtain ⟨P,hP⟩ := (raw_square_dense (𝕜 := 𝕜) (n := n)).nonempty
  exact ⟨ConnectedComponents.mk ⟨P,hP⟩,raw_square_full_output hn _⟩

end StructureCompetition.RankOneAtom
