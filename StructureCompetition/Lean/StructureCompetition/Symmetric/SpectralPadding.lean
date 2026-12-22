module

public import StructureCompetition.Symmetric.Support

@[expose] public section
open scoped Matrix Matrix.Norms.Elementwise Topology
open Filter
namespace StructureCompetition.RankOneAtom
open HermMat
variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}



open scoped Classical

/-- Place a finite list of atoms in a larger set of slots, padding with zero.
Each atom occurs once and no new nonzero slots are introduced. -/
lemma pad_atoms {ι : Type*} [Fintype ι] (B : ι → RankOneAtom 𝕜 n)
    (h : Fintype.card ι ≤ m) :
    ∃ A : Fin m → RankOneAtom 𝕜 n,
      effMap 𝕜 n m A = ∑ i, (B i).val ∧ supportCount A ≤ Fintype.card ι ∧
      ∀ j, A j = 0 ∨ ∃ i, A j = B i := by
  let e : ι ↪ Fin m := (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb h)
  let A := Function.extend e B (fun _ => 0)
  have he (i : ι) : A (e i) = B i := e.injective.extend_apply _ _ _
  have hz (j : Fin m) (hj : j ∉ Set.range e) : A j = 0 :=
    Function.extend_apply' _ _ _ hj
  refine ⟨A, ?_, ?_, ?_⟩
  · exact (Fintype.sum_of_injective e e.injective (fun i => (B i).val) (fun j => (A j).val)
      (fun j hj => by rw [hz j hj, coe_zero]) (fun i => by rw [he])).symm
  · rw [supportCount_sum, ← Fintype.sum_of_injective e e.injective
        (fun i => if B i ≠ 0 then (1 : ℕ) else 0) (fun j => if A j ≠ 0 then (1 : ℕ) else 0)
        (fun j hj => by simp [hz j hj]) (fun i => by rw [he])]
    simp only [Finset.sum_boole, Nat.cast_id]
    exact Finset.card_le_univ _
  · intro j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hj; exact Or.inr ⟨i,he i⟩
    · exact Or.inl (hz j hj)

lemma spectral_count (Y : HermMat 𝕜 n) :
    Fintype.card {k : Fin n // eigDesc Y k ≠ 0} = Y.1.rank := by
  rw [Fintype.card_subtype, ← posIndex_add_negIndex_eq_rank, posIndex, negIndex,
    ← Finset.card_union_of_disjoint, ← Finset.filter_or]
  · congr 1
    exact Finset.filter_congr fun i _ => by rw [or_comm, ne_iff_lt_or_gt]
  · rw [Finset.disjoint_filter]
    exact fun _ _ hp hn => hp.not_ge hn.le

/-- A normalized spectral term is entrywise dominated by its eigenvalue.
No continuous choice of the eigenbasis is needed. -/
lemma spectral_atom_bound (Y : HermMat 𝕜 n) (k : Fin n) :
    dist (mkAtom (eigDesc Y k) (eigBasis Y k).ofLp) 0 ≤ |eigDesc Y k| := by
  rw [Subtype.dist_eq, coe_zero, dist_zero_right, mkAtom_coe, norm_smul, Real.norm_eq_abs]
  have hb (i : Fin n) : ‖(eigBasis Y k).ofLp i‖ ≤ 1 :=
    (PiLp.norm_apply_le _ i).trans_eq ((eigBasis Y).norm_eq_one k)
  apply mul_le_of_le_one_right (abs_nonneg _)
  change ‖(rankOne (eigBasis Y k).ofLp).val‖ ≤ 1
  rw [Matrix.norm_le_iff zero_le_one]
  intro i j
  rw [rankOne_apply, norm_mul, norm_star]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hb j)).trans (hb i)

theorem small_exact_decomposition (Y : HermMat 𝕜 n) (hr : Y.1.rank ≤ m) :
    ∃ A ∈ exactSupport 𝕜 n m, effMap 𝕜 n m A = Y ∧
      ∀ j, A j = 0 ∨ ∃ k, dist (A j) 0 ≤ |eigDesc Y k| := by
  let B := fun k : {k : Fin n // eigDesc Y k ≠ 0} =>
    mkAtom (eigDesc Y k.val) (eigBasis Y k.val).ofLp
  obtain ⟨A,hout,hle,hcases⟩ := pad_atoms B ((spectral_count Y).trans_le hr)
  have he : effMap 𝕜 n m A = Y := by
    rw [hout]
    conv_rhs => rw [spectral_sum Y]
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun _ => rfl)
    intro k hk
    have hz : eigDesc Y k = 0 := by
      by_contra h
      exact hk ⟨⟨k,h⟩,rfl⟩
    rw [hz,zero_smul]
  refine ⟨A,le_antisymm (rank_le_support A) ?_,he,fun j => ?_⟩
  · rw [he]; exact hle.trans_eq (spectral_count Y)
  · rcases hcases j with h|⟨k,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨k.val,by rw [h]; exact spectral_atom_bound Y k.val⟩

/-- At the cone vertex, every sufficiently small feasible output has
a lift in any prescribed neighborhood with no redundant nonzero terms. -/
theorem zero_exact_lifting (U : Set (Fin m → RankOneAtom 𝕜 n))
    (hu : U ∈ 𝓝 (fun _ => 0)) :
    ∀ᶠ Z in 𝓝 (0 : HermMat 𝕜 n), Z.1.rank ≤ m →
      Z ∈ effMap 𝕜 n m '' (U ∩ exactSupport 𝕜 n m) := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hu
  have he : ∀ᶠ Z in 𝓝 (0 : HermMat 𝕜 n), ∀ k, |eigDesc Z k| < ε := by
    refine eventually_all.mpr fun k => ?_
    exact ((continuous_eigDesc k).abs.continuousAt).eventually
      (gt_mem_nhds (by simpa only [Function.comp_apply, eigDesc_zero, abs_zero] using hε))
  filter_upwards [he] with Z hz hr
  obtain ⟨A,hA,hY,hb⟩ := small_exact_decomposition Z hr
  refine ⟨A,⟨hball ((dist_pi_lt_iff hε).mpr ?_),hA⟩,hY⟩
  intro j
  rcases hb j with h|⟨k,h⟩
  · simpa [h]
  · exact lt_of_le_of_lt h (hz k)

end StructureCompetition.RankOneAtom
