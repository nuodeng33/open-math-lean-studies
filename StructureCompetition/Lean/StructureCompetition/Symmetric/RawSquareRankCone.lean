module

public import StructureCompetition.Symmetric.RawSquareTangent
public import Mathlib.Analysis.Calculus.FDeriv.Equiv

@[expose] public section
open scoped Matrix Matrix.Norms.Elementwise Topology
open Filter Matrix
namespace StructureCompetition.RankOneAtom
open HermMat
variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}

/-! Identification with the actual real tangent cone at exact rank.

For the upper inclusion, append the rescaled variation of a kernel
vector to a family of m independent columns of the limiting output.
An extra independent direction persists under small perturbations and
contradicts the rank bound. The lower inclusion uses the derivative of
the fixed-weight frame map and the chain rule for tangent cones.
-/

/-- Every tangent variation at the top stratum sends the kernel into
the original range. The tangent cone is taken in the real space of
self-adjoint matrices with its ordinary topology. -/
theorem tangent_rankLocus_kernel_to_range {Y H : HermMat 𝕜 n}
    (hr : Y.1.rank = m) (h : H ∈ tangentConeAt ℝ (rankLocus 𝕜 n m) Y)
    {v : Fin n → 𝕜} (hv : Y.1 *ᵥ v = 0) :
    H.1 *ᵥ v ∈ LinearMap.range Y.1.mulVecLin := by
  let S := LinearMap.range Y.1.mulVecLin
  let B := Module.finBasisOfFinrankEq 𝕜 S ((finrank_range_mulVecLin Y.1).trans hr)
  let X : Fin m → Fin n → 𝕜 := fun i => (B i).1
  have hi : LinearIndependent 𝕜 X := B.linearIndependent.map' S.subtype S.ker_subtype
  have hX (i : Fin m) : ∃ w, Y.1 *ᵥ w = X i := (B i).2
  choose w hw using hX
  by_contra hn
  have hnot : H.1 *ᵥ v ∉ Submodule.span 𝕜 (Set.range X) := by
    have hsub : Submodule.span 𝕜 (Set.range X) ≤ S := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩; exact (B i).2
    exact fun hx => hn (hsub hx)
  obtain ⟨α,l,hl,c,d,hd,hs,hc⟩ := exists_fun_of_mem_tangentConeAt h
  let V := fun t : α => (c t • d t).1 *ᵥ v
  let T := fun (t : α) (i : Fin m) => (Y + d t).1 *ᵥ w i
  have hV : Tendsto V l (𝓝 (H.1 *ᵥ v)) := by
    have hcont : Continuous (fun A : HermMat 𝕜 n => A.1 *ᵥ v) :=
      continuous_subtypeVal.matrix_mulVec continuous_const
    exact hcont.continuousAt.tendsto.comp hc
  have hT : Tendsto T l (𝓝 X) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hcont : Continuous (fun A : HermMat 𝕜 n => (Y + A).1 *ᵥ w i) :=
      (continuous_subtypeVal.comp (continuous_const.add continuous_id)).matrix_mulVec continuous_const
    have hh := (hcont.continuousAt (x := 0)).tendsto.comp hd
    simpa only [Function.comp_def, add_zero, hw] using hh
  let U : α → Fin (m+1) → Fin n → 𝕜 := fun t => Fin.cons (V t) (T t)
  have hu : ∀ᶠ t in l, LinearIndependent 𝕜 (U t) :=
    (hV.finCons hT) (isOpen_setOfPred_linearIndependent.mem_nhds (hi.finCons hnot))
  obtain ⟨t,ht,hind⟩ := (hs.and hu).exists
  have hsub : Submodule.span 𝕜 (Set.range (U t)) ≤ LinearMap.range (Y + d t).1.mulVecLin := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    cases j using Fin.cases with
    | zero =>
      refine ⟨(c t : 𝕜) • v, ?_⟩
      change (Y + d t).1 *ᵥ ((c t : 𝕜) • v) = (c t • d t).1 *ᵥ v
      rw [coe_add,coe_smul,Matrix.mulVec_smul,add_mulVec,hv,zero_add,smul_mulVec]
    | succ i => exact ⟨w i,rfl⟩
  have he := linearIndependent_iff_card_eq_finrank_span.mp hind
  have hm := Submodule.finrank_mono hsub
  rw [finrank_range_mulVecLin] at hm
  change (Y + d t).1.rank ≤ m at ht
  change Fintype.card (Fin (m+1)) = Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range (U t))) at he
  rw [Fintype.card_fin] at he
  omega

lemma tangent_rankLocus_zero_block {Y H : HermMat 𝕜 n}
    (hr : Y.1.rank = m) (h : H ∈ tangentConeAt ℝ (rankLocus 𝕜 n m) Y)
    {u v : Fin n → 𝕜} (hu : Y.1 *ᵥ u = 0) (hv : Y.1 *ᵥ v = 0) :
    star u ⬝ᵥ H.1 *ᵥ v = 0 := by
  obtain ⟨w,hw⟩ := tangent_rankLocus_kernel_to_range hr h hv
  rw [← hw, mulVecLin_apply, ← Y.2.star_dotProduct_mulVec_comm,hu,dotProduct_zero,star_zero]

lemma fderiv_fixedWeightMap_range_subset_tangent (a : Fin m → ℝ)
    (X : Matrix (Fin n) (Fin m) 𝕜) :
    Set.range (fderiv ℝ (fixedWeightMap a) X) ⊆
      tangentConeAt ℝ (rankLocus 𝕜 n m) (fixedWeightMap a X) := by
  have h := ((differentiable_fixedWeightMap a X).hasFDerivAt.hasFDerivWithinAt
    (s := Set.univ)).mapsTo_tangent_cone
  rw [tangentConeAt_univ, Set.image_univ] at h
  have hs : Set.range (fixedWeightMap (𝕜 := 𝕜) (n := n) a) ⊆ rankLocus 𝕜 n m := by
    rintro _ ⟨A,rfl⟩
    exact effMap_rank_le (collapse fun i => (a i,A.col i))
  rintro _ ⟨Z,rfl⟩
  exact tangentConeAt_mono hs (h (Set.mem_univ Z))

lemma fixedWeightMap_kernel {X : Matrix (Fin n) (Fin m) 𝕜} (a : Fin m → ℝ)
    {v : Fin n → 𝕜} (hv : Xᴴ *ᵥ v = 0) : (fixedWeightMap a X).1 *ᵥ v = 0 := by
  rw [fixedWeightMap_coe, ← mulVec_mulVec, hv, mulVec_zero]

/-- At exact rank the derivative covers the entire tangent cone, so
this cone is a real vector space. -/
theorem fderiv_fixedWeightMap_range_eq_tangent (a : Fin m → ℝ) (ha : ∀ i, a i ≠ 0)
    (X : Matrix (Fin n) (Fin m) 𝕜) (hX : LinearIndependent 𝕜 X.col) :
    Set.range (fderiv ℝ (fixedWeightMap a) X) =
      tangentConeAt ℝ (rankLocus 𝕜 n m) (fixedWeightMap a X) := by
  refine Set.Subset.antisymm (fderiv_fixedWeightMap_range_subset_tangent a X) ?_
  have hr : (fixedWeightMap a X).1.rank = m :=
    (raw_full_rank_iff (fun i => (a i,X.col i))).mpr ⟨hX,ha⟩
  rw [fderiv_fixedWeightMap_range a ha]
  intro H h u v hu hv
  exact tangent_rankLocus_zero_block hr h (fixedWeightMap_kernel a hu) (fixedWeightMap_kernel a hv)

/-- Intrinsic formula at every point of rank m, without a prescribed decomposition. -/
theorem tangentConeAt_rankLocus (Y : HermMat 𝕜 n) (hr : Y.1.rank = m) :
    tangentConeAt ℝ (rankLocus 𝕜 n m) Y =
      {H : HermMat 𝕜 n | ∀ u v, Y.1 *ᵥ u = 0 → Y.1 *ᵥ v = 0 → star u ⬝ᵥ H.1 *ᵥ v = 0} := by
  have hy : Y ∈ Set.range (rawMap (m := m)) := by rw [raw_range]; exact hr.le
  obtain ⟨P,rfl⟩ := hy
  obtain ⟨hX,ha⟩ := (raw_full_rank_iff P).mp hr
  let X := frame P
  let a := fun i => (P i).1
  have he : rawMap P = fixedWeightMap a X := rfl
  rw [he]
  apply Set.Subset.antisymm
  · exact fun _ h _ _ hu hv => tangent_rankLocus_zero_block hr h hu hv
  · rw [← fderiv_fixedWeightMap_range_eq_tangent a ha X hX, fderiv_fixedWeightMap_range a ha]
    exact fun _ h _ _ hu hv => h _ _ (fixedWeightMap_kernel a hu) (fixedWeightMap_kernel a hv)

/-- The upper rank bound agrees locally with exact rank at a full-rank
point of the locus, including m = 0. -/
theorem exact_rank_eventually (Y : HermMat 𝕜 n) (hr : Y.1.rank = m) :
    ∀ᶠ Z in 𝓝 Y, Z ∈ rankLocus 𝕜 n m ↔ Z.1.rank = m := by
  by_cases h : m = 0
  · exact Eventually.of_forall fun Z => by simp [rankLocus,h]
  have hn := (isClosed_rankLocus (𝕜 := 𝕜) (n := n) (m-1)).isOpen_compl.mem_nhds
    (show Y ∈ (rankLocus 𝕜 n (m-1))ᶜ from by change ¬ Y.1.rank ≤ m - 1; omega)
  filter_upwards [hn] with Z hz
  change ¬ Z.1.rank ≤ m - 1 at hz
  change Z.1.rank ≤ m ↔ _
  omega

/-- The same cone is obtained for the rank-m stratum itself. -/
theorem tangentConeAt_exact_rank (Y : HermMat 𝕜 n) (hr : Y.1.rank = m) :
    tangentConeAt ℝ {Z : HermMat 𝕜 n | Z.1.rank = m} Y =
      tangentConeAt ℝ (rankLocus 𝕜 n m) Y := by
  apply tangentConeAt_congr
  apply nhdsWithin_eq_iff_eventuallyEqSet.mpr
  exact (exact_rank_eventually Y hr).mono fun _ h => h.symm

/-- SYMMETRIC §1. For any independent signed frame, all three sets agree:
the derivative image, the tangent cone of the exact-rank stratum, and
the self-adjoint matrices with zero compression to the complementary block. -/
theorem signed_frame_tangent (a : Fin m → ℝ) (ha : ∀ i, a i ≠ 0)
    (X : Matrix (Fin n) (Fin m) 𝕜) (hX : LinearIndependent 𝕜 X.col) :
    Set.range (fderiv ℝ (fixedWeightMap a) X) =
      tangentConeAt ℝ {Z : HermMat 𝕜 n | Z.1.rank = m} (fixedWeightMap a X) ∧
    tangentConeAt ℝ {Z : HermMat 𝕜 n | Z.1.rank = m} (fixedWeightMap a X) =
      {H : HermMat 𝕜 n | ∀ u v, Xᴴ *ᵥ u = 0 → Xᴴ *ᵥ v = 0 → star u ⬝ᵥ H.1 *ᵥ v = 0} := by
  have hr : (fixedWeightMap a X).1.rank = m :=
    (raw_full_rank_iff (fun i => (a i,X.col i))).mpr ⟨hX,ha⟩
  rw [tangentConeAt_exact_rank _ hr, ← fderiv_fixedWeightMap_range_eq_tangent a ha X hX]
  exact ⟨rfl, fderiv_fixedWeightMap_range a ha X⟩

end StructureCompetition.RankOneAtom
