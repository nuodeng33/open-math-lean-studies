module

public import StructureCompetition.MatrixPolynomial.CubeProper

/-!
# The zero-parameter cube (§4)

Scalar strict monotonicity excludes branch collisions even at stationary
inflections. The spectral reconstruction on a single branch then gives
global injectivity, and properness gives continuity of the inverse.
-/

@[expose] public section

namespace StructureCompetition.CubicMenus

open MatrixPolynomial
open scoped Matrix.Norms.L2Operator

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

private lemma no_extremum_of_strictMono {f : ℝ → ℝ} (hf : StrictMono f) (x : ℝ) :
    ¬ IsLocalExtr f x := by
  rintro (h|h)
  · obtain ⟨a, b, ⟨ha, hb⟩, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
    obtain ⟨y, hay, hyx⟩ := exists_between ha
    exact (hf hyx).not_ge (hs ⟨hay, hyx.trans hb⟩)
  · obtain ⟨a, b, ⟨ha, hb⟩, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
    obtain ⟨y, hxy, hyb⟩ := exists_between hb
    exact (hf hxy).not_ge (hs ⟨ha.trans hxy, hyb⟩)

private lemma spectralOpen_of_strictMono (P : OddPosLeadPoly) (hm : StrictMono P.p.eval)
    (A : HermitianMat 𝕜 n) : IsSpectralOpen P A :=
  ⟨fun _ => no_extremum_of_strictMono hm _, fun _ _ h => hm.injective.ne h⟩

private lemma single_branch_of_strictMono (P : OddPosLeadPoly) (hm : StrictMono P.p.eval) :
    P.numExtr = 0 := by
  exact Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
    no_extremum_of_strictMono hm x (P.mem_extrFinset.mp hx))

private lemma subsingleton_branches (P : OddPosLeadPoly) (hm : StrictMono P.p.eval) :
    Subsingleton (Fin (P.numExtr + 1)) := by
  rw [single_branch_of_strictMono P hm]
  exact inferInstanceAs (Subsingleton (Fin 1))

/-- Global spectral reconstruction for a strictly increasing polynomial. -/
theorem injective_matPoly_of_strictMono (P : OddPosLeadPoly) (hm : StrictMono P.p.eval) :
    Function.Injective (matPoly (𝕜 := 𝕜) (n := n) P) := by
  intro A B h
  let _ := subsingleton_branches P hm
  have hw : outputWord P A = outputWord P B := Subsingleton.elim _ _
  have hA := eq_conj_invBranch_of_isSpectralOpen P (spectralOpen_of_strictMono P hm A)
  have hB := eq_conj_invBranch_of_isSpectralOpen P (spectralOpen_of_strictMono P hm B)
  rw [h, hw] at hA
  exact hA.trans hB.symm

theorem strictMono_cubicPoly_zero :
    StrictMono (OddPosLeadPoly.cubicPoly 0).p.eval := by
  have h : (OddPosLeadPoly.cubicPoly 0).p.eval = fun x : ℝ => x ^ 3 := by
    funext x
    simp [OddPosLeadPoly.cubicPoly]
  rw [h]
  exact Odd.strictMono_pow (⟨1, rfl⟩ : Odd 3)

/-- A homeomorphism of the entire space of Hermitian matrices, including
the singular matrices and targets with repeated eigenvalues. -/
noncomputable def cubeHomeomorph : HermitianMat 𝕜 n ≃ₜ HermitianMat 𝕜 n :=
  Equiv.toHomeomorphOfContinuousClosed (Equiv.ofBijective (matPoly (OddPosLeadPoly.cubicPoly 0))
    ⟨injective_matPoly_of_strictMono _ strictMono_cubicPoly_zero, surjective_matPoly _⟩)
    (continuous_matPoly _) (isProperMap_cubicPoly _).isClosedMap

theorem cubeHomeomorph_apply (A : HermitianMat 𝕜 n) :
    cubeHomeomorph A = matPoly (OddPosLeadPoly.cubicPoly 0) A := rfl

theorem cubeHomeomorph_val (A : HermitianMat 𝕜 n) :
    (cubeHomeomorph A).val = A.val ^ 3 := by
  rw [cubeHomeomorph_apply, cubicPoly_val]
  simp

theorem isHomeomorph_cube :
    IsHomeomorph (matPoly (𝕜 := 𝕜) (n := n) (OddPosLeadPoly.cubicPoly 0)) :=
  cubeHomeomorph.isHomeomorph

/-- A globally continuous inverse with uniqueness in the Hermitian space. -/
theorem cube_continuous_inverse (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    ∃ g : HermitianMat 𝕜 n → HermitianMat 𝕜 n, Continuous g ∧
      ∀ Y A, A.val ^ 3 = Y.val ↔ A = g Y := by
  refine ⟨cubeHomeomorph.symm, cubeHomeomorph.symm.continuous, fun Y A => ?_⟩
  rw [← cubeHomeomorph_val, Subtype.val_inj]
  exact cubeHomeomorph.toEquiv.eq_symm_apply.symm

open Filter Topology

/-- At the zero parameter, all choices of preimage converge to the same
cube root whenever the targets converge. No selection regularity is needed. -/
theorem cubic_tendsto_cubeRoot {ι : Type*} {l : Filter ι} {a : ι → ℝ}
    {A : ι → HermitianMat 𝕜 n} {Y : HermitianMat 𝕜 n}
    (ha : Tendsto a l (𝓝 0))
    (hY : Tendsto (fun i => matPoly (OddPosLeadPoly.cubicPoly (a i)) (A i)) l (𝓝 Y)) :
    Tendsto A l (𝓝 (cubeHomeomorph.symm Y)) := by
  intro U hU
  have near := isProperMap_cubicFamily.isClosedMap.eventually_nhds_fiber
    (p := fun x => x.2 ∈ U) (0, Y) (by
      rintro ⟨b, B⟩ h
      change (b, matPoly (OddPosLeadPoly.cubicPoly b) B) = (0, Y) at h
      obtain ⟨rfl, hB⟩ := Prod.mk.inj h
      have he : B = cubeHomeomorph.symm Y := cubeHomeomorph.toEquiv.eq_symm_apply.mpr hB
      exact (continuous_snd.tendsto _).eventually_mem (show U ∈ 𝓝 B by rwa [he]))
  change ∀ᶠ i in l, A i ∈ U
  filter_upwards [(ha.prodMk_nhds hY).eventually near] with i hi
  exact hi (a i, A i) rfl

/-- Stationary zero creates no exceptional locus. -/
theorem cube_robustLocus_eq_univ :
    robustLocus (matPoly (𝕜 := 𝕜) (n := n) (OddPosLeadPoly.cubicPoly 0)) = Set.univ := by
  rw [robustLocus_matPoly_eq]
  exact Set.eq_univ_of_forall (spectralOpen_of_strictMono _ strictMono_cubicPoly_zero)

theorem cube_stableCore_eq_univ :
    stableCore (matPoly (𝕜 := 𝕜) (n := n) (OddPosLeadPoly.cubicPoly 0)) = Set.univ :=
  (stableCore_matPoly_eq_robustLocus _).trans cube_robustLocus_eq_univ

theorem cube_subsingleton_components :
    Subsingleton (ConnectedComponents (robustLocus
      (matPoly (𝕜 := 𝕜) (n := n) (OddPosLeadPoly.cubicPoly 0)))) := by
  let _ := subsingleton_branches _ strictMono_cubicPoly_zero
  exact (componentWord_bijective (𝕜 := 𝕜) (n := n) (OddPosLeadPoly.cubicPoly 0)).1.subsingleton

theorem cube_compOutputs_eq_univ
    (c : ConnectedComponents (robustLocus
      (matPoly (𝕜 := 𝕜) (n := n) (OddPosLeadPoly.cubicPoly 0)))) :
    compOutputs (OddPosLeadPoly.cubicPoly 0) c = Set.univ := by
  let _ := cube_subsingleton_components (𝕜 := 𝕜) (n := n)
  have he : componentSet (matPoly (OddPosLeadPoly.cubicPoly 0)) c = Set.univ := by
    apply Set.eq_univ_of_forall
    intro A
    exact ⟨by rw [cube_robustLocus_eq_univ]; exact Set.mem_univ _, Subsingleton.elim _ _⟩
  rw [compOutputs, he, Set.image_univ, range_cubicPoly]

/-- One actual strategy attains every matrix before taking any closure. -/
theorem cube_one_strategy (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    ∃! c, compOutputs (𝕜 := 𝕜) (n := n) (OddPosLeadPoly.cubicPoly 0) c = Set.univ := by
  let _ := cube_subsingleton_components (𝕜 := 𝕜) (n := n)
  obtain ⟨c⟩ := nonempty_connectedComponents_matPoly (𝕜 := 𝕜) (n := n) (OddPosLeadPoly.cubicPoly 0)
  exact ⟨c, cube_compOutputs_eq_univ c, fun _ _ => Subsingleton.elim _ _⟩

/-- A single member suffices on every nonempty compact test set. -/
theorem cube_W_R_eq_zero {K : Set (HermitianMat 𝕜 n)} (hK : IsCompact K)
    (hne : K.Nonempty) {j : ℕ} (hj : 1 ≤ j) :
    W_R (matPoly (OddPosLeadPoly.cubicPoly 0)) K j = 0 := by
  classical
  change W (compOutputs (OddPosLeadPoly.cubicPoly 0)) K j = 0
  apply le_antisymm
  · obtain ⟨c, hc, -⟩ := cube_one_strategy 𝕜 n
    apply (W_le_iff_closed_nbhd_cover _ hK hne hj _).mpr
    refine ⟨{c}, Finset.singleton_nonempty _, by simpa using hj, fun Y _ => ?_⟩
    refine Set.mem_iUnion₂.mpr ⟨c, Finset.mem_singleton_self c, ?_⟩
    change strategyErr (compOutputs (OddPosLeadPoly.cubicPoly 0)) c Y ≤ 0
    rw [strategyErr_eq_infDist_S, hc, Metric.infDist_zero_of_mem (Set.mem_univ Y)]
  · apply Real.sInf_nonneg
    rintro _ ⟨T, hT, _, rfl⟩
    apply Real.sSup_nonneg
    rintro _ ⟨Y, _, rfl⟩
    exact menuPointErr_nonneg _ _ _ _

theorem cube_W_M_eq_zero {K : Set (HermitianMat 𝕜 n)} (hK : IsCompact K)
    (hne : K.Nonempty) {j : ℕ} (hj : 1 ≤ j) :
    W_M (matPoly (OddPosLeadPoly.cubicPoly 0)) K j = 0 := by
  have : Nonempty (ConnectedComponents (stableCore
      (matPoly (𝕜 := 𝕜) (n := n) (OddPosLeadPoly.cubicPoly 0)))) := by
    rw [stableCore_matPoly_eq_robustLocus]
    infer_instance
  have heq := stableCore_matPoly_eq_robustLocus (𝕜 := 𝕜) (n := n) (OddPosLeadPoly.cubicPoly 0)
  have herr := W_M_eq_W_R_of_stableCore_eq_robustLocus
    (matPoly (𝕜 := 𝕜) (n := n) (OddPosLeadPoly.cubicPoly 0)) heq hK hne hj
  exact herr.symm.trans (cube_W_R_eq_zero hK hne hj)

end StructureCompetition.CubicMenus
