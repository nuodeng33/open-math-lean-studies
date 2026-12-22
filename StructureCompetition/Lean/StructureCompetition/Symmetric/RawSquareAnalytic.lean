module

public import StructureCompetition.Symmetric.RawSquareSubmersion
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section
open scoped Matrix Matrix.Norms.Elementwise Topology
open Filter Matrix
namespace StructureCompetition.RankOneAtom
open HermMat
variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}

open scoped ContDiff

/-- The outer product is real analytic, also at the zero vector. -/
theorem contDiff_rankOne : ContDiff ℝ ω (rankOne (𝕜 := 𝕜) (n := n)) := by
  let c : HermMat 𝕜 n →ₗ[ℝ] (Fin n → Fin n → 𝕜) :=
    { toFun := fun A i j => A.1 i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective c := by
    intro A B h
    exact HermMat.ext (Matrix.ext fun i j => congrFun (congrFun h i) j)
  obtain ⟨p,hp⟩ := c.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let q := LinearMap.toContinuousLinearMap p
  have h : ContDiff ℝ ω (fun v : Fin n → 𝕜 => c (rankOne v)) := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    have hv (k : Fin n) : ContDiff ℝ ω (fun v : Fin n → 𝕜 => v k) :=
      contDiff_apply ℝ _ k
    exact (hv i).mul ((RCLike.conjCLE (K := 𝕜)).contDiff.comp (hv j))
  have he : rankOne (𝕜 := 𝕜) (n := n) = q ∘ fun v => c (rankOne v) := by
    funext v
    exact (DFunLike.congr_fun hp (rankOne v)).symm
  rw [he]
  exact q.contDiff.comp h

/-- The unrestricted parameter polynomial, with values in the real
space of self-adjoint matrices, is real analytic. -/
theorem contDiff_rawMap :
    ContDiff ℝ ω (rawMap (𝕜 := 𝕜) (n := n) (m := m)) := by
  change ContDiff ℝ ω (fun P : Raw 𝕜 n m => ∑ j, (P j).1 • rankOne (P j).2)
  apply ContDiff.sum
  intro j _
  have hj : ContDiff ℝ ω (fun P : Raw 𝕜 n m => P j) := contDiff_apply ℝ _ j
  exact (contDiff_fst.comp hj).smul (contDiff_rankOne.comp (contDiff_snd.comp hj))

theorem contDiff_fixedWeightMap (a : Fin m → ℝ) :
    ContDiff ℝ ω (fixedWeightMap (𝕜 := 𝕜) (n := n) a) := by
  let f := fun X : Matrix (Fin n) (Fin m) 𝕜 => fun i => (a i, X.col i)
  have hc : ContDiff ℝ ω f := by
    apply contDiff_pi.mpr
    intro i
    let c : Matrix (Fin n) (Fin m) 𝕜 →ₗ[ℝ] (Fin n → 𝕜) :=
      { toFun := fun X => X.col i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact contDiff_const.prodMk (LinearMap.toContinuousLinearMap c).contDiff
  exact contDiff_rawMap.comp hc

/-- A local analytic product chart. In the displayed coordinates the
raw map is first projection. The second factor is precisely the kernel
of its real derivative at P. -/
theorem raw_square_submersion_chart {P : Raw 𝕜 n n} (hp : P ∈ robustLocus rawMap) :
    ∃ φ : OpenPartialHomeomorph (Raw 𝕜 n n)
        (HermMat 𝕜 n × (fderiv ℝ rawMap P).ker),
      P ∈ φ.source ∧ (∀ Q, (φ Q).1 = rawMap Q) ∧ ContDiff ℝ ω φ ∧
        ContDiffAt ℝ ω φ.symm (φ P) := by
  let D := fderiv ℝ rawMap P
  have hs : Function.Surjective D := (fderiv_raw_square_surjective_iff P).mpr hp
  obtain ⟨r,hr⟩ := D.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let R := LinearMap.toContinuousLinearMap r
  have hR : Function.RightInverse R D := fun Y => DFunLike.congr_fun hr Y
  let e := ContinuousLinearEquiv.equivOfRightInverse D R hR
  let p := D.projKerOfRightInverse R hR
  let f := fun Q => (rawMap Q, p Q)
  have hc : ContDiff ℝ ω f := contDiff_rawMap.prodMk p.contDiff
  have hd : HasFDerivAt f (e : Raw 𝕜 n n →L[ℝ] HermMat 𝕜 n × D.ker) P :=
    (differentiable_rawMap P).hasFDerivAt.prodMk p.hasFDerivAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have ha : ContDiffAt ℝ ω f P := hc.contDiffAt
  exact ⟨ha.toOpenPartialHomeomorph f hd hn,ha.mem_toOpenPartialHomeomorph_source hd hn,
    fun _ => rfl,hc,ha.to_localInverse hd hn⟩

/-- The chart gives a real analytic local section through the precise
raw tuple. It stays in the same component on a neighborhood of the base. -/
theorem raw_square_analytic_section {P : Raw 𝕜 n n} {c}
    (hp : P ∈ componentSet rawMap c) :
    ∃ f : HermMat 𝕜 n → Raw 𝕜 n n, ContDiffAt ℝ ω f (rawMap P) ∧ f (rawMap P) = P ∧
      ∀ᶠ Y in 𝓝 (rawMap P), f Y ∈ componentSet rawMap c ∧ rawMap (f Y) = Y := by
  obtain ⟨φ,hp',he,-,ha⟩ := raw_square_submersion_chart (componentSet_subset_robustLocus _ c hp)
  let g := fun Y : HermMat 𝕜 n => (Y,(φ P).2)
  have hg : ContDiff ℝ ω g := contDiff_id.prodMk contDiff_const
  have h0 : g (rawMap P) = φ P := Prod.ext (he P).symm rfl
  let f := φ.symm ∘ g
  have hf : ContDiffAt ℝ ω f (rawMap P) := by
    exact (show ContDiffAt ℝ ω φ.symm (g (rawMap P)) by rwa [h0]).comp _ hg.contDiffAt
  have hf0 : f (rawMap P) = P := by
    rw [show f (rawMap P) = φ.symm (g (rawMap P)) from rfl, h0, φ.left_inv hp']
  refine ⟨f,hf,hf0,?_⟩
  have hc : ∀ᶠ Y in 𝓝 (rawMap P), f Y ∈ componentSet rawMap c :=
    hf.continuousAt.preimage_mem_nhds ((isOpen_componentSet _ c).mem_nhds (by rwa [hf0]))
  have ht : ∀ᶠ Y in 𝓝 (rawMap P), g Y ∈ φ.target :=
    hg.continuous.continuousAt.preimage_mem_nhds
      (φ.open_target.mem_nhds (by rw [h0]; exact φ.map_source hp'))
  filter_upwards [hc,ht] with Y hy hy'
  refine ⟨hy,?_⟩
  rw [← he (f Y)]
  exact congrArg Prod.fst (φ.right_inv hy')

end StructureCompetition.RankOneAtom
