module

public import StructureCompetition.BinaryMode.MetricPath

/-! Feasible metric changes supported on the one-eigenspace of the completion. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {m n k : ℕ} {T : Tensor m n} {D : Tensor k n}
  {B : Domain n →L[ℝ] Domain n}

def Supported (T : Tensor m n) (D : Tensor k n) (B : Domain n →L[ℝ] Domain n) :=
  SymmetricOp B ∧ NullProduct B ∧ ∀ z, offset T D (B z)=0

theorem supported_silent (hb : Supported T D B) : Silent T D B := by
  intro x y
  let z := x ⊗ₜ[ℝ] y
  have e := offset_inner_domain T D z (B z)
  have hlo : ⟪offset T D z,B z⟫=0 :=
    (offset_symm T D _ _).trans (by rw [hb.2.2];exact inner_zero_right _)
  have he : ⟪z,B z⟫=0 := (dcomm _ _).trans (hb.2.1 _ _)
  rw [hlo,he,sub_zero] at e
  exact e.symm

theorem metric_feasible (hn : 0<n) (hw : Whole T D) (hb : Supported T D B)
    {R : Domain n →L[ℝ] Domain n} {t : ℝ}
    (hr : ∀ z, ‖R z‖^2=‖z‖^2+t*⟪z,B z⟫) (hl : (offset T D).comp R=offset T D)
    {A : Tensor m n} (hc : Controls T D A) : Feasible (A.comp R) := by
  apply (spectral_le_iff hn _ _).mpr
  intro x hx y hy
  let z := x ⊗ₜ[ℝ] y
  have hz : ‖z‖=1 := by simp [z,hx,hy]
  have hl' : offset T D (R z)=offset T D z := DFunLike.congr_fun hl z
  have he := offset_sq T D (R z)
  have hrz : ‖R z‖^2=1 := by
    rw [hr,dcomm z,hb.2.1,hz,mul_zero,add_zero,one_pow]
  have hlz : ⟪offset T D (R z),R z⟫=0 := by
    rw [hl']
    have hm : ⟪offset T D z,R z⟫=⟪z,offset T D (R z)⟫ := offset_symm T D z _
    rw [hm,hl',dcomm,offset_null hw]
  change ⟪offset T D (R z),R z⟫=_ at he
  rw [hlz,hrz] at he
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow]
  exact (hc (R z)).trans_eq (sub_eq_zero.mp he.symm)

theorem supported_deformation (hn : 0<n) (hw : Whole T D) (hb : Supported T D B) :
    ∃ R : ℝ → Domain n →L[ℝ] Domain n, R 0=ContinuousLinearMap.id ℝ (Domain n) ∧
      DifferentiableAt ℝ R 0 ∧ ∀ᶠ t in 𝓝 (0:ℝ), ∀ U, Controls T D U →
        Feasible (U.comp (R t)) ∧ energy (U.comp (R t))=energy U+t*moment U B := by
  have hsym : B.toLinearMap.IsSymmetric := hb.1
  let b := hsym.eigenvectorBasis (finrank_domain n)
  let a := hsym.eigenvalues (finrank_domain n)
  have he (i) : B (b i)=a i • b i := hsym.apply_eigenvectorBasis (finrank_domain n) i
  have hp : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, 0≤1+t*a i := by
    rw [eventually_all]
    intro i
    have hh : ContinuousAt (fun t : ℝ => 1+t*a i) 0 := by fun_prop
    exact (hh.eventually (lt_mem_nhds (by norm_num : 0 < (fun t : ℝ => 1+t*a i) 0))).mono
      (fun _ h => h.le)
  refine ⟨metricMap b a,metric_zero b a,metric_diff b a,?_⟩
  filter_upwards [hp] with t ht
  exact fun U hc => ⟨metric_feasible hn hw hb (metric_norm b a he ht)
    (metric_fixed b a he hb.2.2 t) hc,metric_energy b a he ht U⟩

end
end StructureCompetition.BinaryMode
