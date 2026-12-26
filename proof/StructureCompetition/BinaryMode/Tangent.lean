module

public import StructureCompetition.BinaryMode.Moment

/-! First variation along changes of the domain that vanish on product tests. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {m n k : ℕ} {T U : Tensor m n} {D : Tensor k n}
  {B : Domain n →L[ℝ] Domain n}

def Silent (T : Tensor m n) (D : Tensor k n) (B : Domain n →L[ℝ] Domain n) :=
  ∀ x y, ⟪T (x ⊗ₜ[ℝ] y),T (B (x ⊗ₜ[ℝ] y))⟫ +
    ⟪D (x ⊗ₜ[ℝ] y),D (B (x ⊗ₜ[ℝ] y))⟫ = 0

def speed (T : Tensor m n) (D : Tensor k n) (B : Domain n →L[ℝ] Domain n) :=
  ‖T.comp B‖^2+‖D.comp B‖^2

def testPath (U : Tensor m n) (B : Domain n →L[ℝ] Domain n) (c : ℝ) (t : ℝ) :=
  (Real.sqrt (1+t^2*c))⁻¹ • (U+t • U.comp B)

theorem path_control (hn : 0<n) (hw : Whole T D) (hc : Controls T D U) (hb : Silent T D B)
    (t : ℝ) : Feasible (testPath U B (speed T D B) t) := by
  apply (spectral_le_iff hn _ _).mpr
  intro x hx y hy
  let z := x ⊗ₜ[ℝ] y
  have hz : ‖z‖=1 := by simp [z,hx,hy]
  have cpos : 0<1+t^2*speed T D B := by unfold speed; positivity
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  change ‖(Real.sqrt (1+t^2*speed T D B))⁻¹ • (U z + t • U (B z))‖^2≤_
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt cpos.le,
    inv_mul_le_iff₀ cpos,one_pow,mul_one,← map_smul,← map_add]
  apply (hc _).trans
  have e : ‖T z‖^2+‖D z‖^2=1 := (hw x y).trans (by rw [hx,hy,one_pow,mul_one])
  have mix0 : ⟪T z,T (B z)⟫+⟪D z,D (B z)⟫=0 := hb x y
  have aux {r : ℕ} (V : Tensor r n) : ‖V (B z)‖^2 ≤ ‖V.comp B‖^2 := by
    have h := (V.comp B).le_opNorm z
    rw [hz,mul_one] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have le := mul_le_mul_of_nonneg_left (add_le_add (aux T) (aux D)) (sq_nonneg t)
  rw [map_add,map_add,map_smul,map_smul,norm_add_sq_real,norm_add_sq_real,real_inner_smul_right,
    real_inner_smul_right,norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,sq_abs]
  unfold speed
  linarith only [e,le,congrArg (fun a : ℝ => t*a) mix0]

private theorem scale_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u v : F) (c : ℝ) :
    DifferentiableAt ℝ (fun t : ℝ => (Real.sqrt (1+t^2*c))⁻¹ • (u+t • v)) 0 := by
  fun_prop (disch := norm_num)

theorem silent_maximum (hn : 0<n) (hw : Whole T D) (hc : Controls T D U)
    (hb : Silent T D B) (h : ThirdOrder U) : moment U B=0 := by
  let c := speed T D B
  have hpos (t : ℝ) : 0<1+t^2*c := by unfold c speed; positivity
  have hdiff : DifferentiableAt ℝ (testPath U B c) 0 := scale_smooth U (U.comp B) c
  have hz : testPath U B c 0=U := by
    apply ContinuousLinearMap.ext
    intro z
    change (Real.sqrt (1+(0:ℝ)^2*c))⁻¹ • (U z+(0:ℝ) • U (B z))=U z
    simp
  let f := fun t => (2*moment U B+t*(energy (U.comp B)-c*energy U))/(1+t^2*c)
  have hf : ContinuousAt f 0 := by unfold f; fun_prop (disch := norm_num)
  have he (t : ℝ) : t^1 * f t = energy (testPath U B c t) - energy U := by
    rw [testPath,energy_smul,inv_pow,Real.sq_sqrt (hpos t).le,energy_expand]
    unfold f
    have hp := (hpos t).ne'
    field_simp
    ring
  have hm := third_odd h hz hdiff (Eventually.of_forall (path_control hn hw hc hb))
    (by decide : (1:ℕ)≤3) odd_one hf (Eventually.of_forall he)
  simpa [f] using hm

theorem silent_total (hb : Silent T D B) : moment T B+moment D B=0 := by
  let b := (standard 2).tensorProduct (standard n)
  rw [moment_basis T B b,moment_basis D B b,←Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  simp only [b,OrthonormalBasis.tensorProduct_apply']
  exact hb _ _

end
end StructureCompetition.BinaryMode
