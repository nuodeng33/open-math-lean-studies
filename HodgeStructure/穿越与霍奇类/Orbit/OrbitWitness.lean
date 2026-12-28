import OrbitSum

open StructureCompetition SupportChoice Set Filter Topology Module
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace OrbitBudget
variable {I G J : Type} [Fintype I] [Fintype J]

variable [DecidableEq I] (u : G → V I) (a b : J → I)

def MixSum : Prop := ∀ g h, g ≠ h →
    (∑ j, (u h (a j) * conj (u g (a j))) *
            conj (u h (b j) * conj (u g (b j)))) = -1

def spike (h : G) : Batch I J :=
  WithLp.toLp 2 fun j => EuclideanSpace.single (a j) (u h (a j)) +
    EuclideanSpace.single (b j) (u h (b j))

theorem spike_norm (hu : ∀ h i, ‖u h i‖ = 1) (hab : ∀ j, a j ≠ b j) (h : G) :
    ‖spike u a b h‖ ^ 2 = (Fintype.card J : ℝ) * 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  have hh (j : J) : ‖(spike u a b h) j‖ ^ 2 = 2 := by
    simp only [spike, WithLp.ofLp_toLp]
    rw [norm_add_sq (𝕜 := ℂ), EuclideanSpace.inner_single_right]
    simp [(hab j).symm, hu]
    norm_num
  simp [hh]

theorem spike_energy (hu : ∀ h i, ‖u h i‖ = 1) (hm : MixSum u a b)
    {g h : G} (hne : g ≠ h) :
    energy (u g) (spike u a b h) = (Fintype.card J : ℝ) * 2 - 2 := by
  let x (i : I) := u h i * conj (u g i)
  have hx (i : I) : Complex.normSq (x i) = 1 := by
    simp [Complex.normSq_eq_norm_sq, x, hu]
  have hs : ∑ j, (x (a j)* conj (x (b j))).re = -1 := by
    rw [← Complex.re_sum]
    exact (congrArg Complex.re (hm g h hne)).trans (by simp)
  have hh (j : J) : ‖⟪u g, spike u a b h j⟫_ℂ‖ ^ 2 =
      2 + 2 * (x (a j) * conj (x (b j))).re := by
    simp only [spike, WithLp.ofLp_toLp, inner_add_right,
      EuclideanSpace.inner_single_right, ← Complex.normSq_eq_norm_sq]
    change Complex.normSq (x (a j) + x (b j)) = _
    rw [Complex.normSq_add, hx, hx]
    ring
  unfold energy
  simp_rw [hh]
  rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, hs, nsmul_eq_mul,
    Finset.card_univ]
  ring

omit [DecidableEq I] in
theorem energy_smul (v : V I) (c : ℂ) (x : Batch I J) :
    energy v (c • x) = ‖c‖ ^ 2 * energy v x := by
  simp only [energy, PiLp.smul_apply, inner_smul_right, norm_mul, mul_pow, Finset.mul_sum]


def sphereK (I J : Type) [Fintype I] [Fintype J] : Set (Batch I J) := Metric.sphere 0 1

def unitVec (x : Batch I J) : Batch I J := (((‖x‖⁻¹ : ℝ) : ℂ)) • x

omit [DecidableEq I] in
theorem unit_sphere {x : Batch I J} (hx : 0 < ‖x‖ ^ 2) : unitVec x ∈ sphereK I J := by
  have hn : ‖x‖ ≠ 0 := by intro h; simp [h] at hx
  rw [sphereK, Metric.mem_sphere, dist_zero_right, unitVec, norm_smul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖x‖⁻¹)]
  exact inv_mul_cancel₀ hn

omit [DecidableEq I] in
theorem unit_energy (v : V I) (x : Batch I J) :
    energy v (unitVec x) = energy v x / ‖x‖ ^ 2 := by
  rw [unitVec, energy_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ ‖x‖⁻¹), inv_pow, div_eq_mul_inv, mul_comm]

theorem missing [Nonempty J] (hu : ∀ h i, ‖u h i‖ = 1)
    (hab : ∀ j, a j ≠ b j) (hm : MixSum u a b) (h : G) :
    ∃ x ∈ sphereK I J, ∀ g, g ≠ h → energy (u g) x = 1 - 1 / (Fintype.card J : ℝ) := by
  have he := spike_norm u a b hu hab h
  refine ⟨unitVec (spike u a b h),unit_sphere (by rw [he]; positivity),?_⟩
  intro g hne
  rw [unit_energy, he, spike_energy u a b hu hm hne]
  have hj : (Fintype.card J : ℝ) ≠ 0 := by positivity
  field_simp

theorem uniform [Nonempty I] [Nonempty J] (hu : ∀ h i, ‖u h i‖ = 1) :
    ∃ x ∈ sphereK I J, ∀ g, energy (u g) x = 1 := by
  let i := Classical.arbitrary I
  let v : Batch I J := WithLp.toLp 2 fun _ => EuclideanSpace.single i 1
  have hv : ‖v‖ ^ 2 = (Fintype.card J : ℝ) := by simp [PiLp.norm_sq_eq_of_L2,v]
  refine ⟨unitVec v,unit_sphere (by rw [hv]; positivity),?_⟩
  intro g
  rw [unit_energy, hv]
  have he : energy (u g) v = (Fintype.card J : ℝ) := by
    simp [energy, v, EuclideanSpace.inner_single_right,hu]
  rw [he, div_self (by positivity)]

end OrbitBudget
