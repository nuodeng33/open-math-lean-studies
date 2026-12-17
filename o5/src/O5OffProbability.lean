module

public import O5AllOff
public import MAISSelectionNonzeroLimit
public import MAISSelectionGaussianSupport

@[expose] public section

/-! Exact Gaussian mass of the all-off event in O5 §3. -/
open Set Filter Topology MeasureTheory ProbabilityTheory
  MAIS.SelectionRadial MAIS.SelectionEnergy MAIS.SelectionAllOff
  MAIS.SelectionLaw MAIS.SelectionNonzeroLimit MAIS.SelectionSupport
  MAIS.SelectionGaussianSupport
open scoped Interval NNReal ENNReal
namespace MAIS.SelectionAllOff
noncomputable section

theorem gaussian_half {τ : ℝ≥0} (hτ : 0 < τ) :
    gaussianReal 0 (τ^2) (Iio 0) = (2:ℝ≥0∞)⁻¹ := by
  let μ := gaussianReal 0 (τ^2)
  let : NullSingletonClass μ := nullSingletonClass_gaussianReal (pow_ne_zero 2 hτ.ne')
  have hm : μ.map (fun x => -x) = μ := by simp [μ,gaussianReal_map_neg]
  have hpre : (fun x : ℝ => -x) ⁻¹' Ioi 0 = Iio 0 := by ext x; simp
  have hsym : μ (Iio 0) = μ (Ioi 0) := by
    rw [← hpre,← Measure.map_apply (by fun_prop) measurableSet_Ioi,hm]
  have hnull : μ (Iio 0) = μ (Iic 0) := by
    have he : Iio (0:ℝ) =ᵐ[μ] Iic 0 := by
      have h0 : ∀ᵐ x ∂μ, x ≠ 0 := by simp [ae_iff]
      filter_upwards [h0] with x hx
      change x < 0 ↔ x ≤ 0
      exact ⟨le_of_lt,fun h => lt_of_le_of_ne h hx⟩
    exact measure_congr he
  have hs : (2:ℝ≥0∞) * μ (Iio 0) = 1 := by
    rw [two_mul]
    nth_rw 1 [hnull]
    have H : Disjoint (Iic (0:ℝ)) (Ioi 0) := disjoint_left.mpr (fun _ hx hy => (not_lt_of_ge (mem_Iic.mp hx)) (mem_Ioi.mp hy))
    rw [hsym,← measure_union (μ:=μ) H measurableSet_Ioi,Iic_union_Ioi]
    exact measure_univ
  change μ (Iio 0) = _
  calc
    μ (Iio 0) = (2:ℝ≥0∞)⁻¹ * (2 * μ (Iio 0)) := by
      rw [← mul_assoc,ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_mul]
    _ = _ := by rw [hs,mul_one]

variable {I G : Type*} [Fintype I] [Fintype G] [Group G]
abbrev Seed (I G : Type*) := (Fin 3 × I × G) → ℝ

def init (s : Seed I G) : Params I G :=
  (fun i a => s (0,i,a), fun i a => s (1,i,a), fun i a => s (2,i,a))

def law (τ : ℝ≥0) : Measure (Seed I G) := iidGaussian (Fin 3 × I × G) τ

def orthant : Set (Seed I G) := {s | Negative (init s)}

def slices (j : Fin 3 × I × G) : Set ℝ :=
  if j.1 = 2 then univ else Iio 0

omit [Fintype I] [Fintype G] [Group G] in
theorem orthant_eq : (orthant : Set (Seed I G)) = univ.pi slices := by
  ext s
  constructor
  · intro hs
    change Negative (init s) at hs
    rintro ⟨j,i,a⟩ _
    fin_cases j
    · exact hs.1 i a
    · exact hs.2 i a
    · simp [slices]
  intro hs
  exact ⟨fun i a => hs (0,i,a) (mem_univ _),fun i a => hs (1,i,a) (mem_univ _)⟩

omit [Group G] in
theorem orthant_measurable : MeasurableSet (orthant : Set (Seed I G)) := by
  rw [orthant_eq]
  apply MeasurableSet.pi countable_univ
  intro j _
  unfold slices
  split_ifs <;> simp [measurableSet_Iio]

omit [Group G] in
theorem orthant_mass {τ : ℝ≥0} (hτ : 0 < τ) :
    law (I:=I) (G:=G) τ orthant = ((2:ℝ≥0∞)⁻¹)^(2 * Fintype.card I * Fintype.card G) := by
  rw [orthant_eq,law,iidGaussian,Measure.pi_pi,Fintype.prod_prod_type,Fin.prod_univ_three]
  simp only [slices,show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide,
    ite_false,ite_true,gaussian_half hτ,measure_univ,Finset.prod_const,Finset.card_univ,
    one_pow,mul_one,← pow_add]
  rw [← two_mul, Fintype.card_prod,mul_assoc]

variable {J K : Type*} [Fintype J] [DecidableEq K]

theorem off_keys {p : Params I G} (hp : rawLogits p = 0)
    (χ : J → G → ℂ) (classOf : J → K) {ε : ℝ} (hε : 0 < ε) :
    keySet ε (fun q : Params I G => spectralWeight classOf χ (centeredLogits q)) p = ∅ := by
  have hc : centeredLogits p = 0 := by ext a b c; simp [centeredLogits,hp,MAIS.Decay.center,MAIS.Decay.mean]
  ext k
  simp [keySet,spectralWeight,hc,hε.not_ge,classWeight,characterPairing]

/-- The exact all-off mass gives a lower bound at every time for each
trajectory selection, even without a measurability assumption on it.
The measurable orthant is an inner witness of the same mass. -/
theorem empty_probability {τ : ℝ≥0} (hτ : 0 < τ) (χ : J → G → ℂ) (classOf : J → K)
    {ε rate T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T)
    (p v : Seed I G → ℝ → Params I G)
    (hpath : ∀ s ∈ orthant, p s 0 = init s ∧ ContinuousOn (p s) (Ici 0) ∧
      (∀ᵐ t : ℝ, 0 < t → -euclideanCovector (v s t) ∈ clarke rate (p s t)) ∧
      ∀ t : ℝ, 0 ≤ t → (∫ u in 0..t, v s u) = p s t - p s 0) :
    ((2:ℝ≥0∞)⁻¹)^(2 * Fintype.card I * Fintype.card G) ≤
      law τ {s | keySet ε (fun q : Params I G => spectralWeight classOf χ (centeredLogits q)) (p s T) = ∅} := by
  rw [← orthant_mass hτ]
  apply measure_mono
  intro s hs
  obtain ⟨hi,hc,hf,hv⟩ := hpath s hs
  have ho : Off (p s 0) := by rw [hi]; exact negative_off hs
  exact off_keys (pure_decay ho hc hf hv hT).2 χ classOf hε

end
end MAIS.SelectionAllOff
#print axioms MAIS.SelectionAllOff.orthant_mass
#print axioms MAIS.SelectionAllOff.empty_probability
