module

public import O5Ball

@[expose] public section

/-! The manuscript's explicit p₁ ≤ mass of the persistent active basin. -/
open Real Set Filter Topology MeasureTheory MAIS.Decay MAIS.SelectionRadial
  MAIS.SelectionNonDirac MAIS.SelectionAllOff MAIS.SelectionLaw
  MAIS.SelectionNonzeroLimit MAIS.SelectionPositiveBarrier
open scoped NNReal ENNReal
namespace MAIS.SelectionGaussianQuantitative
noncomputable section
variable {I G : Type*} [Fintype I] [Fintype G] [Group G]
  [Nonempty I] [Nontrivial G] [DecidableEq G]

def p1 (I G : Type*) [Fintype I] [Fintype G] (τ : ℝ≥0) :=
  ((((2 : ℕ) : ℝ)*h0 I G)* (sqrt (((2 : ℕ) : ℝ)*π*(τ:ℝ)^2))⁻¹) ^ n I G *
    exp (-(r0 G*(1+δ0 G))^2 / (((2 : ℕ) : ℝ)*(τ:ℝ)^2))

theorem quantitative_basin_mass {τ : ℝ≥0} (hτ : 0 < τ) {a : ℝ} (ha : a ≤ κ G/2) :
    0 < p1 I G τ ∧ ENNReal.ofReal (p1 I G τ) ≤ law τ (basin (I:=I) (G:=G) a) := by
  obtain ⟨e,he,hC⟩ := exists_spike_direction (I:=I) (G:=G)
  have hd : 0 < δ0 G := div_pos (κ_pos G) (by norm_num)
  have hr : 0 < r0 G := sqrt_pos.mpr (div_pos (κ_pos G) (by norm_num))
  have hn : 0 < (n I G : ℝ) := by unfold n; positivity
  have hn' : 0 < sqrt (n I G : ℝ) := sqrt_pos.mpr hn
  have hh : 0 < h0 I G := div_pos (mul_pos hr hd) hn'
  let c : X I G := r0 G • e
  let center : Seed I G := WithLp.ofLp c
  have hk : ‖c‖ = r0 G := by rw [show c = r0 G • e from rfl,norm_smul,Real.norm_eq_abs,
    abs_of_pos hr,he,mul_one]
  have hnc : (∑ j, (center j)^2) ≤ (r0 G)^2 := by
    rw [← hk,EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs,sq_abs]
    rfl
  have hEq : cubeMassLower (Coord I G) τ (r0 G) (h0 I G) = p1 I G τ := by
    have hsh : sqrt (n I G : ℝ) * h0 I G = r0 G * δ0 G := by
      unfold h0
      rw [mul_comm,div_mul_cancel₀ _ hn'.ne']
    unfold cubeMassLower p1
    change _ * exp (-(r0 G+sqrt (n I G : ℝ)*h0 I G)^2 / (2*(τ:ℝ)^2)) = _
    rw [hsh, ← mul_one_add]
    rfl
  obtain ⟨hpos,hmass⟩ := cube_mass hτ center hr.le hh hnc
  rw [hEq] at hpos hmass
  refine ⟨hpos,hmass.trans (measure_mono ?_)⟩
  intro x hx
  let y : X I G := WithLp.toLp 2 x
  change (WithLp.ofLp y) ∈ basin a
  apply ball_basin he hC ha
  have hn1 : ‖y-c‖^2 < (r0 G*δ0 G)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h (i : Coord I G) : ‖(y-c) i‖^2 < (h0 I G)^2 := by
      have hI : x i ∈ Ioo (center i-h0 I G) (center i+h0 I G) := hx i (mem_univ _)
      have heq : |x i-center i| < h0 I G := abs_lt.mpr ⟨by linarith [hI.1],by linarith [hI.2]⟩
      exact pow_lt_pow_left₀ heq (abs_nonneg _) (by decide)
    have hv := Finset.sum_lt_sum_of_nonempty (s:=(Finset.univ : Finset (Coord I G)))
      Finset.univ_nonempty (fun i _ => h i)
    refine hv.trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change (n I G : ℝ) * (h0 I G)^2 = _
    rw [h0,div_pow,sq_sqrt hn.le,mul_div_cancel₀ _ hn.ne']
  exact lt_of_pow_lt_pow_left₀ 2 (mul_pos hr hd).le hn1

theorem quantitative_nonempty {J K : Type*}
    [Fintype J] [DecidableEq K] {τ : ℝ≥0} (hτ : 0 < τ)
    (χ : J → G → ℂ) (cls : J → K) (d : J → ℕ)
    (hχ : ∀ x : G, (∑ i, (d i : ℝ) * (χ i x).re) =
      (if x = 1 then (Fintype.card G : ℝ) else 0) - 1)
    {rate a ε : ℝ} (ha : 0 < a) (hr : a ≤ rate) (ha' : a ≤ κ G/2)
    (he : 0 < ε) (hε : ε * (∑ i, (d i : ℝ)) < a)
    (p v : Seed I G → ℝ → Params I G)
    (htraj : ∀ x ∈ basin a, p x 0 = init x ∧ Traj rate (p x) (v x))
    {T : ℝ} (hT : 0 ≤ T) :
    0 < p1 I G τ ∧ ENNReal.ofReal (p1 I G τ) ≤ SelectionAllOff.law τ
      {x | keySet ε (fun q => spectralWeight cls χ (centeredLogits q)) (p x T) ≠ ∅} := by
  refine ⟨(quantitative_basin_mass (I:=I) hτ ha').1,
    (quantitative_basin_mass hτ ha').2.trans ?_⟩
  exact (nonempty_probability hτ χ cls d hχ ha hr
    (ha'.trans_lt (by linarith [κ_pos G])) he hε p v htraj hT).2

end
end MAIS.SelectionGaussianQuantitative
#print axioms MAIS.SelectionGaussianQuantitative.quantitative_basin_mass
#print axioms MAIS.SelectionGaussianQuantitative.quantitative_nonempty
