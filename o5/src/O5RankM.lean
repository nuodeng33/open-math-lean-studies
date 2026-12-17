module

public import O5WidthOneBound

@[expose] public section

/-! Arbitrary row-space dimension in the uniform table model. Use an
orthonormal basis of the centered readout span, Parseval for the row
coordinates, and the proved character-convolution contraction. -/
open Set Finset CategoryTheory MAIS.SelectionNonzeroLimit
open scoped InnerProductSpace
namespace MAIS.O5Regular
noncomputable section
variable {G : Type} [Group G] [Fintype G]

def conjugateVec (v : Signal G) : Signal G := WithLp.toLp 2 fun c => star (v c)

omit [Group G] in
theorem conjugateVec_norm (v : Signal G) : ‖conjugateVec v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  change (∑ c, ‖star (v c)‖^2) = _
  simp only [norm_star]

def complexPair (t : ComplexTable G) (χ : G → ℂ) : ℂ :=
  (∑ a, ∑ b, ∑ c, t a b c * star (χ (a*b*c⁻¹))) / (Fintype.card G : ℂ)^3

def complexNorm (t : ComplexTable G) :=
  Real.sqrt ((∑ a, ∑ b, ∑ c, ‖t a b c‖^2) / (Fintype.card G : ℝ)^3)

def coefficientVec (x : G → G → ℂ) : EuclideanSpace ℂ (G×G) :=
  WithLp.toLp 2 (fun (ab : G×G) => x ab.1 ab.2)

theorem complexPart_pair (χ : G → ℂ) (x : G → G → ℂ) (v : Signal G) :
    complexPair (fun a b c => x a b * v c) χ =
      ⟪repeatedByProduct (convolve χ (conjugateVec v)),coefficientVec x⟫_ℂ /
        (Fintype.card G : ℂ)^2 := by
  unfold complexPair
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  simp only [RCLike.inner_apply',← Complex.star_def]
  change (∑ a, ∑ b, ∑ c, x a b * v c * star (χ (a*b*c⁻¹))) /
        (Fintype.card G : ℂ)^3 =
    (∑ a, ∑ b, star (convolve χ (conjugateVec v) (a*b)) * x a b) /
        (Fintype.card G : ℂ)^2
  let q := (Fintype.card G : ℂ)
  have h (a b : G) : star (convolve χ (conjugateVec v) (a*b)) * x a b =
      q⁻¹ * ∑ c, x a b * v c * star (χ (a*b*c⁻¹)) := by
    rw [convolve_apply]
    change star (q⁻¹*∑ c, χ (a*b*c⁻¹) * star (v c)) * x a b = _
    simp only [star_mul,star_inv₀,show star q=q from star_natCast _,star_sum,star_star]
    rw [mul_assoc,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    ring
  simp only [h,← Finset.mul_sum]
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change _ / q^3 = _ / q^2
  field_simp

theorem complexPair_sum {J : Type*} [Fintype J] (L : J → ComplexTable G) (χ : G → ℂ) :
    complexPair (fun a b c => ∑ j, L j a b c) χ = ∑ j, complexPair (L j) χ := by
  unfold complexPair
  simp only [Finset.sum_mul,Finset.sum_div]
  have h (a b : G) : (∑ c, ∑ j, L j a b c * star (χ (a*b*c⁻¹)) / (Fintype.card G : ℂ)^3) =
      ∑ j, ∑ c, L j a b c * star (χ (a*b*c⁻¹)) / (Fintype.card G : ℂ)^3 := Finset.sum_comm
  have h' (a : G) : (∑ b, ∑ j, ∑ c, L j a b c * star (χ (a*b*c⁻¹)) / (Fintype.card G : ℂ)^3) =
      ∑ j, ∑ b, ∑ c, L j a b c * star (χ (a*b*c⁻¹)) / (Fintype.card G : ℂ)^3 := Finset.sum_comm
  simp_rw [h,h']
  exact Finset.sum_comm

set_option maxHeartbeats 1000000 in
theorem complex_row_bound (V : FDRep ℂ G) [Simple V] (U : Submodule ℂ (Signal G))
    (z : G → G → U) :
    ‖complexPair (fun a b c => (z a b : Signal G) c) V.character‖ ≤
      Real.sqrt (Module.finrank ℂ U : ℝ) *
        complexNorm (fun a b c => (z a b : Signal G) c) / (Module.finrank ℂ V : ℝ) := by
  classical
  let q : ℝ := Fintype.card G
  let d : ℝ := Module.finrank ℂ V
  let r := Module.finrank ℂ U
  let e : OrthonormalBasis (Fin r) ℂ U := stdOrthonormalBasis ℂ U
  let x (j : Fin r) (a b : G) := ⟪e j,z a b⟫_ℂ
  let Uj (j : Fin r) := coefficientVec (x j)
  let v (j : Fin r) : Signal G := e j
  let Wj (j : Fin r) := repeatedByProduct (convolve V.character (conjugateVec (v j)))
  let T : ComplexTable G := fun a b c => (z a b : Signal G) c
  let L (j : Fin r) : ComplexTable G := fun a b c => x j a b * v j c
  have hq : 0 < q := by positivity
  have hd : 0 < d := Nat.cast_pos.mpr (simple_rank_pos V)
  have hRow (a b : G) : (∑ j, x j a b • e j) = z a b := by
    simpa only [x,e.repr_apply_apply] using e.sum_repr (z a b)
  have hTab : T = fun a b c => ∑ j, L j a b c := by
    funext a b c
    let P : Signal G →ₗ[ℂ] ℂ := PiLp.projₗ 2 (fun _ : G => ℂ) c
    have h := congrArg (fun y : U => P (y : Signal G)) (hRow a b)
    simp only [Submodule.coe_sum,map_sum,Submodule.coe_smul,map_smul,smul_eq_mul] at h
    exact h.symm
  have hPair : complexPair T V.character =
      (∑ j, ⟪Wj j,Uj j⟫_ℂ) / (Fintype.card G : ℂ)^2 := by
    rw [hTab,complexPair_sum]
    simp only [L,complexPart_pair, ← Finset.sum_div, Wj,Uj]
  have hVn (j : Fin r) : ‖v j‖ = 1 := e.orthonormal.norm_eq_one j
  have hWn (j : Fin r) : ‖Wj j‖ ^ 2 ≤ q / d^2 := by
    have hC := convolve_norm_le V (conjugateVec (v j))
    rw [conjugateVec_norm,hVn,mul_one] at hC
    change ‖repeatedByProduct _‖^2 ≤ _
    rw [repeated_norm_sq]
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hC 2) hq.le
    simpa only [inv_pow,div_eq_mul_inv,q,d] using h
  have hWsum : ∑ j, ‖Wj j‖^2 ≤ (r:ℝ)*q/d^2 := by
    calc
      _ ≤ ∑ _ : Fin r, q/d^2 := Finset.sum_le_sum fun j _ => hWn j
      _ = _ := by simp [mul_div_assoc]
  have hUsum : ∑ j, ‖Uj j‖^2 = ∑ a, ∑ b, ∑ c, ‖T a b c‖^2 := by
    simp only [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
    change (∑ j, ∑ a, ∑ b, ‖x j a b‖^2) = _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    have h := e.sum_sq_norm_inner_right (z a b)
    change ∑ j, ‖x j a b‖^2 = ‖(z a b : Signal G)‖^2 at h
    rw [h,EuclideanSpace.norm_sq_eq]
  let N := ∑ a, ∑ b, ∑ c, ‖T a b c‖^2
  have hN : 0 ≤ N := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hNorm : (complexNorm T)^2 = N/q^3 :=
    Real.sq_sqrt (div_nonneg hN (pow_nonneg hq.le _))
  have hS : ‖∑ j, ⟪Wj j,Uj j⟫_ℂ‖ ≤ ∑ j, ‖Wj j‖ * ‖Uj j‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_inner_le_norm _ _)
  have hSq : ‖∑ j, ⟪Wj j,Uj j⟫_ℂ‖^2 ≤ ((r:ℝ)*q/d^2)*N := by
    calc
      _ ≤ (∑ j, ‖Wj j‖ * ‖Uj j‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hS 2
      _ ≤ (∑ j, ‖Wj j‖^2)*(∑ j, ‖Uj j‖^2) :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ _ := by rw [hUsum]; exact mul_le_mul_of_nonneg_right hWsum hN
  change ‖complexPair T V.character‖ ≤ Real.sqrt (r:ℝ) * complexNorm T / d
  apply (sq_le_sq₀ (norm_nonneg _)
    (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hd.le)).mp
  rw [hPair,norm_div,norm_pow,Complex.norm_natCast,div_pow,div_pow,mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  change ‖∑ j, ⟪Wj j,Uj j⟫_ℂ‖^2/(q^2)^2 ≤ (r:ℝ)*(complexNorm T)^2/d^2
  rw [hNorm]
  calc
    _ ≤ _ := div_le_div_of_nonneg_right hSq (by positivity)
    _ = _ := by
      field_simp [hq.ne',hd.ne']

end
end MAIS.O5Regular
#print axioms MAIS.O5Regular.complex_row_bound
