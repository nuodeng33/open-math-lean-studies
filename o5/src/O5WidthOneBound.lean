module

public import O5ConvolutionNorm

@[expose] public section

/-! Width-one bound for the literal real gate table times its centered
readout, interpreted in the original uniform g³ norm. -/
open Finset CategoryTheory MAIS.SelectionSupport MAIS.SelectionNonzeroLimit
open scoped InnerProductSpace
namespace MAIS.O5Regular
noncomputable section
variable {G : Type} [Group G] [Fintype G]

def rankOneTable (u : G → G → ℝ) (w : G → ℝ) : LogitTable G :=
  fun a b c => u a b * w c
def gateVec (u : G → G → ℝ) : EuclideanSpace ℂ (G × G) :=
  WithLp.toLp 2 fun (x : G × G) => u x.1 x.2
def readoutVec (w : G → ℝ) : Signal G :=
  WithLp.toLp 2 fun c => w c
def repeatedByProduct (v : Signal G) : EuclideanSpace ℂ (G × G) :=
  WithLp.toLp 2 fun (x : G × G) => v (x.1*x.2)

theorem repeated_norm_sq (v : Signal G) :
    ‖repeatedByProduct v‖ ^ 2 = (Fintype.card G : ℝ)*‖v‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  change (∑ a, ∑ b, ‖v (a*b)‖^2) = _
  have h (a : G) : (∑ b, ‖v (a*b)‖^2) = ∑ c, ‖v c‖^2 :=
    Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun _ => rfl
  simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,EuclideanSpace.norm_sq_eq]

theorem rankOne_norm_sq (u : G → G → ℝ) (w : G → ℝ) :
    logitNorm (rankOneTable u w)^2 =
      (‖gateVec u‖^2 * ‖readoutVec w‖^2)/(Fintype.card G : ℝ)^3 := by
  rw [logitNorm,Real.sq_sqrt (by positivity),EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type]
  change (∑ a, ∑ b, ∑ c, (u a b * w c)^2)/_ =
    ((∑ a, ∑ b, ‖(u a b : ℂ)‖^2)*(∑ c, ‖(w c : ℂ)‖^2)) / _
  simp only [mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,← Finset.mul_sum,← Finset.sum_mul]

theorem pairing_rankOne_eq (χ : G → ℂ) (u : G → G → ℝ) (w : G → ℝ) :
    characterPairing (rankOneTable u w) χ =
      ⟪repeatedByProduct (convolve χ (readoutVec w)),gateVec u⟫_ℂ / (Fintype.card G : ℂ)^2 := by
  unfold characterPairing
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  simp only [RCLike.inner_apply', ← Complex.star_def]
  change (∑ a, ∑ b, ∑ c, (rankOneTable u w a b c : ℂ)*star (χ (a*b*c⁻¹))) /
    (Fintype.card G : ℂ)^3 = (∑ a, ∑ b,
      star (convolve χ (readoutVec w) (a*b))*(u a b : ℂ)) / (Fintype.card G : ℂ)^2
  let q := (Fintype.card G : ℂ)
  have h (a b : G) : star (convolve χ (readoutVec w) (a*b))*(u a b : ℂ) =
      q⁻¹ * ∑ c, (rankOneTable u w a b c : ℂ)*star (χ (a*b*c⁻¹)) := by
    rw [convolve_apply]
    change star (q⁻¹ * ∑ c, χ (a*b*c⁻¹) * (w c : ℂ)) * (u a b : ℂ) = _
    simp only [star_mul,star_inv₀,show star q=q from star_natCast _,star_sum]
    rw [mul_assoc,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [Complex.star_def,Complex.conj_ofReal,rankOneTable,Complex.ofReal_mul]
    ring
  simp only [h,← Finset.mul_sum]
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change _ / q^3 = _ / q^2
  field_simp

theorem rankOne_true_bound (V : FDRep ℂ G) [Simple V] (u : G → G → ℝ) (w : G → ℝ) :
    ‖characterPairing (rankOneTable u w) V.character‖ ≤
      logitNorm (rankOneTable u w) / (Module.finrank ℂ V : ℝ) := by
  let U := gateVec u
  let W := readoutVec w
  let v := convolve V.character W
  let K := repeatedByProduct v
  let q : ℝ := Fintype.card G
  let d : ℝ := Module.finrank ℂ V
  have hq : 0 < q := by positivity
  have hd : 0 < d := Nat.cast_pos.mpr (simple_rank_pos V)
  have hb : ‖v‖ ≤ d⁻¹ * ‖W‖ := convolve_norm_le V W
  have hp : ‖characterPairing (rankOneTable u w) V.character‖ ≤ ‖K‖ * ‖U‖ / q^2 := by
    rw [pairing_rankOne_eq,norm_div,norm_pow]
    change ‖⟪K,U⟫_ℂ‖ / ‖(Fintype.card G:ℂ)‖^2 ≤ _
    simp only [Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_inner_le_norm K U) (by positivity)
  have hN : 0 ≤ logitNorm (rankOneTable u w) := Real.sqrt_nonneg _
  refine hp.trans ((sq_le_sq₀ (by positivity) (div_nonneg hN hd.le)).mp ?_)
  have hk : ‖K‖^2 ≤ q * (d⁻¹ * ‖W‖)^2 :=
    (repeated_norm_sq v).trans_le (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hb 2) hq.le)
  rw [div_pow,mul_pow, div_pow,rankOne_norm_sq]
  calc
    _ ≤ q*(d⁻¹*‖W‖)^2*‖U‖^2/(q^2)^2 := by gcongr
    _ = _ := by
      field_simp [hq.ne',hd.ne']; ring

end
end MAIS.O5Regular
#print axioms MAIS.O5Regular.rankOne_true_bound
