module

public import RA18.SparseIndexRay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! When the exterior form has no positive two-plane, one expanding
singular mode accounts for every possible direction of growth. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Index
open Matrix Finset
variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {T : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ} {g : ℝ}

structure Mode (T : Matrix ι κ ℝ) (g : ℝ) (u : ι → ℝ) (v : κ → ℝ) : Prop where
  large : 1 < g
  left : sq u = 1
  right : sq v = 1
  forward : T *ᵥ v = g • u
  back : Tᵀ *ᵥ u = g • v
  small : ∀ x, u ⬝ᵥ x = 0 → sq (Tᵀ *ᵥ x) ≤ sq x

theorem mode_of_not_two (hp : ∃ x, sq x < sq (Tᵀ *ᵥ x))
    (hn : ¬ Two (fun x => sq (Tᵀ *ᵥ x) - sq x)) :
    ∃ (g : ℝ) (u : ι → ℝ) (v : κ → ℝ), Mode T g u v := by
  obtain ⟨u,hu,ht,hm⟩ := rayleigh T hp
  have he := top_equation hu hm
  let g := Real.sqrt (sq (Tᵀ *ᵥ u))
  have hg : 1 < g := by
    simpa [g] using (Real.sqrt_lt_sqrt zero_le_one ht)
  have hg' : 0 < g := zero_lt_one.trans hg
  have hs : sq (Tᵀ *ᵥ u) = g^2 := (Real.sq_sqrt (sq_nonnegative _)).symm
  let v := g⁻¹ • (Tᵀ *ᵥ u)
  refine ⟨g,u,v,hg,hu,?_,?_,?_,fun x hx => ?_⟩
  · unfold v
    rw [euclid_smul,hs,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hg'.ne')]
  · unfold v
    rw [mulVec_smul,he,hs,smul_smul,show g⁻¹ * g^2 = g by field_simp]
  · unfold v
    rw [smul_smul,mul_inv_cancel₀ hg'.ne',one_smul]
  by_contra! h
  have hv : (Tᵀ *ᵥ u) ⬝ᵥ (Tᵀ *ᵥ x) = 0 := by
    rw [dotProduct_comm,← vecMul_transpose,← dotProduct_mulVec,transpose_transpose,he,dotProduct_smul,
      dotProduct_comm x u,hx,smul_zero]
  apply hn
  refine ⟨u,x,fun a b hab => ?_⟩
  change 0 < sq (Tᵀ *ᵥ (a • u + b • x)) - sq (a • u + b • x)
  rw [mulVec_add,mulVec_smul,mulVec_smul,euclid_sum,euclid_sum,hu,hv,hx]
  rcases hab with ha|hb
  · have hl := mul_lt_mul_of_pos_left ht (sq_pos_of_ne_zero ha)
    have hh := mul_le_mul_of_nonneg_left h.le (sq_nonneg b)
    linarith only [hl,hh]
  have hl := mul_le_mul_of_nonneg_left ht.le (sq_nonneg a)
  have hh := mul_lt_mul_of_pos_left h (sq_pos_of_ne_zero hb)
  linarith only [hl,hh]

theorem Mode.flip (h : Mode T g u v) : Mode Tᵀ g v u := by
  refine ⟨h.large,h.right,h.left,h.back,by rw [transpose_transpose,h.forward],?_⟩
  intro y hy
  rw [transpose_transpose]
  have hs : u ⬝ᵥ (T *ᵥ y) = 0 := by
    rw [dotProduct_mulVec,← mulVec_transpose,h.back,smul_dotProduct,hy,smul_zero]
  have hc : ((Tᵀ *ᵥ (T *ᵥ y)) ⬝ᵥ y)^2 ≤ sq (Tᵀ *ᵥ (T *ᵥ y)) * sq y :=
    sum_mul_sq_le_sq_mul_sq univ _ _
  have he : (Tᵀ *ᵥ (T *ᵥ y)) ⬝ᵥ y = sq (T *ᵥ y) := by
    rw [← vecMul_transpose,← dotProduct_mulVec,transpose_transpose,sq_dot]
  rw [he,pow_two] at hc
  by_cases hz : sq (T *ᵥ y) = 0
  · rw [hz]
    exact sq_nonnegative _
  have hp := lt_of_le_of_ne (sq_nonnegative _) (Ne.symm hz)
  exact le_of_mul_le_mul_left (hc.trans
    (mul_le_mul_of_nonneg_right (h.small _ hs) (sq_nonnegative _))) hp

theorem Mode.residual (h : Mode T g u v) (x : ι → ℝ) :
    sq (Tᵀ *ᵥ x - (g*(u ⬝ᵥ x)) • v) ≤ sq x - (u ⬝ᵥ x)^2 := by
  let t := -(u ⬝ᵥ x)
  have hp : u ⬝ᵥ ((1:ℝ) • x+t • u) = 0 := by
    rw [dotProduct_add,one_smul,dotProduct_smul,← sq_dot,h.left,smul_eq_mul,mul_one]
    exact add_neg_cancel _
  have hl := h.small _ hp
  rw [mulVec_add,mulVec_smul,mulVec_smul,h.back,smul_smul,one_smul,euclid_sum,h.left,
    dotProduct_comm x u] at hl
  rw [show t*g = -(g*(u ⬝ᵥ x)) by unfold t;ring,neg_smul,← sub_eq_add_neg] at hl
  refine hl.trans_eq ?_
  unfold t
  ring

theorem Mode.bound (h : Mode T g u v) (x : ι → ℝ) :
    sq (Tᵀ *ᵥ x) ≤ sq x + (g^2-1)*(u ⬝ᵥ x)^2 := by
  have he : (Tᵀ *ᵥ x) ⬝ᵥ v = g*(u ⬝ᵥ x) := by
    rw [← vecMul_transpose,← dotProduct_mulVec,transpose_transpose,h.forward,dotProduct_smul,
      dotProduct_comm x u,smul_eq_mul]
  have hl := h.residual x
  rw [show Tᵀ *ᵥ x - (g*(u ⬝ᵥ x)) • v =
    (1:ℝ) • (Tᵀ *ᵥ x) + (-(g*(u ⬝ᵥ x))) • v by rw [one_smul,neg_smul,sub_eq_add_neg],
    euclid_sum,h.right,he] at hl
  linarith only [hl]

theorem Mode.entry (h : Mode T g u v) (i : ι) (j : κ) :
    -1 ≤ T i j - g*u i*v j := by
  classical
  have hs := (h.residual (Pi.single i 1)).trans (sub_le_self _ (sq_nonneg _))
  have hh := (single_le_sum (f := fun j =>
    ((Tᵀ *ᵥ (Pi.single i 1) - (g*(u ⬝ᵥ Pi.single i 1)) • v) j)^2)
    (fun j _ => sq_nonneg _) (mem_univ j)).trans hs
  have he : (T i j - g*u i*v j)^2 ≤ 1 := by
    simpa [sq,mulVec_single_one,Pi.single_apply,smul_eq_mul] using hh
  nlinarith only [he]

end RA18.Weight.Index
