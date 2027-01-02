module

public import LogRank.FoldPull

/-! For nested projections, the cost of changing a normalized direction is exactly twice the relative loss of length. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fold

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Grade Rounds
variable {X Y Z V I L H : Type} [Fintype Z] [Fintype V] [Fintype I] [Fintype L] [Fintype H]
    {d G j k r b B c : ℕ} {γ β D τ ξ S : ℝ}
    {w : Z → ℕ} {u : V → ℕ} {z : X → Z → ℝ} {z' : X → V → ℝ}
    {x : X} {K m n h l W a N t : ℕ}


def size (v : I → ℝ) : ℝ := √(en v)

def ray (v : I → ℝ) : I → ℝ := (size v)⁻¹ • v

theorem size_nn (v : I → ℝ) : 0 ≤ size v := Real.sqrt_nonneg _

theorem size_sq (v : I → ℝ) : (size v)^2 = en v := Real.sq_sqrt (en_nn _)

theorem ray_unit (v : I → ℝ) (h : 0 < size v) : en (ray v) = 1 := by
  rw [ray,Square.en_factor,← size_sq,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ h.ne')]

theorem ray_le (v : I → ℝ) : en (ray v) ≤ 1 := by
  rcases (size_nn v).eq_or_lt with h|h
  · rw [ray,← h,_root_.inv_zero,zero_smul]
    simp [en]
  exact (ray_unit _ h).le

theorem ray_dot (v : I → ℝ) : v ⬝ᵥ ray v = size v := by
  rw [ray,dotProduct_smul,smul_eq_mul,← en,← size_sq,sq]
  by_cases h : size v = 0
  · simp [h]
  rw [inv_mul_cancel_left₀ h]

theorem size_le {v : I → ℝ} {x : ℝ} (hx : 0 ≤ x) (hv : en v ≤ x^2) : size v ≤ x :=
  Real.sqrt_le_iff.mpr ⟨hx,hv⟩

theorem size_inject (e : Z ↪ V) (p : Key Z d → ℝ) :
    size (inject d e *ᵥ p) = size p := by rw [size,inject_en]; rfl

theorem ray_formula (e : Z ↪ V) (p : Key Z d → ℝ) (q : Key V d → ℝ)
    (hp : 0 < size p) (hq : 0 < size q) (h : q ⬝ᵥ (inject d e *ᵥ p) = en q) :
    en (ray q - inject d e *ᵥ ray p) = 2*(1-size q/size p) := by
  rw [en_sub,inject_en,ray_unit p hp,ray_unit q hq,ray,ray,mulVec_smul,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,h,← size_sq]
  field_simp
  ring

theorem size_mono (e : Z ↪ V) (p : Key Z d → ℝ) (q : Key V d → ℝ)
    (h : q ⬝ᵥ (inject d e *ᵥ p) = en q) : size q ≤ size p := by
  have hn := en_nn (q - inject d e *ᵥ p)
  rw [en_sub,inject_en,h] at hn
  exact size_le (size_nn _) (by rw [size_sq]; linarith only [hn])

theorem angle_le (e : Z ↪ V) (p : Key Z d → ℝ) (q : Key V d → ℝ)
    (h : q ⬝ᵥ (inject d e *ᵥ p) = en q) (hq : 0 < size q)
    {ρ : ℝ} (hr : ρ * size p ≤ size q) :
    en (ray q - inject d e *ᵥ ray p) ≤ 2*(1-ρ) := by
  have hp := hq.trans_le (size_mono e p q h)
  rw [ray_formula e p q hp hq h]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left ((le_div_iff₀ hp).mpr hr) _) zero_le_two

end LogRank.Fold
