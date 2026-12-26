module

public import TR03.CofMaximum
public import TR03.CofScale
public import TR03.QuadraticSpan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Cof
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Q : Sq ι} {C : Finset ι} {r : ℕ}
  {i : ι}

theorem slope_eq (L F N A b t : ℝ) (he : L = t*F)
    (h : ∀ s : ℝ, 0 < s → L+(s^2-1)*N ≤ t*(F+(s^2-1)*A)*(1+((s^2)⁻¹-1)*b)) :
    N = t*(A-F*b) := by
  refine sub_eq_zero.mp (linear_vanish _ (t*A*(1-b)-N) fun u hu => ?_)
  have hs := h _ (Real.sqrt_pos.mpr hu)
  rw [Real.sq_sqrt hu.le,add_sub_cancel_left,he] at hs
  have hx := mul_le_mul_of_nonneg_right hs hu.le
  have hh : (1+((1+u)⁻¹-1)*b)*(1+u) = 1+u-u*b := by
    field_simp
    ring
  rw [mul_assoc _ (1+_),hh] at hx
  linarith only [hx]

theorem stationary {d : ℕ} {v : ι → ℝ} {t : ℝ} (h : Projection P)
    (ht : P.trace = (d:ℝ)+1) (hv : normSq v = 1) (he : total d P v = t*layer (d+1) P)
    (hb : Bound ι d t) (i : ι) :
    localTotal d P v i = t*(energy (d+1) P i-layer (d+1) P*v i^2) := by
  refine slope_eq _ _ _ _ _ _ he fun s hs => ?_
  obtain ⟨A,hA,hT,c,hc,ha⟩ := reweight h i hs (d := d+1) (by simpa using ht)
  have hf := sum_reweight (minor P) (minor A) (d+1) i c s ha
  change layer (d+1) A = c^2 * (layer (d+1) P + (s^2 - 1) * energy (d+1) P i) at hf
  have hg := sum_reweight (form P v) (form A (vary i s v)) d i c s (form_reweight hs ha v)
  change total d A (vary i s v) = c^2 * (total d P v + (s^2-1) * localTotal d P v i) at hg
  have hx := hb A hA (by simpa using hT) (vary i s v)
  rw [hg,hf,norm_vary,hv,mul_left_comm t (c^2),mul_assoc (c^2) (t*_)] at hx
  exact le_of_mul_le_mul_left hx (by positivity)

theorem projected_form (h : Projection P) (ht : P.trace = (r:ℝ)+1) (hq : Projection Q)
    (hfix : ∀ x, P *ᵥ x = x → Q *ᵥ (fun j => (x j)^2) = (fun j => (x j)^2))
    (v : ι → ℝ) : total r P (Q *ᵥ v) = total r P v := by
  refine sum_congr rfl fun C hc => ?_
  obtain ⟨x,hx,hf⟩ := col_vector (C := C) h (by rw [(mem_powersetCard.mp hc).2,ht])
  have hu : Q *ᵥ col P C = col P C := by
    have hv : col P C = minor P C • (fun j => x j ^ 2) := funext hf
    rw [hv,Matrix.mulVec_smul,hfix x hx]
  change ((Q *ᵥ v) ⬝ᵥ col P C)^2 = (v ⬝ᵥ col P C)^2
  rw [← vecMul_transpose, hq.symm,← dotProduct_mulVec,hu]

omit [DecidableEq ι] in
theorem norm_Pythagoras (hq : Projection Q) (v : ι → ℝ) :
    normSq (Q *ᵥ v) + normSq (v - Q *ᵥ v) = normSq v := by
  have he : Q *ᵥ (Q *ᵥ v) = Q *ᵥ v := by rw [mulVec_mulVec,hq.idem]
  have hu : (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ (Q *ᵥ v) := by
    calc
      _ = (v ᵥ* Q) ⬝ᵥ (Q *ᵥ v) := by rw [← mulVec_transpose,hq.symm]
      _ = _ := by rw [← dotProduct_mulVec,he]
  rw [norm_dot,norm_dot,norm_dot,sub_dotProduct,dotProduct_sub,dotProduct_sub,hu,
    dotProduct_comm (Q *ᵥ v) v]
  ring

theorem fixed_at_max {v : ι → ℝ} {t : ℝ}
    (h : Projection P) (ht : P.trace = (r:ℝ)+1) (hq : Projection Q)
    (hfix : ∀ x, P *ᵥ x = x → Q *ᵥ (fun j => (x j)^2) = (fun j => (x j)^2))
    (hv : normSq v = 1) (hp : 0 < t) (he : total r P v = t * layer (r+1) P)
    (hb : Bound ι r t) : Q *ᵥ v = v := by
  have hu := hb P h ht (Q *ᵥ v)
  rw [projected_form h ht hq hfix,he] at hu
  have hd := mul_pos hp (mass_positive (r := r+1) h (by simpa using ht))
  have hh : 1 ≤ normSq (Q *ᵥ v) := le_of_mul_le_mul_left (by rwa [mul_one]) hd
  have hx := norm_Pythagoras hq v
  have hz : normSq (v - Q *ᵥ v) = 0 :=
    le_antisymm (by linarith only [hh,hx,hv]) (norm_nonneg _)
  rw [norm_dot, dotProduct_self_eq_zero,sub_eq_zero] at hz
  exact hz.symm

end TR03.Cof
