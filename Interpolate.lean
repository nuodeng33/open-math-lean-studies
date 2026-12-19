module

public import CompactGrid
public import Optimality

@[expose] public section

noncomputable section
open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace
namespace Dictionary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}
variable {W : Dict E m} {r B t : ℝ}

theorem mass_bound (hl : 0 < lam) (hz : Minimizes lam y U z) :
    mass z ≤ ‖y‖ ^ 2 / (2 * lam) := by
  rw [le_div_iff₀ (by positivity)]
  have h := hz.2.trans_le (loss_le_zero hl)
  unfold cost at h
  nlinarith [sq_nonneg ‖y - fit U z‖]

theorem fit_variation (hz : 0 ≤ z) (hd : dist U W ≤ r) :
    ‖fit U z - fit W z‖ ≤ mass z * r := by
  rw [fit,fit,← Finset.sum_sub_distrib,mass,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← smul_sub, norm_smul, Real.norm_eq_abs,abs_of_nonneg (hz i),← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left ((dist_le_pi_dist U W i).trans hd) (hz i)

theorem variation (hl : 0 < lam) (hy : ‖y‖ ≤ B) (hd : dist U W ≤ r) :
    loss lam y W ≤ loss lam y U + (B ^ 3 * r / (2 * lam) + B ^ 4 * r^2 / (8 * lam^2)) := by
  obtain ⟨z,hz⟩ := min_exists hl y U
  let R := y - fit U z
  let d := fit U z - fit W z
  have hd' : 0 ≤ r := dist_nonneg.trans hd
  have hR : ‖R‖ ≤ B := (residual_le hl hz).trans hy
  have hB := (norm_nonneg _).trans hy
  have hD : ‖d‖ ≤ B ^ 2 / (2 * lam) * r :=
    (fit_variation hz.1 hd).trans (mul_le_mul_of_nonneg_right
      ((mass_bound hl hz).trans (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hy _) (by positivity))) hd')
  have he : loss lam y W ≤ loss lam y U + (⟪R,d⟫ + ‖d‖^2/2) := by
    refine (loss_le hl hz.1).trans_eq ?_
    rw [← hz.2,cost,cost,show y - fit W z = R + d by unfold R d; abel,norm_add_sq_real]
    unfold R
    ring
  refine he.trans (add_le_add_right ?_ _)
  have h₁ := (cs R d).trans (mul_le_mul hR hD (norm_nonneg _) hB)
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) hD 2
  calc
    _ ≤ B * (B ^ 2 / (2 * lam) * r) + (B^2 / (2*lam) * r)^2/2 := by linarith
    _ = _ := by field_simp;ring

def mesh (lam B t : ℝ) := min t (min (lam * t / (B + 1)^3) (((2 : ℕ) : ℝ) * lam * √t / (B + 1)^2))

theorem mesh_pos (hl : 0 < lam) (hB : 1 ≤ B) (ht : 0 < t) : 0 < mesh lam B t := by
  have : 0 < B := by linarith
  unfold mesh
  positivity

theorem mesh_bound (hl : 0 < lam) (hB : 1 ≤ B) (ht : 0 < t) (hy : ‖y‖ ≤ B + 1)
    (hd : dist U W ≤ mesh lam B t) : loss lam y W ≤ loss lam y U + t := by
  have hb : 0 < B + 1 := by linarith
  let ρ := mesh lam B t
  have hρ : 0 < ρ := mesh_pos hl hB ht
  have h₁ : ρ ≤ lam * t / (B + 1)^3 := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : ρ ≤ 2 * lam * √t / (B + 1)^2 := (min_le_right _ _).trans (min_le_right _ _)
  have h₃ := (le_div_iff₀ (by positivity)).mp h₁
  have h₄ := pow_le_pow_left₀ (by positivity : 0 ≤ ρ * (B + 1)^2)
    ((le_div_iff₀ (by positivity)).mp h₂) 2
  rw [mul_pow (2 * lam), Real.sq_sqrt ht.le] at h₄
  refine (variation hl hy hd).trans (add_le_add_right ?_ _)
  have h₅ : (B+1)^3 * ρ / (2*lam) ≤ t/2 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h₆ : (B+1)^4 * ρ^2 / (8*lam^2) ≤ t/2 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  exact (add_le_add h₅ h₆).trans_eq (by ring)
end Dictionary
