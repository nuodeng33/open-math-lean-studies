module

public import LogRank.RillScaled
public import LogRank.BrookDriver

/-! The directional estimate for the marked field with a variable error bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook.Rill

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate

variable {I J : Type} [Fintype I] {d k m n : ℕ} {F G : FieldOf I}

variable {M : Matrix I (I × I) ℝ} {r : ℝ} {w V' b' a g' : I → ℝ}

open Driver
variable {δ : ℝ}

theorem small_error {x y e : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : y ≤ 4*x)
    (he : |e| ≤ (δ^2*((2:ℝ)^160)⁻¹) * √x * √y) : |e| ≤ δ^2 * x / 2^140 := by
  have h₁ : √y ≤ 2 * √x := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hy,mul_pow,Real.sq_sqrt hx]
    simpa only [show (2:ℝ)^2 = 4 by norm_num] using h
  apply he.trans
  apply (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (δ^2*((2:ℝ)^160)⁻¹) * √x)).trans
  rw [mul_mul_mul_comm,Real.mul_self_sqrt hx]
  norm_num
  linarith only [mul_nonneg (sq_nonneg δ) hx]

theorem growth_lower (hf : Within d F) (hd : 1 ≤ d) (hb : ∀ i, 0 ≤ b' i)
    (hv : ∀ i, 1/2 ≤ V' i) (hg : ∀ i, b' i ≤ g' i) (ha : g' = b'+a)
    (he : |bracket d F (fire M d w (nozzle r V') V'
      (fun i => ((√(b' i) : ℝ):ℂ) • input b' V' F i) -
      raiseOne (fun i => (V' i:ℂ) • (((√(b' i) : ℝ):ℂ) • input b' V' F i)))| ≤
      (δ^2*((2:ℝ)^160)⁻¹) * √(sqMean d F + load d g' F) * √(vsq d (input b' V' F))) :
    load d g' F - δ^2*(sqMean d F + load d g' F) / 2^140 ≤
      bracket d F (driver M d r w V' b' a F) := by
  have hq : 0 ≤ sqMean d F := sqMean_nn _
  have hh : 0 ≤ load d g' F := load_nn _ (fun i => (hb i).trans (hg i)) _
  have hU := (input_budget d F hb hv hg).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hq) (by norm_num : (0:ℝ) ≤ 4))
  have h := (abs_le.mp (small_error (add_nonneg hq hh) (vsq_nn _) hU he)).1
  rw [input_count hb hv F,input_start hb V' F,bracket_sub_right,count_pair b' hf hd] at h
  rw [driver,bracket_add_right,count_pair a hf hd]
  have hs : load d g' F = load d b' F + load d a F := by rw [ha,load_add]
  linarith only [h,hs]

variable {Z : Type} [Fintype Z] {D d k j N : ℕ} {u : Coef Z D} {t L : ℝ}
    {P : FieldOf (Key Z D)}

/-- Energy production for a single field in the rotated basis. -/
theorem Bound.driver_lower (he : Bound u d L N t δ)
    (hd : 1 ≤ d) (hf : Within j P) (hj : j ≤ d) :
    let w := fun i => W (bandTime (N+1)) (band u N i) t
    let V₀ := fun i => V (band u N i) t
    let b₀ := fun i => b (band u N i) t
    let a₀ := fun i => v (band u N i) t
    let g₀ := fun i => g (band u N i) t
    let M := changeProduct (Q u)
    let r := √(d:ℝ) * L
    load d g₀ P - δ^2*(sqMean d P + load d g₀ P) / 2^140 ≤
      bracket d P (driver M d r w V₀ b₀ a₀ P) := by
  have hp := hf.mono hj
  exact growth_lower hp hd (fun _ => (b_pos _ _).le) (fun _ => V_lower _ _)
    (fun _ => b_le_g _ _) rfl (he.remainder hp (Driver.input_within _ _ hp))

end LogRank.Square.Fast.Brook.Rill
