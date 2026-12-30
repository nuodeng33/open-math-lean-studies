module

public import LogRank.BrookSurgeWeights

/-! The two pieces of the marked factor, divided by the square root of occupation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real Matrix Jet Compression
open scoped Classical
variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H] {d k m n : ℕ}

open SourceProof
variable {p : FieldOf I} {w v β γ : I → ℝ} {r : ℝ} {M : Matrix I (I × I) ℝ}

theorem surge_le (hp : Within k p) (hk : k+k ≤ d)
    (hr : 1024 * (d:ℝ) ≤ r^2) (hrp : 0 < r) (hm : Cost M 16)
    (hw : ∀ i, |w i| ≤ 1) (hv : ∀ i, 1/2 ≤ v i)
    (hb : ∀ i, 0 < β i) (hb' : ∀ i, β i ≤ 2)
    (hg : ∀ i, β i ≤ γ i) (hl : ∀ i, 2 * (1 - w i) ≤ β i) :
    joint d (fun i => (↑((√(β i))⁻¹):ℂ) • surge M d r w v β p i) p ≤
      6 * load d γ (p*p) := by
  let X := start (β/v) p
  let U := shift M d w (nozzle r v) X
  let Y (o : I) := ∑ i, ∑ j, (M o (i,j):ℂ) • liftSeries M d r v (U i) j
  have hx : ∀ i, Within (k-1) (X i) := degree_start hp _
  have hu : ∀ i, Within (k-1) (U i) := degree_shift hx _ _ _ _
  have hD : k-1+k ≤ d := by omega
  have h₀ : 0 ≤ load d γ (p*p) := load_nn (fun i => (hb i).le.trans (hg i)) d _
  have h₁ : joint d U p ≤ 8 * load d γ (p*p) := by
    refine (joint_shift hx hp hD hr hrp (nozzle_le hv hrp) hm hw).trans ?_
    exact (mul_le_mul_of_nonneg_left (joint_b hp hv hb hb' hg d)
      (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)
  have h₂ : joint d Y p ≤ 2048 * (d:ℝ) * load d γ (p*p) := by
    refine (joint_composed hu hp hD hr hrp hm hv).trans ?_
    exact (mul_le_mul_of_nonneg_left h₁
      (by positivity : (0:ℝ) ≤ 256 * (d:ℝ))).trans_eq (by ring)
  let a (i : I) := (√(β i))⁻¹ * ((1-w i)/r)
  have ha (i : I) : (a i)^2 ≤ (r^2)⁻¹ :=
    loss_bound (hb i) (hb' i) ((le_abs_self _).trans (hw i)) (hl i) r
  have h₃ : joint d (fun i => (a i:ℂ) • Y i) p ≤ 2 * load d γ (p*p) := by
    refine (joint_scaled ha d Y p).trans ?_
    rw [inv_mul_le_iff₀ (by positivity)]
    refine h₂.trans ?_
    rw [show (2048:ℝ) * d * load d γ (p*p) = 1024 * d * (2 * load d γ (p*p)) by ring]
    exact mul_le_mul_of_nonneg_right hr (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h₀)
  have he : (fun i => (↑((√(β i))⁻¹):ℂ) • surge M d r w v β p i) =
      fun i => (↑((√(β i))⁻¹):ℂ) • X i + (a i:ℂ) • Y i := by
    funext i
    simp only [surge, smul_add, smul_smul, a, X, U, Y, Complex.ofReal_mul]
  rw [he]
  refine (joint_add _ _ _ _).trans ?_
  have h₄ : joint d (fun i => (↑((√(β i))⁻¹):ℂ) • X i) p ≤ load d γ (p*p) :=
    joint_sqrt hp hv hb hg d
  linarith only [h₃,h₄]

end LogRank.Square.Fast.Brook
