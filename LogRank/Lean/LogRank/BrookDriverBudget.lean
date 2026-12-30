module

public import LogRank.BrookDriverWeight
public import LogRank.BrookDriverSquare

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Equiv Finset Matrix Jet Compression Real
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] {d k m n : ℕ} {F G : FieldOf I}

variable {M : Matrix I (I × I) ℝ} {r : ℝ} {w V' b' a g' : I → ℝ}

namespace Driver

theorem small_error {x y e : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : y ≤ 4*x)
    (he : |e| ≤ ((2:ℝ)^160)⁻¹ * √x * √y) : |e| ≤ x / 2^140 := by
  have h₁ : √y ≤ 2 * √x := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hy,mul_pow,Real.sq_sqrt hx]
    simpa only [show (2:ℝ)^2 = 4 by norm_num] using h
  apply he.trans
  apply (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ ((2:ℝ)^160)⁻¹ * √x)).trans
  rw [mul_mul_mul_comm,Real.mul_self_sqrt hx]
  norm_num
  linarith only [hx]

theorem load_add (d : ℕ) (b' a : I → ℝ) (F : FieldOf I) :
    load d (b'+a) F = load d b' F + load d a F := by
  simp only [load,Pi.add_apply,add_mul,sum_add_distrib]

theorem lower (hf : Within d F) (hd : 1 ≤ d) (hb : ∀ i, 0 ≤ b' i)
    (hv : ∀ i, 1/2 ≤ V' i) (hg : ∀ i, b' i ≤ g' i) (ha : g' = b'+a)
    (he : |bracket d F (fire M d w (nozzle r V') V'
      (fun i => ((√(b' i) : ℝ):ℂ) • input b' V' F i) -
      raiseOne (fun i => (V' i:ℂ) • (((√(b' i) : ℝ):ℂ) • input b' V' F i)))| ≤
      ((2:ℝ)^160)⁻¹ * √(sqMean d F + load d g' F) * √(vsq d (input b' V' F))) :
    load d g' F - (sqMean d F + load d g' F) / 2^140 ≤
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

theorem square (hf : Within k F) (hd : 1 ≤ d) (hk : k+k ≤ d)
    (hg : ∀ i, 0 ≤ g' i)
    (he : ∀ Y, Within d Y → load d g' Y - (sqMean d Y + load d g' Y) / 2^140 ≤
      bracket d Y (driver M d r w V' b' a Y)) :
    load d g' (F*F) - sqMean d (F*F)/1000000 ≤
      4 * bracket d (F*F) (F * driver M d r w V' b' a F) := by
  have hu (Y : FieldOf I) (hy : Within k Y) :
      (-(1/2^140):ℝ) * sqMean d Y + (1 - 1/2^140) * load d g' Y ≤
        bracket d Y (driver M d r w V' b' a Y) := by
    apply le_trans _ (he Y (hy.mono (by omega)))
    exact le_of_eq (by ring)
  have hh := square_lower hf hd hk hu
  have hq : 0 ≤ sqMean d (F*F) := sqMean_nn _
  norm_num at hh
  linarith only [hh,hq,load_nn d hg (F*F)]

end Driver

end LogRank.Square.Fast.Brook
