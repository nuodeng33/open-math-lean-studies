import MAISO4Angle
import MAISO4Transfer
/-! # DenseThree reduced to one scalar row inequality
No interval triples or cross-row case split. Nonzero slopes satisfy the
two-dimensional stability estimate. Zero rows and exact rows are handled
directly; the same budget formula covers all permutations. -/
open scoped BigOperators Classical
namespace MAIS.O4.Dense
noncomputable section
variable {a b c t x y r p w z D : ℝ}

open MeasureTheory SparseUniform O4FirstCap Rank

def ScalarBound : Prop :=
  ∀ (i j k : Fin 3), i ≠ j → i ≠ k → j ≠ k → ∀ (g : X 3) (d : ℝ),
    0 < g i → 0 < (g j)^2+(g k)^2 →
    let l := (g j)^2+(g k)^2
    let r := l/((g i)^2+l)
    let w := (g j)^2/l
    r/12 - basic r w / 1000000 ≤ (∫ v, err g d i v ∂inputLaw 3 0)

theorem weighted_zero (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : t+x+y=1) :
    t/12 - allowed t x y/1000000 ≤ 1/12 := by
  have hu : t ≤ 1 := by linarith
  have hv : x ≤ 1 := by linarith
  have hn : t*x*y ≤ y := mul_le_of_le_one_left hy
    ((mul_le_of_le_one_right ht hv).trans hu)
  have he := mul_le_mul_of_nonneg_right (show -2 ≤ 1-3*t by linarith)
    (show 0 ≤ t*x*y by positivity)
  unfold allowed
  linarith

theorem row_pay {n : ℕ} (h : ScalarBound) (W : Net n 3) (d z : X 3) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hz : (z i)^2+(z j)^2+(z k)^2=1)
    (hn : (W.transpose * W) i i * z i + (W.transpose * W) i j * z j +
      (W.transpose * W) i k * z k = 0) :
    (z i)^2/12 - allowed ((z i)^2) ((z j)^2) ((z k)^2)/1000000 ≤ row 0 W d i := by
  let g := (W.transpose * W) i
  have hown : 0 ≤ g i := by
    simp only [g,Matrix.mul_apply,Matrix.transpose_apply]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rcases hown.eq_or_lt with hi|hi
  · have hc : W.col i = 0 := by
      have h0 : ∑ r, (W r i)^2 = 0 := by
        simpa [g,Matrix.mul_apply,sq] using hi.symm
      ext r
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ => sq_nonneg _)).mp h0 r (Finset.mem_univ _))
    refine (weighted_zero (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) hz).trans ?_
    have hg (l : Fin 3) : g l = 0 := by
      have he (r : Fin n) : W r i = 0 := congrFun hc r
      simp [g,Matrix.mul_apply,he]
    change 1/12 ≤ ∫ x, err g (d i) i x ∂inputLaw 3 0
    simp only [err,affineRow,hg,zero_mul,Finset.sum_const_zero,add_zero]
    rw [marginal_integral le_rfl zero_le_one i (f := fun x => (x - relu (d i))^2)
      (by unfold relu; fun_prop)]
    rw [integral_coordinateLaw le_rfl zero_le_one (by unfold relu; fun_prop)]
    rw [show (fun x : ℝ => (x - relu (d i)) ^ 2) =
      fun x => (x^2 - 2 * relu (d i) * x) + (relu (d i))^2 by funext x; ring]
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, integral_pow, integral_id,
      intervalIntegral.integral_const]
    simp only [sub_zero, one_smul]
    norm_num
    nlinarith [sq_nonneg (2*relu (d i)-1)]
  rcases (add_nonneg (sq_nonneg (g j)) (sq_nonneg (g k))).eq_or_lt with hl|hl
  · have hj : g j = 0 := by nlinarith [sq_nonneg (g k)]
    have hk : g k = 0 := by nlinarith [sq_nonneg (g j)]
    change g i * z i + g j * z j + g k * z k = 0 at hn
    have he : z i = 0 := (mul_eq_zero.mp (by simpa [hj,hk] using hn : g i * z i = 0)).resolve_left hi.ne'
    rw [he]
    exact le_trans (by norm_num [allowed]) (row_nonneg W d i)
  let l := (g j)^2+(g k)^2
  let r := l/((g i)^2+l)
  let w := (g j)^2/l
  let t := (z i)^2
  have he : (g j * z j + g k * z k)^2 = (g i)^2*t := by
    have he' : g j * z j + g k * z k = -(g i * z i) := by
      change g i * z i + g j * z j + g k * z k = 0 at hn
      linarith
    rw [he',neg_sq,mul_pow]
  obtain ⟨htr,hr,hw,hw',hv,hv',hd⟩ := angle hi hl (sq_nonneg _) hz he
  have hp := transfer (sq_nonneg _) htr hr.le hw hw' hv hv' hd
  have ht : 0 < 1-(z i)^2 := sub_pos.mpr (htr.trans_lt hr)
  have h₁ : (1-(z i)^2)*((z j)^2/(1-(z i)^2)) = (z j)^2 := by field_simp
  have h₂ : (1-(z i)^2)*(1-(z j)^2/(1-(z i)^2)) = (z k)^2 := by rw [mul_sub,h₁]; linarith
  rw [h₁,h₂] at hp
  have hb : r/12 - basic r w/1000000 ≤ row 0 W d i := h i j k hij hik hjk g (d i) hi hl
  change basic r w ≤ _ + _ * (r - (z i)^2) at hp
  linarith only [hb,hp]

theorem dense_of_scalar (hs : ScalarBound) : DenseThree := by
  intro n W d z hn hz
  rw [Fin.sum_univ_three] at hz
  have hg (i : Fin 3) :
      (W.transpose * W) i 0 * z 0 + (W.transpose * W) i 1 * z 1 +
      (W.transpose * W) i 2 * z 2 = 0 := by
    have he : (W.transpose * W).mulVec z = 0 := by
      rw [← Matrix.mulVec_mulVec,hn,Matrix.mulVec_zero]
    simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_three] using congrFun he i
  have h₀ := row_pay hs W d z 0 1 2 (by decide) (by decide) (by decide) hz (hg 0)
  have h₁ := row_pay hs W d z 1 2 0 (by decide) (by decide) (by decide)
    (by linarith only [hz]) (by linarith only [hg 1])
  have h₂ := row_pay hs W d z 2 0 1 (by decide) (by decide) (by decide)
    (by linarith only [hz]) (by linarith only [hg 2])
  rw [tied_total,Fin.sum_univ_three]
  unfold B₄
  linarith only [hz,cancel hz,h₀,h₁,h₂]

#print axioms dense_of_scalar

end
end MAIS.O4.Dense
