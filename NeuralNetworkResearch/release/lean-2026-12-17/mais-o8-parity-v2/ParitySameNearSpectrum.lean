import ParitySingleFar

/-! The two genuine near-band masks have a unique, simple expanding *real*
root even where the separated three-real-root test is unavailable.  This
file does not assume that the two other roots are real. -/
noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail
open Matrix Set Filter Mixed Finset
open scoped Matrix Topology
set_option maxRecDepth 4096

def pencilA (q x y : ℝ) : ℝ := q^2 + 2*x*y - 1
def pencilB (q x y z : ℝ) : ℝ := 2*x*y-q*(x^2+y^2+z^2)-x^2*y^2

theorem pencil_shift (q x y z w : ℝ) :
    pencil q x y z (1+w) = -w^3+pencilA q x y*w^2+pencilB q x y z*w+x^2*z^2 := by
  simp [pencil,alternatingJac3,det_fin_three,pencilA,pencilB]
  ring

theorem pencil_shift_deriv (q x y z w : ℝ) :
    HasDerivAt (fun t : ℝ => pencil q x y z (1+t)) (-3*w^2+2*pencilA q x y*w+pencilB q x y z) w := by
  simpa only [pencil_shift] using
    (show HasDerivAt (fun t : ℝ => -t^3+pencilA q x y*t^2+pencilB q x y z*t+x^2*z^2)
      (-3*w^2+2*pencilA q x y*w+pencilB q x y z) w from by
        convert (((hasDerivAt_id w).pow 3).neg.add
          (((hasDerivAt_id w).pow 2).const_mul (pencilA q x y))).add
          ((hasDerivAt_id w).const_mul (pencilB q x y z)) |>.add_const (x^2*z^2) using 1 <;> simp only [id_eq] <;> ring)

theorem pencil_deriv_neg_of_upper {q x y z M w : ℝ}
    (hM : pencilA q x y ≤ M) (hB : pencilB q x y z + M^2/3 < 0) (hw : 0 ≤ w) :
    -3*w^2+2*pencilA q x y*w+pencilB q x y z < 0 := by
  nlinarith only [mul_le_mul_of_nonneg_right hM hw, sq_nonneg (3*w-M),hB]

theorem pencil_unique_simple_expander {q x y z M : ℝ} (hx : x ≠ 0) (hz : z ≠ 0)
    (hM : pencilA q x y ≤ M) (hB : pencilB q x y z + M^2/3 < 0) :
    ∃ r > 1, pencil q x y z r = 0 ∧
      (∀ t > 1, pencil q x y z t = 0 → t = r) ∧
      deriv (pencil q x y z) r < 0 := by
  have hmono : StrictAntiOn (fun t : ℝ => pencil q x y z (1+t)) (Ici 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici 0)
    · apply Continuous.continuousOn
      simp only [pencil_shift]
      fun_prop
    · intro t ht
      rw [(pencil_shift_deriv q x y z t).deriv]
      exact pencil_deriv_neg_of_upper hM hB (interior_subset ht)
  obtain ⟨r,hr,hzero⟩ := alternatingJac3_root q x y z hx hz
  refine ⟨r,hr,hzero,fun t ht htz => ?_,?_⟩
  · have htr : t-1 = r-1 := hmono.injOn (sub_nonneg.mpr ht.le) (sub_nonneg.mpr hr.le) (by
      simpa only [add_sub_cancel] using htz.trans hzero.symm)
    linarith only [htr]
  · have H : HasDerivAt (pencil q x y z)
        (-3*(r-1)^2+2*pencilA q x y*(r-1)+pencilB q x y z) r := by
      convert (pencil_shift_deriv q x y z (r-1)).comp r ((hasDerivAt_id r).sub_const 1) using 1
      · ext t
        show pencil q x y z t = pencil q x y z (1+(t-1))
        rw [show 1+(t-1)=t by ring]
      · ring
    rw [H.deriv]
    exact pencil_deriv_neg_of_upper hM hB (sub_nonneg.mpr hr.le)

theorem pencil_pos_nonpositive {q x y z t : ℝ} (hq : 0 < q) (hxy : -1 ≤ x*y)
    (ht : t ≤ 0) : 0 < pencil q x y z t := by
  have hx : 0 < (q+x^2)*(q+y^2+z^2) := by positivity
  have hT : 0 ≤ q^2+2*(1+x*y) := by nlinarith only [sq_nonneg q,hxy]
  have hS : 0 ≤ 2*q^2+q*(x^2+y^2+z^2)+(1+x*y)^2 := by positivity
  have heq : pencil q x y z t = (q+x^2)*(q+y^2+z^2)+(-t)^3
      +(q^2+2*(1+x*y))*(-t)^2+(2*q^2+q*(x^2+y^2+z^2)+(1+x*y)^2)*(-t) := by
    simp [pencil,alternatingJac3,det_fin_three]
    ring
  rw [heq]
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg hx (pow_nonneg (neg_nonneg.mpr ht) _))
    (mul_nonneg hT (sq_nonneg _))) (mul_nonneg hS (neg_nonneg.mpr ht))

theorem pencilB_exact (q x y z : ℝ) :
    pencilB q x y z = (1-q)*(x^2+y^2+z^2)-((x-y)^2+z^2)-x^2*y^2 := by
  unfold pencilB
  ring

/-- A scale-sensitive criterion.  The physical independent-mask gap is of
order η² squared, whereas both curvature and coefficient errors in this
estimate are order η³ or higher. -/
theorem pencil_near_scale {q η α β γ C K D : ℝ}
    (hq : 0 < q) (hq' : q < 1) (hη : 0 < η)
    (hC : 0 < C) (hK : 0 ≤ K) (hD : 0 < D)
    (hband : 1-q ≤ K*η) (hα : |α| ≤ C) (hβ : |β| ≤ C) (hγ : |γ| ≤ C)
    (hsep : D ≤ (α-β)^2+γ^2) (hα0 : α ≠ 0) (hγ0 : γ ≠ 0)
    (hsmall : 3*K*C^2*η +(2*C^2)^2*η^2/3 < D) :
    ∃ r > 1, pencil q (η*α) (η*β) (η*γ) r = 0 ∧
       (∀ t > 1, pencil q (η*α) (η*β) (η*γ) t = 0 → t = r) ∧
       deriv (pencil q (η*α) (η*β) (η*γ)) r < 0 := by
  let M := 2*C^2*η^2
  have habs0 := pow_le_pow_left₀ (abs_nonneg α) hα 2
  have habs1 := pow_le_pow_left₀ (abs_nonneg β) hβ 2
  have habs2 := pow_le_pow_left₀ (abs_nonneg γ) hγ 2
  rw [sq_abs] at habs0 habs1 habs2
  have hxy : α*β ≤ C^2 := by nlinarith only [habs0,habs1,sq_nonneg (α-β)]
  have hA : pencilA q (η*α) (η*β) ≤ M := by
    unfold pencilA M
    nlinarith only [mul_nonneg (sub_nonneg.mpr hq'.le) (show 0 ≤ 1+q by linarith only [hq]),
      mul_le_mul_of_nonneg_right hxy (sq_nonneg η)]
  have hnorm : (η*α)^2+(η*β)^2+(η*γ)^2 ≤ 3*C^2*η^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right (show α^2+β^2+γ^2 ≤ 3*C^2 by
      linarith only [habs0,habs1,habs2]) (sq_nonneg η)]
  have hgap : D*η^2 ≤ (η*α-η*β)^2+(η*γ)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hsep (sq_nonneg η)]
  have hterm : (1-q)*((η*α)^2+(η*β)^2+(η*γ)^2) ≤ 3*K*C^2*η^3 := by
    nlinarith only [mul_le_mul hband hnorm (show 0 ≤ (η*α)^2+(η*β)^2+(η*γ)^2 by positivity)
      (mul_nonneg hK hη.le)]
  have hB : pencilB q (η*α) (η*β) (η*γ) + M^2/3 < 0 := by
    rw [pencilB_exact]
    dsimp [M]
    nlinarith only [hterm,hgap,mul_lt_mul_of_pos_right hsmall (sq_pos_of_ne_zero hη.ne'),
      mul_nonneg (sq_nonneg (η*α)) (sq_nonneg (η*β))]
  exact pencil_unique_simple_expander (mul_ne_zero hη.ne' hα0) (mul_ne_zero hη.ne' hγ0) hA hB

#print axioms pencil_unique_simple_expander
#print axioms pencil_pos_nonpositive
#print axioms pencil_near_scale
end MAIS.CoinLine.Parity.SingleTail
