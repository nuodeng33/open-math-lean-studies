module

public import LogRank.ForkCollision

/-! A transpose identity on matching labels and a quadratic bound
under independent labels give a bound on the entropy of the sum fibre. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fork

open Finset Matrix Real
open scoped Classical
open LogRank.Spread

variable {G L D : Type} [Fintype G] [Fintype L] [Fintype D] [AddCommGroup G]

theorem matched (ht : Binary G) (p q : Law G) (Q : Matrix D (G × L) ℝ)
    (c : G → D → ℝ) (u : G → L → ℝ) (a : ℝ)
    (he : ∀ z x l, (Qᵀ *ᵥ c z) (x,l) = Real.sqrt (p.val x) * u (z+x) l)
    (hu : ∀ y, u y ⬝ᵥ u y = q.val y)
    (hp : ∀ v : L → ℝ, (∑ x, p.val x *
      ((Q.submatrix id (fun l => (x,l)) *ᵥ v) ⬝ᵥ
       (Q.submatrix id (fun l => (x,l)) *ᵥ v))) ≤ a*(v ⬝ᵥ v)) :
    Real.exp (-(Fork.loss p q)) ≤ (∑ z, c z ⬝ᵥ c z)*a := by
  let R (x : G) := Q.submatrix id (fun l : L => (x,l))
  let b z := Real.sqrt (c z ⬝ᵥ c z)
  let w z x := Real.sqrt (p.val x * ((R x *ᵥ u (z+x)) ⬝ᵥ (R x *ᵥ u (z+x))))
  have hb z : b z ^ 2 = c z ⬝ᵥ c z := Real.sq_sqrt (Angle.nn _)
  have hw z x : w z x ^ 2 = p.val x * ((R x *ᵥ u (z+x)) ⬝ᵥ (R x *ᵥ u (z+x))) :=
    Real.sq_sqrt (mul_nonneg (nn _ _) (Angle.nn _))
  have htest (z x) : (p.val x * q.val (z+x))^2 ≤ b z ^ 2 * (w z x)^2 := by
    have hcol : (R x)ᵀ *ᵥ c z = Real.sqrt (p.val x) • u (z+x) := by
      funext l
      exact he z x l
    have hdot : c z ⬝ᵥ (R x *ᵥ u (z+x)) = Real.sqrt (p.val x) * q.val (z+x) := by
      rw [dotProduct_mulVec,← mulVec_transpose,hcol,smul_dotProduct,smul_eq_mul,hu]
    have hcs := mul_le_mul_of_nonneg_left (Angle.cs (c z) (R x *ᵥ u (z+x))) (nn p x)
    rw [hdot,mul_pow,Real.sq_sqrt (nn p x)] at hcs
    rw [hb,hw,mul_pow,sq (p.val x),mul_assoc,mul_left_comm (c z ⬝ᵥ c z)]
    exact hcs
  have hsum : (∑ z, ∑ x, (w z x)^2) ≤ a := by
    simp only [hw]
    rw [sum_comm]
    have hshift (x : G) :
        (∑ z, p.val x * ((R x *ᵥ u (z+x)) ⬝ᵥ (R x *ᵥ u (z+x)))) =
          ∑ y, p.val x * ((R x *ᵥ u y) ⬝ᵥ (R x *ᵥ u y)) :=
      Equiv.sum_comp (Equiv.addRight x)
        (fun y => p.val x * ((R x *ᵥ u y) ⬝ᵥ (R x *ᵥ u y)))
    simp_rw [hshift]
    rw [sum_comm]
    apply (sum_le_sum (s := univ) (fun y _ => hp (u y))).trans
    simp only [hu,← Finset.mul_sum,total,mul_one,le_refl]
  have h := collision_test ht p q b w htest
  simp only [hb] at h
  exact h.trans (mul_le_mul_of_nonneg_left hsum (sum_nonneg fun _ _ => Angle.nn _))

end LogRank.Fork
