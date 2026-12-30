import KSFinalYBalance

namespace KSFinal
noncomputable section
namespace Layer
open Criterion
open Forms

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget
variable {d : ℚ} {I : Type} {K : I → IntermediateField ℚ ℝ}
    (F : FamilyData K d)

open KSClifford.System



theorem read_actual (p : Packet) (hp : Alt p) (X : QMat) :
    base ℝ (actual.χ * Quartic.read p X) =
    readSlot p (base ℝ (X*actual.dual)) := by
  have hm (i j k l : Index) :
      (actual.χ * Quartic.read p (Matrix.single l k 1 * actual.χ)) i j=p i j k l :=
    congrArg (fun q : Packet => q i j k l) (kernel_read Actual.χ Actual.skew hp)
  ext i j
  conv_lhs => rw [← recombine Actual.χ X]
  simp only [map_sum,map_smul,Finset.mul_sum,mul_smul_comm,Matrix.sum_apply,
    Matrix.smul_apply,basisAt,change_apply,show Actual.χ.val = actual.χ from rfl,
    show (Actual.χ⁻¹).val = actual.dual from rfl,
    readSlot,slot,pair,Matrix.of_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [hm,map_mul]
  rfl

theorem dual_inv (G A : RealMat) (hg : D₂ G (base ℝ actual.χ) = 0)
    (ha : G*A.transpose = A.transpose*G) :
    dual G (A*base ℝ actual.dual) = 0 := by
  let U := base ℝ actual.χ
  let V := base ℝ actual.dual
  have hU : U*V=1 := by unfold U V;rw [← map_mul,actual.inverse,map_one]
  have hV : V*U=1 := by unfold U V;rw [← map_mul,actual.inverse',map_one]
  have hh : G.transpose * V + V * G=0 := by
    have hx := congrArg (fun X => V * X * V) hg
    change V*(G * U + U * G.transpose)*V = V*0*V at hx
    rw [mul_add,← mul_assoc V U,hV,one_mul,add_mul,mul_assoc V (G*U) V,mul_assoc G U V,
      hU,mul_one,mul_zero,zero_mul,add_comm] at hx
    exact hx
  have ht := congrArg Matrix.transpose ha
  rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose] at ht
  change G.transpose*(A*V) + A*V*G = 0
  rw [← mul_assoc,← ht,mul_assoc,mul_assoc,← mul_add,hh,mul_zero]

theorem horizontal_actual (p : Packet) (hp : Alt p)
    (h : ∀ i, invariant₄ (periodV ℝ d (F.x i) (F.y i)) p) :
    Layer.horizontal Actual.χ Actual.skew (joint F) p := by
  intro X hX
  let M := Quartic.read p X
  have hh : Criterion.horizontal F (actual.χ * M) := by
    intro i
    have hm : D₂ (periodV ℝ d (F.x i) (F.y i)) (base ℝ actual.χ) = 0 :=
      (chi_type (F.orthogonal i)).2
    rw [show M = Quartic.read p X from rfl,read_actual p hp,map_mul]
    exact balanced _ _ _ (h i) (dual_inv _ _ hm
      (by rw [← change_transpose];exact hX i))
  rw [joint_iff]
  have ht := horizontal_rev F hh
  rw [Matrix.transpose_mul,actual.skew,mul_neg,neg_neg] at ht
  exact ht

def passes (p : Packet) := Alt p ∧ ∀ i, invariant₄ (periodV ℝ d (F.x i) (F.y i)) p

/-- Intrinsic one-layer criterion for arbitrary lists of joint rational
    alternating fourth-order invariants. No auxiliary readout oracle. -/
theorem actual_layer [Nonempty I] (W : Set Packet) (h : ∀ p∈W, passes F p)
    (q : Packet) (ha : Alt q) :
    Quartic.read q∈linearDepth Actual.χ Actual.skew (joint F) W ↔
    q∈F.products ⊔ orbit (joint F) W := by
  rw [← Criterion.products_eq F]
  exact characterisation _ _ _ _ (joint_invariant F) (fun _ hp => (h _ hp).1)
    (fun _ hp => horizontal_actual F _ (h _ hp).1 (h _ hp).2) q ha

end Layer
end
end KSFinal
