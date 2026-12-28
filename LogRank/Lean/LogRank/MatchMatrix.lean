module

public import LogRank.MatchOrbit

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Match

open Equiv Finset Matrix

variable {H L J : Type}

def pair (v : H → ℝ) (w : L → ℝ) : H × L → ℝ := fun z => v z.1 * w z.2

variable [Fintype H] [Fintype L] [Fintype J]
  {v : H → ℝ} {w : L → ℝ} {B : Matrix H L ℝ}
  {Q : Matrix J (H × L) ℝ} {c : J → ℝ}

theorem mass_pair (v : H → ℝ) (w : L → ℝ) :
    mass (pair v w) = (v ⬝ᵥ v) * (w ⬝ᵥ w) := by
  rw [mass, dotProduct, Fintype.sum_prod_type, dotProduct, dotProduct, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  unfold pair
  ring

theorem contract_transpose {A : Matrix H L ℝ} (ha : Contract A) : Contract Aᵀ := by
  intro x
  let u := Aᵀ *ᵥ x
  have hh : x ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ u := by
    rw [dotProduct_mulVec, ← mulVec_transpose]
  have hs : 0 ≤ (x - A *ᵥ u) ⬝ᵥ (x - A *ᵥ u) := mass_nonneg _
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hh, dotProduct_comm (A *ᵥ u) x, hh] at hs
  change u ⬝ᵥ u ≤ x ⬝ᵥ x
  linarith [ha u]

theorem mMass_eq (h : ∀ a b, B a b = (Qᵀ *ᵥ c) (a,b)) :
    mMass B = mass (Qᵀ *ᵥ c) := by
  rw [mass, dotProduct, Fintype.sum_prod_type]
  simp only [mMass, h]

theorem mMass_sub (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1)
    (h : B *ᵥ w = v) :
    mMass (B - vecMulVec v w) = mMass B - 1 := by
  have hd : (∑ i, ∑ j, B i j * (v i * w j)) = 1 := by
    calc
      _ = ∑ i, v i * (B *ᵥ w) i := by
        simp only [mulVec, dotProduct, mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _
      _ = 1 := by rw [h]; exact hv
  have hp : (∑ i, ∑ j, v i * w j * (v i * w j)) = 1 := by
    have hh := mass_pair v w
    rw [mass, dotProduct, Fintype.sum_prod_type, hv, hw, one_mul] at hh
    exact hh
  simp only [mMass, Matrix.sub_apply, vecMulVec_apply,
    show ∀ a b : ℝ, (a-b)*(a-b) = a*a - 2*(a*b)+b*b by intros; ring,
    sum_add_distrib, sum_sub_distrib, ← mul_sum]
  linarith

omit [Fintype L] in
theorem sub_pair_left (hv : v ⬝ᵥ v = 1) (h : Bᵀ *ᵥ v = w) :
    (B - vecMulVec v w)ᵀ *ᵥ v = 0 := by
  rw [transpose_sub, transpose_vecMulVec, sub_mulVec, vecMulVec_mulVec, hv, h]
  simp

omit [Fintype H] in
theorem sub_pair_right (hw : w ⬝ᵥ w = 1) (h : B *ᵥ w = v) :
    (B - vecMulVec v w) *ᵥ w = 0 := by
  rw [sub_mulVec, vecMulVec_mulVec, hw, h]
  simp

theorem contract_sub_pair (hw : w ⬝ᵥ w = 1) (h : B *ᵥ w = v)
    (hb : Contract Bᵀ) : Contract (B - vecMulVec v w)ᵀ := by
  intro x
  have h1 : (B - vecMulVec v w)ᵀ *ᵥ x = Bᵀ *ᵥ x - (v ⬝ᵥ x) • w := by
    rw [transpose_sub, transpose_vecMulVec, sub_mulVec]
    congr 1
    funext i
    simp only [mulVec, vecMulVec_apply, dotProduct, mul_assoc, ← mul_sum,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hh : w ⬝ᵥ Bᵀ *ᵥ x = v ⬝ᵥ x := by
    rw [dotProduct_mulVec, vecMul_transpose, h]
  rw [h1, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_dotProduct, dotProduct_smul, hw, hh,
    dotProduct_comm (Bᵀ *ᵥ x) w, hh]
  simp only [smul_eq_mul]
  nlinarith [hb x, sq_nonneg (v ⬝ᵥ x)]

end LogRank.Match
