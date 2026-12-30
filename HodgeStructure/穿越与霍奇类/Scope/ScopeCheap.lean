import ScopePlane

namespace SignedBlocks
open Matrix Finset
noncomputable section
variable {I : Type*} [Fintype I]
variable {J : Submodule ℝ (Matrix I I ℝ)}
variable {A B C : Matrix I I ℝ}
variable {x y z : I → ℝ}

variable [DecidableEq I] (t : I → ℝ)

theorem cheapEval (ht : ∀ i, |t i| = 1) (r : ℝ) (hy : y ⬝ᵥ y = 1) :
    loss x (vecMulVec x x - r • diagonal t) y = r^2 := by
  unfold loss
  rw [sub_right_comm (vecMulVec x x),sub_self,zero_sub]
  simp only [neg_mulVec,smul_mulVec,
    neg_dotProduct,dotProduct_neg,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  have h : (diagonal t *ᵥ y) ⬝ᵥ (diagonal t *ᵥ y) = y ⬝ᵥ y := by
    apply sum_congr rfl
    intro i _
    rw [mulVec_diagonal,mul_mul_mul_comm,← sq,←sq_abs,ht,one_pow,one_mul]
  rw [h,hy,mul_one,sq,mul_neg,neg_neg]

variable [Nonempty I]
theorem cheapPlane (ht : ∀ i, |t i| = 1) :
    costAtMost (plane t) (1 / Fintype.card I) := by
  intro x hx
  have hs : (vecMulVec x x).transpose = vecMulVec x x := by
    ext i j
    simp [vecMulVec_apply,mul_comm]
  refine ⟨_,correct t ht hs,fun y hy => ?_⟩
  rw [cheapEval t ht _ hy,div_pow,div_pow]
  have hb := abs_le.mp (bounded t ht hx)
  exact div_le_div_of_nonneg_right (sq_le_sq' hb.1 hb.2) (sq_nonneg _)

theorem reallyStrict (ht : ∀ i, |t i| = 1) (hn : 2 < Fintype.card I) :
    strict (plane t) := by
  intro x hx
  obtain ⟨B,hb,he⟩ := cheapPlane t ht x hx
  refine ⟨B,hb,fun y hy => lt_of_le_of_lt (he y hy) ?_⟩
  have hn' : (2:ℝ) < (Fintype.card I : ℝ) := by exact_mod_cast hn
  rw [div_pow,one_pow]
  exact one_div_lt_one_div_of_lt (by norm_num) (by nlinarith)

theorem witness (ht : ∀ i, |t i| = 1) (hu : ∑ i, t i = 0) (hn : 2 < Fintype.card I) :
    1 ∈ plane t ∧ selfAdj (plane t) ∧ ¬covers (plane t) ∧ tells (plane t) ∧
    costAtMost (plane t) (1 / Fintype.card I) ∧ ¬jordan (plane t) := by
  let i : I := Classical.arbitrary _
  have h1 := unitPlane t hu
  have hs : selfAdj (plane t) := fun _ h => h.1
  have hno := misses t i ht
  have hte := lowTells (reallyStrict t ht hn)
  exact ⟨h1,hs,hno,hte,cheapPlane t ht,fun hj => hno ((criterion hj hs h1).mpr hte)⟩

end
end SignedBlocks
