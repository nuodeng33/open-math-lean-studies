import ScopeCheap

namespace SignedBlocks
open Matrix Finset
noncomputable section
variable {I : Type*} [Fintype I]
variable {J : Submodule ℝ (Matrix I I ℝ)}
variable {A B C : Matrix I I ℝ}
variable {x y z : I → ℝ}

variable [DecidableEq I] (t : I → ℝ)

theorem unitDiag (i : I) : (Pi.single i 1 : I → ℝ) ⬝ᵥ Pi.single i 1 = 1 := by
  rw [dotProduct_single,Pi.single_eq_same,one_mul]

theorem diagonalBound {e : ℝ} (he : 0 ≤ e)
    (hh : ∀ w : I → ℝ, w ⬝ᵥ w = 1 → loss x A w ≤ e^2)
    (i : I) : |A i i - (vecMulVec x x) i i| ≤ e := by
  have h := (estimate (unitDiag i) ((A-vecMulVec x x) *ᵥ Pi.single i 1)).trans
    (hh _ (unitDiag i))
  rw [dotProduct_comm,dotProduct_single,mul_one,mulVec_single_one,col_apply,Matrix.sub_apply] at h
  exact (sq_le_sq₀ (abs_nonneg _) he).mp (by rwa [sq_abs])

theorem planeLower (ht : ∀ i, |t i| = 1) (i : I)
    (e : ℝ) (he : 0 ≤ e) (hh : costAtMost (plane t) e) :
    1 / Fintype.card I ≤ e := by
  have : Nonempty I := ⟨i⟩
  obtain ⟨A,ha,h⟩ := hh _ (unitDiag i)
  let x : I → ℝ := Pi.single i 1
  have h0 : frameSum t (vecMulVec x x) = t i := by
    simp [frameSum,x,Pi.single_apply,vecMulVec_apply]
  have hr : |frameSum t A - frameSum t (vecMulVec x x)| = 1 := by
    rw [ha.2,h0,zero_sub,abs_neg,ht]
  apply (div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card I)).mpr
  rw [←hr]
  unfold frameSum
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
   _ ≤ ∑ _j : I, e := by
     apply sum_le_sum
     intro j _
     rw [←mul_sub,abs_mul,ht,one_mul]
     exact diagonalBound he h j
   _ = _ := by simp [mul_comm]

theorem planeSharp [Nonempty I] (ht : ∀ i, |t i| = 1)
    (e : ℝ) (he : 0 ≤ e) :
    costAtMost (plane t) e ↔ 1 / Fintype.card I ≤ e := by
  refine ⟨planeLower t ht (Classical.arbitrary _) e he,?_⟩
  intro h x hx
  obtain ⟨A,ha,hA⟩ := cheapPlane t ht x hx
  exact ⟨A,ha,fun w hw => (hA _ hw).trans ((sq_le_sq₀ (by positivity) he).mpr h)⟩

end
end SignedBlocks
