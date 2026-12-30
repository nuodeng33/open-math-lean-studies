import KSFinalFrameKernel

namespace KSFinal
noncomputable section
open Forms KSFull
namespace Actual

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)



variable (L : Type*) [Field L] [CharZero L] {d : ℚ} (hd : d ≠ 0)

include hd

theorem orthogonal_universal (z : QMat) (h : universal L d z) (i : Fin 8) :
    KSFull.pairing (eV d i) z = 0 := by
  obtain ⟨j,hj⟩ := exists_ne i
  let F := family hd
  have hh : F.τ i z = F.τ j z := by
    have hs := ((seven_test L hd z).2.2.mp ((seven_test L hd z).2.1.mp
      ((seven_test L hd z).1.mp h)))
    have hm := ((system hd).product_criterion j.succ i.succ z.transpose).mpr
      (hs _ (Fin.succ_ne_zero j) _ (Fin.succ_ne_zero i))
    apply (F.product_criterion i j z).mp
    have ht := congrArg Matrix.transpose hm
    simp only [system,axes,Fin.cons_succ,Matrix.transpose_mul,Matrix.transpose_transpose] at ht
    exact ht.symm
  let a := tr ℚ KSFull.C
  have hi := F.trace_invariant a Matrix.trace_mul_comm i (F.E i*z)
  have hk := F.trace_invariant a Matrix.trace_mul_comm j (F.E i*z)
  rw [F.τ_mul,F.τ_letter,ite_eq_left rfl,hh] at hi
  rw [F.τ_mul,F.τ_letter,ite_eq_right hj,neg_mul,map_neg,hi] at hk
  have hz : a (F.E i*z) = 0 := by linarith
  change a (F.E i*z) / 32 = 0
  rw [hz,zero_div]

theorem missing {m : ℕ} (hm : m < 4) (x y : Fin m → Vec8) :
    ∃ z : QMat, (∀ i, intertwines ℚ d (x i) (y i) z) ∧ ¬universal L d z := by
  obtain ⟨v,hv,h⟩ := kernel_test d x y hm
  refine ⟨vecQ d v,fun i => kernel_intertwines _ _ _ _ (h i).1 (h i).2,fun hn => hv ?_⟩
  funext i
  have he := weightedInverse hd v i
  change KSFull.pairing (eV d i) (vecQ d v) / nuV d i = v i at he
  rw [orthogonal_universal L hd _ hn,zero_div] at he
  exact he.symm

theorem minimum_four :
    ((∀ i : Fin 4, vDot ℚ d (fourX d i) (fourX d i)=1 ∧
       vDot ℚ d (fourY d i) (fourY d i)=1 ∧ vDot ℚ d (fourX d i) (fourY d i)=0) ∧
      (∀ z : QMat, fourPass d z ↔ universal L d z)) ∧
    (∀ m : ℕ, m < 4 → ∀ x y : Fin m → Vec8,
      ∃ z : QMat, (∀ i, intertwines ℚ d (x i) (y i) z) ∧ ¬universal L d z) :=
  ⟨⟨four_normal d,four_iff L hd⟩,fun _ hm => missing L hd hm⟩

end Actual

end
end KSFinal
