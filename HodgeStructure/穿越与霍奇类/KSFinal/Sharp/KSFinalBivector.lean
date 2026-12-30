import KSFinalRight

open CliffordAlgebra
namespace KSFinal
noncomputable section

variable {K M N : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {Q : QuadraticForm K M} {Q' : QuadraticForm K N}

variable {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]

namespace Frame
variable (B : Frame Q n)

def biv (i j : Fin (n+1)) : even Q :=
  ⟨ι Q (B.b i) * ι Q (B.b j), ι_mul_ι_mem_evenOdd_zero Q _ _⟩

theorem biv_val (i j : Fin (n+1)) : (B.biv i j).val = ι Q (B.b i) * ι Q (B.b j) := rfl

theorem biv_unit (i j : Fin (n+1)) : IsUnit (B.biv i j).val :=
  (letter_unit _ (B.norm i)).mul (letter_unit _ (B.norm j))

variable {i j k a b : Fin (n+1)}

theorem biv_reverse (h : i ≠ j) : reverse (B.biv i j).val = -(B.biv i j).val := by
  rw [biv_val,reverse.map_mul,reverse_ι,reverse_ι,ι_mul_ι_comm_of_isOrtho (B.orth h.symm)]

theorem biv_commute (hi : i ≠ k) (hj : j ≠ k) :
    (B.biv i j).val * ι Q (B.b k) = ι Q (B.b k) * (B.biv i j).val := by
  rw [biv_val,mul_assoc,ι_mul_ι_comm_of_isOrtho (B.orth hj),mul_neg,← mul_assoc,
    ι_mul_ι_comm_of_isOrtho (B.orth hi),neg_mul,neg_neg,mul_assoc]

theorem biv_anti_left (h : i ≠ j) :
    (B.biv i j).val * ι Q (B.b i) = -(ι Q (B.b i) * (B.biv i j).val) := by
  rw [biv_val,mul_assoc,ι_mul_ι_comm_of_isOrtho (B.orth h.symm),mul_neg]

theorem biv_anti_right (h : i ≠ j) :
    (B.biv i j).val * ι Q (B.b j) = -(ι Q (B.b j) * (B.biv i j).val) := by
  rw [biv_val,← mul_assoc (ι Q (B.b j)),ι_mul_ι_comm_of_isOrtho (B.orth h.symm),neg_mul,neg_neg]

theorem two_commute (hia : i ≠ a) (hib : i ≠ b) (hja : j ≠ a) (hjb : j ≠ b) :
    (B.biv i j).val * (B.biv a b).val = (B.biv a b).val * (B.biv i j).val := by
  rw [biv_val B a,← mul_assoc, biv_commute B hia hja,mul_assoc,biv_commute B hib hjb,mul_assoc]

theorem share_first (h : i ≠ j) (hi : i ≠ k) (hj : j ≠ k) :
    (B.biv i j).val * (B.biv i k).val = -((B.biv i k).val * (B.biv i j).val) := by
  rw [biv_val B i k,← mul_assoc,biv_anti_left B h,neg_mul,mul_assoc,
    biv_commute B hi hj,mul_assoc]

theorem share_last (h : i ≠ j) (hi : i ≠ k) (hj : j ≠ k) :
    (B.biv i j).val * (B.biv k j).val = -((B.biv k j).val * (B.biv i j).val) := by
  rw [biv_val B k j,← mul_assoc,biv_commute B hi hj,mul_assoc,biv_anti_right B h,
    mul_neg,mul_assoc]

theorem share_middle (h : i ≠ j) (hi : i ≠ k) (hj : j ≠ k) :
    (B.biv i j).val * (B.biv j k).val = -((B.biv j k).val * (B.biv i j).val) := by
  rw [biv_val B j k,← mul_assoc,biv_anti_right B h,neg_mul,mul_assoc,
    biv_commute B hi hj,mul_assoc]

end Frame
end
end KSFinal
