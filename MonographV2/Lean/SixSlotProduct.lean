import SixResidualSpan
open Polynomial MultiplicationBudget Set
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section

/-- Translated slot multiplication, exactly the tau/kappa rule of b_cone.py.
The odd-odd product is the only one that changes the ordinary convolution. -/
theorem slotBasis_mul (Z U : P) (tau kap : ℝ)
    (h : U^2=tau•Z+kap•(1:P)) (i j : ℕ) :
    slotBasis Z U i * slotBasis Z U j =
      if i%2=1 ∧ j%2=1 then
        tau•slotBasis Z U (i+j) + kap•slotBasis Z U (i+j-2)
      else slotBasis Z U (i+j) := by
  have hi : i%2=0 ∨ i%2=1 := by omega
  have hj : j%2=0 ∨ j%2=1 := by omega
  rcases hi with hi|hi <;> rcases hj with hj|hj
  · have hs : (i+j)%2=0 := by omega
    have hd : (i+j)/2=i/2+j/2 := by omega
    simp [slotBasis,hi,hj,hs,hd,pow_add]
  · have hs : (i+j)%2=1 := by omega
    have hd : (i+j)/2=i/2+j/2 := by omega
    simp [slotBasis,hi,hj,hs,hd,pow_add,mul_assoc]
  · have hs : (i+j)%2=1 := by omega
    have hd : (i+j)/2=i/2+j/2 := by omega
    simp [slotBasis,hi,hj,hs,hd,pow_add]
    ring
  · have hs : (i+j)%2=0 := by omega
    have hs' : (i+j-2)%2=0 := by omega
    have hd : (i+j)/2=i/2+j/2+1 := by omega
    have hd' : (i+j-2)/2=i/2+j/2 := by omega
    simp only [slotBasis,hi,hj,hs,hs',hd,hd',ite_true,ite_false,one_ne_zero,
      and_self,mul_one,pow_add,pow_one]
    calc
      (Z^(i/2)*U)*(Z^(j/2)*U) = Z^(i/2)*Z^(j/2)*U^2 := by ring
      _ = _ := by rw [h]; simp only [smul_eq_C_mul]; ring

#print axioms slotBasis_mul
end
end ChapterSixVolume
