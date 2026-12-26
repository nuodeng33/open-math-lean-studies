import SixSlotProduct
open Polynomial MultiplicationBudget Set
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section

/-- Exact translated-ring convolution coefficient: the ordinary sum on
mixed parity, tau for odd-odd in slot i+j, kappa for odd-odd in slot i+j-2.
This is the two sums and shifted sum in the original b_cone.py mul(k,A,B). -/
def slotPairCoeff (tau kap a b : ℝ) (i j k : ℕ) : ℝ :=
  if i%2=1 ∧ j%2=1 then
    (if k=i+j then tau*a*b else 0)+(if k+2=i+j then kap*a*b else 0)
  else if k=i+j then a*b else 0

def slotConvolution {n m : ℕ} (tau kap : ℝ) (a : Fin n→ℝ) (b : Fin m→ℝ) : Fin (n+m)→ℝ :=
  fun k=>∑ i,∑ j,slotPairCoeff tau kap (a i) (b j) i.val j.val k.val

theorem decode_single_slot {n : ℕ} (Z U : P) (k : Fin n) (c : ℝ) :
    decodeSlots Z U (fun i : Fin n=>if i.val=k.val then c else 0)=c•slotBasis Z U k.val := by
  unfold decodeSlots
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hi
    have h : i.val≠k.val := fun h=>hi (Fin.ext h)
    simp [h]
  · simp

theorem decode_pairCoeff {n : ℕ} (Z U : P) (tau kap a b : ℝ)
    (i j : ℕ) (hij : i+j<n)
    (hu : U^2=tau•Z+kap•(1:P)) :
    decodeSlots Z U (fun k:Fin n=>slotPairCoeff tau kap a b i j k.val) =
      (a•slotBasis Z U i)*(b•slotBasis Z U j) := by
  have hprod := slotBasis_mul Z U tau kap hu i j
  by_cases h : i%2=1 ∧ j%2=1
  · have hij2 : 2 ≤ i+j := by omega
    let k1 : Fin n := ⟨i+j,hij⟩
    let k2 : Fin n := ⟨i+j-2,by omega⟩
    have hfun : (fun k:Fin n=>slotPairCoeff tau kap a b i j k.val)=
        (fun k:Fin n=>if k.val=k1.val then tau*a*b else 0)+
        (fun k:Fin n=>if k.val=k2.val then kap*a*b else 0) := by
      funext k
      unfold slotPairCoeff
      rw [ite_eq_left h]
      simp only [Pi.add_apply,k1,k2]
      congr 1
      have he : k.val+2=i+j ↔ k.val=i+j-2 := by omega
      simp only [he]
    rw [hfun,decodeSlots_add,decode_single_slot,decode_single_slot]
    rw [ite_eq_left h] at hprod
    rw [smul_eq_C_mul,smul_eq_C_mul]
    calc
      _ = (a*b)•(tau•slotBasis Z U (i+j)+kap•slotBasis Z U (i+j-2)) := by
        dsimp [k1,k2]
        simp only [smul_eq_C_mul,map_mul]
        ring
      _ = _ := by rw [←hprod]; simp only [smul_eq_C_mul,map_mul]; ring
  · have hfun : (fun k:Fin n=>slotPairCoeff tau kap a b i j k.val)=
      fun k:Fin n=>if k.val=(⟨i+j,hij⟩:Fin n).val then a*b else 0 := by
      funext k; unfold slotPairCoeff; rw [ite_eq_right h]
    rw [hfun,decode_single_slot]
    rw [ite_eq_right h] at hprod
    rw [←hprod]
    simp only [smul_eq_C_mul,map_mul]
    ring

/-- The source convolution really evaluates to the product of the two
decoded polynomials, over arbitrary real coefficients and both tau/kappa
terms. This is the algebraic bridge needed for exact quotient residuals. -/
theorem decode_convolution {n m : ℕ} (Z U : P) (tau kap : ℝ)
    (a : Fin n→ℝ) (b : Fin m→ℝ)
    (hu : U^2=tau•Z+kap•(1:P)) :
    decodeSlots Z U (slotConvolution tau kap a b)=decodeSlots Z U a*decodeSlots Z U b := by
  calc
    _ = ∑ i : Fin n, ∑ j : Fin m,
          decodeSlots Z U (fun k : Fin (n+m) => slotPairCoeff tau kap (a i) (b j) i.val j.val k.val) := by
      unfold decodeSlots slotConvolution
      simp only [Finset.sum_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ i : Fin n, ∑ j : Fin m, (a i•slotBasis Z U i.val)*(b j•slotBasis Z U j.val) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact decode_pairCoeff Z U tau kap (a i) (b j) _ _ (by omega) hu
    _ = _ := by
      unfold decodeSlots
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]

#print axioms decode_pairCoeff
#print axioms decode_convolution
end
end ChapterSixVolume
