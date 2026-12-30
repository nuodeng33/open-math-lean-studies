import KSFullBarAugmented

namespace KSCap
open KSUnary KSBar Finset
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ)
variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

variable (A : KSBar.Complex M) (B : KSBar.Complex N) (C : KSBar.Complex P)

def coefficient : ℕ → ℤ
 | 0 => 1
 | p+1 => coefficient p * KSDg.neg (p+1)

theorem addition (p q : ℕ) :
    coefficient (p+q) = coefficient p * coefficient q * KSDg.neg (p*q) := by
  induction q with
  | zero => simp [coefficient,KSDg.neg]
  | succ q h =>
    rw [←Nat.add_assoc,coefficient,h,coefficient,Nat.add_assoc,
      KSDg.sum p (q+1),mul_add,mul_one,KSDg.sum (p*q)]
    ring

theorem productSign (u p q : ℕ) :
    coefficient (p+q) * KSDg.neg ((u+p)*q) =
      coefficient p * coefficient q * KSDg.neg (u*q) := by
  rw [addition,add_mul,KSDg.sum]
  calc
    _ = coefficient p * coefficient q * KSDg.neg (u*q) *
          (KSDg.neg (p*q) * KSDg.neg (p*q)) := by ring
    _ = _ := by rw [KSDg.square,mul_one]

def grade : ℕ → M →+ M
 | 0 => AddMonoidHom.id _
 | n+1 => A.P.comp (grade n)

theorem gradeZero (x : M) : grade A 0 x = x := rfl

theorem gradeSucc (n : ℕ) (x : M) : grade A (n+1) x = A.P (grade A n x) := rfl

theorem gradeSum (p q : ℕ) (x : M) : grade A q (grade A p x) = grade A (p+q) x := by
  induction q with
  | zero => rfl
  | succ q h => rw [gradeSucc,h,←Nat.add_assoc,gradeSucc]

theorem gradeNext (p : ℕ) (x : M) : grade A p (A.P x) = grade A (p+1) x := by
  have h := gradeSum A 1 p x
  rw [Nat.add_comm 1] at h
  exact h

theorem gradeD (p : ℕ) (x : M) : grade A p (A.d x) = KSDg.neg p • A.d (grade A p x) := by
  induction p with
  | zero => simp [gradeZero,KSDg.neg]
  | succ p h =>
    rw [gradeSucc,h,map_zsmul,A.odd,KSDg.next,neg_smul,smul_neg,gradeSucc]

end
end KSCap