import KSFullCapFront

namespace KSCap
open KSUnary KSBar Finset
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ)
variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

variable (A : KSBar.Complex M) (B : KSBar.Complex N) (C : KSBar.Complex P)

open KSDg (neg)
variable {p u : ℕ} {F : Word → M →+ N}

def horizontal := boundary.comp (over A.P)

theorem horizontalAt (n : ℕ) (s : Word) (x : M) :
    horizontal A (atom n s x) = boundary (atom n s (A.P x)) := by
  rw [horizontal,AddMonoidHom.comp_apply,overAt]

theorem afterRight (h : order p F) (t : homogeneous A B u F)
    (r : ℕ) (w : Word) (x : M) :
    horizontal B (cap A p F (atom (p+(r+1)) w x)) =
      coefficient p • neg u •
        boundary (atom (r+1) (advance p w) (F w (grade A (p+1) x))) := by
  rw [effect A h,map_zsmul,horizontalAt,t,gradeSucc,map_zsmul,map_zsmul]

theorem beforeRight (h : order p F) (r : ℕ) (w : Word) (x : M) :
    cap A p F (horizontal A (atom (p+(r+1)) w x)) =
      coefficient p •
        (atom r (advance (p+1) w) (delta p F w (grade A (p+1) x)) +
          neg p • boundary (atom (r+1) (advance p w) (F w (grade A (p+1) x)))) := by
  rw [horizontalAt,←Nat.add_assoc,boundarySucc,map_sum,←allFaces h,smul_sum]
  apply sum_congr rfl
  intro i _
  rw [map_zsmul,effect A h,gradeNext,smul_comm]

theorem signed (p u : ℕ) (x y : N) :
    coefficient p • neg u • y -
      neg (u+p) • coefficient p • (x + neg p • y) =
    neg u • coefficient (p+1) • x := by
  have a : neg (u+p)*coefficient p*neg p = coefficient p*neg u := by
    rw [KSDg.sum]
    calc
      _ = (coefficient p * neg u) * (neg p * neg p) := by ring
      _ = _ := by rw [KSDg.square,mul_one]
  have b : neg u*coefficient (p+1) = -(neg (u+p)*coefficient p) := by
    rw [coefficient,KSDg.next,KSDg.sum]
    ring
  rw [smul_smul,smul_smul,smul_add,smul_smul,a,smul_smul,b,neg_smul]
  abel

end
end KSCap