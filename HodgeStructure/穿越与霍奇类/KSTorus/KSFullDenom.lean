import KSFullPower
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.Normed.Group.AddCircle

namespace KSTorus
open KSClifford Finset
open scoped Matrix
noncomputable section

variable {N : Type*} [Fintype N] [DecidableEq N]

def Q (Z : Mat ℤ N) : Mat ℚ N := (Int.castRingHom ℚ).mapMatrix Z
def R (A : Mat ℚ N) : Mat ℝ N := (Rat.castHom ℝ).mapMatrix A

theorem qentry (Z : Mat ℤ N) (i j : N) : Q Z i j = (Z i j:ℚ) := rfl
theorem rentry (A : Mat ℚ N) (i j : N) : R A i j = (A i j:ℝ) := rfl

theorem integralClear (A : Mat ℚ N) :
    ∃ r : ℕ, 0 < r ∧ ∃ Z : Mat ℤ N, Q Z = (r:ℚ) • A := by
  let den : N×N → ℕ := fun x => (A x.1 x.2).den
  let r := ∏ t, den t
  have h : 0 < r := prod_pos fun t _ => Rat.den_pos _
  have e (i j : N) : ∃ k : ℤ, (k:ℚ) = r * A i j := by
    obtain ⟨n,hn⟩ : (A i j).den ∣ r := dvd_prod_of_mem den (mem_univ (i,j))
    refine ⟨(n:ℤ)*(A i j).num,?_⟩
    rw [hn]
    push_cast
    rw [mul_comm _ (n:ℚ),mul_assoc,Rat.den_mul_eq_num]
  choose z hz using e
  refine ⟨r,h,Matrix.of z,?_⟩
  ext i j
  exact hz i j

theorem twiceClear {A B : Mat ℚ N} (h : A*B=1) {Z W : Mat ℤ N} {r s : ℕ}
    (hz : Q Z = (r:ℚ) • A) (hw : Q W = (s:ℚ) • B) :
    Z * W = ((r*s:ℕ):ℤ) • (1:Mat ℤ N) := by
  have e : Q (Z*W) = ((r*s:ℕ):ℚ) • (1:Mat ℚ N) := by
    change (Int.castRingHom ℚ).mapMatrix (Z*W) = _
    rw [map_mul]
    change Q Z * Q W = _
    rw [hz,hw,smul_mul_assoc,mul_smul_comm,smul_smul,h,Nat.cast_mul]
  ext i j
  have b := congrArg (fun T : Mat ℚ N => T i j) e
  simp only [qentry,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply] at b
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  split_ifs at * <;> exact_mod_cast b

theorem cleared {A : Mat ℚ N} (h : IsUnit A) :
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ ∃ Z W : Mat ℤ N,
      Q Z = (r:ℚ) • A ∧ Z*W = ((r*s:ℕ):ℤ) • (1:Mat ℤ N) ∧
      W*Z = ((r*s:ℕ):ℤ) • (1:Mat ℤ N) := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨r,hr,Z,hz⟩ := integralClear u.val
  obtain ⟨s,hs,W,hw⟩ := integralClear u.inv
  exact ⟨r,s,hr,hs,Z,W,hz,twiceClear u.val_inv hz hw,by rw [mul_comm r s]; exact twiceClear u.inv_val hw hz⟩

end
end KSTorus
