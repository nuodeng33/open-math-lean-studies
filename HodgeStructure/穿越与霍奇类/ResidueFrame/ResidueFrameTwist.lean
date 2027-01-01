import ResidueFrameOrbit
import Mathlib.Algebra.Module.BigOperators

namespace ResidueFrame

variable {k a : ℕ} {K R : Type*} [Field K] [Ring R] [Algebra K R]

def twist (c : Fin k → K) (B : R) := block (fun i => c i • B)

theorem scale_pow (c : Fin k → K) (B : R) (n : ℕ) (i j : Fin k) :
    (twist c B ^ n) i j = (block c ^ n) i j • B^(n+j.val-i.val) := by
  unfold twist
  induction n generalizing i with
  | zero =>
    by_cases h : i=j
    · subst j; simp
    · simp [h]
  | succ n ih =>
    rw [pow_succ',pow_succ' (block c),block_left,block_left,add_smul,Finset.sum_smul]
    congr 1
    · rw [ih,smul_mul_assoc,mul_smul_comm,← smul_assoc,smul_eq_mul]
      by_cases h : i.val≤j.val+n
      · rw [← pow_succ',show n+j.val-i.val+1=n.succ+j.val-i.val by omega]
      · rw [high_zero c n i j (by omega)]
        simp
    · apply Finset.sum_congr rfl
      intro l _
      split
      · rw [ih,show n+j.val-l.val=n.succ+j.val-i.val by omega]
      · exact (zero_smul _ _).symm

theorem twist_nil {c : Fin k → K} (hc : Function.Injective c) (hp : ∀ i, c i ^ a=1)
    {B : R} (hb : B^a=0) : twist c B ^ a=0 := by
  ext i j
  rw [scale_pow,Matrix.zero_apply]
  by_cases h : i=j
  · subst j
    rw [Nat.add_sub_cancel,hb,smul_zero]
  · rw [orbit_off hc hp h,zero_smul]

end ResidueFrame
