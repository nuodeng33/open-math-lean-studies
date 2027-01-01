module

public import LogRank.SlalomLift

/-! The amplified detector has exactly the original independent measurements. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slalom

open Finset Matrix Jet Moment Compression
open scoped Classical

open Match (shuffle av)
variable {H L Z : Type} [Fintype H] [Fintype L] [Fintype Z] {k : ℕ}
    {v z : H → ℝ} {Q : Matrix Z (H × L) ℝ}

omit [Fintype H] in
theorem mono_shuffle (v : H → ℝ) (k : ℕ) : shuffle (mono v k) = mono v k := by
  apply Match.shuffle_invariant
  intro x σ
  exact Equiv.prod_comp σ (fun j => v (x j))

omit [Fintype Z] in
theorem lift_apply (Q : Matrix Z (H × L) ℝ) (k : ℕ) (v : H → ℝ) (w : L → ℝ) :
    lift Q k *ᵥ pair (mono v (k+1)) w = pair (mono v k) (Q *ᵥ pair v w) := by
  funext ⟨x,j⟩
  let F (l : L) (z : Word H (k+1)) := if Match.tail z = x then Q j (z 0,l) else 0
  have he (l : L) : shuffle (F l) ⬝ᵥ mono v (k+1) =
      ∑ i, Q j (i,l) * (v i * mono v k x) := by
    rw [Match.shuffle_pair, mono_shuffle, dotProduct, Match.sum_cons]
    simp [mono_cons, F, ite_mul]
  rw [mulVec, dotProduct, Fintype.sum_prod_type_right]
  change (∑ l, ∑ z, shuffle (F l) z * (mono v (k+1) z * w l)) =
    mono v k x * (Q *ᵥ pair v w) j
  simp_rw [← mul_assoc, ← sum_mul]
  change (∑ l, (shuffle (F l) ⬝ᵥ mono v (k+1)) * w l) = _
  simp_rw [he]
  rw [mulVec, dotProduct, Fintype.sum_prod_type_right]
  simp only [Finset.mul_sum,Finset.sum_mul,pair]
  exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => by ring

theorem lift_test (hv : en v = 1) (Q : Matrix Z (H × L) ℝ) (k : ℕ) (w : L → ℝ) :
    test (lift Q k) (tens (mono v (k+1)) w) = test Q (tens v w) := by
  change en (lift Q k *ᵥ pair (mono v (k+1)) w) = en (Q *ᵥ pair v w)
  rw [lift_apply, en_pair, en_mono, hv, one_pow,one_mul]

def amplify (B : Matrix H L ℝ) (v : H → ℝ) (k : ℕ) :
    Matrix (Word H (k+1)) L ℝ :=
  Matrix.of fun x l => shuffle (position v (B.col l) 0) x

omit [Fintype L] in
theorem amplify_lift {B : Matrix H L ℝ} {c : Z → ℝ} (h : flat B = Qᵀ *ᵥ c)
    (v : H → ℝ) (k : ℕ) :
    flat (amplify B v k) = (lift Q k)ᵀ *ᵥ pair (mono v k) c := by
  funext ⟨x,l⟩
  rw [lift_transpose]
  change shuffle (position v (B.col l) 0) x = _
  apply congrArg (fun F => shuffle F x)
  funext a
  rw [position_zero]
  have hh : B (a 0) l = ∑ j, Q j (a 0,l) * c j := congrFun h (a 0,l)
  simp only [slice, Matrix.col_apply, hh, Finset.sum_mul,pair]
  exact sum_congr rfl fun j _ => by ring

end LogRank.Slalom
