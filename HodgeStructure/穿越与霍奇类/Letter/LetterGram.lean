import LetterRatio

open LogRank LogRank.Jet LogRank.Compression Matrix Finset
open scoped Classical
noncomputable section
namespace LetterCost

variable {X Z : Type} [Fintype X] [Fintype Z] {k d m n : ℕ} {δ a b : ℝ}

omit [Fintype Z] in
theorem trim_zero (z : Z → ℝ) (d : ℕ) : trimEval 0 z = Jet.one Z d := by
  funext w
  by_cases hw : w = Jet.empty Z d
  · subst w
    simp [trimEval,Jet.empty,Jet.one,Jet.eval]
  have h : ¬w.val.length ≤ 0 := fun h' =>
    hw (Subtype.ext (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h')))
  simp [trimEval,h,Jet.one,hw]

omit [Fintype Z] in
theorem trim_top (z : Z → ℝ) (d : ℕ) : trimEval d z = Jet.eval (d := d) z := by
  funext w
  exact ite_eq_left w.property

omit [Fintype Z] in
theorem trim_first (z : Z → ℝ) (i : Z) (w : Key Z d) :
    trimEval (k+1) z (prepend d i w) = z i * trimEval k z w := by
  simp [trimEval,prepend,Jet.eval,mul_ite]

theorem dot_all (x y : Z → ℝ) (hk : k ≤ d) :
    trimEval (d := d) k x ⬝ᵥ trimEval k y = ∑ i ∈ range (k+1), (x ⬝ᵥ y)^i := by
  induction k generalizing d with
  | zero =>
    simp only [trim_zero,one_dot]
    simp [Jet.one]
  | succ k ih =>
    cases d with
    | zero => omega
    | succ d =>
      have h := ih (Nat.le_of_succ_le_succ hk)
      rw [dotProduct, key_sum_succ, sum_range_succ']
      have h₀ (z : Z → ℝ) : trimEval (k+1) z (Jet.empty Z (d+1)) = 1 := by
        simp [trimEval,Jet.empty,Jet.eval]
      rw [h₀,h₀,one_mul,pow_zero,add_comm]
      congr 1
      simp_rw [pow_succ', ← Finset.mul_sum,← h]
      rw [dotProduct,Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dotProduct,Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [trim_first, trim_first]
      ring

def row (d k : ℕ) (v : Z → ℝ) : Key Z d → ℝ := trimEval k v - Jet.one Z d

theorem row_dot (x y : Z → ℝ) (hk : k ≤ d) :
    row d k x ⬝ᵥ row d k y = ∑ i ∈ range k, (x ⬝ᵥ y)^(i+1) := by
  have h₀ (z : Z → ℝ) : trimEval k z (Jet.empty Z d) = 1 := by
    simp [trimEval,Jet.empty,Jet.eval]
  rw [row,row,sub_dotProduct,dotProduct_sub,dot_all _ _ hk, sum_range_succ',
    dotProduct_comm _ (Jet.one _ _),one_dot,one_dot,Pi.sub_apply,h₀,h₀,pow_zero]
  simp [Jet.one]

theorem dot_scaled (x y : Z → ℝ) (a : ℝ) (hk : k ≤ d) :
    row d k (a • x) ⬝ᵥ row d k (a • y) =
    ∑ i ∈ range k, (a^(i+1))^2 * (x ⬝ᵥ y)^(i+1) := by
  rw [row_dot _ _ hk, smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  refine sum_congr rfl fun _ _ => ?_
  simp only [mul_pow]
  ring

def joinRows (z : X → Z → ℝ) (c : X → ℝ) (d k : ℕ) (a : ℝ) :=
  ∑ i, c i • row d k (a • z i)

theorem join_en (z : X → Z → ℝ) (c : X → ℝ) (hk : k ≤ d) (a : ℝ) :
    en (joinRows z c d k a) = total z c a k := by
  unfold en joinRows total layer
  rw [sum_dotProduct]
  conv_rhs => simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := range k) (t := (univ : Finset X))]
  refine sum_congr rfl ?_
  intro i _
  rw [smul_dotProduct, dotProduct_sum,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm (s := range k) (t := (univ : Finset X))]
  apply sum_congr rfl
  intro l _
  rw [dotProduct_smul,smul_eq_mul,dot_scaled _ _ _ hk,Finset.mul_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  ring

end LetterCost
end
