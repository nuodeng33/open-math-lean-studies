import KSFinalDbSix
import Mathlib.Tactic.FinCases

namespace KSFinal
namespace DoubleSource

open HodgeWidth UniversalSource AnySource

namespace Six

def axis (j : Axis) : Row := fun i => if i = j then 2 else 0
def spin : Row := fun _ => 1

theorem axis_row (j : Axis) : axis j ∈ rows := by
  refine ⟨⟨0,fun i => by unfold axis; split <;> decide⟩,?_⟩
  intro a b c d e f pa pb pc pd pe pf _
  unfold Unit at *
  fin_cases j <;> norm_num [query,axis] <;> omega

theorem double : Word rows 6 ((2 : ℕ) • spin) := by
  have g (j : Axis) := single (axis_row j)
  have h := ((((g 0).plus (g 1)).plus (g 2)).plus (g 3)).plus ((g 4).plus (g 5))
  convert h using 1
  funext i
  fin_cases i <;> norm_num [spin,axis]

theorem even_entries {n : ℕ} {x : Row} (w : Word rows n x) (i : Axis) :
    x i % 2 = 0 := by
  induction w with
  | nil => rfl
  | step h _ ih =>
    have := integral h i
    rw [Pi.add_apply]
    omega

theorem width {n : ℕ} {x : Row} (w : Word rows n x) :
    query x 1 1 1 1 1 1 ≤ 2*n := by
  induction w with
  | nil => simp [query]
  | step h _ ih =>
    have u : Unit 1 := .inl rfl
    have k := h.2 _ _ _ _ _ _ u u u u u u rfl
    simp only [query,Pi.add_apply,one_mul] at ih k ⊢
    omega

theorem lower {n k : ℕ} (w : Word rows n (k • spin)) :
    2 ∣ k ∧ 3*k ≤ n := by
  have d := even_entries w 0
  have p := width w
  simp only [query,Pi.smul_apply,nsmul_eq_mul,spin,one_mul,mul_one] at d p
  omega

theorem achieve {k : ℕ} (h : 2 ∣ k) : Word rows (3*k) (k • spin) := by
  obtain ⟨l,rfl⟩ := h
  rw [show 3*(2*l) = l*6 by ring,Nat.mul_comm 2 l,mul_smul]
  exact double.repeat l

theorem spectrum (k : ℕ) :
    (Reach rows (k • spin) ↔ 2 ∣ k) ∧
    (2 ∣ k → Word rows (3*k) (k • spin)) ∧
    (∀ n, Word rows n (k • spin) → 3*k ≤ n) :=
  ⟨⟨fun ⟨_,w⟩ => (lower w).1,fun d => ⟨_,achieve d⟩⟩,achieve,fun _ w => (lower w).2⟩

theorem empty {k : ℕ} (p : 0 < k) : ¬ Reach mixed (k • spin) := by
  have zero {n : ℕ} {x : Row} (w : Word mixed n x) : x = 0 := by
    induction w with
    | nil => rfl
    | step h _ ih => rw [inactive h,ih,zero_add]
  rintro ⟨n,w⟩
  have := congrFun (zero w) 0
  rw [Pi.smul_apply,nsmul_eq_mul,spin,mul_one,Pi.zero_apply] at this
  omega

end Six

end DoubleSource
end KSFinal
