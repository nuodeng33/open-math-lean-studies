import SlotDegree
import Mathlib.Tactic.Ring

open Finset Polynomial Matrix
namespace Slot
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The two occupied odd slots have complementary factorial weights. -/
theorem factorialRatio {n j : ℕ} (hj : j ≤ n) {a b : ℚ}
    (e : b * ((j.factorial : ℚ) * (n-j).factorial) = a * n.factorial) :
    b = a * (n.choose j : ℚ) := by
  have hc := Nat.choose_mul_factorial_mul_factorial hj
  have h : ((n.choose j : ℚ) * j.factorial * (n-j).factorial) = n.factorial := by
    exact_mod_cast hc
  have hp : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  have hq : ((n-j).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (n-j)).ne'
  apply mul_right_cancel₀ (mul_ne_zero hp hq)
  rw [e,←h]
  ring

theorem interior {n j : ℕ} (hj : 0 < j) (hn : j < n) : 1 < n.choose j := by
  cases n with
  | zero => omega
  | succ k =>
    cases j with
    | zero => omega
    | succ l =>
      rw [Nat.choose_succ_succ]
      have h := Nat.choose_pos (by omega : l.succ ≤ k)
      have h' := Nat.choose_pos (by omega : l ≤ k)
      omega

theorem oddValue {n j : ℕ} (hj : 0 < j) (hn : j < n) {a b : ℚ}
    (ha : a ≠ 0)
    (e : b * ((j.factorial : ℚ) * (n-j).factorial) = -a * n.factorial) :
    a+b ≠ 0 := by
  rw [factorialRatio hn.le e,neg_mul,←sub_eq_add_neg]
  intro bad
  have eq := sub_eq_zero.mp bad
  have he : (n.choose j : ℚ) = 1 := mul_left_cancel₀ ha (by simpa using eq.symm)
  have hne : 1 < (n.choose j : ℚ) := by exact_mod_cast interior hj hn
  exact hne.ne' he

/-- The leading part on the exceptional odd rows is the sum of a
same-slot term and a two-slot term. Outside these rows only the former remains. -/
def Odd (q n j : ℕ) (M : Matrix I I ℚ[X]) : Prop :=
   0 < j ∧ j < n-1 ∧
   (∀ i k, (M i k).natDegree ≤ q+1) ∧
   (∀ i k, i ≠ k → (M i k).natDegree < q+1) ∧
   ∃ a : ℚ, a ≠ 0 ∧ ∀ i,
      (M i i).coeff (q+1) = a ∨ ∃ b : ℚ,
      (M i i).coeff (q+1) = a+b ∧
      b*((j.factorial : ℚ) * (n-1-j).factorial) = -a * (n-1).factorial

def peak (q : ℕ) (e i : I) : ℕ := if i=e then q+2 else q+1

/-- In even degree exactly one row can have degree q+2. The other
coefficient of degree q+1 outside the diagonal can occur in column e. -/
def Even (q n j : ℕ) (M : Matrix I I ℚ[X]) : Prop :=
   j ≤ n ∧ ∃ e : I,
     (∀ i k, (M i k).natDegree ≤ peak q e i) ∧
     (∀ i k, i ≠ k → k ≠ e → (M i k).natDegree < peak q e i) ∧
     ∃ a : ℚ, a ≠ 0 ∧ (∀ i, i ≠ e → (M i i).coeff (q+1) = a) ∧
      (M e e).coeff (q+2) * ((j.factorial : ℚ) * (n-j).factorial) =
        a * n.factorial

omit [Fintype I] [DecidableEq I] in
theorem oddTip {q n j : ℕ} {M : Matrix I I ℚ[X]} (O : Odd q n j M) :
    ∀ i, (M i i).coeff (q+1) ≠ 0 := by
  obtain ⟨hj,hn,_,_,a,ha,h⟩ := O
  intro i
  rcases h i with eq|⟨b,eq,hb⟩
  · exact eq ▸ ha
  rw [eq]
  exact oddValue hj hn ha hb

omit [Fintype I] in
theorem assign {q n : ℕ} {M : Matrix I I ℚ[X]}
    (H : ∃ j, Even q n j M ∨ Odd q n j M) :
    ∃ h : I → ℕ, Board M h ∧ ∀ i, h i ≤ q+2 := by
  obtain ⟨j,H⟩ := H
  rcases H with E|O
  · obtain ⟨hj,e,hcap,hoff,a,ha,hm,he⟩ := E
    refine ⟨peak q e,⟨hcap,?_,?_⟩,fun i => by unfold peak;split <;> omega⟩
    · intro i
      by_cases hh : i=e
      · subst i
        rw [peak,ite_eq_left_iff.mpr (fun ne => False.elim (ne rfl)),factorialRatio hj he]
        exact mul_ne_zero ha (by exact_mod_cast (Nat.choose_pos hj).ne')
      simpa only [peak, hh, ↓reduceIte, hm i hh] using ha
    intro i k hik
    by_cases hke : k=e
    · exact .inr (fun t hti => hoff _ _ hti (by exact hik ∘ (·.trans hke.symm)))
    exact .inl (hoff i k hik hke)
  exact ⟨fun _ => q+1,
    ⟨O.2.2.1,oddTip O,fun i k hik => .inl (O.2.2.2.1 i k hik)⟩,
    fun _ => Nat.le_succ _⟩

end Slot
