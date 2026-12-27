module

public import LogRank.WeightSupply

/-!
Reserve space for each prescribed marginal. Keeping a small
fraction in reserve leaves enough choices on each side for the
next distribution, regardless of all earlier choices.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Coupling

open LogRank.Positive Finset
variable {X Y : Type} [Fintype X] [Fintype Y] {p r : X → ℝ} {q : Y → ℝ}
    {w : X → Y → ℝ} {B J : ℕ}

structure Prior (p : X → ℝ) (B : ℕ) : Prop where
  pos : ∀ x, 0 ≤ p x
  one : ∑ x, p x = 1
  bound : ∀ x, (Fintype.card X:ℝ)*p x ≤ B

def row (w : X → Y → ℝ) (x : X) := ∑ y, w x y
def col (w : X → Y → ℝ) (y : Y) := ∑ x, w x y

theorem mass_row (w : X → Y → ℝ) : ∑ x, row w x = mass w := rfl

theorem mass_col (w : X → Y → ℝ) : ∑ y, col w y = mass w := by
  unfold col mass box
  rw [sum_comm]

omit [Fintype Y] in
theorem available (hp : Prior p B) (hr : ∀ x, 0 ≤ r x) (hj : 0 < J)
    (hm : (∑ x, r x) + 2*(J:ℝ) ≤ (B:ℝ)*J) :
    ∃ A : Finset X, Fintype.card X ≤ B^2*A.card ∧
      ∀ x ∈ A, (J:ℝ) ≤ (Fintype.card X:ℝ) * ((B:ℝ)*J*p x - r x) := by
  classical
  let n : ℝ := Fintype.card X
  let d (x : X) : ℝ := n * ((B:ℝ)*J*p x - r x)
  let A := univ.filter (fun x => (J:ℝ) ≤ d x)
  have hh (x : X) : d x ≤ (J:ℝ) + (if x ∈ A then (B:ℝ)*J*B else 0) := by
    split
    · unfold d
      rw [mul_sub,mul_left_comm]
      have hx := mul_le_mul_of_nonneg_left (hp.bound x) (show 0 ≤ (B:ℝ)*J by positivity)
      have hy : 0 ≤ n*r x := mul_nonneg (by unfold n; positivity) (hr x)
      change (B:ℝ)*J*(n*p x) ≤ _ at hx
      linarith
    · rename_i hx
      simp only [A,mem_filter,mem_univ,true_and,not_le] at hx
      exact hx.le.trans (le_add_of_nonneg_right le_rfl)
  have hu := sum_le_sum (s := univ) (fun x _ => hh x)
  rw [sum_add_distrib,← sum_filter] at hu
  rw [show univ.filter (fun x => x ∈ A) = A by ext x; simp] at hu
  simp only [sum_const,nsmul_eq_mul,card_univ] at hu
  have hd : ∑ x, d x = n * ((B:ℝ)*J - ∑ x, r x) := by
    unfold d
    rw [← mul_sum,sum_sub_distrib,← mul_sum,hp.one,mul_one]
  rw [hd] at hu
  have hl := mul_le_mul_of_nonneg_left hm (show 0 ≤ n by unfold n; positivity)
  change n * _ ≤ n * (J:ℝ) + _ at hu
  have hb : n ≤ (B:ℝ)^2 * A.card := by
    apply le_of_mul_le_mul_right _ (show 0 < (J:ℝ) by positivity)
    linarith
  refine ⟨A,?_,fun x hx => (mem_filter.mp hx).2⟩
  unfold n at hb
  exact_mod_cast hb

omit [Fintype Y] in
theorem compare_prior {x : X} (hr : 0 ≤ r x) (hj : 0 < J)
    (ha : (J:ℝ) ≤ (Fintype.card X:ℝ) * ((B:ℝ)*J*p x-r x)) :
    1 ≤ (B:ℝ)*Fintype.card X*p x := by
  apply le_of_mul_le_mul_right _ (show 0 < (J:ℝ) by positivity)
  rw [one_mul]
  apply ha.trans
  rw [mul_sub]
  exact (sub_le_self _ (mul_nonneg (by positivity) hr)).trans_eq (by ring)

end LogRank.Coupling
