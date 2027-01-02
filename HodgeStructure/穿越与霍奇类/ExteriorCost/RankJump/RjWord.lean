import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi

noncomputable section
namespace RankJump

abbrev Word (ι : Type) := Lex (ι → ℕ)

variable {ι : Type} [LinearOrder ι] [Fintype ι]

def wt (x : Word ι) : ℕ := ∑ i, ofLex x i

def ray (i : ι) (n : ℕ) : Word ι := toLex (fun j => if j = i then n else 0)

omit [LinearOrder ι] [Fintype ι] in
theorem put (x y : Word ι) (i : ι) :
    ofLex (x+y) i = ofLex x i + ofLex y i := rfl

theorem ray_wt (i : ι) (n : ℕ) : wt (ray i n) = n := by
  unfold wt
  rw [Finset.sum_eq_single i]
  · simp [ray]
  · intro j _ g
    simp [ray,g]
  · simp

omit [LinearOrder ι] in
theorem add_wt (x y : Word ι) : wt (x + y) = wt x + wt y := by
  simp only [wt,put,Finset.sum_add_distrib]

omit [Fintype ι] in
theorem ray_add (i : ι) (a b : ℕ) : ray i a + ray i b = ray i (a+b) := by
  apply ofLex.injective
  funext j
  rw [put]
  by_cases h : j = i <;> simp [ray,h]

omit [LinearOrder ι] [Fintype ι] in
theorem take_rest (x w : Word ι) (h : ∀ i, ofLex w i ≤ ofLex x i) :
    ∃ y, x = y + w := by
  refine ⟨toLex (fun i => ofLex x i - ofLex w i), ?_⟩
  apply ofLex.injective
  funext i
  rw [put]
  exact (Nat.sub_add_cancel (h i)).symm

theorem split_wt (x : Word ι) (k l : ℕ) (h : wt x = k+l) :
    ∃ a b, x = a+b ∧ wt a = k ∧ wt b = l := by
  induction k generalizing x with
  | zero =>
    exact ⟨0,x,(zero_add x).symm,by change (∑ _ : ι, (0 : ℕ)) = 0; simp,by omega⟩
  | succ k ih =>
    have hx : ∑ i, ofLex x i ≠ 0 := show wt x ≠ 0 by omega
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨y,e⟩ := take_rest x (ray i 1) (by
      intro j
      by_cases g : j = i
      · subst j
        simpa [ray] using Nat.one_le_of_lt (Nat.pos_of_ne_zero hi)
      · simp [ray,g])
    rw [e,add_wt,ray_wt] at h
    obtain ⟨a,b,g,r,u⟩ := ih y (by omega)
    refine ⟨a + ray i 1,b,?_,?_,u⟩
    · rw [e,g,add_right_comm]
    · rw [add_wt,ray_wt,r]

end RankJump
