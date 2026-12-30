import HurwitzSum
namespace Hurwitz

theorem even_sum (xs : List Entry) (h : valid xs)
    (free : ∀ a ∈ xs, loss a = 0) : gap xs % 2 = 0 := by
  induction xs with
  | nil => simp [gap]
  | cons a l ih =>
    have top := lossless (h a (by simp)) (free a (by simp))
    have bot := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      (fun x hx => free x (List.mem_cons_of_mem _ hx))
    change (a.bias + gap l) % 2 = 0
    omega

theorem penalty (xs : List Entry) (h : valid xs) :
    gap xs % 2 ≤ defect xs := by
  have e := bound xs h
  by_cases hz : defect xs = 0
  · rw [even_sum xs h (all_zero xs h hz),hz]
    omega
  · omega

theorem neutral (xs : List Entry) (h : valid xs)
    (free : ∀ a ∈ xs, loss a = 0) :
    0 ≤ gap xs ∧ (gap xs = 0 → ∀ a ∈ xs, a.bias = 0) := by
  induction xs with
  | nil => simp [gap]
  | cons a l ih =>
    have top := (local_zero (h a (by simp)) (free a (by simp))).1
    have bot := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      (fun x hx => free x (List.mem_cons_of_mem _ hx))
    change 0 ≤ a.bias + gap l ∧ (a.bias + gap l = 0 → _)
    refine ⟨by omega,?_⟩
    intro hg x hx
    rcases List.mem_cons.mp hx with rfl | t
    · omega
    · exact bot.2 (by omega) x t

end Hurwitz
