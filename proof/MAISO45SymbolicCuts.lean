module

public import MAISPolynomialBranches
public import Mathlib.Data.List.Sort

@[expose] public section

/-! # Sorting symbolic vertical cut abscissae by polynomial signs -/

open MAIS.PolynomialBranches SignType

namespace MAIS.O45SymbolicCuts

noncomputable section

def insertCut {ι : Type*} (z : Expr ι) : List (Expr ι) → SignTree ι (List (Expr ι))
  | [] => .leaf [z]
  | a :: xs => (z - a).signTree.bind fun s =>
    if s = -1 then .leaf (z :: a :: xs)
    else if s = 0 then .leaf (a :: xs)
    else (insertCut z xs).bind fun inserted => .leaf (a :: inserted)

private def realInsert (z : ℝ) : List ℝ → List ℝ
  | [] => [z]
  | a :: xs => if z < a then z :: a :: xs else if z = a then a :: xs else a :: realInsert z xs

private theorem eval_insertCut {ι : Type*} (env : ι → ℝ) (z : Expr ι) (xs : List (Expr ι)) :
    ((insertCut z xs).run env).map (Expr.eval env) = realInsert (z.eval env) (xs.map (Expr.eval env)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [insertCut, realInsert, List.map_cons, SignTree.run_bind, Expr.run_signTree,
      Expr.eval_sub, sign_eq_neg_one_iff, sub_neg, sign_eq_zero_iff, sub_eq_zero]
    split_ifs <;> simp [ih]

@[simp] private theorem mem_realInsert (z a : ℝ) (xs : List ℝ) :
    a ∈ realInsert z xs ↔ a = z ∨ a ∈ xs := by
  induction xs with
  | nil => simp [realInsert]
  | cons b xs ih =>
    rw [realInsert]
    split_ifs with h hz
    · exact List.mem_cons
    · simp [hz]
    · simp only [List.mem_cons, ih]
      tauto

private theorem pairwise_realInsert (z : ℝ) {xs : List ℝ} (h : xs.Pairwise (· < ·)) :
    (realInsert z xs).Pairwise (· < ·) := by
  induction xs with
  | nil => simp [realInsert]
  | cons a xs ih =>
    obtain ⟨ha, htail⟩ := List.pairwise_cons.mp h
    rw [realInsert]
    split_ifs with hz he
    · exact List.pairwise_cons.mpr ⟨fun b hb => by
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hz
        · exact hz.trans (ha b hb), h⟩
    · exact h
    · refine List.pairwise_cons.mpr ⟨fun b hb => ?_, ih htail⟩
      rcases (mem_realInsert z b xs).mp hb with rfl | hb
      · exact lt_of_le_of_ne (not_lt.mp hz) (Ne.symm he)
      · exact ha b hb

/-- Sort and deduplicate the interior cuts after specialization. -/
def sortInterior {ι : Type*} : List (Expr ι) → SignTree ι (List (Expr ι))
  | [] => .leaf []
  | a :: xs => (sortInterior xs).bind fun sorted =>
    a.signTree.bind fun lo =>
      (1-a).signTree.bind fun hi =>
        if lo = 1 ∧ hi = 1 then insertCut a sorted else .leaf sorted

theorem sortInterior_correct {ι : Type*} (env : ι → ℝ) (xs : List (Expr ι)) :
    let ys := ((sortInterior xs).run env).map (Expr.eval env)
    ys.Pairwise (· < ·) ∧ ∀ t, t ∈ ys ↔ t ∈ xs.map (Expr.eval env) ∧ 0 < t ∧ t < 1 := by
  induction xs with
  | nil => simp [sortInterior]
  | cons a xs ih =>
    dsimp only at ih ⊢
    simp only [sortInterior, SignTree.run_bind, Expr.run_signTree, Expr.eval_sub, Expr.eval_one,
      sign_eq_one_iff, sub_pos, List.map_cons]
    split_ifs with h
    · rw [eval_insertCut]
      refine ⟨pairwise_realInsert _ ih.1, fun t => ?_⟩
      rw [mem_realInsert, ih.2, List.mem_cons]
      constructor
      · rintro (rfl | ⟨ht, ht0, ht1⟩)
        · exact ⟨Or.inl rfl, h⟩
        · exact ⟨Or.inr ht, ht0, ht1⟩
      · rintro ⟨rfl | ht, h0, h1⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨ht, h0, h1⟩
    · simp only [SignTree.run_leaf]
      refine ⟨ih.1, fun t => ?_⟩
      rw [ih.2, List.mem_cons]
      constructor
      · rintro ⟨ht, h0, h1⟩
        exact ⟨Or.inr ht, h0, h1⟩
      · rintro ⟨rfl | ht, h0, h1⟩
        · exact False.elim (h ⟨h0, h1⟩)
        · exact ⟨ht, h0, h1⟩

end

end MAIS.O45SymbolicCuts

#print axioms MAIS.O45SymbolicCuts.sortInterior_correct
