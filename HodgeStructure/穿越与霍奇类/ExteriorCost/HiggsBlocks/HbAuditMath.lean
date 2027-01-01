import HbEnds

namespace HiggsBlocks

theorem one_index (j : Fin 12) :
    (pNeg j.val = 0 ∨ amount 3 j.val = 0) ∧
    (pPos j.val = 0 ∨ amount 2 j.val = 0) := by
  fin_cases j <;> decide

theorem simple_rows (j : Fin 12) (x y : ℕ) :
    -1 ≤ per j.val x + pyr j.val y ∧ per j.val x + pyr j.val y ≤ 1 := by
  have h := one_index j
  unfold per pyr exponents
  split_ifs <;> omega

theorem corner (inf : Bool) :
    (∀ j : Fin 12, ∀ x y, -1 ≤ per j.val x + pyr j.val y ∧
                                  per j.val x + pyr j.val y ≤ 1) ∧
    (profile inf = data inf) ∧
    (∀ c : Fin 6, ∀ m b, ¬ Levels (profile inf) inf c m b) :=
  ⟨simple_rows,formula inf,no_levels inf⟩

end HiggsBlocks
