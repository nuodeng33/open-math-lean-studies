import RowParityOrder

namespace RowParity

open Finset
open scoped Classical

theorem log_ninety : Nat.log 2 90 = 6 :=
  (Nat.log_eq_iff (Or.inl (by decide))).mpr (by decide)

theorem test_ninety {ι κ B : Type*} (f : ι → κ → B) (u : Finset ι) (s : Finset κ)
    (hn : u.card = 90) :
    Paired f u s ↔ ∀ t ⊆ s, t.card ≤ 6 → Paired f u t := by
  rw [pair_test,hn,log_ninety]

theorem ninety :
    ∃ (ι : Type) (_inst : Fintype ι) (f : ι → Fin 6 → Bool),
      Fintype.card ι = 90 ∧ Critical f univ univ ∧
      ∀ s, Paired f univ s ↔ s.card < 6 := by
  have h := sharp_log (n := 90) (by decide) (by decide)
  rwa [log_ninety] at h

end RowParity
