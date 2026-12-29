module

public import LogRank.ResilientRate

/-! Maximum depth survives arbitrary restrictions of sufficient lengths and any Boolean replacement whose difference has rank at most r/16. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Resilient

open Finset Matrix LogRankConjecture Evasive
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {s u v g N : ℕ} {F : Fin m → Fin m → Bool}
variable [Fintype X] [Fintype Y] {l : X ↪ Fin m} {e : Y ↪ Fin m} {G : X → Y → Bool}

theorem full (h : Both F r 8) (hr : (commMatrix F).rank = r)
    (hr' : 2 ≤ r) (hd : Error F l e G d) (he : 16*d ≤ r)
    (hx : r ≤ Fintype.card X) (hy : r ≤ Fintype.card Y)
    (nx : 2^n ≤ Fintype.card X) (ny : 2^n ≤ Fintype.card Y) :
    n < detCommComplexity G := by
  have hq := rate h hr hr' (by decide) hd (by omega) hx hy
  apply lt_of_not_ge
  intro hl
  have ht := Nat.pow_le_pow_right (by decide : 0 < 2) hl
  omega

theorem maximum (h : Both F r 8) (hr : (commMatrix F).rank = r)
    (hr' : 2 ≤ r) (hd : Error F l e G d) (he : 16*d ≤ r)
    (hx : r ≤ Fintype.card X) (hy : r ≤ Fintype.card Y)
    (hn : min (Fintype.card X) (Fintype.card Y) = 2^n) :
    detCommComplexity G = n+1 := by
  refine le_antisymm ?_ (full h hr hr' hd he hx hy (by omega) (by omega))
  rcases le_total (Fintype.card X) (Fintype.card Y) with hh|hh
  · exact (computes_row_count G ((Fintype.card_range_le G).trans (by omega))).cost_le
  exact (computes_column_count G ((Fintype.card_range_le (Function.swap G)).trans
    (by omega))).cost_le

omit [Fintype X] [Fintype Y] in
theorem unchanged (F : Fin m → Fin m → Bool) (l : X ↪ Fin m) (e : Y ↪ Fin m) :
    Error F l e (fun x y => F (l x) (e y)) 0 := by
  change ((commMatrix F).submatrix l e - (commMatrix F).submatrix l e).rank ≤ 0
  simp

end LogRank.Resilient
