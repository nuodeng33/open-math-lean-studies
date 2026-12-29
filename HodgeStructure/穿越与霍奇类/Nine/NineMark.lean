import NineSpin

namespace NineTable

/-- The frequency of a real channel in a wedge monomial. The second list
is in Y variables. The Poincare pairing exchanges the two adjacent slots. -/
def useX (a : ℕ) (x : List ℕ) := (x.filter (fun j => j % 4 == a)).length

def useY (a : ℕ) (y : List ℕ) :=
  (y.filter (fun j => (j % 4 ^^^ 1) == a)).length

def respects (x y : List ℕ) : Prop :=
  ∀ a : Fin 4, (useX a x : ℤ) - useY a y = (useX 0 x : ℤ) - useY 0 y

theorem excludes (x y : List ℕ) (e : ℤ) (h : e ≠ 0 → respects x y)
    (h' : ¬ respects x y) : e = 0 := by
  by_contra he
  exact h' (h he)

theorem blocked :
    ¬ respects [8,9] [22,23] ∧ ¬ respects [9,11] [21,23] ∧
    ¬ respects [9,10] [21,22] := by
  unfold respects
  decide

theorem invert : ∀ j, applyAfter halfTest halfTest j = diag (-1) j := by decide +kernel

/-- Four possible contributions to the coordinate (9,21,22,23).
The signs from restoring exterior order are +,-,-,+. -/
def signal (v a b c : ℤ) : ℤ :=
  (halfTest 20).2 * v - (halfTest 8).2 * a - (halfTest 11).2 * b + (halfTest 10).2 * c

theorem nonzeroProbe (v a b c : ℤ)
    (hv : 4 * 2^10 * v = aggregate probe * 4^4)
    (ha : a ≠ 0 → respects [8,9] [22,23])
    (hb : b ≠ 0 → respects [9,11] [21,23])
    (hc : c ≠ 0 → respects [9,10] [21,22]) :
    signal v a b c = 33792 := by
  have ea := excludes _ _ _ ha blocked.1
  have eb := excludes _ _ _ hb blocked.2.1
  have ec := excludes _ _ _ hc blocked.2.2
  have ev : v = -33792 := by rw [unitProbe] at hv; norm_num at hv; omega
  rw [signal,ea,eb,ec,ev,fourMoves.1,fourMoves.2.1,fourMoves.2.2.1,fourMoves.2.2.2]
  norm_num

end NineTable
