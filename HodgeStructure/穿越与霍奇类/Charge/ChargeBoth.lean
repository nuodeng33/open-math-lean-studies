import ChargeWords
import CubeRelations

namespace Charge
variable {A Y : Type*} [AddCommGroup A] [AddCommGroup Y]

def row (D : Law A Y) (e : A × A) :=
  D.pair e.1 e.2 + D.pair (e.1+e.2) (-(e.1+e.2))

def marks (e : A × A) : List A := [e.1,e.2,-(e.1+e.2)]

theorem read_rows (D : Law A Y) (R : List (A × A)) :
    put D (R.map (row D)).sum = read D (R.map marks).flatten := by
  induction R with
  | nil => simp [read]
  | cons e R ih =>
    rw [List.map_cons, List.sum_cons, map_add, ih, List.map_cons,
      List.flatten_cons, read_append, row, encode]
    simp [read, marks, add_assoc]

theorem shared (D : Law A Y) (R S : List (A × A))
    (h : (R.map marks).flatten.Perm (S.map marks).flatten) :
    (R.map (row D)).sum = (S.map (row D)).sum := by
  apply faithful D
  rw [read_rows, read_rows]
  exact (h.map (token D)).sum_eq

variable (J : Triangle A Y)

theorem plain (e : A × A) : row (law J) e = J.v e.1 e.2 := by
  change J.v _ _ + J.v _ _ = _
  rw [opposite, add_zero]

theorem jacobi_same (R S : List (A × A))
    (h : (R.map marks).flatten.Perm (S.map marks).flatten) :
    (R.map (fun e => J.v e.1 e.2)).sum = (S.map (fun e => J.v e.1 e.2)).sum := by
  rw [← show row (law J) = fun e => J.v e.1 e.2 from funext (plain J)]
  exact shared _ _ _ h

theorem jacobi_zero (R : List (A × A)) (p : List A)
    (h : (R.map marks).flatten.Perm (p ++ p.map Neg.neg)) :
    (R.map (fun e => J.v e.1 e.2)).sum = 0 := by
  apply faithful (law J)
  rw [← show row (law J) = fun e => J.v e.1 e.2 from funext (plain J),
    read_rows, map_zero]
  exact balanced J _ p h

variable (T : CubeRelations.Table A Y)

def cubeLaw : Law A Y := ⟨T.delta,T.rightZero,T.swap,T.cocycle⟩

include T in
theorem cube_neg (a : A) : -a = a := by
  exact neg_eq_of_add_eq_zero_left (T.twice a)

theorem cube_row (e : A × A) :
    row (cubeLaw T) e = T.pair e.1 e.2 - T.pair 0 0 := by
  change T.delta e.1 e.2 + T.delta _ _ = _
  rw [cube_neg T, CubeRelations.Table.delta, CubeRelations.Table.delta,
    T.diag, T.twice]
  abel

theorem cube_same (R S : List (A × A))
    (h : (R.map marks).flatten.Perm (S.map marks).flatten) :
    (R.map (fun e => T.pair e.1 e.2 - T.pair 0 0)).sum =
    (S.map (fun e => T.pair e.1 e.2 - T.pair 0 0)).sum := by
  rw [← show row (cubeLaw T) = fun e => T.pair e.1 e.2 - T.pair 0 0 from
        funext (cube_row T)]
  exact shared _ _ _ h

end Charge
