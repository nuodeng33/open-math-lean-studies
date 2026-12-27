module

public import RankCompetition.NR01.CapProtocol

/-!
Only combine masks selected by the first coordinate. Inactive checks and isolated entries at other positions require no extra large integer.
-/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.Ten.Verify

def reduceRow (es : List Event) (i : ℕ) : ℕ :=
  es.foldr (fun e z => if e.onFirst.testBit i then e.grid ||| z else z) 0

theorem reduceRow_eq (es : List Event) (i : ℕ) : reduceRow es i = testRow es i := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    unfold reduceRow testRow anyBit at *
    simp only [List.foldr_cons,ih]
    split <;> simp

def compactRows (ns : List ℕ) (get : ℕ → ℕ) (es : List Event) (lo n : ℕ) : Bool :=
  (List.range' lo n).all fun i =>
    let req := needed ns get i
    (reduceRow es i &&& req) == req

theorem from_compact {p i n : ℕ} {bs : List Chunk} {ns : List ℕ} {r : Records} {z : Tickets}
    (h : compactRows ns (see p bs) (events r ++ z.map exceptOne) i n) :
    doScan p bs ns r z i n := by
  simpa only [compactRows,reduceRow_eq,doScan,scanRows] using h

end RankCompetition.NR01.Odd.Ten.Verify
