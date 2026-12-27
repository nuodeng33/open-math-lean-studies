module

public import RankCompetition.NR01.CapRaw

/-!
A rectangle whose rows are indexed by possible hidden cells. Each
column represents a separate cut. Zero bits may be used as padding.
-/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.Ten.Verify

def width : ℕ := 8192

def trim (v : ℕ) := v % 2^width

/-- Unit digits separated by a uniform number of bits. -/
def repeatOne (step : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (repeatOne step n <<< step) ||| 1

/-- Spread a short row selector onto the low bits of wide fields.
The first multiplication places copy j one bit earlier per field,
so the mask reads the j-th selector bit on that field. -/
def spread (x : ℕ) :=
  ((x % 2^128) * repeatOne (width-1) 128) &&& repeatOne width 128

def rect (v x : ℕ) := trim v * spread x

/-- A row/column cell mask eliminates one orientation of a pair. -/
structure Event where
  onFirst : ℕ
  grid : ℕ

def makeEvent (i j s : ℕ) : Event := ⟨i,rect s j⟩

def testRow (es : List Event) (i : ℕ) :=
  anyBit es (fun e => if e.onFirst.testBit i then e.grid else 0)

def reachRows (es : List Event) (lo n : ℕ) (domain : ℕ) :=
  (List.range' lo n).all fun i => (testRow es i &&& domain) == domain

end RankCompetition.NR01.Odd.Ten.Verify
