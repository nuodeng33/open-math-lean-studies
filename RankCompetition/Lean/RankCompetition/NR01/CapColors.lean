module

public import RankCompetition.NR01.CapStamp

/-!
Ten incidence words let the checker count common labels at all possible positions in one operation. Their bits are compared to the list of actual cell names.
-/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.Ten.Verify

def paint (d k : ℕ) := (d >>> (128*k)) % 2^128

def painted (ns : List ℕ) (d : ℕ) : Bool :=
  (List.range 10).all fun k =>
    (paint d k) == marked ns (fun x => x.testBit k)

def pigment (n d u k : ℕ) :=
  let m := (1 <<< n) - 1
  minus m (tally m k ((keys u).map (paint d)))

def colorStamp (n d m : ℕ) (get : ℕ → ℕ) (q : ℕ) : Stamp :=
  let u := q % 1024
  let v := q >>> 10
  if v == 0 then
    ⟨pigment n d u 4,pigment n d u 5,weight m get u 4⟩
  else
    let a := pigment n d u 4 &&& pigment n d v 4
    ⟨a,a,meets m get u v⟩

def colorAll (n d m : ℕ) (get : ℕ → ℕ) (entries : List (ℕ × Stamp)) : Bool :=
  entries.all fun e =>
    let u := colorStamp n d m get e.1
    (u.first == e.2.first) && (u.second == e.2.second) && (u.bits == e.2.bits)

end RankCompetition.NR01.Odd.Ten.Verify
