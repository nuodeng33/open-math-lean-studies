module

public import RankCompetition.NR01.CapBand

/-!
Separate checking the cuts that activate a geometric test from combining the exclusion rectangles. The three masks for each test are compared in full.
-/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.Ten.Verify

structure Stamp where
  first : ℕ
  second : ℕ
  bits : ℕ

def stamp (names : List ℕ) (m : ℕ) (get : ℕ → ℕ) (q : ℕ) : Stamp :=
  let u := q % 1024
  let v := q >>> 10
  if v == 0 then
    ⟨distant names u,exterior names u,weight m get u 4⟩
  else
    let d := distant names u &&& distant names v
    ⟨d,d,meets m get u v⟩

def Stamp.events (e : Stamp) :=
  let h := makeEvent e.first e.second e.bits
  if e.first == e.second then [h]
  else [h, makeEvent e.second e.first e.bits]

def agrees (ns : List ℕ) (m : ℕ) (get : ℕ → ℕ) (q : ℕ) (s : Stamp) : Bool :=
  let u := stamp ns m get q
  (u.first == s.first) && (u.second == s.second) && (u.bits == s.bits)

def agreeAll (ns : List ℕ) (m : ℕ) (get : ℕ → ℕ) (entries : List (ℕ × Stamp)) : Bool :=
  entries.all fun t => agrees ns m get t.1 t.2

def events (entries : List (ℕ × Stamp)) : List Event :=
  entries.flatMap (fun s => s.2.events)

end RankCompetition.NR01.Odd.Ten.Verify
