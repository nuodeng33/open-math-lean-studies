module

public import RankCompetition.NR01.GaleTenLPStages
public import RankCompetition.NR01.GaleTenCellTest
public import RankCompetition.NR01.GaleTenListed39

/-!
# Obstruction rectangles for the cuts left by the integer bound
-/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.Ten.Verify.Triples

open Forty.Check (cells)

def rail42 := 4398046511103

def slant (x : ℕ) :=
  ((x % (2^42)) * repeatOne 43 42) &&& repeatOne 44 42

def box (a b : ℕ) := (a % (2^44)) * slant b

def avoid (i : ℕ) :=
  let x := minus rail42 (1 <<< i)
  minus (box x x) (repeatOne 45 42)

def lookup (G x : ℕ) : ℕ := if G.testBit x then 1 else 0

def directHit (G e : ℕ) :=
  (fires 1 (lookup G) (e%1024) (e >>> 10)).testBit 0

def points (e x : ℕ) :=
  price (e%1024) (e >>> 10) x ((keys (e >>> 10)).length == 4)

def required (e : ℕ) := if (keys (e >>> 10)).length == 4 then 2 else 1

structure Gate where
  far : ℕ
  outside : ℕ
  strong : ℕ
  weak : ℕ

def gate (ns : List ℕ) (e : ℕ) : Gate :=
  let a := marked ns (fun x => points e x == 0)
  let b := marked ns (fun x => decide (points e x < required e))
  let r := box a b ||| box b a
  ⟨a,b,r,box a a⟩

def shade (g : Gate) (i : ℕ) :=
  if g.far.testBit i then g.strong else if g.outside.testBit i then g.weak else 0

def nameAt (ns : List ℕ) (i : ℕ) := ns[i]?.getD 0

def ticket (p w : ℕ) (ns : List ℕ) (z : ℕ) : ℕ :=
  let a := z % 64
  let b := (z >>> 6) % 64
  let c := z >>> 12
  if ThirtyNine.Listed p w (nameAt ns a) (nameAt ns b) (nameAt ns c)
  then (1 <<< a) ||| (1 <<< b) ||| (1 <<< c)
  else 0

def known (ns : List ℕ) (p w x i : ℕ) :=
  let r := ticket p w ns x
  if r.testBit i then box r r else 0

structure Trial where
  pos : ℕ
  ns : List ℕ
  initial : ℕ
  rest : List ℕ
  certified : List ℕ

def grid (p w : ℕ) (r : Trial) : Bool :=
  let g := cells p w
  let es := r.initial :: r.rest
  let ns := r.ns
  let gs := es.map (gate ns)
  let rows := (List.range 42).filter fun i => !(gate ns r.initial).far.testBit i
  decide (ns.length ≤ 42) && (g &&& packedNames ns) == g &&
    es.all (directHit g) &&
    rows.all fun i =>
      let bad := anyBit gs (fun c => shade c i) |||
        anyBit r.certified (fun id => known ns p w id i)
      (bad &&& avoid i) == avoid i

def remainder (p : ℕ) (b : Batch) (xs : List Trial) : Bool :=
  anyBit xs (fun t => 1 <<< (32*t.pos)) == b.2 &&
    xs.all (fun t => grid p (cutAt (sheet b.1) t.pos) t)

def Cleaned (p : ℕ) (b : Batch) : Prop := ∃ xs, remainder p b xs

def Completed (p : ℕ) : Prop :=
  ∃ bs : List Batch, Prepared p bs ∧ ∀ b ∈ bs, Cleaned p b

theorem cleaned_cons {p : ℕ} {b : Batch} {bs : List Batch} (h : Cleaned p b)
    (hs : ∀ v ∈ bs, Cleaned p v) : ∀ v ∈ b :: bs, Cleaned p v := by
  intro v hv
  exact (List.mem_cons.mp hv).elim (fun he => he.symm ▸ h) (hs v)

theorem cleaned_nil (p : ℕ) : ∀ v ∈ ([] : List Batch), Cleaned p v := by simp

end RankCompetition.NR01.Odd.Ten.Verify.Triples
