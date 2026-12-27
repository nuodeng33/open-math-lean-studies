module

public import RankCompetition.NR01.CapColors
public import RankCompetition.NR01.GaleTenWideListed
public import RankCompetition.NR01.TransferTenCandidates

/-!
The verifier compares its masks against the input tables. Remaining individual positions must refer to one of the checked angle obstructions.
-/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.Ten.Verify

abbrev Tickets := List ℕ
abbrev Records := List (ℕ × Stamp)

def sample (bs : List Chunk) (t : ℕ) :=
  (((bs[t%32]?.getD (0,0)).2 >>> (32*(t/32))) % 2^32)

def leftOf (q : ℕ) := (q >>> 7) % 128
def rightOf (q : ℕ) := q % 128
def atCut (q : ℕ) := q >>> 14

def ticket (p : ℕ) (bs : List Chunk) (ns : List ℕ) (q : ℕ) : Bool :=
  atCut q < width && Forty.WideListed p (sample bs (atCut q))
    (ns[rightOf q]?.getD 0) (ns[leftOf q]?.getD 0)

def exceptOne (q : ℕ) : Event :=
  ⟨2^(leftOf q),1 <<< (atCut q + rightOf q * width)⟩

def gate (p : ℕ) (bs : List Chunk) (ns : List ℕ) (d : ℕ) :=
  (bs.length ≤ 32) && (full bs < 2^width) && namesFit p ns && painted ns d &&
    (List.range 30).all (fun i => (keys (core p i)).length == 5)

def validate (p : ℕ) (bs : List Chunk) (ns : List ℕ) (d : ℕ) (rows : Records) :=
  colorAll ns.length d (full bs) (see p bs) rows = true

def hold (p : ℕ) (bs : List Chunk) (ns : List ℕ) (ts : Tickets) :=
  ts.all (ticket p bs ns) = true

def doScan (p : ℕ) (bs : List Chunk) (ns : List ℕ)
    (rows : Records) (ts : Tickets) (lo n : ℕ) :=
  scanRows ns (see p bs) (events rows ++ ts.map exceptOne) lo n = true

theorem mergeChecked {p d : ℕ} {bs : List Chunk} {ns : List ℕ} {a b : Records}
    (h₁ : validate p bs ns d a) (h₂ : validate p bs ns d b) : validate p bs ns d (a ++ b) := by
  rw [validate,colorAll,List.all_append,Bool.and_eq_true]
  exact ⟨h₁,h₂⟩

theorem mergeHolds {p : ℕ} {bs : List Chunk} {ns : List ℕ} {a b : Tickets}
    (h₁ : hold p bs ns a) (h₂ : hold p bs ns b) : hold p bs ns (a ++ b) := by
  rw [hold,List.all_append,Bool.and_eq_true]
  exact ⟨h₁,h₂⟩

theorem mergeScan {p i a b : ℕ} {bs : List Chunk} {ns : List ℕ} {r : Records} {z : Tickets}
    (h₁ : doScan p bs ns r z i a) (h₂ : doScan p bs ns r z (i+a) b) :
    doScan p bs ns r z i (a+b) := by
  rw [doScan,scanRows,← List.range'_append_1,List.all_append,Bool.and_eq_true]
  exact ⟨h₁,h₂⟩

inductive CompleteBand (p : ℕ) : List Chunk → Prop
  | piece {bs : List Chunk} {ns : List ℕ} {d : ℕ} {rows : Records} {ts : Tickets} :
      gate p bs ns d →
      validate p bs ns d rows →
      hold p bs ns ts →
      doScan p bs ns rows ts 0 ns.length →
      CompleteBand p bs
  | join {bs cs : List Chunk} :
      CompleteBand p bs → CompleteBand p cs → CompleteBand p (bs ++ cs)

end RankCompetition.NR01.Odd.Ten.Verify
