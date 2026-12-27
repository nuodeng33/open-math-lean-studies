module

public import LogRank.PanelProbability

/-! Assign a label and an independent row dictionary to each
vertex. A leaf matrix has at most q different columns. The
symmetric graph requires a hit in both directions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FourTree

open Finset Grid Signal LogRank.Positive
variable {n t m q N k u p : ℕ}

abbrev Vertex (n q : ℕ) := Label n q × Book n q
abbrev Sample (N n q : ℕ) := Fin N → Vertex n q

def directed (z : Sample N n q) : Layer N :=
  fun i j => answer (z i).1 (z i).2 (z j).1

def readBit (z : Sample N n q) (k : Leaf n) (i : Fin N) (v : Fin q) :=
  decide ((z i).1 k = v) || (z i).2 k v

def source (z : Sample N n q) (k : Leaf n) : Layer N :=
  fun i j => readBit z k i ((z j).1 k)

theorem source_diag (z : Sample N n q) (k : Leaf n) (i : Fin N) :
    source z k i i = true := by simp [source,readBit]

theorem source_rank (z : Sample N n q) (k : Leaf n) :
    (bitMatrix (source z k)).rank ≤ q :=
  (rank_pullInputs (readBit z k) id (fun j => (z j).1 k)).trans
    ((Matrix.rank_le_card_width _).trans (Fintype.card_fin _).le)

theorem directed_rank (z : Sample N n q) (hq : 0 < q) :
    (bitMatrix (directed z)).rank ≤ (7*q)^(2^n) := by
  have he := network_rank hq (source z) (source_rank z)
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 7)).trans he

def bothWays (z : Sample N n q) : Layer N :=
  fun i j => directed z i j && directed z j i

theorem bothWays_symm (z : Sample N n q) : Function.swap (bothWays z) = bothWays z := by
  funext i j
  exact Bool.and_comm _ _

theorem bothWays_diag (z : Sample N n q) (i : Fin N) : bothWays z i i = true := by
  have h : directed z i i = true := network_diag _ (source_diag z) i
  simp [bothWays,h]

def unitRank (n q : ℕ) := ((7*q)^(2^n))^2

theorem bothWays_rank (z : Sample N n q) (hq : 0 < q) :
    (bitMatrix (bothWays z)).rank ≤ unitRank n q := by
  apply (meet_rank (directed z) (Function.swap (directed z))).trans
  rw [swap_rank (directed z),unitRank,sq]
  exact Nat.mul_le_mul (directed_rank z hq) (directed_rank z hq)

end LogRank.FourTree
