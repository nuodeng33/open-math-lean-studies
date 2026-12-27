module

public import LogRank.FactorPrices

/-! Deterministic composition by substituting a fresh protocol
at each leaf of the protocol computing a Boolean selector. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Queries

open LogRankConjecture
variable {X Y : Type} {d m n s r k t : ℕ} {f : X → Y → Bool}

def graft (P : Protocol X Y) (Q : Bool → Protocol X Y) : Protocol X Y :=
  match P with
  | .leaf b => Q b
  | .sendLeft h p => .sendLeft h (fun b => graft (p b) Q)
  | .sendRight h p => .sendRight h (fun b => graft (p b) Q)

theorem graft_eval (P : Protocol X Y) (Q : Bool → Protocol X Y) (x : X) (y : Y) :
    (graft P Q).eval x y = (Q (P.eval x y)).eval x y := by
  induction P with
  | leaf b => rw [graft,Protocol.eval]
  | sendLeft h p ih => rw [graft,Protocol.eval,Protocol.eval,ih]
  | sendRight h p ih => rw [graft,Protocol.eval,Protocol.eval,ih]

theorem graft_depth (P : Protocol X Y) (Q : Bool → Protocol X Y) (h : ∀ b, (Q b).depth ≤ n) :
    (graft P Q).depth ≤ P.depth+n := by
  induction P with
  | leaf b => simpa [graft,Protocol.depth] using h b
  | sendLeft h p ih =>
    rw [graft,Protocol.depth,Protocol.depth]
    have := ih true
    have := ih false
    omega
  | sendRight h p ih =>
    rw [graft,Protocol.depth,Protocol.depth]
    have := ih true
    have := ih false
    omega

theorem compose (hf : Computes f m) {g : Bool → X → Y → Bool}
    (hg : ∀ i, Computes (g i) n) : Computes (fun x y => g (f x y) x y) (m+n) := by
  obtain ⟨P,hp,hd⟩ := hf
  unfold Computes at hg
  choose Q he hs using hg
  refine ⟨graft P Q,?_,(graft_depth P Q hs).trans (Nat.add_le_add_right hd _)⟩
  funext x y
  rw [graft_eval,hp,he]

end LogRank.Queries
