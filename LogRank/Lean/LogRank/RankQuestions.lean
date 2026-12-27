module

public import LogRank.QueryGraft

/-! Joint Boolean questions of bounded real rank. A later question
can be chosen as an arbitrary function of the earlier answers. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Queries

open LogRankConjecture
variable {X Y : Type} {d m n s r k t : ℕ} {f : X → Y → Bool}

variable [Fintype X] [Fintype Y]

inductive Via (r : ℕ) : ℕ → (X → Y → Bool) → Prop
  | stop (d : ℕ) (b : Bool) : Via r d (fun _ _ => b)
  | ask {d : ℕ} (h : X → Y → Bool) (g : Bool → X → Y → Bool)
      (hr : (bitMatrix h).rank ≤ r) (go : ∀ b, Via r d (g b)) :
      Via r (d+1) (fun x y => g (h x y) x y)

omit [Fintype X] [Fintype Y] in
theorem Via.simulate (h : Via r d f)
    (p : ∀ g : X → Y → Bool, (bitMatrix g).rank ≤ r → Computes g m) : Computes f (d*m) := by
  induction h with
  | stop d b => exact ⟨.leaf b,rfl,Nat.zero_le _⟩
  | @ask d h g hr _ ih =>
    rw [Nat.succ_mul,Nat.add_comm]
    exact compose (p h hr) ih

theorem Via.upper (h : Via r d f) :
    detCommComplexity f ≤ d*(400064*(Nat.sqrt r+1)) := by
  apply Computes.cost_le
  apply h.simulate
  intro g hg
  apply (computes_iff g).mpr
  exact (SparsePhase.root _).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.sqrt_le_sqrt hg) _))

omit [Fintype X] [Fintype Y] in
theorem single (h : (bitMatrix f).rank ≤ r) : Via r 1 f := by
  exact Via.ask (d := 0) f (fun b _ _ => b) h (fun b => Via.stop 0 b)

omit [Fintype X] in
theorem row_rank (h : X → Bool) :
    (bitMatrix fun x (_ : Y) => h x).rank ≤ 1 := by
  let g (x : X) (_ : Unit) := h x
  exact (rank_pullInputs g id (fun _ : Y => ())).trans
    ((Matrix.rank_le_card_width _).trans (by simp))

theorem col_rank (h : Y → Bool) :
    (bitMatrix fun (_ : X) y => h y).rank ≤ 1 := by
  have ht := swap_rank (fun y (_ : X) => h y)
  exact ht.trans_le (row_rank h)

theorem binary_queries (P : Protocol X Y) (hd : P.depth ≤ d) (hr : 0 < r) : Via r d P.eval := by
  induction P generalizing d with
  | leaf b => exact Via.stop _ b
  | sendLeft h p ih =>
    rw [Protocol.depth] at hd
    cases d with
    | zero => omega
    | succ d =>
      exact Via.ask (fun x _ => h x) (fun i => (p i).eval) ((row_rank h).trans hr)
        fun b => ih b (by cases b <;> omega)
  | sendRight h p ih =>
    rw [Protocol.depth] at hd
    cases d with
    | zero => omega
    | succ d =>
      exact Via.ask (fun _ y => h y) (fun i => (p i).eval) ((col_rank h).trans hr)
        fun b => ih b (by cases b <;> omega)

theorem of_protocol (h : Computes f d) (hr : 0 < r) : Via r d f := by
  obtain ⟨P,rfl,hp⟩ := h
  exact binary_queries P hp hr

end LogRank.Queries
