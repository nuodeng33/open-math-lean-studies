module

public import LogRank.FoldMerge

/-! A read supported on one experiment is unchanged by taking all of its test columns from a larger chart. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fold

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Grade Rounds
variable {X Y Z V I L H : Type} [Fintype Z] [Fintype V] [Fintype I] [Fintype L] [Fintype H]
    {d G j k r b B c : ℕ} {γ β D τ ξ S : ℝ}
    {w : Z → ℕ} {u : V → ℕ} {z : X → Z → ℝ} {z' : X → V → ℝ}
    {x : X} {K m n h l W a N t : ℕ}

variable (e : Z ↪ V)

omit [Fintype Z] in
theorem pull_peek (u : Key V d → ℝ) (a : List Z) :
    peek u (a.map e) = peek ((inject d e)ᵀ *ᵥ u) a := by
  by_cases ha : a.length ≤ d
  · exact (peek_val u (along d e ⟨a,ha⟩)).trans
      ((inject_pull e u ⟨a,ha⟩).symm.trans (peek_val _ ⟨a,ha⟩).symm)
  simp [peek,ha]

theorem pull_mix (u v : Key V d → ℝ) :
    (inject d e)ᵀ *ᵥ mix u v = mix ((inject d e)ᵀ *ᵥ u) ((inject d e)ᵀ *ᵥ v) := by
  funext a
  rw [inject_pull,mix_read,mix_read]
  change splitSum (a.val.map e) _ = _
  simp only [split_map,pull_peek]

theorem pull_chain (s : ℕ) (v : Fin s → Key V d → ℝ) :
    (inject d e)ᵀ *ᵥ mixChain v = mixChain (fun i => (inject d e)ᵀ *ᵥ v i) := by
  induction s with
  | zero =>
    simp only [mixChain]
    rw [← Jet.eval_zero,inject_eval]
    exact Jet.eval_zero Z d
  | succ s ih => rw [mixChain,mixChain,pull_mix,ih]

omit [Fintype L] in
theorem read_inject (A : Matrix (Key V d) L ℝ) (v : Key Z d → ℝ) (s : ℕ) :
    read A (inject d e *ᵥ v) s = read ((inject d e)ᵀ * A) v s := by
  funext y
  rw [Square.read,Square.read,dotProduct_comm,adjoint,pull_chain,dotProduct_comm]
  rfl

omit [Fintype L] in
theorem read_square (A : Matrix (Key V d) L ℝ) (v : Key Z d → ℝ) (a : ℝ) (s : ℕ) :
    let f := inject d e *ᵥ v
    read A (concat f f + a • f) s =
      read ((inject d e)ᵀ * A) (concat v v + a • v) s := by
  intro f
  unfold f
  rw [← inject_quadratic,read_inject]

end LogRank.Fold
