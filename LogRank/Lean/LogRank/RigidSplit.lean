module

public import LogRank.RigidSplitAxis
public import LogRank.RowCodesReduced

/-! A single bit from the column holder selects either the
low-rank residual table or an indexed column. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Layers.Split

open LogRankConjecture
open scoped Classical

variable {X Y : Type} {f : X → Y → Bool} {P : Y → Prop} {a b : ℕ}

private theorem patch (h : Computes (block f P) a) :
    ∃ Q : Protocol X Y, Q.depth ≤ a ∧ ∀ x y, P y → Q.eval x y = f x y := by
  cases isEmpty_or_nonempty (Subtype P) with
  | inl h₀ => exact ⟨.leaf false,Nat.zero_le _,fun _ y hy => isEmptyElim (⟨y,hy⟩ : Subtype P)⟩
  | inr h₁ =>
    let g : Y → Subtype P := fun y => if h : P y then ⟨y,h⟩ else Classical.choice h₁
    obtain ⟨Q,hq,hd⟩ := h.pullInputs id g
    refine ⟨Q,hd,fun x y hy => ?_⟩
    rw [hq]
    simp [g,hy,block]

theorem combine (h : Computes (block f P) a)
    (k : Computes (block f (fun y => ¬ P y)) b) :
    Computes f (1 + max a b) := by
  obtain ⟨Q,hQ,he⟩ := patch h
  obtain ⟨T,hT,ht⟩ := patch k
  refine ⟨.sendRight (fun y => decide (P y)) (fun t => if t then Q else T),?_,?_⟩
  · funext x y
    by_cases hy : P y
    · simpa only [Protocol.eval,decide_eq_true hy,↓reduceIte] using he x y hy
    simpa [Protocol.eval,hy] using ht x y hy
  simp only [Protocol.depth,Bool.false_eq_true,↓reduceIte]
  omega

def addressCost (f : X → Y → Bool) : ℕ := Nat.clog 2 (2 * (Paths.signed f).rank) + 1

variable [Fintype X] [Fintype Y] [Nonempty X]

theorem reduction (f : X → Y → Bool) :
    ∃ P : Y → Prop, (Paths.signed (block f P)).rank ≤ 2 * deficiency f ∧
      (commMatrix (block f P)).rank ≤ 2 * deficiency f + 1 ∧
      ∀ b : ℕ, Computes (block f P) b → Computes f (1 + max b (addressCost f)) := by
  obtain ⟨P,hs,hb,hc⟩ := split_columns f
  refine ⟨P,hs,hb,fun b h => combine h ?_⟩
  exact computes_column_count _ (hc.trans (Nat.le_pow_clog (by decide : 1 < 2) _))

theorem bound (f : X → Y → Bool) :
    detCommComplexity f ≤ 1 + max (2 * deficiency f + 2) (addressCost f) := by
  obtain ⟨P,_,hb,h⟩ := reduction f
  have hh := h _ (computes_rank_succ (block f P))
  apply hh.cost_le.trans
  rw [matrix_eq] at hb
  omega

end LogRank.Layers.Split
