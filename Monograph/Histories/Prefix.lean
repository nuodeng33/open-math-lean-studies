module

public import Histories.Strict
import all MatrixCertificates.MultiplicationClassifyStart

/-! The full low-degree space and the normalized common octic prefix. -/

@[expose] public section

namespace MultiplicationBudget.Histories
open Polynomial MultiplicationBudget.Normal Symbolic Classify32 HighStrip
noncomputable section


variable {h : History} {V W : State} {a b : ℕ}
variable {α β : Type} {bs : Basis α} {cs : Basis β} {ds : Degrees}

theorem Update.state (pr : Update bs ds a b cs) (ha : 0 < a)
    (walk : Walk V [(a,b)] W) (u : α → ℝ)
    (c : Compatible (spec u bs) ds) (inc : V ≤ spanList (spec u bs)) :
    ∃ v, Compatible (spec v cs) (extendDegrees ds a b) ∧ W ≤ spanList (spec v cs) := by
  obtain ⟨xs,ys,hx,hy,U,sub,tail⟩ := normalized_step walk c inc ha
  obtain rfl := walk_nil_iff.mp tail
  obtain ⟨v,hv,hsub⟩ := pr u c xs ys hx hy
  exact ⟨v,hv,sub.trans hsub⟩

private theorem pdegs_range (d : ℕ) : pdegs d = List.range (d+1) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [pdegs,ih,List.range_succ (n:=d+1)]

theorem bounded_start {d : ℕ} (s : Strict (List.range (d+1)) h) :
    Covered (price (List.range (d+1)) h)
      (fun p => ∃ V, Bound V d ∧ Reaches V h p) := by
  rw [←pdegs_range] at s ⊢
  have hc := strict_cover (powerBasis d) s
  rw [Fintype.card_eq_zero,Nat.zero_add] at hc
  apply hc.mono
  rintro p ⟨V,hv,hp⟩
  refine ⟨Empty.elim,?_,?_⟩
  · rw [spec_powers]; exact powers_comp d
  · rw [spec_powers]
    exact hp.mono (fun f hf => all_low (hv f hf))

theorem inputs_bound : Bound (inputs ℝ) 1 := inputs_degree_le_one

/-- Three actual doublings, before any further products are considered.
The old generators can be replaced by the four-parameter quartic and octic. -/
theorem octic_prefix (run : Walk (inputs ℝ) (doubles 1 3) V) :
    ∃ θ, Compatible (spec θ octicBasis) [0,1,2,4,8] ∧
      V ≤ spanList (spec θ octicBasis) := by
  change Walk _ ([(1,1)] ++ ([(2,2)] ++ [(4,4)])) _ at run
  obtain ⟨V₂,r₂,rest⟩ := walk_append_iff.mp run
  obtain ⟨V₄,r₄,r₈⟩ := walk_append_iff.mp rest
  let u : Empty → ℝ := Empty.elim
  have c₂ : Compatible (spec u (powerBasis 2)) [0,1,2] := by
    rw [spec_powers]
    exact powers_comp 2
  have inc : V₂ ≤ spanList (spec u (powerBasis 2)) := by
    rw [spec_powers]
    exact fun f hf => all_low (r₂.bound inputs_bound f hf)
  obtain ⟨v,c₄,in₄⟩ := (sparse_update (powerBasis 2)
    (by decide : Growing [0,1,2] 2 2)).state (by decide) r₄ u c₂ inc
  obtain ⟨x,hx⟩ := transfer_quartic v
  change Compatible (spec v (sparseGate (powerBasis 2) [0,1,2] 2 2)) [0,1,2,4] at c₄
  change V₄ ≤ spanList (spec v (sparseGate (powerBasis 2) [0,1,2] 2 2)) at in₄
  erw [hx] at c₄ in₄
  obtain ⟨y,c₈,in₈⟩ := (sparse_update quarticBasis
    (by decide : Growing [0,1,2,4] 4 4)).state (by decide) r₈ x c₄ in₄
  obtain ⟨θ,hθ⟩ := transfer_octic y
  refine ⟨θ,?_,?_⟩ <;> rw [←hθ]
  · exact c₈
  · exact in₈

theorem octic_state (run : Walk (inputs ℝ) (doubles 1 3) V) :
    ∃ c u v w, V ≤ spanList [H c u v w,G c,X^2,X] := by
  obtain ⟨θ,_,inc⟩ := octic_prefix run
  rw [spec_octic] at inc
  exact ⟨_,_,_,_,inc⟩

end
end MultiplicationBudget.Histories
