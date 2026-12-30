module

public import LogRank.BrookPolyCore

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] {d k m n : ℕ} {F G : FieldOf I}

theorem Within.by_letter (hf : Within k F) (P : ℕ → FieldOf I → Prop)
    (hc : ∀ k (c : ℝ), P k (fun _ => (c:ℂ)))
    (ha : ∀ {k F G}, Within k F → Within k G → P k F → P k G → P k (F+G))
    (hv : ∀ {k F}, ∀ i : I, Within k F → P k F → P (k+1) (variableAt i * F)) :
    P k F := by
  have hz (l : ℕ) : P l 0 := by
    change P l (fun _ => 0)
    simpa only [Complex.ofReal_zero] using hc l 0
  have hp (n l : ℕ) (U : Tape I n → ℝ) (hn : n ≤ l) : P l (poly U) := by
    induction n generalizing l with
    | zero =>
      have he : poly U = fun _ => (U default : ℂ) := by
        funext g
        simp [poly,Fast.mono]
      rw [he]
      exact hc _ _
    | succ n ih =>
      obtain _ | l := l
      · omega
      let V (i : I) := poly (fun y => U (Match.cons i y))
      have hw (i : I) : Within l (V i) := .form (show n ≤ l by omega) ⟨_,rfl⟩
      have he : poly U = ∑ i, variableAt i * V i := by
        funext g
        rw [poly_cons,Finset.sum_apply]
        rfl
      rw [he]
      suffices hh : ∀ s : Finset I, P (l+1) (∑ i ∈ s, variableAt i * V i) from hh univ
      intro s
      induction s using Finset.induction_on with
      | empty => rw [sum_empty]; exact hz _
      | @insert i s hi hh =>
        have hu (a : I) : Within (l+1) (variableAt a * V a) := by
          rw [Nat.add_comm l]
          exact (Within.var a).mul (hw a)
        rw [sum_insert hi]
        exact ha (hu i) (Within.sum s (fun j _ => hu j))
          (hv i (hw _) (ih _ _ (by omega))) hh
  induction hf with
  | form hn hu =>
    obtain ⟨U,rfl⟩ := hu
    exact hp _ _ U hn
  | add hf hg ih ig => exact ha hf hg ih ig

end LogRank.Square.Fast.Brook
