module

public import Packing.Regime

@[expose] public section
namespace MultiplicationBudget.Packing
open Polynomial CutRanks Variations
noncomputable section

open ReverseBounds SecondTerm AlgebraicBoundary Filter Specialization

namespace Scale

variable {m n h t r b : ℕ} {K : Type} [Field K] [CharZero K] {P : Route K} {p : K[X]}

theorem Efficient.source (e : Efficient m r h t) (valid : P.Valid b n) (hn : n ≤ m)
    (hit : p ∈ P.V n) (ind : AlgebraicIndependent ℚ (fun j : Fin (r+1) => p.coeff j.val)) :
    Nonempty (Outcomes m h t) ∧ ∃ x : Outcomes m h t → ℕ,
      Law ((P.old (start m h)).filter fun j => 4 ≤ j) m h t x := by
  have upper : r ≤ totalCost n := history_short (valid.history le_rfl) hit ind
  have effective := e.effective hn upper
  have init : start m h ≤ n := by unfold start;omega
  obtain ⟨_,groups⟩ := sources valid init hit ind e.first_pos (Nat.div_pos
    (show steps h t ≤ m by have := e.large;omega) e.positive) e.enough
    (show 0 ≤ (m:ℝ)/steps h t by positivity) (e.room hn)
  exact law e.ph e.cycle e.large e.cap groups

/-- The initial law uses the actual unmodified prefix. All later
reachable pivot sets satisfy the terminal difference obstruction. -/
theorem necessary (e : Efficient m r h t) (unobstructed : NoIdentity m r) :
    Nonempty (Outcomes m h t) ∧
    ∃ (n : ℕ) (c : ℕ → ℕ) (initial : ℕ → Finset ℕ) (states : ℕ → Finset ℕ → Prop)
      (x : Outcomes m h t → ℕ),
      n ≤ m ∧ 2*(m-n) ≤ first m h ∧ r + (∑ j ∈ Finset.range n, c j) ≤ totalCost n ∧
      Branches n r c initial states ∧
      Law ((initial (start m h)).filter fun j => 4 ≤ j) m h t x := by
  obtain ⟨_,_,_,P,n,p,hn,valid,hit,_,ind,sum,game,_⟩ := Specialization.necessary unobstructed
  obtain ⟨ne,x,law'⟩ := e.source valid hn hit ind
  exact ⟨ne,n,P.loss ⊤,P.old,Reached P,x,hn,e.effective hn (by omega),sum,game,law'⟩

theorem shift_dispersion {c : ℝ} (hc : c < 1) :
    ∃ h : ℕ, 12 ≤ h ∧
      ∀ᶠ m : ℕ in atTop, ∀ r : ℕ, (m:ℝ)^2-c*(m:ℝ)^2/T m ≤ r → NoIdentity m r →
        let t := cycles m h
        Nonempty (Outcomes m h t) ∧
        ∃ (n : ℕ) (fees : ℕ → ℕ) (initial : ℕ → Finset ℕ)
          (states : ℕ → Finset ℕ → Prop) (x : Outcomes m h t → ℕ),
          n ≤ m ∧ 2*(m-n) ≤ first m h ∧ r + (∑ j ∈ Finset.range n, fees j) ≤ totalCost n ∧
          Branches n r fees initial states ∧ Law ((initial (start m h)).filter fun j => 4 ≤ j)
            m h t x := by
  obtain ⟨h,ph,fit⟩ := regime hc
  refine ⟨h,ph,?_⟩
  filter_upwards [fit] with m e
  exact fun r hr free => Scale.necessary (e r hr) free

end Scale

end
end MultiplicationBudget.Packing
