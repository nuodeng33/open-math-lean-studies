module

public import LogRank.FrontierRates

/-! Once the price class is sent, its index and the computation share a single bit budget. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frontier

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Sample
variable {a j s u v N L D : ℕ}


variable {f : X → Y → Bool}

theorem tier (F : Finset (Finset X)) (hc : F.card ≤ 2^(q+h))
    (hp : ∀ A ∈ F, detCommComplexity (strip f A)+q ≤ d) :
    ∃ P : Protocol X Y, P.depth ≤ h+d ∧ ∀ x, (∃ A ∈ F, x ∈ A) → ∀ y, P.eval x y = f x y := by
  by_cases hs : F.Nonempty
  · let _ : Nonempty ↥F := hs.to_subtype
    let I x := ∃ A ∈ F, x ∈ A
    have hn (x : X) : ∃ A : ↥F, I x → x ∈ A.val := by
      by_cases ha : I x
      · obtain ⟨A,hw,hx⟩ := ha
        exact ⟨⟨A,hw⟩,fun _ => hx⟩
      exact ⟨Classical.arbitrary _,fun hh => (ha hh).elim⟩
    choose msg he using hn
    choose L hl hv using fun A : ↥F => Panels.lift_strip A.val
      ((computes_iff (strip f A.val)).mpr (show _ ≤ d-q by have := hp _ A.property;omega))
    obtain ⟨P,hP,hg⟩ := sendLeft (show Fintype.card ↥F ≤ 2^(q+h) by simpa) msg L hl
    obtain ⟨A,ha⟩ := hs
    have := hp _ ha
    exact ⟨P,by omega,fun x hx y => (hg x y).trans (hv _ _ (he x hx) y)⟩
  exact ⟨.leaf false,Nat.zero_le _,fun _ ⟨A,ha,_⟩ => (hs ⟨A,ha⟩).elim⟩

end LogRank.Frontier
