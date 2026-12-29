module

public import LogRank.RelayRank

/-! The protocol first sends one position from each side. For a completion with short protocols, all of that cost disappears from the lower bound on public changes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Relay

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {f : X → Y → Bool} {M : A → B → Bool}
  {l : Picks t q Y → A} {e : Input t q X → B}
  {T : I → B → B} {u : U → X} {v : V → Y}

theorem overhead (ht : 0 < t) (hq : 0 < q) (hc : Computes f c) :
    Computes (table t q f) (height t+(height q+c)) := by
  let : Nonempty (Fin t) := ⟨⟨0,ht⟩⟩
  let : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
  have ht' : Fintype.card (Fin t) ≤ 2^height t :=
    (Fintype.card_fin _).trans_le (lt_two_height _).le
  have hq' : Fintype.card (Fin q) ≤ 2^height q :=
    (Fintype.card_fin _).trans_le (lt_two_height _).le
  have hp (j : Fin t) (i : Fin q) :
      Computes (fun (p : Picks t q Y) (u : Input t q X) => f (u.2 i) (p j).2) c :=
    hc.swap.pullInputs (fun p : Picks t q Y => (p j).2) (fun u : Input t q X => u.2 i)
  unfold Computes at hp
  choose P he hd using hp
  choose Q hq eq using fun j => sendLeft hq' (fun p : Picks t q Y => (p j).1) (P j) (hd j)
  obtain ⟨G,hG,hg⟩ := sendRight ht' Prod.fst Q hq
  refine ⟨G,?_,hG⟩
  funext p u
  rw [hg,eq,he]
  rfl

theorem cost_floor [Fintype Y] (ht : 0 < t) (hq : 0 < q) (f : X → Y → Bool) :
    detCommComplexity f ≤ detCommComplexity (table t q f) :=
  ((computes_min (table t q f)).swap.pullInputs (fun x => (⟨0,ht⟩,fun _ => x))
    (fun y _ => (⟨0,hq⟩,y))).cost_le

theorem call [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] [Fintype A]
    [Fintype B] [Nonempty B] [Fintype I] [Nonempty I] (he : Includes f M l e)
    (ht : Switchboard.Common T)
    (hq : 64*(detCommComplexity M+1) < q) (hs : 64*(detCommComplexity M+1) < t)
    (hc : ∀ i, detCommComplexity (Translates.change (T i) M) ≤ c) :
    detCommComplexity f ≤ 4*height (commMatrix f).rank+c :=
  (typical he ht hq hs (computes_min _) (fun i => (computes_min _).weaken (hc i))).protocol.cost_le

end LogRank.Relay
