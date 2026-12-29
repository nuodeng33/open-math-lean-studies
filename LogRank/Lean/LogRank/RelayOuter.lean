module

public import LogRank.RelaySharp

/-! A second word on the column side allows one protocol selected from a sparse set of public directions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Relay

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


abbrev Left (m t q : ℕ) (Y : Type) := Fin m × Picks t q Y
abbrev Right (m t q : ℕ) (X : Type) := (Fin m → Fin t) × (Fin q → X)

def address (q : ℕ) (f : X → Y → Bool) (u : Fin q × Y) (v : Fin q → X) :=
  f (v u.1) u.2

def outer (m t q : ℕ) (f : X → Y → Bool) : Left m t q Y → Right m t q X → Bool :=
  Axis.bundle m t (address q f)

def Realizes (f : X → Y → Bool) (M : A → B → Bool) (l : Left m t q Y → A)
    (e : Right m t q X → B) :=
  ∀ p z, M (l p) (e z) = outer m t q f p z

variable [Fintype X] [Fintype Y]

theorem rank_address (q : ℕ) (f : X → Y → Bool) :
    (bitMatrix (address q f)).rank ≤ q * (commMatrix f).rank := by
  have h := rank_pullInputs (table 1 q f)
    (fun p : Fin q × Y => fun _ => p) (fun x : Fin q → X => (0,x))
  exact h.trans ((upper 1 q f).trans_eq (by rw [one_mul]))

theorem outer_rank (m t q : ℕ) (f : X → Y → Bool) :
    (commMatrix (outer m t q f)).rank ≤ m*t*(q*(commMatrix f).rank) :=
  (Axis.rank_bundle m t _).trans (Nat.mul_le_mul_left _ (rank_address q f))

theorem outer_cost (f : X → Y → Bool) (m : ℕ) (ht : 0 < t) (hq : 0 < q) :
    detCommComplexity (outer m t q f) ≤
      height m+(height t+(1+(height q+detCommComplexity f))) := by
  have h := (overhead (Nat.one_pos) hq (computes_min f)).pullInputs
    (fun p : Fin q × Y => fun _ => p) (fun x : Fin q → X => (0,x))
  have hv : detCommComplexity (address q f) ≤ 1+(height q+detCommComplexity f) := h.cost_le
  exact (Axis.depth_upper (f := address q f) m t ht).trans
    (Nat.add_le_add_left (Nat.add_le_add_left hv _) _)

theorem contained (f : X → Y → Bool) (hm : 0 < m) (ht : 0 < t) (hq : 0 < q) :
    (commMatrix f).rank ≤ (commMatrix (outer m t q f)).rank ∧
    detCommComplexity f ≤ detCommComplexity (outer m t q f) := by
  let l (y) : Left m t q Y := (⟨0,hm⟩,fun _ => (⟨0,hq⟩,y))
  let r (x) : Right m t q X := (fun _ => ⟨0,ht⟩,fun _ => x)
  exact ⟨(swap_rank f).ge.trans (rank_pullInputs (outer m t q f) l r),
    ((computes_min (outer m t q f)).swap.pullInputs r l).cost_le⟩

end LogRank.Relay
