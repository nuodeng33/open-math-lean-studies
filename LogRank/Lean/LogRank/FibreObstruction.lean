module

public import LogRank.FibreBound

/-! Public changes cannot uniformly save more than a logarithmic additive term under prescribed rank enlargement. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fibre

open Finset Matrix Module Switchboard Axis LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q u a b c d h k m n r p : ℕ}

variable {f : X → Y → Bool} {g : Input s q X → B → Bool} {e : Query s q Y → B}
variable {K : Type} {x₀ : X} {l : Z → X} {t : B → B}
  {P : ∀ j : Fin s, Plan (fun u z => g (j,u) z) a}
variable [Fintype I] [Nonempty I] [Fintype B] [Fintype Y] [Fintype X]
  {T : I → B → B} {S : Finset I}
variable [Fintype A] {M : A → B → Bool} {ℓ : Input s q X → A}

theorem recover (he : ∀ x y, M (ℓ x) (e y) = bundle s q f x y) (hq : 2*(10*a+1) ≤ q)
    (ht : Common T) (hd : 2*Fintype.card I ≤ 2^s * S.card)
    (hr : (commMatrix M).rank ≤ (commMatrix (bundle s q f)).rank+a)
    (hc : ∀ i ∈ S, detCommComplexity (Translates.change (T i) M) ≤ c) :
    detCommComplexity f ≤ c+extraCost (commMatrix f).rank s q := by
  apply Computes.cost_le
  apply from_rank (g := fun u => M (ℓ u)) he hq ht hd ((rank_pullInputs M ℓ id).trans hr)
  exact fun i hi => ((computes_min _).weaken (hc i hi)).pullInputs ℓ id

theorem rare (he : ∀ x y, M (ℓ x) (e y) = bundle s q f x y) (hq : 2*(10*a+1) ≤ q)
    (ht : Common T) (hr : (commMatrix M).rank ≤ (commMatrix (bundle s q f)).rank+a)
    (hf : c+extraCost (commMatrix f).rank s q < detCommComplexity f) :
    let U := univ.filter fun i => detCommComplexity (Translates.change (T i) M) ≤ c
    2^s * U.card < 2*Fintype.card I := by
  intro U
  by_contra! hn
  exact hf.not_ge (recover he hq ht hn hr (fun i hi => (mem_filter.mp hi).2))

theorem signed_recovery (he : ∀ x y, M (ℓ x) (e y) = bundle s q f x y)
    (hq : 2*(10*(a+2)+1) ≤ q)
    (ht : Common T) (hd : 2*Fintype.card I ≤ 2^s * S.card)
    (hr : (Paths.signed M).rank ≤ (Paths.signed (bundle s q f)).rank+a)
    (hc : ∀ i ∈ S, detCommComplexity (Translates.change (T i) M) ≤ c) :
    detCommComplexity f ≤ c+extraCost (commMatrix f).rank s q := by
  apply recover he hq ht hd _ hc
  have hh := (Periods.unsigned_rank M).trans (Nat.succ_le_succ hr)
  have hb := Paths.signed_rank (bundle s q f)
  change (bitMatrix M).rank ≤ (bitMatrix (bundle s q f)).rank + (a+2)
  omega

end LogRank.Fibre
