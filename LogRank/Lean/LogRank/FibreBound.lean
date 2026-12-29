module

public import LogRank.FibreRouting

/-! A single public call plus logarithmic overhead. The arity grows only linearly with the allowed rank increase. -/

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

def extraCost (r s q : ℕ) := 2*height r + indexCost s q + 3

theorem from_plans (he : Includes f g e) (hq : 2*(10*a+1) ≤ q)
    (ht : Common T) (hd : 2*Fintype.card I ≤ 2^s * S.card)
    (hc : ∀ i ∈ S, Computes (Translates.change (T i) g) c) (x₀ : X)
    (P : ∀ j : Fin s, Plan (fun u z => g (j,u) z) a) :
    Computes f (c+extraCost (bitMatrix f).rank s q) := by
  have hs : S.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left
    (lt_of_lt_of_le (Nat.mul_pos (by decide) Fintype.card_pos) hd))
  let l := representative f
  let y := representative (Function.swap f)
  let row := Set.rangeFactorization f
  let col := Set.rangeFactorization (Function.swap f)
  have : Nonempty (Set.range f) := ⟨row x₀⟩
  have hu (z j) : (skip P x₀ l z j).card ≤ 10*a+1 := (P j).bill _ _ _
  have hh := directions hs hq (Nat.succ_pos _) hu ht hd e y
  let F := fun v u => f (l u) (y v)
  have hb (U : Finset (Set.range (Function.swap f)))
      (h : ∃ i ∈ S, ∀ z ∈ U, useful (skip P x₀ l) e (T i) (y z)) :
      Computes (strip F U) (indexCost s q+(1+height (bitMatrix f).rank+(c+1))) := by
    obtain ⟨i,hi,h⟩ := h
    exact (routing he (hc i hi) (row_card f) (fun z : U => y z.val)
      (fun z => h z z.property)).swap
  have h' := hh.compute (by decide) (Periods.few (column_card f)) (Periods.select_cost _ 1) F hb
  have hf : (fun x v => F (col v) (row x)) = f := by
    funext x v
    have h₁ : f (l (row x)) = f x := representative_apply f (row x)
    have h₂ : f x (y (col v)) = f x v := congrFun (representative_apply _ (col v)) x
    exact (congrFun h₁ _).trans h₂
  have hm := h'.swap.pullInputs row col
  change Computes (fun x v => F (col v) (row x)) _ at hm
  rw [hf] at hm
  exact hm.weaken (by unfold extraCost;omega)

theorem from_rank (he : Includes f g e) (hq : 2*(10*a+1) ≤ q)
    (ht : Common T) (hd : 2*Fintype.card I ≤ 2^s * S.card)
    (hr : (bitMatrix g).rank ≤ (bitMatrix (bundle s q f)).rank+a)
    (hc : ∀ i ∈ S, Computes (Translates.change (T i) g) c) :
    Computes f (c+extraCost (bitMatrix f).rank s q) := by
  cases isEmpty_or_nonempty X with
  | inl h => exact ⟨.leaf false,funext fun x => isEmptyElim x,Nat.zero_le _⟩
  | inr h =>
    obtain ⟨x₀⟩ := h
    exact from_plans he hq ht hd hc x₀ (fun j =>
      Classical.choice (plan (Classical.choice (models f he x₀ hr j)) (by omega)))

end LogRank.Fibre
