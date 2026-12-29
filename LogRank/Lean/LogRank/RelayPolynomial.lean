module

public import LogRank.RelayPrice

/-! Polynomial enlargement cannot make all public changes uniformly easier than every original table by more than an additive logarithmic term. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Relay

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] {f : X → Y → Bool}
  [Fintype A] [Fintype B] [Nonempty B] [Fintype I] [Nonempty I]
  {M : A → B → Bool} {l : Picks (side r) (side r) Y → A}
  {e : Input (side r) (side r) X → B} {T : I → B → B}

theorem polynomial (hr : 2 ≤ r) (hk : threshold n ≤ r) (hf : (commMatrix f).rank ≤ r)
    (he : Includes f M l e) (ht : Switchboard.Common T)
    (hM : (commMatrix M).rank ≤ ((commMatrix (table (side r) (side r) f)).rank+1)^n) :
    ∃ i, detCommComplexity f ≤ 4*height (commMatrix f).rank +
      detCommComplexity (Translates.change (T i) M) := by
  have hb := affordable hr hk (hM.trans (Nat.pow_le_pow_left (small_table hr hf) _))
  obtain ⟨i,_,hi⟩ := univ.exists_max_image
    (fun i => detCommComplexity (Translates.change (T i) M)) univ_nonempty
  exact ⟨i,call he ht (room hr hb) (room hr hb) (fun j => hi j (mem_univ _))⟩

def Lasts (F : U → V → Bool) [Fintype V] (n d h : ℕ) :=
  ∀ {A B I : Type} [Fintype A] [Fintype B] [Nonempty B] [Fintype I] [Nonempty I]
    (M : A → B → Bool) (l : U → A) (e : V → B) (T : I → B → B),
    (∀ x y, M (l x) (e y) = F x y) → Switchboard.Common T →
    (commMatrix M).rank ≤ ((commMatrix F).rank+1)^n →
    ∃ i, d ≤ h + detCommComplexity (Translates.change (T i) M)

theorem full (hr : 2 ≤ (commMatrix f).rank) (hn : threshold n ≤ (commMatrix f).rank) :
    let R := (commMatrix f).rank
    ∃ (U V : Type) (_ : Fintype U) (_ : Fintype V) (F : U → V → Bool),
      R ≤ (commMatrix F).rank ∧ (commMatrix F).rank ≤ side R*side R*R ∧
      detCommComplexity f ≤ detCommComplexity F ∧
      detCommComplexity F ≤ height (side R)+(height (side R)+detCommComplexity f) ∧
      Lasts F n (detCommComplexity f) (4*height R) := by
  intro R
  have hp : 0 < side R := by unfold R side; omega
  refine ⟨_,_,inferInstance,inferInstance,table (side R) (side R) f,
    lower hp hp f,upper _ _ _,cost_floor hp hp f,(overhead hp hp (computes_min f)).cost_le,?_⟩
  intro A B I _ _ _ _ _ M l e T he ht hrank
  exact polynomial hr hn le_rfl he ht hrank

end LogRank.Relay
