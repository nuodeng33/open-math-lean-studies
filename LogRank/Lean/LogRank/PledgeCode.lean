module

public import LogRank.PledgeActual

/-! Give a separate mistake allowance to each certificate. Pad its
positions at the witnessing column and keep one label per padded pattern. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Pledge

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Echo Braid Latch Glide Literals Oracle
variable {X Y I J : Type} {f : X → Y → Bool} {a d h k m n r s t u R : ℕ}
variable {l : Fin r ↪ X} {C : I → Y → Bool} {g : Y → Bool} {D : Finset (Finset Y)}
variable {i : Fin r} {j z : J}

abbrev Code (r k : ℕ) := (Fin k ↪ Fin r) × (Fin k → Bool)

theorem number (hr : 2 ≤ r) : Fintype.card (Code r k) ≤ r^(2*k) := by
  have hi : Fintype.card (Fin k ↪ Fin r) ≤ r^k := by
    have h := Fintype.card_le_of_injective (fun e : Fin k ↪ Fin r => (e : Fin k → Fin r))
      (fun _ _ he => Function.Embedding.ext (congrFun he))
    simpa [Fintype.card_fun] using h
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,two_mul k,pow_add]
  exact Nat.mul_le_mul hi (Nat.pow_le_pow_left hr _)

def accepts (f : X → Y → Bool) (l : Fin r ↪ X) (p : Code r k) (y : Y) :=
  ∀ i, f (l (p.1 i)) y = p.2 i

theorem pad (f : X → Y → Bool) (l : Fin r ↪ X) (y : Y)
    (S : Finset (Fin r)) (hs : S.card ≤ k) (hk : k ≤ r) :
    ∃ p : Code r k, accepts f l p y ∧
      ∀ z, accepts f l p z → ∀ j ∈ S, f (l j) z = f (l j) y := by
  obtain ⟨T,hT,_,he⟩ := exists_subsuperset_card_eq (subset_univ S) hs (by simpa using hk)
  let q := Fintype.equivFinOfCardEq (show Fintype.card ↥T = k by simpa using he)
  let e : Fin k ↪ Fin r := q.symm.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨(e,fun i => f (l (e i)) y),fun _ => rfl,fun z hz j hj => ?_⟩
  have ht : e (q ⟨j,hT hj⟩) = j := by
    change (q.symm (q ⟨j,hT hj⟩)).val = j
    rw [q.symm_apply_apply]
  have hu : f (l (e (q ⟨j,hT hj⟩))) z = f (l (e (q ⟨j,hT hj⟩))) y := hz _
  rwa [ht] at hu

variable [Fintype Y]

def mistakes (f : X → Y → Bool) (l : Fin r ↪ X) (g z : Y → Bool) (p : Code r k) :=
  univ.filter fun y => accepts f l p y ∧ g y ≠ z y

def useful (f : X → Y → Bool) (l : Fin r ↪ X) (C : I → Y → Bool)
    (g : Y → Bool) (k n : ℕ) :=
  univ.filter fun p : Code r k => ∃ i, n*(mistakes f l g (C i) p).card ≤ Fintype.card Y

def Individual (f : X → Y → Bool) (l : Fin r ↪ X) (C : I → Y → Bool)
    (k n : ℕ) (g : Y → Bool) :=
  ∃ E : Finset Y, n*E.card ≤ Fintype.card Y ∧ ∀ y ∉ E, ∃ i, ∃ S : Finset (Fin r),
    S.card ≤ k ∧ n*(univ.filter fun z =>
      (∀ j ∈ S, f (l j) z = f (l j) y) ∧ g z ≠ C i z).card ≤ Fintype.card Y

end LogRank.Pledge
