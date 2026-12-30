module

public import LogRank.PledgeEstimate

/-! An unrestricted rank alternative with certificates on the actual
columns alone. All local choices may be made after the target is fixed. -/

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

variable [Fintype X] [Fintype Y]

def local_limit (f : X → Y → Bool) (h m k : ℕ) :=
  let r := (bitMatrix f).rank
  exponent h m k ≤ r ∧
  ∀ (I : Type) [Fintype I], Fintype.card I ≤ r^m → ∀ C : I → Y → Bool,
    (candidates f C).card ≤ Fintype.card I ∧
    ∃ l : Fin r ↪ X, LinearIndependent ℝ ((bitMatrix f).row ∘ l) ∧
      (∀ g, affine f g → Can f l C m k g → g ∈ candidates f C ∨ ReadsOne f l g) ∧
      (targets f l C m k).card ≤ Fintype.card I+2*r ∧
      (rows f l C m k).card*r^(exponent h m k) ≤ (Fintype.card I+2*r)*Fintype.card X

theorem extract (hc : Stable f 1 (exponent h m k))
    (hr : 2 ≤ (bitMatrix f).rank) (hr' : (bitMatrix f).rank < 2^h) :
    local_limit f h m k := by
  have hh : 0 < h := Nat.pos_of_ne_zero fun hz => by rw [hz,pow_zero] at hr';omega
  have he := large_rank (m:=m) (k:=k) hh
  have ht := stable_size hc hr
  refine ⟨ht,?_⟩
  intro I _ hi C
  obtain ⟨l,hl,hs⟩ := Pledge.select hc (by omega) hr' (by omega) hi C
  exact ⟨list_bound hc (by omega) (by omega) C,l,hl,hs,estimate hc (by omega) (by omega) hs⟩

theorem alternative (f : X → Y → Bool) (hr : (commMatrix f).rank ≤ R) (m k : ℕ) :
    detCommComplexity f ≤ cutoff R (3*exponent (height R) m k) ∨
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (l : I ↪ X) (e : J ↪ Y),
      let g := fun i j => f (l i) (e j)
      (commMatrix g).rank ≤ R ∧ local_limit g (height R) m k ∧
        local_limit (Function.swap g) (height R) m k := by
  let a := exponent (height R) m k
  by_cases hd : detCommComplexity f ≤ cutoff R (3*a)
  · exact .inl hd
  rw [show 3*a = a*(2*1+1) by omega] at hd
  obtain ⟨I,J,iI,iJ,l,e,h,h₀⟩ := Braid.select (d:=1) (a:=a) hr (lt_of_not_ge hd)
  have h₁ := (rank_pullInputs f l e).trans hr
  have h₂ := h₁.trans_lt (lt_two_height R)
  exact .inr ⟨I,J,iI,iJ,l,e,h₁,extract h h₀ h₂,
    extract h.swap (by rwa [swap_rank]) (by rwa [swap_rank])⟩

end LogRank.Pledge
