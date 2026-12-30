module

public import LogRank.OracleVolume

/-! At high communication cost, even adaptive access to a suitable
actual basis contributes only literals beyond a fixed list of labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Oracle

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Echo Braid Latch Glide Literals
variable {X Y I J : Type} {f : X → Y → Bool} {a b d h k m n r s t u R : ℕ}
variable {l : Fin r ↪ X} {P : (Fin r → Bool) → I} {C : I → Y → Bool}
variable {g : Y → Bool} {D : Finset (Finset Y)}

variable [Fintype X] [Fintype Y]

def restrictive (f : X → Y → Bool) (h m k : ℕ) :=
  let r := (bitMatrix f).rank
  exponent h m k ≤ r ∧
  ∀ (I : Type) [Fintype I], Fintype.card I ≤ r^m → ∀ C : I → Y → Bool,
    (candidates f C).card ≤ Fintype.card I ∧
    ∃ l : Fin r ↪ X, LinearIndependent ℝ ((bitMatrix f).row ∘ l) ∧
      (∀ g, affine f g → Solves f l C m k g → g ∈ candidates f C ∨ ReadsOne f l g) ∧
      (virtual f l C m k).card ≤ Fintype.card I+2*r ∧
      (reached f l C m k).card*r^(exponent h m k) ≤ (Fintype.card I+2*r)*Fintype.card X

theorem large_rank (hh : 0 < h) : 64+4*k ≤ exponent h m k := by
  have he := Nat.le_mul_of_pos_left (6*m+24*k+15) hh
  unfold exponent
  omega

theorem extract (hc : Stable f 1 (exponent h m k))
    (hr : 2 ≤ (bitMatrix f).rank) (hr' : (bitMatrix f).rank < 2^h) :
    restrictive f h m k := by
  have hh : 0 < h := Nat.pos_of_ne_zero fun hz => by rw [hz,pow_zero] at hr';omega
  have he := large_rank (m:=m) (k:=k) hh
  have ht := stable_size hc hr
  refine ⟨ht,?_⟩
  intro I _ hi C
  obtain ⟨l,hl,hs⟩ := menu hc (by omega) hr' (by omega) hi C
  exact ⟨list_bound hc (by omega) (by omega) C,l,hl,hs,volume hc (by omega) (by omega) hs⟩

theorem alternative (f : X → Y → Bool) (hr : (commMatrix f).rank ≤ R) (m k : ℕ) :
    detCommComplexity f ≤ cutoff R (3*exponent (height R) m k) ∨
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (l : I ↪ X) (e : J ↪ Y),
      let g := fun i j => f (l i) (e j)
      (commMatrix g).rank ≤ R ∧ restrictive g (height R) m k ∧
        restrictive (Function.swap g) (height R) m k := by
  let a := exponent (height R) m k
  by_cases hd : detCommComplexity f ≤ cutoff R (3*a)
  · exact .inl hd
  rw [show 3*a = a*(2*1+1) by omega] at hd
  obtain ⟨I,J,iI,iJ,l,e,h,h₀⟩ := Braid.select (d:=1) (a:=a) hr (lt_of_not_ge hd)
  have h₁ := (rank_pullInputs f l e).trans hr
  have h₂ := h₁.trans_lt (lt_two_height R)
  exact .inr ⟨I,J,iI,iJ,l,e,h₁,extract h h₀ h₂,
    extract h.swap (by rwa [swap_rank]) (by rwa [swap_rank])⟩

end LogRank.Oracle
