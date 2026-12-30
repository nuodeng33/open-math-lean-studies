module

public import LogRank.OracleList

/-! A basis chosen for an arbitrary menu of auxiliary binary labels.
The routing program may be selected after the target is known. -/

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

def exponent (h m k : ℕ) := 8*(h*(6*m+24*k+15))

theorem exponent_eq (h m k : ℕ) :
    exponent h m k = Latch.budget h (2*m+5) (2*m+2) (4*k) := by
  unfold exponent Latch.budget
  congr 2
  omega

def price (r m k : ℕ) := r^(2*m+8*k+8)

theorem price_eq (r m k : ℕ) : price r m k = r^(Latch.fee (2*m+5) (4*k)+3) := by
  unfold price Latch.fee
  congr 1
  omega

variable [Fintype X] [Fintype Y]

def Solves (f : X → Y → Bool) (l : Fin r ↪ X) (C : I → Y → Bool) (m k : ℕ)
    (g : Y → Bool) :=
  ∃ P : (Fin r → Bool) → I, Short P k ∧
    price r m k*(diff g (answer f l P C)).card ≤ Fintype.card Y

omit [Fintype X] in
theorem tree (T : Queries r I) (ht : T.cost ≤ k)
    (he : price r m k*(diff g (answer f l T.read C)).card ≤ Fintype.card Y) :
    Solves f l C m k g :=
  ⟨T.read,T.short ht,he⟩

theorem menu [Fintype I] (hc : Stable f 1 (exponent h m k))
    (hr : 64 ≤ (bitMatrix f).rank) (hr' : (bitMatrix f).rank < 2^h)
    (ht : 4*k+1 ≤ (bitMatrix f).rank) (hi : Fintype.card I ≤ (bitMatrix f).rank^m)
    (C : I → Y → Bool) :
    let r := (bitMatrix f).rank
    ∃ l : Fin r ↪ X, LinearIndependent ℝ ((bitMatrix f).row ∘ l) ∧
      ∀ g, affine f g → Solves f l C m k g →
        (g ∈ candidates f C ∨ ReadsOne f l g) := by
  let r := (bitMatrix f).rank
  have he := few (by omega : 2 ≤ (bitMatrix f).rank) hi C
  obtain ⟨l,hl,hs⟩ := Latch.basis hc hr hr' ht (exponent_eq h m k).ge he
    (fun _ hx => (mem_filter.mp hx).2)
  rw [← price_eq] at hs
  refine ⟨l,hl,?_⟩
  rintro g hg ⟨P,hp,hq⟩
  have hb := covers (by omega : 2 ≤ (bitMatrix f).rank) hi P C
  have hn : r^3 ≤ price r m k :=
    Nat.pow_le_pow_right (by unfold r;omega) (by omega : 3 ≤ 2*m+8*k+8)
  have hh : 0 < h := Nat.pos_of_ne_zero fun hz => by rw [hz,pow_zero] at hr';omega
  rcases collapse hc (by unfold exponent;positivity) hr hs ht hp hg hb hn hq rfl with h'|h'
  · exact .inl (mem_candidates.mpr ⟨hg,P (base _),h'⟩)
  exact .inr h'

end LogRank.Oracle
