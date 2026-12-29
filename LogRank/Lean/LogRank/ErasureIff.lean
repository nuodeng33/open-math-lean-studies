module

public import LogRank.ErasureLocal

/-! Uniform existence on one chosen side is equivalent to the deterministic log-rank conjecture. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Erasure

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Greedy
variable {z a s j : ℕ} {f : X → Y → Bool}

variable {S : Finset X} {T : Finset Y}

theorem Offer.mono (h : Offer f S T s c) (hc : c ≤ t) : Offer f S T s t := by
  obtain ⟨U,hu,V,hv,a,q,b,z,hx,hy,h₁,h₂,he⟩ := h
  exact ⟨U,hu,V,hv,a,q,b,z,hx,hy,h₁.trans hc,h₂.trans hc,he⟩

def Test (A p : ℕ) :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool) (s : ℕ),
    (commMatrix f).rank ≤ s → ∀ (S : Finset X) (T : Finset Y), S.Nonempty → T.Nonempty →
      Answer f S T s (A*height s^p) ∨ Answer (Function.swap f) T S s (A*height s^p)

theorem Test.localize {A p : ℕ} (h : Test A p) (f : X → Y → Bool) (r : ℕ) :
    Local f r (A*height r^p) := by
  intro I J _ _ l e s S T g hs ht _ hr hf
  have hu := Nat.mul_le_mul_left A (Nat.pow_le_pow_left (height_mono hr) p)
  exact (h I J g s hf S T hs ht).imp (fun hx => hx.offer.mono hu) (fun hx => hx.offer.mono hu)

theorem power (A p r : ℕ) : cost r (A*height r^p) ≤ (A+4)*height r^(p+2) := by
  let h := height r
  have hh : 1 ≤ h := height_pos r
  have h₁ : h^(p+1) ≤ h^(p+2) := Nat.pow_le_pow_right hh (by omega)
  have h₂ : h^2 ≤ h^(p+2) := Nat.pow_le_pow_right hh (by omega)
  have h₃ := one_le_pow₀ (n := p+2) hh
  change h * (A*h^p+h)+3 ≤ (A+4)*h^(p+2)
  rw [show h*(A*h^p+h)+3 = A*h^(p+1)+h^2+3*1 by ring]
  exact (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left A h₁) h₂)
    (Nat.mul_le_mul_left 3 h₃)).trans_eq (by ring)

theorem claim_iff_test : Claim ↔ ∃ A p, Test A p := by
  constructor
  · intro hc
    obtain ⟨A,p,h⟩ := claim_iff_covers.mp hc
    refine ⟨A+2,p,fun X Y _ _ f s hr S T _ _ => .inl ?_⟩
    apply answer_of_covers (h X Y f false) (h X Y f true)
    have hh : 1 ≤ height s^p := one_le_pow₀ (height_pos _)
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (height_mono hr) p))
      (by omega)
  rintro ⟨A,p,h⟩
  apply claim_iff_polyCost.mpr
  refine ⟨A+4,p+2,fun X Y _ _ f => (computes_iff f).mpr ?_⟩
  exact (protocol (h.localize f _) le_rfl).trans (power A p _)

end LogRank.Erasure
