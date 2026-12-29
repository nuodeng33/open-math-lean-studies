module

public import LogRank.ErasureHalf

/-! An equivalent local width test with an absolute radius and arbitrary sparse input corruptions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Erasure

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Greedy
variable {z a s j : ℕ} {f : X → Y → Bool}

def WidthTest (A p : ℕ) :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool) (s : ℕ),
    (commMatrix f).rank ≤ s → ∀ (S : Finset X) (T : Finset Y), S.Nonempty → T.Nonempty →
      Fit f S T s (A*height s^p) ∨ Fit (Function.swap f) T S s (A*height s^p)

theorem WidthTest.localize {A p : ℕ} (h : WidthTest A p) (ha : 0 < A)
    (f : X → Y → Bool) (r : ℕ) : Local f r (7*A*height r^(p+1)) := by
  intro I J _ _ l e s S T g hs ht _ hr hf
  have hp : 1 ≤ A*height s^p := Nat.mul_pos ha (pow_pos (height_pos _) _)
  have hv : 7*(A*height s^p)*height s ≤ 7*A*height r^(p+1) := by
    rw [Nat.mul_assoc,Nat.mul_assoc,← pow_succ,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (height_mono hr) _))
  exact (h I J g s hf S T hs ht).imp
    (fun hx => (hx.offer hp).mono hv) (fun hx => (hx.offer hp).mono hv)

theorem claim_iff_half : Claim ↔ ∃ A p, 0 < A ∧ WidthTest A p := by
  constructor
  · intro hc
    obtain ⟨A,p,h⟩ := claim_iff_covers.mp hc
    refine ⟨A+1,p,by omega,fun X Y _ _ f s hr S T _ _ => .inl ?_⟩
    apply fit_of_covers (h X Y f false) (h X Y f true)
    rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (height_mono hr) p))
      (one_le_pow₀ (height_pos _))
  rintro ⟨A,p,ha,h⟩
  apply claim_iff_polyCost.mpr
  refine ⟨7*A+4,p+1+2,fun X Y _ _ f => (computes_iff f).mpr ?_⟩
  exact (protocol (h.localize ha f _) le_rfl).trans (power (7*A) (p+1) _)

end LogRank.Erasure
