module

public import LogRank.RefineStep

/-! Keep the small column loss for the full sequence of exact fits. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Refine

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend
variable {X Y Z V I : Type} {a b c d j k m n p q r s t u v B C G K : ℕ} {f : X → Y → Bool}
set_option exponentiation.threshold 70000

variable [Fintype Z] [Fintype X] {w : Z → ℕ}
    {z : X → Z → ℝ} {T : X → Finset Y} {g : X → Y → Bool}

theorem iterate (h : Parameters k s B) (hr : (Paths.signed g).rank ≤ (B^17)^(170*k))
    (hkK : k ≤ K) (hd : lastLength j K + lastLength j K + 1 ≤ B)
    (ht : Track g z w T B s t (j+10) K G C) :
    ∃ (V : Type) (_inst : Fintype V) (u : V → ℕ) (z' : X → V → ℝ) (U : X → Finset Y),
      Counts (B^17) (2*k*j) T U ∧ Track g z' u U B s (t+j) 10 (lastLength j K)
        ((8*k)^j*G) (C+stepCost (170*k)*(2*k*j)) := by
  induction j generalizing t K G C Z T with
  | zero =>
    rw [Nat.mul_zero,Nat.mul_zero,Nat.add_zero C,pow_zero,one_mul]
    exact ⟨Z,inferInstance,w,z,T,Counts.self ht.2.2.2.1 _,ht⟩
  | succ j ih =>
    have hl : 2*K ≤ lastLength (j+1) K := two_k_le le_rfl
    obtain ⟨V,inst,u,z',U,hc,hs⟩ := step h hkK hr (by omega) (by omega) ht
    rw [show j+1+10-1 = j+10 by omega] at hs
    rw [lastLength] at hd
    obtain ⟨V',inst',u',z'',U',hc',hs'⟩ := ih (by omega) hd hs
    rw [show t+1+j = t+(j+1) by omega] at hs'
    rw [Nat.mul_succ,Nat.add_comm (2*k*j),Nat.mul_add (stepCost (170*k)),← Nat.add_assoc C,
      pow_succ (8*k) j, Nat.mul_assoc ((8*k)^j)]
    exact ⟨V',inst',u',z'',U',hc.trans hc',hs'⟩

end LogRank.Refine
