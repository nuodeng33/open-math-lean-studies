module

public import LogRank.RillRunStep

/-! Iterate the exact stage transition over any verified run. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RillRun

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
variable {X Y Z V I : Type} {a b d e j k l m n p q r s t u v B C G K L : ℕ}
    {f : X → Y → Bool} {c : ℝ}

variable [Fintype Z] [Fintype X] {w : Z → ℕ}
    {z : X → Z → ℝ} {T : X → Finset Y} {g : X → Y → Bool}

theorem iterate (h : Plan n p s B k L c) (hi : Grade.RillCap.Inverse n) (hr : (Paths.signed g).rank ≤ B^k)
    (hp : Run n p t j m l) (hkK : k ≤ K)
    (hd : lastLength j K + lastLength j K + 1 ≤ B)
    (ht : Stage n g z w T B c t m K G) :
    ∃ (V : Type) (_inst : Fintype V) (u : V → ℕ) (z' : X → V → ℝ) (U : X → Finset Y),
      Ribbon.Counts (B^tally n) (2*k*j) T U ∧ Stage n g z' u U B c (t+j) l (lastLength j K)
        (grades n^j*G) := by
  induction hp generalizing K G Z T with
  | stop =>
    rw [Nat.mul_zero,pow_zero,one_mul]
    exact ⟨Z,inferInstance,w,z,T,Ribbon.Counts.self ht.2.2.2.1 _,ht⟩
  | @step a b t j m l ha hin hm hf _ ih =>
    have hl : 2*K ≤ lastLength (j+1) K := two_k_le le_rfl
    obtain ⟨V,inst,u,z',U,hc,hs⟩ :=
      RillRun.step h hi hkK hr (by omega) ha hin (by omega) hf ht
    rw [Nat.add_sub_cancel] at hs
    rw [lastLength] at hd
    obtain ⟨V',inst',u',z'',U',hc',hs'⟩ := ih (by omega) hd hs
    rw [show t+1+j = t+(j+1) by omega] at hs'
    rw [Nat.mul_succ,Nat.add_comm (2*k*j),pow_succ (grades n) j,Nat.mul_assoc (grades n^j)]
    exact ⟨V',inst',u',z'',U',hc.trans hc',hs'⟩

end LogRank.RillRun
