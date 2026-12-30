module

public import LogRank.ThinRunStep
public import LogRank.ThinRunSchedule
public import LogRank.QuadraticScaleFitBudget
public import LogRank.WeightTollBase

/-! All point enlargements and price reductions along one run. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ThinRun

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
open Slope
open QuadraticScale (gain powers unscale price)
open WeightToll (bill grow)
open Precision (Radix)
variable {X Y Z V I : Type} {a b d j k m n p q r s t u v B C G K L : ℕ} {f : X → Y → Bool} {c : ℝ}
set_option exponentiation.threshold 66000

variable [Fintype Z] [Fintype X] {w : Z → ℕ}
    {z : X → Z → ℝ} {T : X → Finset Y} {g : X → Y → Bool}

theorem iterate (h : Settings p s B k c) (hL : Radix p B L) (hr : (Paths.signed g).rank ≤ B^(34627200*p))
    (hp : Run p t j m n) (hkK : k ≤ K)
    (hd : lastLength j K + lastLength j K + 1 ≤ B)
    (ht : StageState g z w T B c t m K G) :
    ∃ (V : Type) (_inst : Fintype V) (u : V → ℕ) (z' : X → V → ℝ) (U : X → Finset Y),
      Ribbon.Counts (B^250) (2*k*j) T U ∧ StageState g z' u U B c (t+j) n (lastLength j K)
        (65536^j*G) := by
  induction hp generalizing K G Z T with
  | stop =>
    rw [Nat.mul_zero,pow_zero,one_mul]
    exact ⟨Z,inferInstance,w,z,T,Ribbon.Counts.self ht.2.2.2.1 _,ht⟩
  | @step a t j m l h₁ h₂ hin hm hf _ ih =>
    have hl : 2*K ≤ lastLength (j+1) K := two_k_le le_rfl
    obtain ⟨V,inst,u,z',U,hc,hs⟩ :=
      ThinRun.step h hL hkK hr (by omega) h₁ h₂ hin (by omega) hf ht
    rw [Nat.add_sub_cancel] at hs
    rw [lastLength] at hd
    obtain ⟨V',inst',u',z'',U',hc',hs'⟩ := ih (by omega) hd hs
    rw [show t+1+j = t+(j+1) by omega] at hs'
    rw [Nat.mul_succ,Nat.add_comm (2*k*j),pow_succ 65536 j,Nat.mul_assoc (65536^j)]
    exact ⟨V',inst',u',z'',U',hc.trans hc',hs'⟩

end LogRank.ThinRun
