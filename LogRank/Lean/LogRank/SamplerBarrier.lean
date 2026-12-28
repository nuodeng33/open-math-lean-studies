module

public import LogRank.UniformWordCriterion

/-! A possible route to a Boolean counterexample. An efficient
public sampler in terms of branch ranks would suffice. We do not
have such a sampler. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Saddle

open Finset Real
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {a b u v : ℝ} {w s t : I → ℝ} {F : Matrix X Y ℝ} {r n k h : ℕ}

open Paths
variable {d m : ℕ} {T : Potential X Y}

open LogRank.Positive PolygonXC

variable {P : Bits d → X → ℝ} {Q : Bits d → Y → ℝ}

variable {G : Matrix (Bits (m^2)) (Bits (m^2)) ℝ}

variable {W : J → ℝ} {f : J → Bits (m^2) → Bits (m^2) → Bool}

def Samples (m : ℕ) (W : J → ℝ) (f : J → Bits (m^2) → Bits (m^2) → Bool) :=
  Mass W ∧ Near (exampleTable m) (lottery W (fun j => bitMatrix (f j)))

theorem Samples.cost (hs : Samples m W f) (hm : 1 ≤ m) (hc : ∀ j, Computes (f j) h) :
    (m:ℝ) ≤ 12*(2*(h-log (baseMass m))+1) := by
  obtain ⟨_,ht⟩ := public_depth hs.1 hc
  have hh := robust_constraint hm hs.2 ht
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at hh
  linarith only [hh,mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) h) log_two_small]

theorem sampling_barrier (hc : Claim) (B q : ℕ) :
    ∃ k₀, 0 < k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      ∀ (J : Type) [Fintype J] (W : J → ℝ)
        (f : J → Bits ((2^k)^2) → Bits ((2^k)^2) → Bool),
      Samples (2^k) W f →
      ∃ j, B*height (exampleTable (2^k)).rank^q < height (bitMatrix (f j)).rank := by
  obtain ⟨A,p,he⟩ := claim_iff_polyCost.mp hc
  obtain ⟨k₀,hk,hu⟩ := robust_barrier (A*B^p) (q*p)
  refine ⟨k₀,hk,fun k hv J _ W f hs => ?_⟩
  by_contra! hh
  apply (hu k hv _ hs.2).1
  apply public_depth hs.1
  intro j
  apply (he _ _ _).weaken
  have ht := Nat.mul_le_mul_left A (Nat.pow_le_pow_left (hh j) p)
  rw [mul_pow,← pow_mul _ q p,← Nat.mul_assoc] at ht
  exact ht

end LogRank.Saddle
