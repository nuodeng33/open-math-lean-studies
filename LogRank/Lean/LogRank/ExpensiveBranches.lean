module

public import LogRank.AcceptedMass

/-! A single exceptional label of negligible accepting weight
cannot explain the sampler lower bound. The rank consequence
is conditional on the original conjecture. -/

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

open scoped Classical

theorem Samples.tail (hs : Samples m W f) (hm : 1 ≤ m) {S : Set J}
    (hc : ∀ j ∈ S, Computes (f j) h)
    (hu : 24*(2*(log (↑(2^h:ℕ):ℝ)-log (baseMass m))+1) ≤ m) :
    2*baseMass m ≤ 256*accepted W f Sᶜ ∧
      densityOf (lottery W (fun j => bitMatrix (f j))) ≤ 256*accepted W f Sᶜ := by
  have hn := hs.2
  rw [← picked_sum W f S] at hn
  have hv := retained_mass hm hn (picked_nn hs.1 f S) (picked_nn hs.1 f Sᶜ)
    (picked_price hs.1 hc) hu
  rw [picked_density] at hv
  exact ⟨hv,(mass_bound hm fun x y => (hs.2.estimate x y).2).trans hv⟩

theorem Samples.high_cost (hs : Samples m W f) (hm : 1 ≤ m)
    (hu : 24*(2*(h-log (baseMass m))+1) ≤ m) :
    densityOf (lottery W (fun j => bitMatrix (f j))) ≤
      256*accepted W f {j | h < LogRankConjecture.detCommComplexity (f j)} := by
  let S := {j | LogRankConjecture.detCommComplexity (f j) ≤ h}
  rw [show {j | h < LogRankConjecture.detCommComplexity (f j)} = Sᶜ by ext; simp [S]]
  apply (hs.tail hm (fun j hj => (computes_iff _).mpr (show j ∈ S from hj)) ?_).2
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  linarith only [hu,mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) h) log_two_small]

theorem high_rank_mass (hc : Claim) (B q : ℕ) :
    ∃ k₀, 0 < k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      ∀ (J : Type) [Fintype J] (W : J → ℝ)
        (f : J → Bits ((2^k)^2) → Bits ((2^k)^2) → Bool),
      Samples (2^k) W f →
      let S := {j | B*height (exampleTable (2^k)).rank^q < height (bitMatrix (f j)).rank}
      2*baseMass (2^k) ≤ 256*accepted W f S ∧
      densityOf (lottery W (fun j => bitMatrix (f j))) ≤ 256*accepted W f S := by
  obtain ⟨A,p,he⟩ := claim_iff_polyCost.mp hc
  obtain ⟨k₀,hk,hu⟩ := fee_small (A*B^p) (q*p) 72
  refine ⟨k₀,hk,fun k hv J _ W f hs => ?_⟩
  let H := height (exampleTable (2^k)).rank
  let h := A*B^p*H^(q*p)
  let S := {j | height (bitMatrix (f j)).rank ≤ B*H^q}
  have hw (j) (hj : j ∈ S) : Computes (f j) h := by
    apply (he _ _ _).weaken
    have ht := Nat.mul_le_mul_left A (Nat.pow_le_pow_left (show
      height (bitMatrix (f j)).rank ≤ B*H^q from hj) p)
    rw [mul_pow,← pow_mul _ q p,← Nat.mul_assoc] at ht
    exact ht
  have h₂ : (72:ℝ)*(h+2*(k:ℝ)+4) < (↑(2^k:ℕ):ℝ) := by exact_mod_cast hu k hv
  have hf : 24*(2*(log (↑(2^h:ℕ):ℝ)-log (baseMass (2^k)))+1) ≤ (↑(2^k:ℕ):ℝ) := by
    linarith only [h₂,log_mass k h,Nat.cast_nonneg (α := ℝ) h,Nat.cast_nonneg (α := ℝ) k]
  have hh : Sᶜ = {j | B*H^q < height (bitMatrix (f j)).rank} := by ext; simp [S]
  have hr := hs.tail (Nat.two_pow_pos _) hw hf
  rw [hh] at hr
  exact hr

end LogRank.Saddle
