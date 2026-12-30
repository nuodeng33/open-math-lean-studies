module

public import LogRank.ArcReadPaths

/-! The original and corrected readouts at every positive order have comparable
weighted energy.  Both bounds depend on the degree of the signal. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {Z : Type} [Fintype Z] {d k n m s : ℕ}
    {f : Coef Z d} {X A L : ℝ} {G H K : Op Z d} {B : Bi Z d}


private theorem pairCost (hs : Gᵀ = G) (hi : G * G = G) (hc : Cost B (A^2)) :
    Cost (G * B) (A^2) := by
  simpa only [one_mul] using (cost_one (proj_contractive hs hi)).comp hc zero_le_one

private theorem clear (G : Op Z d) (B : Bi Z d) (L : ℝ) (hf : DegreeLE f k)
    (n m : ℕ) (h : k < n + m) :
    rated L (stem Z d * G) (bent B * G) f n m = 0 := by
  rw [rated,both_zero (read_stem_zero G) (read_bent_zero B G) hf h,mul_zero]

theorem bent_reads_degree (hs : Gᵀ = G) (hi : G * G = G)
    (he : G * B = G * B * kronecker G G) (hc : Cost B (A^2))
    (ha : 1 ≤ A) (hl : A ≤ L) (hf : DegreeLE f k)
    (hx : ∀ s : ℕ, 1 ≤ s → s ≤ k → L^(2*s) * en (read (stem Z d * G) f s) ≤ X)
    (s : ℕ) (hp : 1 ≤ s) (hk : s ≤ k) :
    L^(2*s) * en (read (bent B * G) f s) ≤ (2:ℝ)^(4*k) * X := by
  have hl' := (zero_le_one.trans ha).trans hl
  have hn := (mul_nonneg (pow_nonneg hl' _) (en_nn _)).trans (hx s hp hk)
  have hr := rated_step (pairCost hs hi hc) ha hl (testSlot_bent hs he f)
  have hb : ∀ i, 1 ≤ i → i ≤ k →
      rated L (stem Z d * G) (bent B * G) f i 0 ≤ X := by
    simpa only [rated,both_first,Nat.add_zero] using hx
  simpa only [rated,both_second,Nat.zero_add] using
    march _ hn (clear G B L hf) (fun n m => (hr n m).1) hb hp hk

theorem stem_reads_degree (hs : Gᵀ = G) (hi : G * G = G)
    (he : G * B = G * B * kronecker G G) (hc : Cost B (A^2))
    (ha : 1 ≤ A) (hl : A ≤ L) (hf : DegreeLE f k)
    (hx : ∀ s : ℕ, 1 ≤ s → s ≤ k → L^(2*s) * en (read (bent B * G) f s) ≤ X)
    (s : ℕ) (hp : 1 ≤ s) (hk : s ≤ k) :
    L^(2*s) * en (read (stem Z d * G) f s) ≤ (2:ℝ)^(4*k) * X := by
  have hl' := (zero_le_one.trans ha).trans hl
  have hn := (mul_nonneg (pow_nonneg hl' _) (en_nn _)).trans (hx s hp hk)
  have hr := rated_step (pairCost hs hi hc) ha hl (testSlot_bent hs he f)
  have hb : ∀ i, 1 ≤ i → i ≤ k →
      rated L (stem Z d * G) (bent B * G) f 0 i ≤ X := by
    simpa only [rated,both_second,Nat.zero_add] using hx
  simpa only [rated,both_first,Nat.add_zero] using
    unbend _ hn (clear G B L hf) (fun n m => (hr n m).2) hb hp

theorem bent_reads (hs : Gᵀ = G) (hi : G * G = G)
    (he : G * B = G * B * kronecker G G) (hc : Cost B (A^2))
    (ha : 1 ≤ A) (hl : A ≤ L)
    (hx : ∀ s : ℕ, 1 ≤ s → s ≤ d → L^(2*s) * en (read (stem Z d * G) f s) ≤ X)
    (s : ℕ) (hp : 1 ≤ s) (hk : s ≤ d) :
    L^(2*s) * en (read (bent B * G) f s) ≤ (2:ℝ)^(4*d) * X :=
  bent_reads_degree hs hi he hc ha hl (degreeLE_self f) hx s hp hk

theorem stem_reads (hs : Gᵀ = G) (hi : G * G = G)
    (he : G * B = G * B * kronecker G G) (hc : Cost B (A^2))
    (ha : 1 ≤ A) (hl : A ≤ L)
    (hx : ∀ s : ℕ, 1 ≤ s → s ≤ d → L^(2*s) * en (read (bent B * G) f s) ≤ X)
    (s : ℕ) (hp : 1 ≤ s) (hk : s ≤ d) :
    L^(2*s) * en (read (stem Z d * G) f s) ≤ (2:ℝ)^(4*d) * X :=
  stem_reads_degree hs hi he hc ha hl (degreeLE_self f) hx s hp hk

end LogRank.Square.Fast.Arc
