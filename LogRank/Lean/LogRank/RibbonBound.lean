module

public import LogRank.RibbonLetters
public import LogRank.BeaconMasked

/-! The anchor selection keeps the mark count out of the exponent for the Gaussian dimension. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Ribbon

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
variable {X Y Z V I : Type} {a b c d j k m n p q r s t u v B C G K : ℕ} {f : X → Y → Bool}
set_option exponentiation.threshold 18000

private theorem pad {B x u : ℕ} (hb : 2^40 ≤ B)
    (hx : x ≤ 40*B^3*(8*B^u)+1) : x ≤ B^(u+4) := by
  have hp : 0 < B := by omega
  have hh : 0 < B^(u+3) := by positivity
  rw [show 40*B^3*(8*B^u) = 320*B^(u+3) by rw [pow_add]; ring] at hx
  rw [show u+4=u+3+1 by omega,pow_succ']
  have := Nat.mul_le_mul_right (B^(u+3)) (show 321 ≤ B by omega)
  omega

theorem cut_degree (hb : 2^40 ≤ B) :
    Beacon.depth (B^3) ((B^32)^22) (B^4065) ≤ B^4776 := by
  have hp : 0 < B := by omega
  have ht : B^4065+1 ≤ 2*B^4065 := by
    have : 0 < B^4065 := by positivity
    omega
  calc
    _ ≤ 2^33*(B^3)^2*(B^32)^22*(2*B^4065) := Nat.mul_le_mul_left _ ht
    _ = 2^34*B^4775 := by
      rw [← pow_mul,← pow_mul,mul_assoc (2^33) (B^_),← pow_add,mul_mul_mul_comm,← pow_add,← pow_succ]
    _ ≤ B*B^4775 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := (pow_succ' B 4775).symm

theorem charges (hb : 2^40 ≤ B) :
    Beacon.rows (B^3) ((B^32)^22) (B^4065) (B^10) ((B^17)^133) ≤ B^4791 ∧
    Beacon.cols (B^3) ((B^17)^133) ≤ B^2265 := by
  have h₀ : 0 < B := by omega
  have ht : B^10+2 ≤ B^11 := by
    have h : 0 < B^10 := by positivity
    have hh := Nat.mul_le_mul_right (B^10) (show 3 ≤ B by omega)
    rw [← pow_succ',show 10+1=11 by decide] at hh
    omega
  have hx := Nat.mul_le_mul (cut_degree hb) ht
  rw [← pow_add,show 4776+11 = 4787 by decide] at hx
  have hq : (B^17)^133 = B^2261 := by rw [← pow_mul]
  have hs : B^2261 ≤ B^4787 := Nat.pow_le_pow_right h₀ (by decide)
  have hh : 0 < B^2261 := by positivity
  rw [Beacon.rows,Beacon.cols,hq,← mul_assoc 4 10]
  refine ⟨pad (u := 4787) hb ?_,pad (u := 2261) hb ?_⟩
  · exact Nat.add_le_add_right (Nat.mul_le_mul_left (40*B^3) (by omega)) 1
  exact le_trans (Nat.mul_le_mul_left (40*B^3) (by omega)) (Nat.le_succ _)

end LogRank.Ribbon
