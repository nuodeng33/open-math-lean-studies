module

public import LogRank.PositivePieces

/-!
Signed representations with a pointwise variation bound. Negative
and positive terms may both be present at the same entry.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Positive

open Finset
variable {X Y I : Type} [Fintype I] [Fintype X] [Fintype Y]
    {f : X → Y → Bool} {r k d B : ℕ}

omit [Fintype X] [Fintype Y] in
theorem power_price (a : I → X → ℝ) (b : I → Y → ℝ)
    (h : ∀ x y, variation a b x y ≤ (B:ℝ))
    (hk : Fintype.card I * (4*B) ≤ 2^k) (d : Bool) :
    Cost (matching a b d) ((2:ℝ)^k) :=
  (matching_cost a b h (by positivity) d).mono (by exact_mod_cast hk)

theorem signed_drop [Nonempty X] [Nonempty Y]
    (a : I → X → ℝ) (b : I → Y → ℝ)
    (he : ∀ x y, (∑ i, a i x*b i y) = sign (f x y))
    (h : ∀ x y, variation a b x y ≤ (B:ℝ))
    (hB : 0 < B) (hk : Fintype.card I * (4*B) ≤ 2^k)
    (hr : (bitMatrix f).rank ≤ r) (hu : 4 ≤ r) :
    Drop f r (k*(B*(height r+1))+6) ∨
      Drop (Function.swap f) r (k*(B*(height r+1))+6) :=
  (matching_margin f a b he h).drop hB (power_price a b h hk) hr hu

omit [Fintype X] [Fintype Y] in
theorem signed_of_computes (h : Computes f d) :
    ∃ (a : (Fin (2^d) ⊕ Fin (2^d)) → X → ℝ)
      (b : (Fin (2^d) ⊕ Fin (2^d)) → Y → ℝ),
      (∀ x y, (∑ i, a i x*b i y) = sign (f x y)) ∧ ∀ x y, variation a b x y = 1 := by
  obtain ⟨U,V,hu,hv,hp⟩ := width_witness (h.width true)
  obtain ⟨P,Q,hP,hQ,hm⟩ := width_witness (h.width false)
  let a := Sum.elim (fun i x => U x i) (fun i x => - P x i)
  let b := Sum.elim (fun i y => V y i) (fun i y => Q y i)
  refine ⟨a,b,fun x y => ?_,fun x y => ?_⟩
  · simp only [a,b,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,neg_mul,sum_neg_distrib,
      ← hp,← hm]
    cases hxy : f x y <;> simp [hxy,sign]
  have h₁ (i) := abs_of_nonneg (mul_nonneg (hu x i) (hv y i))
  have h₂ (i) := abs_of_nonneg (mul_nonneg (hP x i) (hQ y i))
  simp only [variation,a,b,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    neg_mul,abs_neg,h₁,h₂,← hp,← hm]
  cases hxy : f x y <;> simp [hxy]

def PolySigned : Prop :=
  ∃ A p : ℕ, ∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → Bool), 4 ≤ (bitMatrix f).rank →
    ∃ (I : Type) (_ : Fintype I) (a : I → X → ℝ) (b : I → Y → ℝ) (B k : ℕ),
      0 < B ∧ Fintype.card I * (4*B) ≤ 2^k ∧
      k*B ≤ A*height (bitMatrix f).rank ^ p ∧
      (∀ x y, (∑ i, a i x*b i y) = sign (f x y)) ∧
      ∀ x y, variation a b x y ≤ (B:ℝ)

theorem claim_iff_signed : Claim ↔ PolySigned := by
  constructor
  · intro hc
    obtain ⟨A,p,h⟩ := claim_iff_polyCost.mp hc
    refine ⟨A+3,p,fun X Y _ _ _ _ f _ => ?_⟩
    let d := A * height (bitMatrix f).rank ^ p
    obtain ⟨a,b,he,hh⟩ := signed_of_computes (h X Y f)
    refine ⟨_,_,a,b,1,d+3,by decide,?_,?_,he,fun x y => by rw [hh]; simp⟩
    · rw [Fintype.card_sum,Fintype.card_fin,pow_add]
      unfold d
      omega
    have ht : 1 ≤ height (bitMatrix f).rank ^ p := one_le_pow₀ (height_pos _)
    unfold d
    rw [Nat.mul_one,Nat.add_mul]
    omega
  rintro ⟨A,p,h⟩
  apply PolyScores.claim
  refine ⟨2*A,p+1,fun X Y _ _ _ _ f hr => ?_⟩
  obtain ⟨I,_,a,b,B,k,hb,hk,hc,he,hv⟩ := h X Y f hr
  let H := height (bitMatrix f).rank
  refine ⟨matching a b,k,B*(H+1),?_,power_price a b hv hk,
    (matching_margin f a b he hv).wins hb _⟩
  rw [← Nat.mul_assoc]
  apply (Nat.mul_le_mul hc (show H+1 ≤ 2*H by have : 0 < H := height_pos _; omega)).trans
  unfold H
  rw [pow_succ]
  exact le_of_eq (by ring)

end LogRank.Positive
