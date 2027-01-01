module

public import LogRank.BasinRunMarks
public import LogRank.FrostRunInitial

/-! Extract a common rectangle under the enlarged initial rank cap. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FrostRun

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
open Slope
open WeightToll (bill grow)
open Precision (Radix)
variable {X Y Z V I : Type} {a b d j k m n p q r s t u v B C G K L : ℕ} {f : X → Y → Bool} {c : ℝ}
set_option exponentiation.threshold 66000

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

theorem terminal [Fintype Z] {z : X → Z → ℝ} {T : X → Finset Y}
    (h : Settings p s B k c) (hf : (commMatrix f).rank ≤ r) (hr : r+1 ≤ B^(16252928*p))
    (hd : d ≤ B) (hj : j ≤ 7939*p) (ht : Ribbon.Counts (B^125) (2*k*j) (fun _ => univ) T)
    (hw : Fintype.card Z ≤ 2^(B^6)) (he : ∀ x, en (z x) ≤ (B:ℝ)^16340)
    (hp : ∀ x, ∀ y ∈ T x, Represents f z B 10 d x y) :
    ∃ (A : Finset X) (U : Finset Y) (w : Bool),
      Fintype.card X ≤ 2^(B^16382)*A.card ∧
      Fintype.card Y ≤ 2^(B^16382)*U.card ∧ ∀ x ∈ A, ∀ y ∈ U, f x y = w := by
  have hb := h.high
  have h₂ := h.toParameters.lo
  have hh (i : X) := BasinRun.marks h hj ht i
  let e := Fintype.equivFin Z
  let v := relabel e ((B:ℝ) • z)
  have hv (x : X) : en (v x) ≤ ((↑(B^16342):ℝ)) := by
    unfold v
    rw [relabel_en,Pi.smul_apply,Square.en_factor,Nat.cast_pow]
    apply (mul_le_mul_of_nonneg_left (he x) (sq_nonneg _)).trans_eq
    rw [← pow_add]
  have h₀ : 16 ≤ B^3 := le_trans (by omega : 16 ≤ B) (Nat.le_self_pow (by decide) _)
  have hL : B^3 ≤ B^6 := Nat.pow_le_pow_right (by omega) (by decide)
  obtain ⟨A,U,w,hA,hU,hc⟩ := Beacon.masked (u := B^22) h₀ (rank_cap h (hr.trans (Nat.pow_le_pow_right (by omega) (by omega)))) hf hL
    (by simpa using hw) hv (by positivity)
    hh (fun x y hy => Tuned.mask_bound (hp x y hy) e h₂ hd)
  obtain ⟨ha,hb'⟩ := BasinRun.charges hb
  exact ⟨A,U,w,hA.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ha)),
    hU.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hb')),hc⟩

end LogRank.FrostRun
