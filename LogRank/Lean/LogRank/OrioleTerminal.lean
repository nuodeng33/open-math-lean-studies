module

public import LogRank.OrioleReady

/-! Extract a large monochromatic rectangle using the terminal degree and both cumulative bounds. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Oriole

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
variable {X Y Z V I : Type} {a b d e j k l m n p q r s t u v z₀ B C G K : ℕ}
    {f : X → Y → Bool} {c : ℝ}
open RillRun (grades slot charge updated grade_scaled grade_shift grade_enough slot_large grades_large)


variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

theorem Ready.rectangle (h : Ready n r B f) (hf : (commMatrix f).rank ≤ r) :
    ∃ (A : Finset X) (U : Finset Y) (w : Bool),
      Fintype.card X ≤ 2^(B^(energy n+42))*A.card ∧
      Fintype.card Y ≤ 2^(B^(energy n+42))*U.card ∧
      ∀ x ∈ A, ∀ y ∈ U, f x y = w := by
  obtain ⟨hb,hr,Z,inst,d,z,P,hd,hw,he,hh,hp⟩ := h
  let e := Fintype.equivFin Z
  let v := relabel e ((B:ℝ) • z)
  have hv (x : X) : en (v x) ≤ ((↑(B^(energy n+2)):ℝ)) := by
    unfold v
    rw [relabel_en,Pi.smul_apply,Square.en_factor,Nat.cast_pow]
    apply (mul_le_mul_of_nonneg_left (he x) (sq_nonneg _)).trans_eq
    rw [← pow_add,Nat.add_comm]
  have h₀ : 16 ≤ B^3 := le_trans (by omega : 16 ≤ B) (Nat.le_self_pow (by decide) _)
  have hL : B^3 ≤ B^6 := Nat.pow_le_pow_right (by omega) (by decide)
  obtain ⟨A,U,w,hA,hU,hc⟩ := Beacon.masked (u := B^22) h₀ hr hf hL
    (by simpa using hw) hv (by positivity) hh
    (fun x y hy => Tuned.mask_bound (hp x y hy) e (by omega) hd)
  obtain ⟨ha,hb'⟩ := Precision.charge_bound (e := energy n+2) (l := 6)
    (u := energy n+38) (n := energy n+38) hb (by omega) le_rfl
  exact ⟨A,U,w,hA.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ha)),
    hU.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hb')),hc⟩

end LogRank.Oriole
