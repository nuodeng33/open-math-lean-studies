module

public import LogRank.RibbonBound
public import LogRank.RibbonInitial
public import LogRank.RibbonIteration
public import LogRank.TunedSeparate

/-! Construct exact masks at the final grade and recover a common rectangle in the clipped table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Ribbon

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
variable {X Y Z V I : Type} {a b c d j k m n p q r s t u v B C G K : ℕ} {f : X → Y → Bool}
set_option exponentiation.threshold 18000

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

theorem terminal [Fintype Z] {z : X → Z → ℝ} {T : X → Finset Y}
    (h : Parameters k s B) (hf : (commMatrix f).rank ≤ r) (hr : r+1 ≤ B^(191*k))
    (hd : d ≤ B) (ht : Ribbon.Counts (B^17) (2*k*(3*k)) (fun _ => univ) T)
    (hw : Fintype.card Z ≤ 2^(B^10)) (he : ∀ x, en (z x) ≤ (B:ℝ)^4001)
    (hp : ∀ x, ∀ y ∈ T x, Represents f z (B^32) 10 d x y) :
    ∃ (A : Finset X) (U : Finset Y) (c : Bool),
      Fintype.card X ≤ 2^(B^4791)*A.card ∧
      Fintype.card Y ≤ 2^(B^2265)*U.card ∧ ∀ x ∈ A, ∀ y ∈ U, f x y = c := by
  have hb := high h
  have hx : B ≤ B^17 := Nat.le_self_pow (by decide) _
  have hs : B ≤ B^32 := Nat.le_self_pow (by decide) _
  have h₂ : 2 ≤ B^32 := h.lo.trans hs
  have hh (i : X) := ht.every_row (h.lo.trans hx) ((calls h).trans hx) i
  let e := Fintype.equivFin Z
  let v := relabel e ((↑(B^32):ℝ) • z)
  have hv (x : X) : en (v x) ≤ ((↑(B^4065):ℝ)) := by
    unfold v
    rw [relabel_en,Pi.smul_apply,Square.en_factor]
    push_cast
    apply (mul_le_mul_of_nonneg_left (he x) (sq_nonneg _)).trans_eq
    rw [← pow_mul,← pow_add]
  have h₀ : 16 ≤ B^3 := le_trans (by omega : 16 ≤ B) (Nat.le_self_pow (by decide) _)
  have hL : B^3 ≤ B^10 := Nat.pow_le_pow_right (by omega) (by decide)
  obtain ⟨A,U,c,hA,hU,hc⟩ := Beacon.masked (u := (B^32)^22) h₀ (rank_cap h hr) hf hL
    (by simpa using hw) hv (by positivity)
    hh (fun x y hy => Tuned.mask_bound (hp x y hy) e h₂ (hd.trans hs))
  obtain ⟨ha,hb'⟩ := charges hb
  exact ⟨A,U,c,hA.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ha)),
    hU.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hb')),hc⟩

theorem after_clip (h : Parameters k s B) (hk : 4 ≤ k) (hf : (commMatrix f).rank ≤ r)
    (hr : r+1 ≤ B^(191*k)) (hp : Price (Paths.signed f) (2*√((r:ℝ)+1))) :
    ∃ (A : Finset X) (U : Finset Y) (c : Bool),
      Fintype.card X ≤ 2^(B^4791)*A.card ∧
      Fintype.card Y ≤ 2^(B^2265)*U.card ∧ ∀ x ∈ A, ∀ y ∈ U, f x y = c := by
  obtain ⟨d,z,hz⟩ := start h hf hr hp
  have hs := (Paths.signed_rank f).trans ((Nat.add_le_add_right hf 1).trans (support h hr))
  obtain ⟨V,inst,u,z',P,hC,_,hu,hW,_,hen,hrep⟩ := iterate h hk hs le_rfl (length h) hz
  rw [Nat.zero_add] at hen
  have hl := length h
  have hb : 2 ≤ B^17 := h.lo.trans (Nat.le_self_pow (by decide) _)
  exact terminal h hf hr (d := lastLength (3*k) k) (by omega)
    hC (alphabet h.small (letters h) (hW.card hb hu))
    (fun x => (active_rows_en z' x).trans ((hen x).trans_eq (last h)))
    (fun x y hy => active_represents (hrep x y hy).represents)

end LogRank.Ribbon
