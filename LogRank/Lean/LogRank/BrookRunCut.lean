module

public import LogRank.BrookRunMarks
public import LogRank.BrookRunInitial

/-! Extract a common rectangle from the terminal evaluations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BrookRun

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
open Slope
open WeightToll (bill grow)
open Precision (Radix)
variable {X Y Z V I : Type} {a b d j k m n p q r s t u v B C G K L : ℕ} {f : X → Y → Bool} {c A : ℝ}
set_option exponentiation.threshold 66000


variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

theorem terminal [Fintype Z] {z : X → Z → ℝ} {T : X → Finset Y}
    (h : Settings p s B k c) (hf : (commMatrix f).rank ≤ r) (hr : r+1 ≤ B^(15658288*p))
    (hd : d ≤ B) (hj : j ≤ 7880*p) (ht : Ribbon.Counts (B^136) (2*k*j) (fun _ => univ) T)
    (hw : Fintype.card Z ≤ 2^(B^6)) (he : ∀ x, en (z x) ≤ (B:ℝ)^17782)
    (hp : ∀ x, ∀ y ∈ T x, Represents f z B 10 d x y) :
    ∃ (A : Finset X) (U : Finset Y) (w : Bool),
      Fintype.card X ≤ 2^(B^17824)*A.card ∧
      Fintype.card Y ≤ 2^(B^17824)*U.card ∧ ∀ x ∈ A, ∀ y ∈ U, f x y = w := by
  have hb := h.high
  have h₂ := h.toParameters.lo
  have hh (i : X) := marks h hj ht i
  let e := Fintype.equivFin Z
  let v := relabel e ((B:ℝ) • z)
  have hv (x : X) : en (v x) ≤ ((↑(B^17784):ℝ)) := by
    unfold v
    rw [relabel_en,Pi.smul_apply,Square.en_factor,Nat.cast_pow]
    apply (mul_le_mul_of_nonneg_left (he x) (sq_nonneg _)).trans_eq
    rw [← pow_add]
  have h₀ : 16 ≤ B^3 := le_trans (by omega : 16 ≤ B) (Nat.le_self_pow (by decide) _)
  have hL : B^3 ≤ B^6 := Nat.pow_le_pow_right (by omega) (by decide)
  obtain ⟨A,U,w,hA,hU,hc⟩ := Beacon.masked (u := B^22) h₀ (rank_cap h (hr.trans (Nat.pow_le_pow_right (by omega) (by omega)))) hf hL
    (by simpa using hw) hv (by positivity)
    hh (fun x y hy => Tuned.mask_bound (hp x y hy) e h₂ hd)
  obtain ⟨ha,hb'⟩ := BrookRun.charges hb
  exact ⟨A,U,w,hA.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ha)),
    hU.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hb')),hc⟩

theorem after_clip (h : Settings p s B k c) (hA : Room A B k c) (hi : Grade.BrookCap.Inverse A)
    (hL : Radix p B L) (hf : (commMatrix f).rank ≤ r)
    (hr : r+1 ≤ B^(15658288*p)) (hp : Price (Paths.signed f) (2*√((r:ℝ)+1))) :
    ∃ (A : Finset X) (U : Finset Y) (w : Bool),
      Fintype.card X ≤ 2^(B^17824)*A.card ∧
      Fintype.card Y ≤ 2^(B^17824)*U.card ∧ ∀ x ∈ A, ∀ y ∈ U, f x y = w := by
  obtain ⟨m,hm,hsched⟩ := Run.schedule h.many
  obtain ⟨d,z,hz⟩ := BrookRun.start h hf hr hp hm
  have hs := (Paths.signed_rank f).trans ((Nat.add_le_add_right hf 1).trans hr)
  have hj : 7879*p+3760 ≤ 7880*p := by have := h.many;omega
  have hl := Slope.length h (hj.trans (Nat.mul_le_mul_right p (by decide : 7880 ≤ 8001)))
  obtain ⟨V,inst,u,z',P,hC,_,hu,hW,_,hen,hrep⟩ :=
    BrookRun.iterate h hA hi hL (hs.trans (Nat.pow_le_pow_right (by have := h.toParameters.lo;omega)
      (by omega))) hsched le_rfl hl hz
  rw [Nat.zero_add] at hen hW
  exact BrookRun.terminal h hf hr (d := lastLength (7879*p+3760) k) (by omega) hj
    hC (ThinRun.alphabet h (hj.trans (Nat.mul_le_mul_right p (by decide : 7880 ≤ 7989))) (hW.card h.toParameters.lo hu))
    (fun x => (active_rows_en z' x).trans ((WeightToll.forward h.toParameters.lo _ _ _).trans
      ((hen x).trans (BrookRun.last h hj))))
    (fun x y hy => active_represents (hrep x y hy).represents)

end LogRank.BrookRun
