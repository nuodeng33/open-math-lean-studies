module

public import LogRank.FrostRunIteration
public import LogRank.FrostRunTerminal

/-! Extract a common rectangle from the terminal evaluations. -/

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

theorem after_clip (h : Settings p s B k c) (hA : (2:ℝ)^6400 ≤ c) (hi : Grade.BasinCap.Inverse)
    (hL : Dial p B L) (hf : (commMatrix f).rank ≤ r)
    (hr : r+1 ≤ B^(16252928*p)) (hp : Price (Paths.signed f) (2*√((r:ℝ)+1))) :
    ∃ (A : Finset X) (U : Finset Y) (w : Bool),
      Fintype.card X ≤ 2^(B^16382)*A.card ∧
      Fintype.card Y ≤ 2^(B^16382)*U.card ∧ ∀ x ∈ A, ∀ y ∈ U, f x y = w := by
  have hsched := Run.schedule p
  obtain ⟨d,z,hz⟩ := FrostRun.start h hf hr hp le_rfl
  have hs := (Paths.signed_rank f).trans ((Nat.add_le_add_right hf 1).trans hr)
  have hj : 7936*p+3760 ≤ 7939*p := by have := h.many;omega
  have hl := Slope.length h (hj.trans (Nat.mul_le_mul_right p (by decide : 7939 ≤ 8001)))
  obtain ⟨V,inst,u,z',P,hC,_,hu,hW,_,hen,hrep⟩ :=
    FrostRun.iterate h hA hi hL (hs.trans (Nat.pow_le_pow_right (by have := h.toParameters.lo;omega)
      (by omega))) hsched le_rfl hl hz
  rw [Nat.zero_add] at hen hW
  exact FrostRun.terminal h hf hr (d := lastLength (7936*p+3760) k) (by omega) hj
    hC (ThinRun.alphabet h (hj.trans (Nat.mul_le_mul_right p (by decide : 7939 ≤ 7989))) (hW.card h.toParameters.lo hu))
    (fun x => (active_rows_en z' x).trans ((WeightToll.forward h.toParameters.lo _ _ _).trans
      ((hen x).trans (BasinRun.last h hj))))
    (fun x y hy => active_represents (hrep x y hy).represents)

end LogRank.FrostRun
