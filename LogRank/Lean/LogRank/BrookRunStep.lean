module

public import LogRank.BrookRunBudget
public import LogRank.BrookRunEnergy
public import LogRank.WeightTollPass
public import LogRank.SlopeWidth

/-! One stage with the locally corrected and physically rescaled observations. -/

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


variable [Fintype Z] [Fintype X] {w : Z → ℕ}
    {z : X → Z → ℝ} {T : X → Finset Y} {g : X → Y → Bool}

def StageState (f : X → Y → Bool) (z : X → Z → ℝ) (w : Z → ℕ) (T : X → Finset Y)
    (B : ℕ) (c : ℝ) (t m K G : ℕ) : Prop :=
  1 ≤ G ∧ RangeOK w G ∧ Width B (charge B t) w z ∧ (∀ x, (T x).Nonempty) ∧
    (∀ x, en (bill B G w (z x)) ≤ radius B c t) ∧ ∀ x, ∀ y ∈ T x, Grade.Fits f z w B m K G x y

set_option maxHeartbeats 650000 in
theorem step (h : Settings p s B k c) (hA : Room A B k c) (hi : Grade.BrookCap.Inverse A)
     (hL : Radix p B L) (hkK : k ≤ K)
    (hr : (Paths.signed g).rank ≤ B^(34627200*p))
    (hd : 2*K+2*K+1 ≤ B) (ha₀ : 1 ≤ a) (ha : a ≤ 185) (hin : 7710000*a*p ≤ 120*(386000*p+2207*t))
    (hm : 10 ≤ m) (hf : 16*a ≤ m+3) (hs : StageState g z w T B c t m K G) :
    ∃ (V : Type) (_inst : Fintype V) (u : V → ℕ) (z' : X → V → ℝ) (U : X → Finset Y),
      Ribbon.Counts (B^136) (2*k) T U ∧
      StageState g z' u U B c (t+1) (m-(gain a)) (4*K) (65536*G) := by
  have h₂ := h.toParameters.lo
  obtain ⟨hg,hw,hz,hT,hrow,hrep⟩ := hs
  choose F hh hn using fun x => Grade.normalize h₂ x (hrep x)
  have hk := h.order
  have hγ : 1 ≤ 2*(k:ℝ) := by exact_mod_cast (by omega : 1 ≤ 2*k)
  have hp : WeightToll.Pass w (2*G) z T (smallTests F g B m) (2*(k:ℝ)) (1+(2*(k:ℝ))⁻¹)
      (B^a) (34627200*p) (2*k) (charge B t) 1920 (L^a) (B^136) B := by
    refine WeightToll.passes h₂ (budget hL h ha₀ ha hr) (by omega) hγ rfl _ (hw.mono (by omega))
      (change_base h₂ ha₀ hz) (test_rank hh) hT ?_ ?_
    · intro x y
      exact testColumn_mass (hn x y).1.energy
        ((correction_small g h₂ hm x y).trans (p_small h₂))
    intro x y
    exact quadratic (hn x y).2 (hn x y).1
  obtain ⟨V,inst,u,z',e,U,hU,hu,hW,he,hclean⟩ := hp
  have hrange : 2*G ≤ 65536*G := Nat.mul_le_mul_right G (by omega)
  refine ⟨V,inst,u,updated B G u c z',U,hU,by omega,hu.mono hrange,
    WeightToll.active B G u _ u
      (((charged h (by omega : a ≤ 470) hW).smul (c^1002)).smul (c^100)) c,hU.pos,
    BrookRun.lift_price hg h hL hin hrow he,?_⟩
  intro x y hy
  exact BrookRun.refit (F := F) h hA hi ha₀ ha hkK hd hm hf (hn x y).1 e hg (hn x y).2 hclean
    hy ((hU x).1 hy)

end LogRank.BrookRun
